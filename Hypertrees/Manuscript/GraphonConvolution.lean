import Hypertrees.DenseFiniteKernel
import Hypertrees.GraphonEntropy
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Semicontinuity.Basic

/-! The convolution and entropy equality case in §4.1 on a probability
space. Symmetric kernels on the unit interval are the cochain graphons.
All integrals over pairs use the product measure. -/

open MeasureTheory
open scoped Classical ENNReal BigOperators

noncomputable section

namespace Hypertrees.Manuscript.Graphon

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]

/-- A measurable representative, with orientation symmetry imposed separately. -/
structure Kernel (Ω G : Type*) [MeasurableSpace Ω] [Fintype G] where
  law : Ω × Ω → FiniteLaw G
  measurable_mass : ∀ g, Measurable (fun xy => law xy g)

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Kernel Ω G)

def Symmetric : Prop :=
  ∀ᵐ xy ∂μ.prod μ, ∀ g, W.law xy g = W.law (xy.2,xy.1) (-g)

private def twoStep (xy : Ω × Ω) (z : Ω) : FiniteLaw G :=
  (W.law (xy.1,z)).convolution (W.law (z,xy.2))

private theorem measurable_twoStep (g : G) :
    Measurable (fun a : (Ω × Ω) × Ω => twoStep W a.1 a.2 g) := by
  simp only [twoStep, FiniteLaw.convolution_apply]
  apply Finset.measurable_fun_sum
  intro b _
  apply Measurable.mul
  · exact (W.measurable_mass b).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  · exact (W.measurable_mass (g-b)).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))

private theorem integrable_twoStep (xy : Ω × Ω) (g : G) :
    Integrable (fun z => twoStep W xy z g) μ := by
  apply Integrable.mono' (integrable_const (1:ℝ))
    (((measurable_twoStep W g).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  exact ae_of_all _ fun z => by
    change ‖twoStep W xy z g‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg ((twoStep W xy z).nonneg g)]
    exact (twoStep W xy z).mass_le_one g

/-- Law of the sum of two independent labels, integrated over the middle vertex. -/
def square : Kernel Ω G where
  law xy := {
    mass := fun g => ∫ z, twoStep W xy z g ∂μ
    nonneg := fun g => integral_nonneg fun z => (twoStep W xy z).nonneg g
    total := by
      rw [← integral_finsetSum Finset.univ (fun g _ => integrable_twoStep μ W xy g)]
      simp only [FiniteLaw.total, integral_const, probReal_univ, one_smul] }
  measurable_mass g := ((measurable_twoStep W g).stronglyMeasurable.integral_prod_right'
    (ν := μ)).measurable

def character (χ : AddChar G ℂ) (xy : Ω × Ω) : ℂ := (W.law xy).fourierCoeff χ

/-- Fourier transformation turns the graphon square into integral-kernel composition. -/
theorem character_square (χ : AddChar G ℂ) (xy : Ω × Ω) :
    character (square μ W) χ xy =
      ∫ z, character W χ (xy.1,z) * character W χ (z,xy.2) ∂μ := by
  let f (g : G) (z : Ω) : ℂ := (twoStep W xy z g : ℂ) * χ g
  have hf (g : G) : Integrable (f g) μ :=
    ((integrable_twoStep μ W xy g).ofReal (𝕜 := ℂ)).mul_const _
  calc
    _ = ∑ g, ∫ z, f g z ∂μ := by
      apply Finset.sum_congr rfl
      intro g _
      change ((∫ z, twoStep W xy z g ∂μ : ℝ) : ℂ) * χ g = ∫ z, f g z ∂μ
      simp only [f, integral_mul_const, integral_complex_ofReal]
    _ = ∫ z, ∑ g, f g z ∂μ := (integral_finsetSum Finset.univ (fun g _ => hf g)).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun z =>
      FiniteLaw.fourierCoeff_convolution (W.law (xy.1,z)) (W.law (z,xy.2)) χ)

private theorem measurable_divergence {α : Type*} [MeasurableSpace α]
    (P Q : α → FiniteLaw G) (hP : ∀ g, Measurable fun x => P x g)
    (hQ : ∀ g, Measurable fun x => Q x g) :
    Measurable fun x => FiniteLaw.relativeEntropy (P x) (Q x) := by
  let S := {x | FiniteLaw.Dominated (P x) (Q x)}
  have hS : MeasurableSet S := by
    have heq : S = ⋂ g : G, ({x | Q x g = 0}ᶜ ∪ {x | P x g = 0}) := by
      ext x
      simp [S, FiniteLaw.Dominated, Set.mem_iInter, imp_iff_not_or]
    rw [heq]
    apply MeasurableSet.iInter
    intro g
    exact ((measurableSet_eq_fun (hQ g) measurable_const).compl).union
      (measurableSet_eq_fun (hP g) measurable_const)
  let a := fun x => ENNReal.ofReal (∑ g, P x g * Real.log (P x g / Q x g))
  have ha : Measurable a := by
    apply ENNReal.measurable_ofReal.comp
    apply Finset.measurable_fun_sum
    intro g _
    exact (hP g).mul (Real.measurable_log.comp ((hP g).div (hQ g)))
  have heq : (fun x => FiniteLaw.relativeEntropy (P x) (Q x)) =
      S.piecewise a (fun _ => ⊤) := by
    funext x
    by_cases hx : FiniteLaw.Dominated (P x) (Q x)
    · simp [S, Set.piecewise, hx, a, FiniteLaw.relativeEntropy_of_dominated _ _ hx]
    · simp [S, Set.piecewise, hx, FiniteLaw.relativeEntropy]
  rw [heq]
  exact Measurable.piecewise hS ha measurable_const

/-- Extended relative entropy; a positive numerator over a zero denominator
has infinite cost. -/
def defect : ℝ≥0∞ :=
  ∫⁻ xy, FiniteLaw.relativeEntropy (W.law xy) ((square μ W).law xy) ∂μ.prod μ

theorem defect_eq_zero_iff :
    defect μ W = 0 ↔ ∀ᵐ xy ∂μ.prod μ, W.law xy = (square μ W).law xy := by
  unfold defect
  rw [lintegral_eq_zero_iff (measurable_divergence W.law (square μ W).law
    W.measurable_mass (square μ W).measurable_mass)]
  apply Filter.eventually_congr
  exact ae_of_all _ fun xy => FiniteLaw.relativeEntropy_eq_zero_iff _ _

theorem character_idempotent_of_zero (hW : defect μ W = 0) (χ : AddChar G ℂ) :
    ∀ᵐ xy ∂μ.prod μ, character W χ xy =
      ∫ z, character W χ (xy.1,z) * character W χ (z,xy.2) ∂μ := by
  filter_upwards [(defect_eq_zero_iff μ W).mp hW] with xy hxy
  exact (congrArg (fun q : FiniteLaw G => q.fourierCoeff χ) hxy).trans
    (character_square μ W χ xy)

/-- Compactness step of §4.1. K is a compact family in a chosen topology
on representatives (or parametrized representatives). Lower semicontinuity
of the defect and exclusion of fixed points are explicit inputs. -/
theorem uniform_defect_of_compact {A : Type*} [TopologicalSpace A] (F : A → Kernel Ω G)
    (K : Set A) (hK : IsCompact K)
    (hlsc : LowerSemicontinuousOn (fun a => defect μ (F a)) K)
    (hex : ∀ a ∈ K, ¬ (∀ᵐ xy ∂μ.prod μ, (F a).law xy = (square μ (F a)).law xy)) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ a ∈ K, c ≤ defect μ (F a) := by
  by_cases hk : K.Nonempty
  · obtain ⟨a,ha,hm⟩ := LowerSemicontinuousOn.exists_isMinOn hk hK hlsc
    refine ⟨_,pos_iff_ne_zero.mpr (fun h => hex a ha ((defect_eq_zero_iff μ (F a)).mp h)),?_⟩
    exact isMinOn_iff.mp hm
  · exact ⟨1,zero_lt_one,fun a ha => False.elim (hk ⟨a,ha⟩)⟩

end Hypertrees.Manuscript.Graphon
