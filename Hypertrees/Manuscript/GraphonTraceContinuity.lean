import Hypertrees.Manuscript.GraphonRelabel
import Hypertrees.Manuscript.GraphonL1
import Hypertrees.Manuscript.GraphonGridCut
import Hypertrees.Manuscript.GraphonFiniteTraceCut
import Hypertrees.Manuscript.GraphonCutFunction

/-! Continuity of the actual cubic character trace on graphons. -/

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal BigOperators unitInterval Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Hypertrees.Manuscript.Graphon

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem character_sub_norm_le_l1Density (U V : Kernel Ω G) (χ : AddChar G ℂ)
    (xy : Ω × Ω) :
    ‖character U χ xy-character V χ xy‖ ≤ l1Density (U.law xy) (V.law xy) := by
  unfold character FiniteLaw.fourierCoeff
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ g, ‖(U.law xy g : ℂ)*χ g-(V.law xy g : ℂ)*χ g‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, AddChar.norm_apply, mul_one]
      rw [Complex.norm_real, Real.norm_eq_abs]

def cubicDensity (W : Kernel Ω G) (χ : AddChar G ℂ) (xy : Ω × Ω) : ℝ :=
  (character (square μ W) χ xy * character W χ (xy.2,xy.1)).re

theorem cubicTrace_eq_integral (W : Kernel Ω G) (χ : AddChar G ℂ) :
    cubicTrace μ W χ = ∫ xy, cubicDensity μ W χ xy ∂μ.prod μ := by
  unfold cubicTrace cubicDensity
  simp only [character_square]

theorem cubicDensity_integrable (W : Kernel Ω G) (χ : AddChar G ℂ) :
    Integrable (cubicDensity μ W χ) (μ.prod μ) := by
  apply Integrable.mono' (integrable_const (1:ℝ))
    ((Complex.continuous_re.measurable.comp
      ((character_measurable (square μ W) χ).mul
        ((character_measurable W χ).comp measurable_swap))).aestronglyMeasurable)
  exact ae_of_all _ fun xy => by
    change ‖(character (square μ W) χ xy * character W χ (xy.2,xy.1)).re‖ ≤ 1
    rw [Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right
      (FiniteLaw.norm_fourierCoeff_le_one ((square μ W).law xy) χ) (norm_nonneg _)).trans
      (by simpa only [one_mul, character] using FiniteLaw.norm_fourierCoeff_le_one (W.law (xy.2,xy.1)) χ)

theorem cubicDensity_sub_le (U V : Kernel Ω G) (χ : AddChar G ℂ) (xy : Ω × Ω) :
    |cubicDensity μ U χ xy-cubicDensity μ V χ xy| ≤
      l1Density ((square μ U).law xy) ((square μ V).law xy) +
        l1Density (U.law (xy.2,xy.1)) (V.law (xy.2,xy.1)) := by
  let a := character (square μ U) χ xy
  let b := character U χ (xy.2,xy.1)
  let c := character (square μ V) χ xy
  let d := character V χ (xy.2,xy.1)
  have hb : ‖b‖ ≤ 1 := FiniteLaw.norm_fourierCoeff_le_one (U.law (xy.2,xy.1)) χ
  have hc : ‖c‖ ≤ 1 := FiniteLaw.norm_fourierCoeff_le_one ((square μ V).law xy) χ
  have heq : a*b-c*d = (a-c)*b+c*(b-d) := by ring
  calc
    _ = |(a*b-c*d).re| := by simp only [cubicDensity, Complex.sub_re, a,b,c,d]
    _ ≤ ‖a*b-c*d‖ := Complex.abs_re_le_norm _
    _ ≤ ‖a-c‖*‖b‖ + ‖c‖*‖b-d‖ := by rw [heq]; simpa only [norm_mul] using norm_add_le ((a-c)*b) (c*(b-d))
    _ ≤ ‖a-c‖ + ‖b-d‖ := by
      nlinarith [mul_le_mul_of_nonneg_left hb (norm_nonneg (a-c)),
        mul_le_mul_of_nonneg_right hc (norm_nonneg (b-d))]
    _ ≤ _ := add_le_add (character_sub_norm_le_l1Density (square μ U) (square μ V) χ xy)
      (character_sub_norm_le_l1Density U V χ (xy.2,xy.1))

/-- Cubic traces have a dimension-independent `L¹` modulus. -/
theorem cubicTrace_sub_le_l1Distance (U V : Kernel Ω G) (χ : AddChar G ℂ) :
    |cubicTrace μ U χ-cubicTrace μ V χ| ≤ 3*l1Distance μ U V := by
  have hU := cubicDensity_integrable μ U χ
  have hV := cubicDensity_integrable μ V χ
  have hsquare := l1Density_integrable (μ.prod μ) (square μ U).law (square μ V).law
    (square μ U).measurable_mass (square μ V).measurable_mass
  have hd := l1Density_integrable (μ.prod μ) U.law V.law U.measurable_mass V.measurable_mass
  have hswap : Integrable (fun xy : Ω × Ω =>
      l1Density (U.law (xy.2,xy.1)) (V.law (xy.2,xy.1))) (μ.prod μ) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp_of_integrable hd
  rw [cubicTrace_eq_integral, cubicTrace_eq_integral, ← integral_sub hU hV]
  calc
    _ ≤ ∫ xy, |cubicDensity μ U χ xy-cubicDensity μ V χ xy| ∂μ.prod μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ xy, l1Density ((square μ U).law xy) ((square μ V).law xy) +
        l1Density (U.law (xy.2,xy.1)) (V.law (xy.2,xy.1)) ∂μ.prod μ := by
      apply integral_mono (hU.sub hV).abs (hsquare.add hswap)
      intro xy
      exact cubicDensity_sub_le μ U V χ xy
    _ = l1Distance μ (square μ U) (square μ V) + l1Distance μ U V := by
      rw [integral_add hsquare hswap]
      congr 1
      exact integral_prod_swap (μ := μ) (ν := μ) (fun xy => l1Density (U.law xy) (V.law xy))
    _ ≤ _ := by linarith [l1Distance_square_le μ U V]

theorem cubicTrace_grid_tendsto (W : Kernel I G) (χ : AddChar G ℂ) :
    Tendsto (fun k : ℕ => cubicTrace volume (Step.ofFinite (Step.gridKernel (k+1) W)) χ)
      atTop (𝓝 (cubicTrace volume W χ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := (grid_l1Distance_tendsto W).const_mul 3
  simp only [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk
  rw [Real.dist_eq, abs_sub_comm]
  exact (cubicTrace_sub_le_l1Distance volume W _ χ).trans_lt hk

/-- The actual cubic trace is Lipschitz in labeled coordinate cut distance. -/
theorem cubicTrace_sub_le_cut (U V : Kernel I G) (χ : AddChar G ℂ) :
    |cubicTrace volume U χ-cubicTrace volume V χ| ≤
      3*(Fintype.card G : ℝ)^3 * Cut.distance volume U V := by
  have hlim := ((cubicTrace_grid_tendsto U χ).sub (cubicTrace_grid_tendsto V χ)).abs
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro k
  rw [Step.cubicTrace_ofFinite, Step.cubicTrace_ofFinite]
  exact FiniteCochainKernel.abs_trace_cube_sub_le_cut _ _
    (Step.gridKernel_coordinateCutClose (n := k+1) U V) χ

theorem continuous_cubicTrace_representative (χ : AddChar G ℂ) :
    Continuous (fun W : Cut.Representative (G := G) (volume : Measure I) =>
      cubicTrace volume W.val χ) := by
  apply Cut.continuous_of_labeled_modulus volume (fun W => cubicTrace volume W χ)
    (fun e W => cubicTrace_pullback volume e W χ)
  intro U _ ε hε
  have hC : 0 < 3*(Fintype.card G : ℝ)^3 := by
    have hq : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    positivity
  refine ⟨ε / (3*(Fintype.card G : ℝ)^3), div_pos hε hC, ?_⟩
  intro V _ hdist
  exact (cubicTrace_sub_le_cut U V χ).trans_lt (by
    simpa only [mul_comm] using (lt_div_iff₀ hC).mp hdist)

/-- The actual cubic character trace on the compact cut metric quotient. -/
def cubicTraceQ (χ : AddChar G ℂ) : Cut.Space (G := G) (volume : Measure I) → ℝ :=
  Cut.descend volume (fun W => cubicTrace volume W χ) (continuous_cubicTrace_representative χ)

@[simp] theorem cubicTraceQ_mk (χ : AddChar G ℂ) (W : Kernel I G) (hW : Symmetric volume W) :
    cubicTraceQ χ (Cut.mk volume W hW) = cubicTrace volume W χ := rfl

theorem continuous_cubicTraceQ (χ : AddChar G ℂ) : Continuous (cubicTraceQ χ) :=
  Cut.continuous_descend volume _ (continuous_cubicTrace_representative χ)

@[simp] theorem cubicTraceQ_ofFinite {n : ℕ} [NeZero n]
    (W : FiniteCochainKernel n G) (hW : W.Symmetric) (χ : AddChar G ℂ) :
    cubicTraceQ χ (Cut.mk volume (Step.ofFinite W) (Step.symmetric_ofFinite W hW)) =
      (FiniteCochainKernel.characterMatrix W χ ^ 3).trace.re := by
  rw [cubicTraceQ_mk, Step.cubicTrace_ofFinite]

end Hypertrees.Manuscript.Graphon
