import Hypertrees.Manuscript.GraphonSmoothedEntropy
import Hypertrees.Manuscript.GraphonMeasureTools
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Entropy of measurable finite-law averages

These are actual integral inequalities and approximation estimates. Jensen's
inequality compares every conditional finite-law average with the original
entropy integral. Finite measurable fibers partition the integral exactly.
-/

open MeasureTheory
open scoped Classical ENNReal BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000



namespace Hypertrees.FiniteLaw

variable {A G : Type*} [MeasurableSpace A] [Fintype G] [Nonempty G]
variable (μ : Measure A) [IsFiniteMeasure μ]
variable (P : A → FiniteLaw G) (hP : ∀ g, Measurable fun x => P x g)

include hP

omit [Nonempty G] in
theorem measurable_mass_integrable (g : G) : Integrable (fun x => P x g) μ := by
  apply Integrable.mono' (integrable_const (1 : ℝ)) (hP g).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg ((P x).nonneg g)]
    exact (P x).mass_le_one g

omit [Nonempty G] in
theorem measurable_mass_mul_log_integrable (g : G) :
    Integrable (fun x => P x g * Real.log (P x g)) μ := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    (Real.continuous_mul_log.measurable.comp (hP g)).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    change ‖P x g * Real.log (P x g)‖ ≤ 1
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor
    · have h := Real.self_sub_one_le_mul_log ((P x).nonneg g)
      linarith [(P x).nonneg g]
    · exact (Real.mul_log_nonpos ((P x).nonneg g) ((P x).mass_le_one g)).trans
        (by norm_num)

theorem measurable_uniformEntropy_integrable :
    Integrable (fun x => uniformEntropy (P x)) μ := by
  have heq : (fun x => uniformEntropy (P x)) =
      fun x => Real.log (Fintype.card G) + ∑ g, P x g * Real.log (P x g) := by
    funext x
    exact uniformEntropy_eq_log_card_add (P x)
  rw [heq]
  exact (integrable_const _).add
    (integrable_finsetSum Finset.univ (fun g _ => measurable_mass_mul_log_integrable μ P hP g))

/-- The entropy of the actual finite-law average on a nonnull measurable
cell is bounded by the average entropy on that cell. -/
theorem uniformEntropy_average_le {S : Set A} (hS : μ S ≠ 0)
    (m : FiniteLaw G) (hm : ∀ g, m g = ⨍ x in S, P x g ∂μ) :
    uniformEntropy m ≤ ⨍ x in S, uniformEntropy (P x) ∂μ := by
  have ht (g : G) : m g * Real.log (m g) ≤
      ⨍ x in S, P x g * Real.log (P x g) ∂μ := by
    rw [hm]
    exact Real.convexOn_mul_log.map_set_average_le
      Real.continuous_mul_log.continuousOn isClosed_Ici hS (measure_ne_top _ _)
      (ae_of_all _ fun x => (P x).nonneg g)
      ((measurable_mass_integrable μ P hP g).integrableOn)
      ((measurable_mass_mul_log_integrable μ P hP g).integrableOn)
  have heq : (fun x => uniformEntropy (P x)) =
      fun x => Real.log (Fintype.card G) + ∑ g, P x g * Real.log (P x g) := by
    funext x
    exact uniformEntropy_eq_log_card_add (P x)
  rw [uniformEntropy_eq_log_card_add, heq,
    average_fun_add (integrable_const (Real.log (Fintype.card G)))
      (integrable_finsetSum Finset.univ
        (fun g _ => (measurable_mass_mul_log_integrable μ P hP g).integrableOn)),
    setAverage_const hS (measure_ne_top _ _) (Real.log (Fintype.card G)),
    average_fun_finsetSum
      (fun g _ => (measurable_mass_mul_log_integrable μ P hP g).integrableOn)]
  exact add_le_add le_rfl (Finset.sum_le_sum (fun g _ => ht g))

end Hypertrees.FiniteLaw

namespace Hypertrees.FiniteLaw

variable {G : Type*} [Fintype G] [Nonempty G]

/-- Uniform continuity on the finite simplex gives an affine TV bound with
arbitrarily small constant term. -/
theorem uniformEntropy_affine_tv_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ ν : FiniteLaw G,
      |uniformEntropy μ - uniformEntropy ν| ≤ ε + C * tv μ ν := by
  obtain ⟨B, hB, hbound⟩ := continuous_bounded (continuous_uniformEntropy (α := G))
  obtain ⟨δ, hδ, hmod⟩ := continuous_tv_modulus
    (continuous_uniformEntropy (α := G)) hε
  let C := 2 * B / δ
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro μ ν
  by_cases htv : tv μ ν < δ
  · have h := hmod μ ν htv
    have hpos : 0 ≤ C * tv μ ν := mul_nonneg hC.le (tv_nonneg μ ν)
    linarith
  · have hlower : δ ≤ tv μ ν := le_of_not_gt htv
    have habs : |uniformEntropy μ - uniformEntropy ν| ≤ 2*B := by
      exact (abs_sub _ _).trans (by linarith [hbound μ, hbound ν])
    have hc : 2*B ≤ C * tv μ ν := by
      have h := mul_le_mul_of_nonneg_left hlower hC.le
      have he : C * δ = 2*B := by dsimp [C]; field_simp
      rw [he] at h
      exact h
    linarith

/-- Entropy integration is uniformly continuous in the coordinate L1
metric on probability-valued measurable functions. -/
theorem uniformEntropy_integral_l1_modulus
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P Q : A → FiniteLaw G,
      (∀ g, Measurable fun x => P x g) →
      (∀ g, Measurable fun x => Q x g) →
      (∫ x, ∑ g, |P x g - Q x g| ∂μ) < δ →
        |(∫ x, uniformEntropy (P x) ∂μ) -
          (∫ x, uniformEntropy (Q x) ∂μ)| < ε := by
  obtain ⟨C, hC, hpoint⟩ := uniformEntropy_affine_tv_bound (G := G)
    (show 0 < ε/2 by positivity)
  refine ⟨ε / C, div_pos hε hC, ?_⟩
  intro P Q hP hQ hsmall
  have hEP := measurable_uniformEntropy_integrable μ P hP
  have hEQ := measurable_uniformEntropy_integrable μ Q hQ
  have hD : Integrable (fun x => ∑ g, |P x g - Q x g|) μ :=
    integrable_finsetSum Finset.univ (fun g _ =>
      ((measurable_mass_integrable μ P hP g).sub
        (measurable_mass_integrable μ Q hQ g)).abs)
  have hTV : Integrable (fun x => tv (P x) (Q x)) μ := hD.div_const 2
  have h := integral_mono ((hEP.sub hEQ).abs)
    ((integrable_const (ε/2)).add (hTV.const_mul C))
    (fun x => hpoint (P x) (Q x))
  simp only [Pi.add_apply, Pi.sub_apply] at h
  rw [integral_add (integrable_const _) (hTV.const_mul C), integral_const_mul] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  have htv : (∫ x, tv (P x) (Q x) ∂μ) =
      (∫ x, ∑ g, |P x g - Q x g| ∂μ) / 2 := by
    simp only [tv, integral_div]
  rw [htv] at h
  have hc := (lt_div_iff₀ hC).mp hsmall
  rw [← integral_sub hEP hEQ]
  calc
    _ ≤ ∫ x, |uniformEntropy (P x) - uniformEntropy (Q x)| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ε/2 + C * ((∫ x, ∑ g, |P x g - Q x g| ∂μ) / 2) := h
    _ < ε := by nlinarith

end Hypertrees.FiniteLaw
