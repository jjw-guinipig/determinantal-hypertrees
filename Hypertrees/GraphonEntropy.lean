import Hypertrees.EntropyQuadratic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The entropy estimate for measurable normalized kernels

This module goes beyond the finite vertex model. Its domain is an arbitrary
finite measure space; taking the square of the unit interval gives exactly the
local-entropy part of the manuscript's normalized graphon rate function.
No cut topology, compactness, or large-deviation assertion is claimed here.
-/

open scoped BigOperators Classical
open MeasureTheory

noncomputable section

namespace Hypertrees
namespace FiniteLaw

variable {G : Type*} [Fintype G] [Nonempty G]

/-- Separate the uniform reference density from ordinary entropy. -/
theorem uniformEntropy_eq_log_card_add (μ : FiniteLaw G) :
    uniformEntropy μ = Real.log (Fintype.card G) + ∑ g, μ g * Real.log (μ g) := by
  have hq : (Fintype.card G : ℝ) ≠ 0 := by positivity
  have ht (g : G) : μ g * Real.log ((Fintype.card G : ℝ) * μ g) =
      μ g * Real.log (Fintype.card G) + μ g * Real.log (μ g) := by
    by_cases hg : μ g = 0
    · simp [hg]
    · rw [Real.log_mul hq hg, mul_add]
  simp only [uniformEntropy, ht, Finset.sum_add_distrib, ← Finset.sum_mul, μ.total, one_mul]

/-- The local entropy density is bounded on the whole simplex. -/
theorem uniformEntropy_le_log_card (μ : FiniteLaw G) :
    uniformEntropy μ ≤ Real.log (Fintype.card G) := by
  rw [uniformEntropy_eq_log_card_add]
  have h : (∑ g, μ g * Real.log (μ g)) ≤ 0 := Finset.sum_nonpos fun g _ =>
    Real.mul_log_nonpos (μ.nonneg g) (μ.mass_le_one g)
  linarith

/-- The local squared deviation from the uniform law. -/
def centeredDensity (μ : FiniteLaw G) : ℝ :=
  ∑ g, (μ g - (Fintype.card G : ℝ)⁻¹)^2

omit [Nonempty G] in
theorem centeredDensity_nonneg (μ : FiniteLaw G) : 0 ≤ centeredDensity μ := by
  unfold centeredDensity
  positivity

theorem centeredDensity_le_two_entropy (μ : FiniteLaw G) :
    centeredDensity μ ≤ 2 * uniformEntropy μ :=
  sum_sq_sub_uniform_le_two_entropy μ

omit [Nonempty G] in
theorem continuous_centeredDensity : Continuous (centeredDensity : FiniteLaw G → ℝ) := by
  unfold centeredDensity
  apply continuous_finsetSum
  intro g _
  exact ((continuous_apply g).sub continuous_const).pow 2

end FiniteLaw

namespace MeasurableKernelEntropy

variable {Ω G : Type*} [MeasurableSpace Ω] [Fintype G] [Nonempty G]
variable (μ : Measure Ω) [IsFiniteMeasure μ]
variable (W : Ω → FiniteLaw G)

/-- Half the mean entropy, with exactly the graphon rate normalization. -/
def rate : ℝ := (∫ x, FiniteLaw.uniformEntropy (W x) ∂μ) / 2

/-- Integrated squared distance from the uniform kernel. -/
def centeredEnergy : ℝ := ∫ x, FiniteLaw.centeredDensity (W x) ∂μ

/-- Integrability follows from measurability and the proved simplex bound. -/
theorem entropy_integrable (hW : AEStronglyMeasurable W μ) : Integrable (fun x => FiniteLaw.uniformEntropy (W x)) μ := by
  apply Integrable.mono' (integrable_const (Real.log (Fintype.card G)))
    (FiniteLaw.continuous_uniformEntropy.comp_aestronglyMeasurable hW)
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (FiniteLaw.uniformEntropy_nonneg (W x))]
    exact FiniteLaw.uniformEntropy_le_log_card (W x)

/-- The quadratic density is integrable, with no integrability supplied as a hypothesis. -/
theorem centeredDensity_integrable (hW : AEStronglyMeasurable W μ) :
    Integrable (fun x => FiniteLaw.centeredDensity (W x)) μ := by
  apply Integrable.mono' ((entropy_integrable μ W hW).const_mul 2)
    (FiniteLaw.continuous_centeredDensity.comp_aestronglyMeasurable hW)
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (FiniteLaw.centeredDensity_nonneg (W x))]
    exact FiniteLaw.centeredDensity_le_two_entropy (W x)

/-- The actual continuum entropy inequality used in the manuscript. -/
theorem centeredEnergy_le_four_rate (hW : AEStronglyMeasurable W μ) : centeredEnergy μ W ≤ 4 * rate μ W := by
  have h := integral_mono (centeredDensity_integrable μ W hW)
    ((entropy_integrable μ W hW).const_mul 2)
    (fun x => FiniteLaw.centeredDensity_le_two_entropy (W x))
  rw [integral_const_mul] at h
  unfold centeredEnergy rate
  linarith

omit [IsFiniteMeasure μ] in
theorem rate_nonneg : 0 ≤ rate μ W := by
  apply div_nonneg _ (by norm_num)
  exact integral_nonneg (fun x => FiniteLaw.uniformEntropy_nonneg (W x))

/-- The rate is zero exactly for the almost-everywhere uniform kernel. -/
theorem rate_eq_zero_iff (hW : AEStronglyMeasurable W μ) : rate μ W = 0 ↔ ∀ᵐ x ∂μ, W x = FiniteLaw.uniform := by
  rw [rate, div_eq_zero_iff]
  simp only [OfNat.ofNat_ne_zero, or_false]
  rw [integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun x => FiniteLaw.uniformEntropy_nonneg (W x)) (entropy_integrable μ W hW)]
  apply Filter.eventually_congr
  exact ae_of_all _ fun x => FiniteLaw.uniformEntropy_eq_zero_iff (W x)

end MeasurableKernelEntropy
end Hypertrees
