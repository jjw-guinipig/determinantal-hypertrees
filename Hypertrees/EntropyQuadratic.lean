import Hypertrees.EntropyFiniteLaw

/-!
# Quadratic control by entropy

A direct strong-convexity argument gives the finite `L²` entropy bound used in
the dense proof. It avoids adding Pinsker's inequality as an assumption.
The constant is the one used in the manuscript: squared deviation from the
uniform law is at most twice the local relative entropy.
-/

open scoped BigOperators Classical
open Set

noncomputable section

namespace Hypertrees

private def strongEntropy (x : ℝ) : ℝ := x * Real.log x - x ^ 2 / 2

private theorem strongEntropy_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt strongEntropy (Real.log x + 1 - x) x := by
  unfold strongEntropy
  convert (Real.hasDerivAt_mul_log hx).sub (((hasDerivAt_id x).pow 2).div_const 2) using 1
  · rfl
  · norm_num

private theorem strongEntropy_convex : ConvexOn ℝ (Icc (0 : ℝ) 1) strongEntropy := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := fun x => Real.log x + 1 - x) (f'' := fun x => x⁻¹ - 1)
  · exact (Real.continuous_mul_log.sub ((continuous_id.pow 2).div_const 2)).continuousOn
  · intro x hx
    have hx' : 0 < x ∧ x < 1 := by simpa only [interior_Icc, mem_Ioo] using hx
    exact (strongEntropy_hasDerivAt hx'.1.ne').hasDerivWithinAt
  · intro x hx
    have hx' : 0 < x ∧ x < 1 := by simpa only [interior_Icc, mem_Ioo] using hx
    exact (((Real.hasDerivAt_log hx'.1.ne').add_const 1).sub (hasDerivAt_id x)).hasDerivWithinAt
  · intro x hx
    have hx' : 0 < x ∧ x < 1 := by simpa only [interior_Icc, mem_Ioo] using hx
    have hi : 1 ≤ x⁻¹ := (one_le_inv₀ hx'.1).2 hx'.2.le
    linarith

private theorem strongEntropy_tangent {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hypos : 0 < y) :
    strongEntropy y + (Real.log y + 1 - y) * (x - y) ≤ strongEntropy x := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have h := strongEntropy_convex.slope_le_of_hasDerivAt hx hy hxy
      (strongEntropy_hasDerivAt hypos.ne')
    rw [slope_def_field] at h
    have h' := (div_le_iff₀ (sub_pos.mpr hxy)).mp h
    nlinarith
  · subst y
    simp
  · have h := strongEntropy_convex.le_slope_of_hasDerivAt hy hx hxy
      (strongEntropy_hasDerivAt hypos.ne')
    rw [slope_def_field] at h
    have h' := (le_div_iff₀ (sub_pos.mpr hxy)).mp h
    nlinarith

/-- The local strong-convexity bound, including a zero first mass. -/
theorem entropy_gap_ge_half_sq {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (x - y)^2 / 2 ≤ x * Real.log (x / y) + y - x := by
  have h := strongEntropy_tangent ⟨hx0, hx1⟩ ⟨hy0.le, hy1⟩ hy0
  have he : x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [Real.log_div hx hy0.ne', mul_sub]
  rw [he]
  dsimp [strongEntropy] at h
  nlinarith

namespace FiniteLaw

variable {α : Type*} [Fintype α]

/-- Squared `L²` distance is bounded by twice the finite log-ratio sum. -/
theorem sum_sq_sub_le_two_logRatio (μ ν : FiniteLaw α) (hdom : Dominated μ ν) :
    (∑ a, (μ a - ν a)^2) ≤ 2 * ∑ a, μ a * Real.log (μ a / ν a) := by
  have he (a : α) : (μ a - ν a)^2 / 2 ≤
      μ a * Real.log (μ a / ν a) + ν a - μ a := by
    by_cases hν : ν a = 0
    · simp [hν, hdom a hν]
    · exact entropy_gap_ge_half_sq (μ.nonneg a) (μ.mass_le_one a)
        (lt_of_le_of_ne (ν.nonneg a) (Ne.symm hν)) (ν.mass_le_one a)
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset α)) => he a)
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    μ.total, ν.total] at hsum
  linarith

/-- The manuscript's local quadratic entropy inequality against uniformity. -/
theorem sum_sq_sub_uniform_le_two_entropy [Nonempty α] (μ : FiniteLaw α) :
    (∑ a, (μ a - (Fintype.card α : ℝ)⁻¹)^2) ≤ 2 * uniformEntropy μ := by
  have h := sum_sq_sub_le_two_logRatio μ uniform (dominated_uniform μ)
  change (∑ a, (μ a - (Fintype.card α : ℝ)⁻¹)^2) ≤
    2 * ∑ a, μ a * Real.log (μ a / (Fintype.card α : ℝ)⁻¹) at h
  simpa only [uniformEntropy, div_inv_eq_mul, mul_comm (μ _) (Fintype.card α : ℝ)] using h

end FiniteLaw
end Hypertrees
