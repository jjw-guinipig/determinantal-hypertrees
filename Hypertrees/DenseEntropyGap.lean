import Hypertrees.ApproximateProjectionGap
import Hypertrees.DenseFourierEnergy

/-!
# A quantitative entropy gap for actual finite kernels

The bound is uniform in the number of vertices.  It combines the spectral
obstruction to approximate projections with the proved finite entropy
inequality, including the case of infinite relative entropy.
-/

open scoped BigOperators Classical ComplexConjugate ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace Hypertrees
namespace FiniteLaw

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem norm_fourierCoeff_le_one (μ : FiniteLaw G) (χ : AddChar G ℂ) :
    ‖fourierCoeff μ χ‖ ≤ 1 := by
  calc
    _ ≤ ∑ g, ‖(μ g : ℂ) * χ g‖ := norm_sum_le _ _
    _ = 1 := by
      simp only [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (μ.nonneg _), μ.total]

theorem norm_fourierCoeff_sub_sq_le (μ ν : FiniteLaw G) (χ : AddChar G ℂ) :
    ‖fourierCoeff μ χ - fourierCoeff ν χ‖ ^ 2 ≤
      (Fintype.card G : ℝ) * ∑ g, (μ g - ν g)^2 := by
  have he : fourierCoeff μ χ - fourierCoeff ν χ =
      ∑ g, ((μ g - ν g : ℝ) : ℂ) * χ g := by
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, fourierCoeff]
  have hn : ‖fourierCoeff μ χ - fourierCoeff ν χ‖ ≤ ∑ g, |μ g - ν g| := by
    rw [he]
    simpa only [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real,
      Real.norm_eq_abs] using norm_sum_le (Finset.univ : Finset G)
        (fun g => ((μ g - ν g : ℝ) : ℂ) * χ g)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G)
    (fun _ => (1 : ℝ)) (fun g => |μ g - ν g|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hcs

omit [AddCommGroup G] in
theorem ofReal_sum_sq_sub_le_two_relativeEntropy (μ ν : FiniteLaw G) :
    ENNReal.ofReal (∑ g, (μ g - ν g)^2) ≤ 2 * relativeEntropy μ ν := by
  by_cases hdom : Dominated μ ν
  · rw [relativeEntropy_of_dominated μ ν hdom]
    have h := ENNReal.ofReal_le_ofReal (sum_sq_sub_le_two_logRatio μ ν hdom)
    simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat] using h
  · simp [relativeEntropy, hdom]

end FiniteLaw

namespace FiniteCochainKernel

variable {n : ℕ} [NeZero n] {G : Type*} [AddCommGroup G] [Fintype G]

/-- The normalized squared error in convolution idempotence. -/
def defectEnergy (W : FiniteCochainKernel n G) : ℝ :=
  (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, ∑ g, (W i j g - square W i j g)^2

theorem defectEnergy_nonneg (W : FiniteCochainKernel n G) : 0 ≤ defectEnergy W := by
  unfold defectEnergy
  positivity

theorem characterMatrix_energy_le_one (W : FiniteCochainKernel n G)
    (χ : AddChar G ℂ) : (∑ i, ∑ j, ‖characterMatrix W χ i j‖ ^ 2) ≤ 1 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he (i j : Fin n) : ‖characterMatrix W χ i j‖ ≤ (n : ℝ)⁻¹ := by
    simp only [characterMatrix, norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_of_le_one_right (by positivity) (FiniteLaw.norm_fourierCoeff_le_one _ _)
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ((n : ℝ)⁻¹)^2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (he i j) 2
    _ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

theorem characterMatrix_residual_energy_le (W : FiniteCochainKernel n G)
    (χ : AddChar G ℂ) :
    (∑ i, ∑ j, ‖(characterMatrix W χ ^ 2 - characterMatrix W χ) i j‖ ^ 2) ≤
      (Fintype.card G : ℝ) * defectEnergy W := by
  rw [← characterMatrix_square]
  have hterm (i j : Fin n) :
      ‖(characterMatrix (square W) χ - characterMatrix W χ) i j‖ ^ 2 ≤
        (n : ℝ)⁻¹ ^ 2 * ((Fintype.card G : ℝ) *
          ∑ g, (W i j g - square W i j g)^2) := by
    simp only [Matrix.sub_apply, characterMatrix, ← mul_sub, norm_mul,
      norm_inv, Complex.norm_natCast, mul_pow]
    have h := FiniteLaw.norm_fourierCoeff_sub_sq_le (W i j) (square W i j) χ
    rw [norm_sub_rev] at h
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hterm i j))
  simp only [← Finset.mul_sum] at hsum
  simpa only [defectEnergy, mul_left_comm] using hsum

theorem defectEnergy_le_two_relativeEntropy (W : FiniteCochainKernel n G) :
    ENNReal.ofReal (defectEnergy W) ≤ 2 * relativeEntropy W := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
      FiniteLaw.ofReal_sum_sq_sub_le_two_relativeEntropy (W i j) (square W i j)))
  have hm := mul_le_mul_of_nonneg_left hs
    (show (0 : ℝ≥0∞) ≤ (n : ℝ≥0∞)⁻¹ ^ 2 from zero_le)
  simp only [← Finset.mul_sum] at hm
  rw [defectEnergy, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos hn, ENNReal.ofReal_natCast]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  have he (i : Fin n) :
      ENNReal.ofReal (∑ j, ∑ g, (W i j g - square W i j g)^2) =
        ∑ j, ENNReal.ofReal (∑ g, (W i j g - square W i j g)^2) :=
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)
  simp_rw [he]
  simpa only [relativeEntropy, mul_left_comm] using hm

/-- Uniform quantitative entropy separation from a nonzero projection. -/
theorem relativeEntropy_ge_gap (W : FiniteCochainKernel n G) (hW : W.Symmetric)
    (χ : AddChar G ℂ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (htrace : (characterMatrix W χ ^ 3).trace.re ≤ 1 - δ)
    (hnorm : η ≤ ‖matrixOperator (characterMatrix W χ)‖) :
    ENNReal.ofReal (ApproximateProjection.gap η δ ^ 2) ≤
      2 * (Fintype.card G : ℝ≥0∞) * relativeEntropy W := by
  have hgap := ApproximateProjection.matrix_residual_lower_bound
    (characterMatrix W χ) (characterMatrix_isHermitian W hW χ) hη hδ
    (characterMatrix_energy_le_one W χ) htrace hnorm
  have hsqrt : 0 ≤ (∑ i, ∑ j, ‖(characterMatrix W χ ^ 2 - characterMatrix W χ) i j‖ ^ 2) :=
    by positivity
  have hsq := pow_le_pow_left₀ (le_of_lt (ApproximateProjection.gap_pos hη hδ)) hgap 2
  rw [Real.sq_sqrt hsqrt] at hsq
  have h := ENNReal.ofReal_le_ofReal (hsq.trans (characterMatrix_residual_energy_le W χ))
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast] at h
  apply h.trans
  have hh := mul_le_mul_of_nonneg_left (defectEnergy_le_two_relativeEntropy W)
    (show (0 : ℝ≥0∞) ≤ Fintype.card G from zero_le)
  simpa only [mul_left_comm, mul_assoc] using hh

end FiniteCochainKernel
end Hypertrees
