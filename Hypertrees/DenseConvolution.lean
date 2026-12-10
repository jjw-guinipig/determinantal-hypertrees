import Hypertrees.DenseFourierEnergy

/-!
# Convolution contracts centered kernel energy

This is the actual finite-kernel Parseval/operator argument behind
`||X*X||₂ <= omega ||X||₂`. Neither a Fourier-energy identity nor an
operator-composition bound is supplied as a hypothesis: both are proved.
-/

open scoped BigOperators Classical ComplexConjugate

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees
namespace FiniteLaw

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem transform_centered_zero (μ : FiniteLaw G) :
    FiniteFourier.transform (fun g => ((μ g - (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ)) 0 = 0 := by
  have hq : (Fintype.card G : ℝ) ≠ 0 := by positivity
  simp only [FiniteFourier.transform, AddChar.zero_apply, mul_one,
    ← Complex.ofReal_sum, Finset.sum_sub_distrib, μ.total, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hq, sub_self, Complex.ofReal_zero]

theorem transform_centered_eq_fourier (μ : FiniteLaw G)
    (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
    FiniteFourier.transform (fun g => ((μ g - (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ)) χ =
      fourierCoeff μ χ := (fourierCoeff_eq_centered μ χ hχ).symm

end FiniteLaw

namespace FiniteCochainKernel

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- The Fourier matrices of the centered kernel. The trivial character matrix
is zero, and every other one is the ordinary character matrix. -/
def centeredCharacterMatrix (W : FiniteCochainKernel n G) (χ : AddChar G ℂ) :
    Matrix (Fin n) (Fin n) ℂ := fun i j =>
  (n : ℂ)⁻¹ * FiniteFourier.transform
    (fun g => ((W i j g - (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ)) χ

@[simp] theorem centeredCharacterMatrix_zero (W : FiniteCochainKernel n G) :
    centeredCharacterMatrix W 0 = 0 := by
  ext i j
  simp only [centeredCharacterMatrix, FiniteLaw.transform_centered_zero,
    mul_zero, Matrix.zero_apply]

theorem centeredCharacterMatrix_eq (W : FiniteCochainKernel n G)
    (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
    centeredCharacterMatrix W χ = characterMatrix W χ := by
  ext i j
  simp only [centeredCharacterMatrix, characterMatrix,
    FiniteLaw.transform_centered_eq_fourier (W i j) χ hχ]

/-- Parseval for the entire centered finite kernel. -/
theorem sum_centeredCharacterMatrix_energy (W : FiniteCochainKernel n G) :
    (∑ χ : AddChar G ℂ, ∑ i, ∑ j, ‖centeredCharacterMatrix W χ i j‖ ^ 2) =
      (Fintype.card G : ℝ) * centeredEnergy W := by
  have hlocal (i j : Fin n) :
      (∑ χ : AddChar G ℂ, ‖centeredCharacterMatrix W χ i j‖ ^ 2) =
        (n : ℝ)⁻¹ ^ 2 * ((Fintype.card G : ℝ) *
          ∑ g, (W i j g - (Fintype.card G : ℝ)⁻¹)^2) := by
    simp only [centeredCharacterMatrix, norm_mul, norm_inv,
      Complex.norm_natCast, mul_pow, ← Finset.mul_sum]
    rw [FiniteFourier.sum_norm_transform_sq]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc
    _ = ∑ i, ∑ j, ∑ χ : AddChar G ℂ, ‖centeredCharacterMatrix W χ i j‖ ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [hlocal, ← Finset.mul_sum, centeredEnergy]
      ring

/-- Centered Fourier matrices also turn convolution into composition. -/
theorem centeredCharacterMatrix_square [NeZero n] (W : FiniteCochainKernel n G)
    (χ : AddChar G ℂ) :
    centeredCharacterMatrix (square W) χ = centeredCharacterMatrix W χ ^ 2 := by
  by_cases hχ : χ = 0
  · subst χ
    simp
  · rw [centeredCharacterMatrix_eq _ χ hχ, centeredCharacterMatrix_eq _ χ hχ,
      characterMatrix_square]

/-- The centered convolution energy estimate, with a genuine bound on the
nontrivial character operators. -/
theorem centeredEnergy_square_le [NeZero n] (W : FiniteCochainKernel n G)
    {ω : ℝ} (hω : 0 ≤ ω)
    (hbound : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖matrixOperator (characterMatrix W χ)‖ ≤ ω) :
    centeredEnergy (square W) ≤ ω ^ 2 * centeredEnergy W := by
  have hC (χ : AddChar G ℂ) : ‖matrixOperator (centeredCharacterMatrix W χ)‖ ≤ ω := by
    by_cases hχ : χ = 0
    · subst χ
      simp only [centeredCharacterMatrix_zero, matrixOperator, map_zero, norm_zero]
      exact hω
    · rw [centeredCharacterMatrix_eq _ χ hχ]
      exact hbound χ hχ
  have hχ (χ : AddChar G ℂ) :
      (∑ i, ∑ j, ‖centeredCharacterMatrix (square W) χ i j‖ ^ 2) ≤
        ω ^ 2 * ∑ i, ∑ j, ‖centeredCharacterMatrix W χ i j‖ ^ 2 := by
    have hm := matrix_mul_energy_le_opNorm_sq
      (centeredCharacterMatrix W χ) (centeredCharacterMatrix W χ)
    rw [← pow_two, ← centeredCharacterMatrix_square] at hm
    rw [Finset.sum_comm] at hm
    have he : (∑ j, ∑ i, ‖centeredCharacterMatrix W χ i j‖ ^ 2) =
        ∑ i, ∑ j, ‖centeredCharacterMatrix W χ i j‖ ^ 2 := Finset.sum_comm
    rw [he] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hC χ) 2) (by positivity))
  have hsum := Finset.sum_le_sum (fun χ (_ : χ ∈ (Finset.univ : Finset (AddChar G ℂ))) => hχ χ)
  rw [← Finset.mul_sum, sum_centeredCharacterMatrix_energy,
    sum_centeredCharacterMatrix_energy] at hsum
  have hq : (0 : ℝ) < Fintype.card G := by positivity
  apply (mul_le_mul_iff_right₀ hq).mp
  calc
    _ ≤ _ := hsum
    _ = _ := by ring

end FiniteCochainKernel
end Hypertrees
