import Hypertrees.DenseKernelNorm

/-!
# Parseval and convolution energy for finite group-valued kernels

Fourier energy identities are proved from character orthogonality. The
Hilbert--Schmidt composition estimate uses the actual Euclidean operator norm.
-/

open scoped BigOperators Classical ComplexConjugate
open WithLp

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees

namespace FiniteFourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Unnormalized finite Fourier transformation for arbitrary complex functions. -/
def transform (f : G → ℂ) (χ : AddChar G ℂ) : ℂ := ∑ g, f g * χ g

set_option maxHeartbeats 1000000 in
/-- The bilinear Parseval identity, with the exact group-order factor. -/
theorem sum_transform_mul_conj (f h : G → ℂ) :
    (∑ χ : AddChar G ℂ, transform f χ * conj (transform h χ)) =
      (Fintype.card G : ℂ) * ∑ g, f g * conj (h g) := by
  unfold transform
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    (∑ a, ∑ χ : AddChar G ℂ, ∑ g, f g * χ g * (conj (h a) * conj (χ a))) =
        ∑ a, ∑ g, (f g * conj (h a)) * ∑ χ : AddChar G ℂ, χ (g - a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
      ring
    _ = _ := by
      simp only [AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Finset.sum_mul, mul_comm, Finset.mul_sum]

/-- Squared-norm Parseval, valid without any positivity hypothesis. -/
theorem sum_norm_transform_sq (f : G → ℂ) :
    (∑ χ : AddChar G ℂ, ‖transform f χ‖ ^ 2) =
      (Fintype.card G : ℝ) * ∑ g, ‖f g‖ ^ 2 := by
  have h := sum_transform_mul_conj f f
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

end FiniteFourier

/-- The columnwise Hilbert--Schmidt estimate for an actual product. -/
theorem matrix_mul_energy_le_opNorm_sq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (∑ j, ∑ i, ‖(A * B) i j‖ ^ 2) ≤
      ‖matrixOperator A‖ ^ 2 * ∑ j, ∑ i, ‖B i j‖ ^ 2 := by
  have hj (j : Fin n) : (∑ i, ‖(A * B) i j‖ ^ 2) ≤
      ‖matrixOperator A‖ ^ 2 * ∑ i, ‖B i j‖ ^ 2 := by
    let b : EuclideanSpace ℂ (Fin n) := toLp 2 (fun i => B i j)
    have h := (matrixOperator A).le_opNorm b
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    simpa only [matrixOperator, b, Matrix.toEuclideanCLM_toLp,
      PiLp.norm_sq_eq_of_L2, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      ofLp_toLp, mul_pow] using hsq
  calc
    _ ≤ ∑ j, ‖matrixOperator A‖ ^ 2 * ∑ i, ‖B i j‖ ^ 2 :=
      Finset.sum_le_sum fun j _ => hj j
    _ = _ := (Finset.mul_sum _ _ _).symm

end Hypertrees
