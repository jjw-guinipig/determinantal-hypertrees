import Hypertrees.DenseKernelRate

/-!
# Entropy controls the genuine character operator norm

The proof uses the actual Euclidean operator norm and finite Cauchy--Schwarz.
It establishes `omega² <= |G| * ||W-1/|G|||₂² <= 4 |G| I(W)` for
normalized finite cochain kernels, the same estimate used in the manuscript.
-/

open scoped BigOperators Classical ComplexConjugate
open WithLp

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees

set_option maxHeartbeats 1000000 in
/-- The actual Euclidean operator norm is bounded by the Hilbert--Schmidt norm. -/
theorem matrixOperator_norm_sq_le_energy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖matrixOperator A‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  let E : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hv (v : EuclideanSpace ℂ (Fin n)) :
      ‖matrixOperator A v‖ ^ 2 ≤ E * ‖v‖ ^ 2 := by
    have hrow (i : Fin n) : ‖∑ j, A i j * ofLp v j‖ ^ 2 ≤
        (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖ofLp v j‖ ^ 2 := by
      have ht : ‖∑ j, A i j * ofLp v j‖ ≤ ∑ j, ‖A i j‖ * ‖ofLp v j‖ := by
        simpa only [norm_mul] using norm_sum_le (Finset.univ : Finset (Fin n))
          (fun j => A i j * ofLp v j)
      exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖ofLp v j‖))
    simp only [matrixOperator, PiLp.norm_sq_eq_of_L2, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, dotProduct]
    change (∑ i, ‖∑ j, A i j * ofLp v j‖ ^ 2) ≤ E * ∑ j, ‖ofLp v j‖ ^ 2
    calc
      _ ≤ ∑ i, (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖ofLp v j‖ ^ 2 :=
        Finset.sum_le_sum (fun i _ => hrow i)
      _ = _ := by rw [← Finset.sum_mul]
  have hb : ‖matrixOperator A‖ ≤ Real.sqrt E := by
    refine (matrixOperator A).opNorm_le_bound (Real.sqrt_nonneg E) (fun v => ?_)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg E) (norm_nonneg v))).mp
    rw [mul_pow, Real.sq_sqrt hE]
    exact hv v
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (Real.sq_sqrt hE)

namespace FiniteCochainKernel

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- The energy bound for any nontrivial character of a normalized kernel. -/
theorem characterMatrix_energy_le (W : FiniteCochainKernel n G)
    (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
    (∑ i, ∑ j, ‖characterMatrix W χ i j‖ ^ 2) ≤
      (Fintype.card G : ℝ) * centeredEnergy W := by
  have hterm (i j : Fin n) :
      ‖characterMatrix W χ i j‖ ^ 2 ≤
        (n : ℝ)⁻¹ ^ 2 * ((Fintype.card G : ℝ) *
          ∑ g, (W i j g - (Fintype.card G : ℝ)⁻¹)^2) := by
    simp only [characterMatrix, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (FiniteLaw.norm_fourierCoeff_sq_le_centered_energy (W i j) χ hχ) (sq_nonneg _)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hterm i j))
  simp only [← Finset.mul_sum] at hsum
  unfold centeredEnergy
  nlinarith

theorem characterOperator_norm_sq_le (W : FiniteCochainKernel n G)
    (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
    ‖matrixOperator (characterMatrix W χ)‖ ^ 2 ≤
      (Fintype.card G : ℝ) * centeredEnergy W :=
  (matrixOperator_norm_sq_le_energy _).trans (characterMatrix_energy_le W χ hχ)

/-- The rate controls every actual nontrivial character operator. -/
theorem characterOperator_norm_sq_le_four_rate (W : FiniteCochainKernel n G)
    (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
    ‖matrixOperator (characterMatrix W χ)‖ ^ 2 ≤
      4 * (Fintype.card G : ℝ) * rate W := by
  apply (characterOperator_norm_sq_le W χ hχ).trans
  have h := mul_le_mul_of_nonneg_left (centeredEnergy_le_four_rate W)
    (show (0 : ℝ) ≤ Fintype.card G by positivity)
  nlinarith

/-- A nontrivial character operator separated from zero forces a positive rate. -/
theorem rate_ge_of_characterOperator (W : FiniteCochainKernel n G)
    (χ : AddChar G ℂ) (hχ : χ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hW : ε ≤ ‖matrixOperator (characterMatrix W χ)‖) :
    ε ^ 2 / (4 * (Fintype.card G : ℝ)) ≤ rate W := by
  have hsq := pow_le_pow_left₀ hε hW 2
  have hq : (0 : ℝ) < 4 * (Fintype.card G : ℝ) := by positivity
  apply (div_le_iff₀ hq).2
  nlinarith [characterOperator_norm_sq_le_four_rate W χ hχ]

end FiniteCochainKernel
end Hypertrees
