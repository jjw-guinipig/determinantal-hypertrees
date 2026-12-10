import Hypertrees.CochainWeightSpectrum
import Hypertrees.CochainAnalyticBound
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Binomial bounds for the actual determinant coefficients

The spectral bound applies before any restriction to small character norm.
It controls the contribution omitted when restricting the expectation to U.
The binomial parameter is the full edge dimension; this has the same n²/2
leading term as the cycle dimension and suffices for the cutoff argument.
-/

open scoped Classical BigOperators
open Polynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees
namespace SpectralBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Polynomial spectral factorization, including zero eigenvalues. -/
theorem det_polynomial_eq_diagonal (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (1 + (X : ℝ[X]) • A.map C).det =
      (1 + (X : ℝ[X]) • (Matrix.diagonal hA.eigenvalues).map C).det := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let V : Matrix ι ι ℝ := star hA.eigenvectorUnitary
  let D : Matrix ι ι ℝ := Matrix.diagonal hA.eigenvalues
  have hVU : V * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hAeq : A = U * D * V := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq, U, V, D] using hA.spectral_theorem
  rw [Matrix.mul_assoc] at hAeq
  have h := Matrix.det_one_add_mul_comm (U.map C) ((X : ℝ[X]) • (D * V).map C)
  simpa only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul,
    Matrix.mul_assoc, hVU, Matrix.mul_one, ← hAeq, D] using h

/-- Coefficients are the elementary symmetric sums of the actual eigenvalues. -/
theorem det_polynomial_coeff (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (k : ℕ) :
    ((1 + (X : ℝ[X]) • A.map C).det).coeff k =
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ S, hA.eigenvalues i := by
  rw [det_polynomial_eq_diagonal A hA,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  apply Finset.sum_congr rfl
  intro S _
  have hdiag : (Matrix.diagonal hA.eigenvalues).submatrix
      (Subtype.val : S → ι) (Subtype.val : S → ι) =
      Matrix.diagonal (fun i : S => hA.eigenvalues i.val) := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.diagonal_apply]
  rw [hdiag, Matrix.det_diagonal]
  exact Finset.prod_attach S _

/-- A uniform spectral interval bounds every determinant coefficient. -/
theorem abs_det_polynomial_coeff_le (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    {b : ℝ} (_hb : 0 ≤ b) (heig : ∀ i, |hA.eigenvalues i| ≤ b) (k : ℕ) :
    |((1 + (X : ℝ[X]) • A.map C).det).coeff k| ≤
      ((Fintype.card ι).choose k : ℝ) * b ^ k := by
  rw [det_polynomial_coeff A hA]
  calc
    _ ≤ ∑ S ∈ (Finset.univ : Finset ι).powersetCard k,
        |∏ i ∈ S, hA.eigenvalues i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ (Finset.univ : Finset ι).powersetCard k, b ^ k := by
      apply Finset.sum_le_sum
      intro S hS
      rw [Finset.abs_prod]
      have hprod := Finset.prod_le_prod₀ (fun i (_ : i ∈ S) => abs_nonneg (hA.eigenvalues i))
        (fun i (_ : i ∈ S) => heig i)
      simpa only [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2] using hprod
    _ = _ := by simp [Finset.card_powersetCard]

end SpectralBounds

namespace CochainWeightPolynomial

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- The actual D_f coefficient is bounded uniformly over all cochains. -/
theorem abs_coeff_le_binomial (c : CochainClass (n+1) G) (hq : 2 ≤ Fintype.card G) (k : ℕ) :
    |(polynomial c).coeff k| ≤
      ((Fintype.card (Edge (n+1))).choose k : ℝ) * ((Fintype.card G : ℝ)-1)^k := by
  have hpoly : polynomial c =
      (1 + (X : ℝ[X]) • (centeredMatrix c).map C).det := by
    unfold polynomial WeightedGram.polynomial centeredMatrix
    rw [WeightedGram.matrix_smul]
  rw [hpoly]
  apply SpectralBounds.abs_det_polynomial_coeff_le _ (centeredMatrix_isHermitian c)
  · have hqR : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hq
    linarith
  · intro i
    obtain ⟨hl, hu⟩ := centeredMatrix_eigenvalue_mem c i
    apply abs_le.mpr
    have hqR : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hq
    exact ⟨by linarith, hu⟩

/-- The discrepancy between the restricted and unrestricted coefficients
retains the probability of the discarded event. -/
theorem restricted_coefficient_error_bound
    (U : Set (CochainClass (n+1) G)) (hq : 2 ≤ Fintype.card G) (k : ℕ) :
    |(UniformCochains.law (n+1) G).expect
        (fun f => if CochainClass.mk f ∈ U then (polynomial (CochainClass.mk f)).coeff k else 0) -
      (UniformCochains.law (n+1) G).expect
        (fun f => (polynomial (CochainClass.mk f)).coeff k)| ≤
      ((Fintype.card (Edge (n+1))).choose k : ℝ) * ((Fintype.card G : ℝ)-1)^k *
        (UniformCochains.law (n+1) G).prob (fun f => CochainClass.mk f ∉ U) := by
  let μ := UniformCochains.law (n+1) G
  let B : ℝ := ((Fintype.card (Edge (n+1))).choose k : ℝ) * ((Fintype.card G : ℝ)-1)^k
  have heq : μ.expect
      (fun f => if CochainClass.mk f ∈ U then (polynomial (CochainClass.mk f)).coeff k else 0) -
      μ.expect (fun f => (polynomial (CochainClass.mk f)).coeff k) =
      μ.expect (fun f => if CochainClass.mk f ∉ U then -(polynomial (CochainClass.mk f)).coeff k else 0) := by
    rw [← FiniteLaw.expect_sub]
    congr 1
    funext f
    by_cases h : CochainClass.mk f ∈ U <;> simp [h]
  rw [heq]
  calc
    _ ≤ μ.expect (fun f => |if CochainClass.mk f ∉ U then
        -(polynomial (CochainClass.mk f)).coeff k else 0|) := FiniteLaw.abs_expect_le _ _
    _ ≤ μ.expect (fun f => B * (if CochainClass.mk f ∉ U then 1 else 0)) := by
      apply FiniteLaw.expect_mono
      intro f
      by_cases h : CochainClass.mk f ∈ U
      · simp [h]
      · simpa only [h, not_false_eq_true, ite_true, abs_neg, mul_one] using
          abs_coeff_le_binomial (CochainClass.mk f) hq k
    _ = _ := by
      rw [FiniteLaw.expect_const_mul]
      change B * μ.expect _ = B * μ.prob _
      congr 1
      unfold FiniteLaw.expect FiniteLaw.prob
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : CochainClass.mk f ∈ U <;> simp [hf]

end CochainWeightPolynomial
end Hypertrees
