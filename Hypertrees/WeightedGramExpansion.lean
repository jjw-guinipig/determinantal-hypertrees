import Hypertrees.Determinantal
import Hypertrees.SparseMomentReduction
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Exact weighted Gram determinant expansion

This is the finite algebraic expansion at the beginning of the manuscript's
coefficient lemma. It holds for arbitrary real column weights, with no sign
or probabilistic assumption.
-/

open scoped BigOperators Classical
open Polynomial

noncomputable section

namespace Hypertrees.WeightedGram

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The weighted Gram matrix of a family of columns. -/
def matrix (J : Matrix ι κ ℝ) (w : κ → ℝ) : Matrix ι ι ℝ :=
  J * Matrix.diagonal w * J.transpose

/-- The determinant polynomial of the weighted Gram matrix. -/
def polynomial (J : Matrix ι κ ℝ) (w : κ → ℝ) : ℝ[X] :=
  (1 + (X : ℝ[X]) • (matrix J w).map C).det

omit [DecidableEq ι] [Fintype ι] in
/-- A scalar in every column weight is a scalar of the Gram matrix. -/
theorem matrix_smul (J : Matrix ι κ ℝ) (w : κ → ℝ) (a : ℝ) :
    matrix J (fun s => a * w s) = a • matrix J w := by
  change J * Matrix.diagonal (a • w) * J.transpose = _
  rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
  rfl

omit [DecidableEq ι] [Fintype ι] in
/-- Indicator weights select exactly the prescribed column set. -/
theorem matrix_indicator (J : Matrix ι κ ℝ) (S : Finset κ) :
    matrix J (fun s => if s ∈ S then 1 else 0) =
      Determinantal.restrictColumns J S * (Determinantal.restrictColumns J S).transpose := by
  ext i j
  change (∑ s, (J * Matrix.diagonal (fun s => if s ∈ S then (1 : ℝ) else 0)) i s * J j s) = _
  simp only [Matrix.mul_diagonal, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  symm
  exact Finset.sum_attach S (fun s => J i s * J j s)

omit [DecidableEq ι] [Fintype ι] in
/-- The centered allowed-face matrix is exactly the weighted Gram matrix in the expansion. -/
theorem matrix_centered_indicator (J : Matrix ι κ ℝ) (S : Finset κ) (q : ℝ) :
    matrix J (fun s => q * (if s ∈ S then 1 else 0) - 1) =
      q • (Determinantal.restrictColumns J S *
        (Determinantal.restrictColumns J S).transpose) - J * J.transpose := by
  have hd : Matrix.diagonal (fun s => q * (if s ∈ S then (1 : ℝ) else 0) - 1) =
      q • Matrix.diagonal (fun s => if s ∈ S then 1 else 0) - 1 := by
    ext s t
    by_cases hst : s = t <;>
      simp [Matrix.sub_apply, Matrix.smul_apply, hst]
  unfold matrix
  rw [hd,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
  rw [← matrix, matrix_indicator]

/-- Sylvester's determinant identity moves the expansion from rows to columns. -/
theorem polynomial_eq_column_det (J : Matrix ι κ ℝ) (w : κ → ℝ) :
    polynomial J w =
      (1 + (X : ℝ[X]) • (Matrix.diagonal w * (J.transpose * J)).map C).det := by
  have h := Matrix.det_one_add_mul_comm (J.map C)
    ((X : ℝ[X]) • (Matrix.diagonal w * J.transpose).map C)
  simpa only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul,
    matrix, polynomial, Matrix.mul_assoc] using h

/-- An orthonormal embedding leaves the full determinant polynomial unchanged. -/
theorem polynomial_orthonormal_embedding {μ : Type*} [Fintype μ] [DecidableEq μ]
    (B : Matrix ι μ ℝ) (hB : B.transpose * B = 1)
    (M : Matrix μ κ ℝ) (w : κ → ℝ) :
    polynomial (B * M) w = polynomial M w := by
  have hgram : matrix (B * M) w = B * matrix M w * B.transpose := by
    simp only [matrix, Matrix.transpose_mul, Matrix.mul_assoc]
  have h := Matrix.det_one_add_mul_comm (B.map C)
    ((X : ℝ[X]) • (matrix M w * B.transpose).map C)
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul,
    Matrix.mul_assoc, hB, Matrix.mul_one] at h
  simpa only [polynomial, hgram, Matrix.mul_assoc] using h

omit [DecidableEq ι] in
/-- A principal minor of the column matrix factors into the column weights and Gram minor. -/
theorem principal_minor (J : Matrix ι κ ℝ) (w : κ → ℝ) (S : Finset κ) :
    ((Matrix.diagonal w * (J.transpose * J)).submatrix
      (Subtype.val : S → κ) (Subtype.val : S → κ)).det =
      (∏ s ∈ S, w s) *
        ((Determinantal.restrictColumns J S).transpose * Determinantal.restrictColumns J S).det := by
  have h : (Matrix.diagonal w * (J.transpose * J)).submatrix
      (Subtype.val : S → κ) (Subtype.val : S → κ) =
      Matrix.diagonal (fun s : S => w s) *
        ((Determinantal.restrictColumns J S).transpose * Determinantal.restrictColumns J S) := by
    ext s t
    simp only [Matrix.submatrix_apply, Matrix.diagonal_mul]
    rfl
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  congr 1
  exact Finset.prod_attach S w

/-- The exact coefficient formula, before averaging over cochains. -/
theorem polynomial_coeff (J : Matrix ι κ ℝ) (w : κ → ℝ) (k : ℕ) :
    (polynomial J w).coeff k =
      ∑ S ∈ Finset.univ.powersetCard k,
        ((Determinantal.restrictColumns J S).transpose * Determinantal.restrictColumns J S).det *
          ∏ s ∈ S, w s := by
  rw [polynomial_eq_column_det, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  apply Finset.sum_congr rfl
  intro S _
  rw [principal_minor, mul_comm]

/-- Scaling all column weights extracts the expected factor in each coefficient. -/
theorem polynomial_coeff_scaled (J : Matrix ι κ ℝ) (w : κ → ℝ) (a : ℝ) (k : ℕ) :
    (polynomial J (fun s => a * w s)).coeff k =
      a ^ k * ∑ S ∈ Finset.univ.powersetCard k,
        ((Determinantal.restrictColumns J S).transpose * Determinantal.restrictColumns J S).det *
          ∏ s ∈ S, w s := by
  rw [polynomial_coeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  ring

/-- The complete polynomial expansion, indexed by actual column subsets. -/
theorem polynomial_expansion (J : Matrix ι κ ℝ) (w : κ → ℝ) :
    polynomial J w =
      ∑ S : Finset κ, monomial S.card
        (((Determinantal.restrictColumns J S).transpose *
          Determinantal.restrictColumns J S).det * ∏ s ∈ S, w s) := by
  ext k
  rw [polynomial_coeff, Polynomial.finsetSum_coeff]
  have hsets : (Finset.univ : Finset κ).powersetCard k =
      Finset.univ.filter (fun S : Finset κ => S.card = k) := by
    ext S
    simp
  rw [hsets, Finset.sum_filter]
  simp only [Polynomial.coeff_monomial_apply]

/-- Evaluating the determinant polynomial gives the finite weighted determinant. -/
theorem eval_polynomial (J : Matrix ι κ ℝ) (w : κ → ℝ) (z : ℝ) :
    (polynomial J w).eval z = (1 + z • matrix J w).det := by
  change (Polynomial.evalRingHom z) (1 + (X : ℝ[X]) • (matrix J w).map C).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change Polynomial.eval z ((1 + (X : ℝ[X]) • (matrix J w).map C) i j) =
    (1 + z • matrix J w) i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, apply_ite,
    Polynomial.eval_one, Polynomial.eval_zero]

/-- The determinant expansion used in the manuscript, before expectation. -/
theorem determinant_expansion (J : Matrix ι κ ℝ) (w : κ → ℝ) (z : ℝ) :
    (1 + z • matrix J w).det =
      ∑ S : Finset κ, z ^ S.card *
        ((Determinantal.restrictColumns J S).transpose *
          Determinantal.restrictColumns J S).det * ∏ s ∈ S, w s := by
  rw [← eval_polynomial, polynomial_expansion]
  change (Polynomial.evalRingHom z) _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro S _
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
  ring

/-- The exact centered determinant expansion, with arbitrary scalar normalization. -/
theorem centered_determinant_expansion (J : Matrix ι κ ℝ) (Y : Finset κ)
    (q a z : ℝ) :
    (1 + z • (a • (q • (Determinantal.restrictColumns J Y *
        (Determinantal.restrictColumns J Y).transpose) - J * J.transpose))).det =
      ∑ S : Finset κ, (z * a) ^ S.card *
        ((Determinantal.restrictColumns J S).transpose *
          Determinantal.restrictColumns J S).det *
            ∏ s ∈ S, (q * (if s ∈ Y then 1 else 0) - 1) := by
  rw [← matrix_centered_indicator, smul_smul]
  exact determinant_expansion J _ (z * a)

omit [DecidableEq ι] [Fintype κ] in
/-- Every Gram minor occurring in the expansion is nonnegative. -/
theorem gram_minor_nonneg (J : Matrix ι κ ℝ) (S : Finset κ) :
    0 ≤ ((Determinantal.restrictColumns J S).transpose *
      Determinantal.restrictColumns J S).det := by
  have hsum : 0 ≤ ∑ a : S → ι,
      Determinantal.weight (Determinantal.restrictColumns J S).transpose a :=
    Finset.sum_nonneg (fun a _ => Determinantal.weight_nonneg _ a)
  rw [Determinantal.sum_weight_eq_det_gram, Matrix.transpose_transpose] at hsum
  exact nonneg_of_mul_nonneg_right hsum
    (Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm S)))

/-- Finite expectation commutes with the exact coefficient expansion. -/
theorem expect_polynomial_coeff {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (J : Matrix ι κ ℝ) (w : Ω → κ → ℝ) (k : ℕ) :
    μ.expect (fun ω => (polynomial J (w ω)).coeff k) =
      ∑ S ∈ Finset.univ.powersetCard k,
        ((Determinantal.restrictColumns J S).transpose *
          Determinantal.restrictColumns J S).det *
            μ.expect (fun ω => ∏ s ∈ S, w ω s) := by
  simp only [FiniteLaw.expect, polynomial_coeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro ω _
  ring

end Hypertrees.WeightedGram

#print axioms Hypertrees.WeightedGram.polynomial_coeff
#print axioms Hypertrees.WeightedGram.centered_determinant_expansion
#print axioms Hypertrees.WeightedGram.expect_polynomial_coeff
