import Hypertrees.SupportLineComparison
import Mathlib.Analysis.Matrix.Order

/-!
# A determinant comparison using the actual inverse diagonal

A positive semidefinite matrix whose quadratic form is bounded by a
positive definite reference matrix plus a diagonal error satisfies the
trace-exponential determinant bound. The proof factors the inverse of the
reference matrix and compares the trace after congruence; no determinant
monotonicity estimate is assumed.
-/

open scoped BigOperators Classical MatrixOrder

noncomputable section

namespace Hypertrees.SparseDeterminantComparison

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The determinant is bounded by the exponential of the trace minus dimension. -/
theorem det_le_exp_trace_sub_card (A : Matrix E E ℝ) (hA : A.PosSemidef) :
    A.det ≤ Real.exp (A.trace - Fintype.card E) := by
  have hprod : (∏ i : E, hA.isHermitian.eigenvalues i) ≤
      ∏ i : E, Real.exp (hA.isHermitian.eigenvalues i - 1) := by
    apply Finset.prod_le_prod₀
    · intro i _
      exact hA.eigenvalues_nonneg i
    · intro i _
      simpa only [sub_add_cancel] using
        Real.add_one_le_exp (hA.isHermitian.eigenvalues i - 1)
  rw [← Real.exp_sum, Finset.sum_sub_distrib] at hprod
  simpa only [hA.isHermitian.det_eq_prod_eigenvalues,
    hA.isHermitian.trace_eq_sum_eigenvalues, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, RCLike.ofReal_real_eq_id, id_eq] using hprod

omit [DecidableEq E] in
/-- A congruence trace is the sum of the row quadratic forms. -/
theorem trace_congruence_rows (C A : Matrix E E ℝ) :
    (C*A*C.transpose).trace = ∑ i : E, C i ⬝ᵥ A.mulVec (C i) := by
  rw [Matrix.mul_assoc]
  rfl

omit [DecidableEq E] in
theorem sum_diagonal_error (C : Matrix E E ℝ) (d : E → ℝ) :
    (∑ i : E, ∑ e : E, d e * (C i e)^2) =
      ∑ e : E, d e * (C.transpose*C) e e := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.mul_sum]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two]

/-- Quadratic domination by `M + diag d` gives the determinant bound with
exact inverse diagonal of `M`. -/
theorem det_le_reference_exp_inverse_diagonal
    (A M : Matrix E E ℝ) (hA : A.PosSemidef) (hM : M.PosSemidef)
    (hdet : 0 < M.det) (d : E → ℝ)
    (henergy : ∀ x : E → ℝ, x ⬝ᵥ A.mulVec x ≤
      x ⬝ᵥ M.mulVec x + ∑ e : E, d e * (x e)^2) :
    A.det ≤ M.det * Real.exp (∑ e : E, d e * M⁻¹ e e) := by
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.inv.nonneg
  have hC' : M⁻¹ = C.transpose*C := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hC
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_gt hdet)
  have hB : (C*A*C.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.mul_mul_conjTranspose_same C
  have htraceM : (C*M*C.transpose).trace = Fintype.card E := by
    rw [Matrix.trace_mul_cycle, ← hC', Matrix.nonsing_inv_mul M hunit, Matrix.trace_one]
  have htrace : (C*A*C.transpose).trace ≤
      (Fintype.card E : ℝ) + ∑ e : E, d e * M⁻¹ e e := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => henergy (C i))
    rw [← trace_congruence_rows, Finset.sum_add_distrib, ← trace_congruence_rows,
      htraceM, sum_diagonal_error, ← hC'] at h
    exact h
  have hbound : (C*A*C.transpose).det ≤
      Real.exp (∑ e : E, d e * M⁻¹ e e) := by
    apply (det_le_exp_trace_sub_card _ hB).trans
    apply Real.exp_le_exp.mpr
    linarith
  have hrecover : (C*A*C.transpose).det * M.det = A.det := by
    calc
      _ = A.det * ((C.transpose*C).det * M.det) := by
        simp only [Matrix.det_mul, Matrix.det_transpose]
        ring
      _ = A.det * (M⁻¹.det * M.det) := by rw [← hC']
      _ = A.det := by rw [Matrix.det_nonsing_inv_mul_det M hunit, mul_one]
  calc
    A.det = (C*A*C.transpose).det * M.det := hrecover.symm
    _ ≤ Real.exp (∑ e : E, d e * M⁻¹ e e) * M.det :=
      mul_le_mul_of_nonneg_right hbound hdet.le
    _ = _ := mul_comm _ _

end Hypertrees.SparseDeterminantComparison
