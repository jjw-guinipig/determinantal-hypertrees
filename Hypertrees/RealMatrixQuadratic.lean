import Hypertrees.MatrixHadamardFischer
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Frobenius control of real quadratic forms

These elementary estimates give a spectral bound for a graph Laplacian
from its maximum degree and its number of edges.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.RealMatrixQuadratic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem quadratic_sq_le (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    (x ⬝ᵥ A.mulVec x) ^ 2 ≤
      (∑ i, ∑ j, (A i j) ^ 2) * (∑ i, (x i) ^ 2) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun z => A z.1 z.2) (fun z => x z.1 * x z.2)
  simp only [Fintype.sum_prod_type, mul_pow] at h
  have hx : (∑ i, ∑ j, x i ^ 2 * x j ^ 2) = (∑ i, x i ^ 2) ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  rw [hx] at h
  convert h using 1
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq ι] in
theorem abs_quadratic_le_of_energy (A : Matrix ι ι ℝ) (x : ι → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hA : ∑ i, ∑ j, A i j ^ 2 ≤ b ^ 2)
    (hx : ∑ i, x i ^ 2 = 1) : |x ⬝ᵥ A.mulVec x| ≤ b := by
  have h := quadratic_sq_le A x
  rw [hx, one_pow, mul_one] at h
  nlinarith [sq_abs (x ⬝ᵥ A.mulVec x), abs_nonneg (x ⬝ᵥ A.mulVec x)]

theorem eigenvalue_le_diag_add_energy (A B : Matrix ι ι ℝ)
    (hA : A.IsHermitian) (d : ι → ℝ) (hdecomp : A = Matrix.diagonal d - B)
    {a b : ℝ} (hd : ∀ i, d i ≤ a) (hb : 0 ≤ b)
    (hB : ∑ i, ∑ j, B i j ^ 2 ≤ b ^ 2) (i : ι) :
    hA.eigenvalues i ≤ a + b := by
  let x : ι → ℝ := hA.eigenvectorBasis i
  have hx : ∑ j, x j ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq (hA.eigenvectorBasis i),
      hA.eigenvectorBasis.orthonormal.norm_eq_one i]
    norm_num
  have hq := abs_quadratic_le_of_energy B x hb hB hx
  have hdiag : ∑ j, d j * x j ^ 2 ≤ a := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_right (hd j) (sq_nonneg (x j)))
    rw [← Finset.mul_sum, hx, mul_one] at h
    exact h
  have heig : hA.eigenvalues i =
      (∑ j, d j * x j ^ 2) - x ⬝ᵥ B.mulVec x := by
    rw [hA.eigenvalues_eq i]
    change (x ⬝ᵥ A.mulVec x) = _
    rw [hdecomp, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    simp only [Matrix.mulVec_diagonal, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heig]
  linarith [(abs_le.mp hq).1]

end Hypertrees.RealMatrixQuadratic
