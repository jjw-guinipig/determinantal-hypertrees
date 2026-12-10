import Hypertrees.SparseDeterminantComparison

/-!
# From the actual support Gram determinant to weighted forests

This module connects the odd-order support Gram comparison, the inverse
diagonal estimate, and the weighted matrix-tree formula. The determinant
bound is for each actual cochain and each choice of marked support edges.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SupportGramComparison

open SupportGram SupportLaplacian SparseMatrixTree SparseInverseDiagonal

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- The principal support Gram matrix on the unmarked support edges. -/
def principalGram (f : Cochain n G) (marked : SupportEdge f → Prop) :
    Matrix {e : SupportEdge f // ¬ marked e} {e : SupportEdge f // ¬ marked e} ℝ :=
  (gram f).submatrix Subtype.val Subtype.val

def principalOrientedGram (f : Cochain n G) (marked : SupportEdge f → Prop) :
    Matrix {e : SupportEdge f // ¬ marked e} {e : SupportEdge f // ¬ marked e} ℝ :=
  (signMatrix f * gram f * signMatrix f).submatrix Subtype.val Subtype.val

/-- Restricting to unmarked coordinates preserves the sign-conjugation identity. -/
theorem principalOrientedGram_det (f : Cochain n G)
    (marked : SupportEdge f → Prop) [DecidablePred marked] :
    (principalOrientedGram f marked).det = (principalGram f marked).det := by
  let D : Matrix {e : SupportEdge f // ¬ marked e} {e : SupportEdge f // ¬ marked e} ℝ :=
    Matrix.diagonal (fun e => orientation f e.val)
  have heq : principalOrientedGram f marked = D * principalGram f marked * D := by
    ext e d
    simp [principalOrientedGram, principalGram, signMatrix, D,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.submatrix_apply]
  have hD : D.det * D.det = 1 := by
    simp only [D, Matrix.det_diagonal]
    rw [← Finset.prod_mul_distrib]
    simp only [← pow_two, orientation_sq, Finset.prod_const_one]
  rw [heq, Matrix.det_mul, Matrix.det_mul]
  calc
    _ = (principalGram f marked).det * (D.det * D.det) := by ring
    _ = _ := by rw [hD, mul_one]

theorem principalOrientedGram_posSemidef (f : Cochain n G)
    (marked : SupportEdge f → Prop) :
    (principalOrientedGram f marked).PosSemidef := by
  have h : (signMatrix f * gram f * signMatrix f).PosSemidef := by
    rw [← orientedGram_eq]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (orientedBoundary f)
  exact h.submatrix Subtype.val

theorem principalMatrix_posSemidef (f : Cochain n G)
    (marked : SupportEdge f → Prop) [DecidablePred marked] {lam : ℝ} (hlam : 0 ≤ lam) :
    (principalMatrix f marked lam).PosSemidef := by
  apply Matrix.PosSemidef.add
  · exact (matrix_posSemidef f hlam).submatrix Subtype.val
  · exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (by positivity : 0 ≤ 2*lam)

omit [Fintype G] in
theorem principalMatrix_energy (f : Cochain n G)
    (marked : SupportEdge f → Prop) [DecidablePred marked] (lam : ℝ)
    (x : {e : SupportEdge f // ¬ marked e} → ℝ) :
    x ⬝ᵥ (principalMatrix f marked lam).mulVec x =
      x ⬝ᵥ ((SupportLaplacian.matrix f lam).submatrix
        (fun e : {e : SupportEdge f // ¬ marked e} => e.val) Subtype.val).mulVec x +
        2*lam*(∑ e : {e : SupportEdge f // ¬ marked e}, (x e)^2) := by
  rw [principalMatrix, Matrix.add_mulVec, dotProduct_add]
  congr 1
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- The actual principal Gram is bounded by the marked line matrix and its
three-face diagonal error. -/
theorem principal_gram_energy_le (hodd : Odd (Fintype.card G)) (f : Cochain n G)
    (marked : SupportEdge f → Prop) [DecidablePred marked]
    {lam : ℝ} (hlam : 0 ≤ lam) (x : {e : SupportEdge f // ¬ marked e} → ℝ) :
    x ⬝ᵥ (principalOrientedGram f marked).mulVec x ≤
      x ⬝ᵥ (principalMatrix f marked lam).mulVec x +
        ∑ e : {e : SupportEdge f // ¬ marked e},
          (3*(fullDegree f e.val : ℝ))*(x e)^2 := by
  let U : SupportEdge f → Prop := fun e => ¬ marked e
  let y : SupportEdge f → ℝ := SparseInverseDiagonal.extend U x
  have h := support_gram_energy_le_line hodd f hlam y
  have hgram : y ⬝ᵥ (signMatrix f * gram f * signMatrix f).mulVec y =
      x ⬝ᵥ (principalOrientedGram f marked).mulVec x :=
    (principal_energy _ U x).symm
  have hline : y ⬝ᵥ (SupportLaplacian.matrix f lam).mulVec y =
      x ⬝ᵥ ((SupportLaplacian.matrix f lam).submatrix
        (fun e : {e : SupportEdge f // ¬ marked e} => e.val) Subtype.val).mulVec x :=
    (principal_energy _ U x).symm
  have hdiag : 3*(∑ e : SupportEdge f, (fullDegree f e : ℝ)*(y e)^2) =
      ∑ e : {e : SupportEdge f // ¬ marked e}, (3*(fullDegree f e.val : ℝ))*(x e)^2 := by
    calc
      _ = ∑ e : SupportEdge f, ((3*(fullDegree f e : ℝ))*y e)*y e := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ = ∑ e : {e // U e}, ((3*(fullDegree f e.val : ℝ))*y e.val)*x e :=
        sum_mul_extend U x _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e _
        simp only [y, extend_subtype, pow_two, mul_assoc]
  rw [hgram, hline, hdiag] at h
  have hM := principalMatrix_energy f marked lam x
  have hnonneg : 0 ≤ 2*lam*(∑ e : {e : SupportEdge f // ¬ marked e}, (x e)^2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => sq_nonneg _)
  linarith only [h, hM, hnonneg]

/-- The manuscript's determinant bound, with actual full-face incidences and
actual support degrees. -/
theorem support_det_le_line_det_exp (hodd : Odd (Fintype.card G)) (f : Cochain n G)
    (marked : SupportEdge f → Prop) [DecidablePred marked]
    {lam : ℝ} (hlam : 0 < lam) :
    (principalGram f marked).det ≤ (principalMatrix f marked lam).det *
      Real.exp ((6/lam)*∑ e : {e : SupportEdge f // ¬ marked e},
        (fullDegree f e.val : ℝ)/((Cochain.rowDegree f e.val.val.val.1 : ℝ) +
          Cochain.rowDegree f e.val.val.val.2)) := by
  have hdet := principalMatrix_det_pos f marked hlam
  have h := SparseDeterminantComparison.det_le_reference_exp_inverse_diagonal
    (principalOrientedGram f marked) (principalMatrix f marked lam)
    (principalOrientedGram_posSemidef f marked) (principalMatrix_posSemidef f marked hlam.le)
    hdet (fun e => 3*(fullDegree f e.val : ℝ))
    (principal_gram_energy_le hodd f marked hlam.le)
  rw [principalOrientedGram_det] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hdet.le
  apply Real.exp_le_exp.mpr
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have hi := principalMatrix_inverse_diagonal f marked hlam e
  calc
    (3*(fullDegree f e.val : ℝ))*(principalMatrix f marked lam)⁻¹ e e ≤
        (3*(fullDegree f e.val : ℝ)) *
          (2/(lam*((Cochain.rowDegree f e.val.val.val.1 : ℝ) +
            Cochain.rowDegree f e.val.val.val.2))) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- The entire actual support determinant is bounded by its weighted rooted
forest expansion and the triangle-charge exponential factor. -/
theorem support_det_le_forest_sum_exp (hodd : Odd (Fintype.card G)) (f : Cochain n G)
    (marked : SupportEdge f → Prop) [DecidablePred marked]
    {lam : ℝ} (hlam : 0 < lam) :
    (principalGram f marked).det ≤
      (∑ p : Parent {e : SupportEdge f // ¬ marked e} (Roots (fun e => ¬ marked e)),
        if IsForest p then
          ∏ e : {e : SupportEdge f // ¬ marked e},
            principalWeights (weight f lam) (fun e => ¬ marked e) (2*lam) e (p e)
        else 0) *
      Real.exp ((6/lam)*∑ e : {e : SupportEdge f // ¬ marked e},
        (fullDegree f e.val : ℝ)/((Cochain.rowDegree f e.val.val.val.1 : ℝ) +
          Cochain.rowDegree f e.val.val.val.2)) := by
  rw [← principalMatrix_det_forest_sum]
  exact support_det_le_line_det_exp hodd f marked hlam

end Hypertrees.SupportGramComparison
