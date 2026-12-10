import Hypertrees.CochainWeightPolynomial
import Hypertrees.CochainCoefficientSupport
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# The completed boundary determinant and its edge diagonals

Adding the lower boundary Gram matrix fills the orthogonal complement of
the cycle space. This gives a full-edge positive semidefinite matrix whose
determinant is the actual containment probability.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.BoundaryMatrices

variable {n : ℕ}

/-- The upper Gram matrix restricted to allowed triangles, completed on
the orthogonal complement of the cycle space. -/
def completedMatrix (Y : Finset (Triangle (n+1))) :
    Matrix (Edge (n+1)) (Edge (n+1)) ℝ :=
  ((n : ℝ) + 1)⁻¹ •
    (Determinantal.restrictColumns (triangleBoundary (n+1)) Y *
       (Determinantal.restrictColumns (triangleBoundary (n+1)) Y).transpose +
     (edgeBoundary (n+1)).transpose * edgeBoundary (n+1))

theorem completedMatrix_eq_centered (Y : Finset (Triangle (n+1))) :
    completedMatrix Y = 1 + ((n : ℝ) + 1)⁻¹ •
      WeightedGram.matrix (triangleBoundary (n+1))
        (fun t => (if t ∈ Y then 1 else 0) - 1) := by
  have hh := complete_boundary_hodge (n := n+1)
  simp only [Nat.cast_add, Nat.cast_one] at hh
  have hlow : (edgeBoundary (n+1)).transpose * edgeBoundary (n+1) =
      ((n : ℝ) + 1) • (1 : Matrix (Edge (n+1)) (Edge (n+1)) ℝ) -
        triangleBoundary (n+1) * (triangleBoundary (n+1)).transpose := by
    rw [← hh]
    abel
  have hw := WeightedGram.matrix_centered_indicator (triangleBoundary (n+1)) Y 1
  simp only [one_mul, one_smul] at hw
  rw [hw, completedMatrix, hlow]
  simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ (by positivity :
    (n : ℝ) + 1 ≠ 0), one_smul]
  abel

/-- The paper's descent probability is a full-edge determinant after adding
the lower boundary projection. -/
theorem containment_eq_completed_det (Y : Finset (Triangle (n+1))) :
    (BoundaryModel.law n).prob (fun T => T ⊆ Y) = (completedMatrix Y).det := by
  obtain ⟨B, hB, hD, hspan⟩ := exists_orthonormal_cycle_basis n
  have heval :
      (WeightedGram.polynomial (triangleBoundary (n+1))
        (fun t => ((n : ℝ) + 1)⁻¹ * ((if t ∈ Y then 1 else 0) - 1))).eval 1 =
        (completedMatrix Y).det := by
    rw [WeightedGram.eval_polynomial, one_smul, WeightedGram.matrix_smul,
      completedMatrix_eq_centered]
  rw [← heval, triangleBoundary_eq_cycle_mul B hB hspan,
    WeightedGram.polynomial_orthonormal_embedding B hB]
  have hgram : cycleBoundary B * (cycleBoundary B).transpose =
      ((n : ℝ) + 1) • (1 : Matrix (Edge n) (Edge n) ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      cycleBoundary_gram_of_incidence B hB hD
  have hcenter := WeightedGram.eval_centered_one (cycleBoundary B) Y 1
    ((n : ℝ) + 1) (by positivity) hgram
  simp only [one_mul, one_pow] at hcenter
  rw [hcenter]
  exact hypertree_containment_orthonormal B hB hD Y

theorem completedMatrix_posSemidef (Y : Finset (Triangle (n+1))) :
    (completedMatrix Y).PosSemidef := by
  apply Matrix.PosSemidef.smul _ (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹)
  apply Matrix.PosSemidef.add
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose
        (Determinantal.restrictColumns (triangleBoundary (n+1)) Y)
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (edgeBoundary (n+1))

/-- The number of allowed triangles incident with an edge. -/
def triangleDegree (Y : Finset (Triangle n)) (e : Edge n) : ℕ :=
  (Y.filter fun t => triangleBoundary n e t ≠ 0).card

theorem boundary_entry_cases (e : Edge n) (t : Triangle n) :
    triangleBoundary n e t = -1 ∨ triangleBoundary n e t = 0 ∨
      triangleBoundary n e t = 1 := by
  have hij := t.property.1
  have hjk := t.property.2
  unfold triangleBoundary
  split_ifs <;> simp_all

theorem boundary_entry_sq (e : Edge n) (t : Triangle n) :
    triangleBoundary n e t * triangleBoundary n e t =
      if triangleBoundary n e t ≠ 0 then 1 else 0 := by
  rcases boundary_entry_cases e t with h | h | h <;> simp [h]

theorem restricted_gram_diag (Y : Finset (Triangle n)) (e : Edge n) :
    (Determinantal.restrictColumns (triangleBoundary n) Y *
      (Determinantal.restrictColumns (triangleBoundary n) Y).transpose) e e =
      (triangleDegree Y e : ℝ) := by
  change (∑ t : Y, triangleBoundary n e t.val * triangleBoundary n e t.val) = _
  simp_rw [boundary_entry_sq]
  have hsum := Finset.sum_attach Y
    (fun t => if triangleBoundary n e t ≠ 0 then (1 : ℝ) else 0)
  change (∑ t ∈ Y.attach, if triangleBoundary n e t.val ≠ 0 then (1 : ℝ) else 0) = _
  rw [hsum]
  simp [triangleDegree, Finset.card_filter, Nat.cast_sum]

theorem lower_gram_diag (e : Edge n) :
    ((edgeBoundary n).transpose * edgeBoundary n) e e = 2 := by
  have he : e.val.1 ≠ e.val.2 := ne_of_lt e.property
  have hsq (i : Fin n) : edgeBoundary n i e * edgeBoundary n i e =
      (if i = e.val.1 then 1 else 0) + (if i = e.val.2 then 1 else 0) := by
    by_cases h₁ : i = e.val.1
    · subst i
      simp [edgeBoundary, he]
    · by_cases h₂ : i = e.val.2
      · subst i
        simp [edgeBoundary, he.symm]
      · simp [edgeBoundary, h₁, h₂]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hsq, Finset.sum_add_distrib]
  norm_num

theorem completedMatrix_diag (Y : Finset (Triangle (n+1))) (e : Edge (n+1)) :
    completedMatrix Y e e = ((triangleDegree Y e : ℝ) + 2) / ((n : ℝ) + 1) := by
  simp only [completedMatrix, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    restricted_gram_diag, lower_gram_diag]
  rw [div_eq_mul_inv, mul_comm]

/-- Hadamard's inequality for a positive semidefinite real matrix with positive
diagonal. Only this nonsingular diagonal normalization is needed below. -/
theorem posSemidef_det_le_prod_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (hdiag : ∀ i, 0 < A i i) :
    A.det ≤ ∏ i, A i i := by
  let s : ι → ℝ := fun i => Real.sqrt (A i i)
  let D : Matrix ι ι ℝ := Matrix.diagonal (fun i => (s i)⁻¹)
  let E : Matrix ι ι ℝ := Matrix.diagonal s
  let B : Matrix ι ι ℝ := D * A * D
  have hs (i : ι) : s i ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hdiag i))
  have hsq (i : ι) : s i ^ 2 = A i i := Real.sq_sqrt (hdiag i).le
  have hB : B.PosSemidef := by
    have h := hA.mul_mul_conjTranspose_same D
    simpa only [D, Matrix.diagonal_conjTranspose, star_trivial] using h
  have hBdiag (i : ι) : B i i = 1 := by
    simp only [B, D, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [← hsq]
    field_simp [hs i]
  have htrace : B.trace = (Fintype.card ι : ℝ) * 1 := by
    simp [Matrix.trace, hBdiag]
  have hdet : B.det ≤ 1 := by
    simpa only [one_pow] using
      CochainCoefficients.posSemidef_det_le_pow_of_trace B hB 1 htrace
  have hED : E * D = 1 := by
    simp only [E, D, Matrix.diagonal_mul_diagonal]
    ext i j
    simp [hs, Matrix.diagonal_apply, Matrix.one_apply]
  have hDE : D * E = 1 := by
    simp only [E, D, Matrix.diagonal_mul_diagonal]
    ext i j
    simp [hs, Matrix.diagonal_apply, Matrix.one_apply]
  have hrecover : E * B * E = A := by
    simp only [B, ← Matrix.mul_assoc, hED, Matrix.one_mul]
    rw [Matrix.mul_assoc, hDE, Matrix.mul_one]
  have hprod : E.det * E.det = ∏ i, A i i := by
    simp only [E, Matrix.det_diagonal, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simpa only [pow_two] using hsq i
  have hdetA : A.det = B.det * ∏ i, A i i := by
    calc
      A.det = (E * B * E).det := congrArg Matrix.det hrecover.symm
      _ = B.det * ∏ i, A i i := by
        rw [Matrix.det_mul, Matrix.det_mul, ← hprod]
        ring
  rw [hdetA]
  exact (mul_le_mul_of_nonneg_right hdet
    (Finset.prod_nonneg fun i _ => (hdiag i).le)).trans_eq (one_mul _)

/-- The product estimate used in the entropy bound, for the actual determinant
law and the actual number of allowed triangles through each edge. -/
theorem containment_le_product_degrees (Y : Finset (Triangle (n+1))) :
    (BoundaryModel.law n).prob (fun T => T ⊆ Y) ≤
      ∏ e : Edge (n+1), ((triangleDegree Y e : ℝ) + 2) / ((n : ℝ) + 1) := by
  rw [containment_eq_completed_det]
  have hdiag (e : Edge (n+1)) : 0 < completedMatrix Y e e := by
    rw [completedMatrix_diag]
    positivity
  simpa only [completedMatrix_diag] using
    posSemidef_det_le_prod_diag (completedMatrix Y) (completedMatrix_posSemidef Y) hdiag

end Hypertrees.BoundaryMatrices
