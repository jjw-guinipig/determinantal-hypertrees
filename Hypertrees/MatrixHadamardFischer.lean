import Hypertrees.DescentHadamard
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Set

/-!
# A principal-block Hadamard inequality

The determinant of a positive semidefinite matrix is bounded by the
determinant of a chosen principal block times the remaining diagonal
entries. The singular principal-block case is included.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.MatrixHadamardFischer

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem det_le_prod_diag (A : Matrix ι ι ℝ) (hA : A.PosSemidef) :
    A.det ≤ ∏ i, A i i := by
  by_cases hpos : ∀ i, 0 < A i i
  · exact BoundaryMatrices.posSemidef_det_le_prod_diag A hA hpos
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    have hii : A i i = 0 := le_antisymm hi hA.diag_nonneg
    have hx : (Pi.single i (1 : ℝ) : ι → ℝ) ≠ 0 := by
      intro h
      have := congrFun h i
      simp at this
    have hquad : star (Pi.single i (1 : ℝ)) ⬝ᵥ A.mulVec (Pi.single i 1) = 0 := by
      simpa only [star_trivial, Matrix.mulVec_single_one, single_dotProduct,
        one_mul, Matrix.col_apply] using hii
    have hdet : A.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨Pi.single i 1, hx, hA.dotProduct_mulVec_zero_iff.mp hquad⟩
    rw [hdet]
    exact Finset.prod_nonneg (fun i _ => hA.diag_nonneg)

theorem det_fromBlocks_le
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ κ ℝ)
    (hM : (Matrix.fromBlocks A B B.transpose D).PosSemidef) :
    (Matrix.fromBlocks A B B.transpose D).det ≤ A.det * ∏ j, D j j := by
  have hA : A.PosSemidef := by
    exact hM.submatrix Sum.inl
  have hD : D.PosSemidef := by
    exact hM.submatrix Sum.inr
  by_cases hdet : A.det = 0
  · obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let x : ι ⊕ κ → ℝ := Sum.elim v 0
    have hx : x ≠ 0 := by
      intro hx
      apply hv
      ext i
      exact congrFun hx (Sum.inl i)
    have hquad : star x ⬝ᵥ (Matrix.fromBlocks A B B.transpose D).mulVec x = 0 := by
      simp [x, star_trivial, Matrix.fromBlocks_mulVec, Function.comp_def,
        sumElim_dotProduct_sumElim, hAv]
      change (v ⬝ᵥ B.mulVec (0 : κ → ℝ)) = 0
      simp
    have hzero : (Matrix.fromBlocks A B B.transpose D).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp
        ⟨x, hx, hM.dotProduct_mulVec_zero_iff.mp hquad⟩
    simp only [hzero, hdet, zero_mul, le_refl]
  · let := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hdet)
    have hpd : A.PosDef := hA.posDef_iff_det_ne_zero.mpr hdet
    have hS : (D - B.transpose * A⁻¹ * B).PosSemidef := by
      apply (Matrix.PosDef.fromBlocks₁₁ B D hpd).mp
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM
    have hC : (B.transpose * A⁻¹ * B).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hA.inv.conjTranspose_mul_mul_same B
    have hdiag (j : κ) : (D - B.transpose * A⁻¹ * B) j j ≤ D j j := by
      exact sub_le_self _ hC.diag_nonneg
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    apply mul_le_mul_of_nonneg_left _ hA.det_nonneg
    exact (det_le_prod_diag _ hS).trans (Finset.prod_le_prod₀
      (fun j _ => hS.diag_nonneg) (fun j _ => hdiag j))

/-- Keep one principal block intact and apply Hadamard only to its complement. -/
theorem det_le_principal_mul_prod
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef)
    (p : ι → Prop) [DecidablePred p] :
    A.det ≤ (A.submatrix (Subtype.val : {i // p i} → ι) Subtype.val).det *
      ∏ j : {i // ¬ p i}, A j.val j.val := by
  let e : {i // p i} ⊕ {i // ¬ p i} ≃ ι := Equiv.sumCompl p
  let B : Matrix {i // p i} {i // ¬ p i} ℝ :=
    A.submatrix Subtype.val Subtype.val
  have heq : A.submatrix e e = Matrix.fromBlocks
      (A.submatrix (Subtype.val : {i // p i} → ι) Subtype.val) B B.transpose
      (A.submatrix (Subtype.val : {i // ¬ p i} → ι) Subtype.val) := by
    ext i j
    cases i with
    | inl i => cases j <;> rfl
    | inr i =>
      cases j with
      | inr j => rfl
      | inl j =>
        change A i.val j.val = A j.val i.val
        have hh := congrFun (congrFun hA.isHermitian.eq j.val) i.val
        simpa only [Matrix.conjTranspose_apply, star_trivial] using hh
  have hM := hA.submatrix e
  rw [heq] at hM
  have hb := det_fromBlocks_le _ B _ hM
  rw [← heq, Matrix.det_submatrix_equiv_self] at hb
  exact hb

/-- The same principal-block bound indexed by an arbitrary embedding. -/
theorem det_le_embedding_mul_prod
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (e : κ ↪ ι) :
    A.det ≤ (A.submatrix e e).det *
      ∏ j : {j : ι // j ∉ Set.range e}, A j.val j.val := by
  let : Fintype (Set.range e) := Subtype.fintype (fun i => i ∈ Set.range e)
  have h := det_le_principal_mul_prod A hA (fun i => i ∈ Set.range e)
  have he := Matrix.det_submatrix_equiv_self (Equiv.ofInjective e e.injective)
    (A.submatrix (Subtype.val : Set.range e → ι) Subtype.val)
  change (A.submatrix e e).det =
    (A.submatrix (Subtype.val : Set.range e → ι) Subtype.val).det at he
  calc
    A.det ≤ (A.submatrix (Subtype.val : Set.range e → ι) Subtype.val).det *
        ∏ j : {j : ι // j ∉ Set.range e}, A j.val j.val := h
    _ = _ := congrArg (fun x : ℝ => x *
      ∏ j : {j : ι // j ∉ Set.range e}, A j.val j.val) he.symm

end Hypertrees.MatrixHadamardFischer
