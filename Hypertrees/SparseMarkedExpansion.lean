import Hypertrees.SupportForestDeterminant
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Marked-edge expansion of the actual support determinant

Expanding in the added diagonal entries produces principal Gram minors on
the unmarked support. The exact expansion is then combined with the proved
support-line forest estimate, with no positivity assumption on intermediate
minors beyond the genuine Gram structure.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparseMarkedExpansion

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Selecting diagonal rows on a predicate leaves the complementary principal minor. -/
theorem selected_rows_det (A : Matrix E E ℝ) (a : E → ℝ)
    (P : E → Prop) [DecidablePred P] :
    Matrix.det (fun i j => if P i then Matrix.diagonal a i j else A i j) =
      (∏ e : {e // P e}, a e.val) *
        (A.submatrix (fun e : {e // ¬ P e} => e.val) Subtype.val).det := by
  let B : Matrix E E ℝ := fun i j => if P i then Matrix.diagonal a i j else A i j
  have hz : ∀ i, P i → ∀ j, ¬ P j → B i j = 0 := by
    intro i hi j hj
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [B, hi, hij]
  have h := Matrix.twoBlockTriangular_det' B P hz
  have hmarked : B.toSquareBlockProp P =
      Matrix.diagonal (fun e : {e // P e} => a e.val) := by
    ext i j
    change B i.val j.val = _
    simp only [B, i.property, ite_true, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp
    · have hij' : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      simp [hij, hij']
  have hunmarked : B.toSquareBlockProp (fun e => ¬ P e) =
      A.submatrix (fun e : {e // ¬ P e} => e.val) Subtype.val := by
    ext i j
    simp [Matrix.toSquareBlockProp, Matrix.toBlock, B, i.property]
  rw [hmarked, hunmarked, Matrix.det_diagonal] at h
  exact h

/-- The exact determinant expansion over marked coordinates. -/
theorem det_add_diagonal (A : Matrix E E ℝ) (a : E → ℝ) :
    (A + Matrix.diagonal a).det =
      ∑ R : Finset E, (∏ e ∈ R, a e) *
        (A.submatrix (fun e : {e // e ∉ R} => e.val) Subtype.val).det := by
  rw [add_comm]
  change Matrix.detRowAlternating.toMultilinearMap (Matrix.diagonal a + A) = _
  rw [Matrix.detRowAlternating.toMultilinearMap.map_add_univ]
  apply Finset.sum_congr rfl
  intro R _
  have h := selected_rows_det A a (fun e => e ∈ R)
  rw [← Finset.prod_subtype R (fun _ => Iff.rfl) a] at h
  change Matrix.det (R.piecewise (Matrix.diagonal a) A) = _
  convert h using 1
  congr 1
  ext i j
  by_cases hi : i ∈ R <;> simp [Finset.piecewise, hi]

end Hypertrees.SparseMarkedExpansion

namespace Hypertrees.SupportGramComparison

open SupportGram SupportLaplacian SparseMatrixTree

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
/-- Expansion of the actual perturbed support Gram determinant in marked edges. -/
theorem support_det_add_diagonal (f : Cochain n G) (a : SupportEdge f → ℝ) :
    (gram f + Matrix.diagonal a).det =
      ∑ R : Finset (SupportEdge f),
        (∏ e ∈ R, a e) * (principalGram f (fun e => e ∈ R)).det :=
  SparseMarkedExpansion.det_add_diagonal (gram f) a

/-- The full marked-edge inequality for the actual determinant in the forest lemma. -/
theorem support_det_add_diagonal_le (hodd : Odd (Fintype.card G)) (f : Cochain n G)
    (a : SupportEdge f → ℝ) (ha : ∀ e, 0 ≤ a e) {lam : ℝ} (hlam : 0 < lam) :
    (gram f + Matrix.diagonal a).det ≤
      ∑ R : Finset (SupportEdge f), (∏ e ∈ R, a e) *
        ((principalMatrix f (fun e => e ∈ R) lam).det *
          Real.exp ((6/lam)*∑ e : {e : SupportEdge f // e ∉ R},
            (fullDegree f e.val : ℝ)/((Cochain.rowDegree f e.val.val.val.1 : ℝ) +
              Cochain.rowDegree f e.val.val.val.2))) := by
  rw [support_det_add_diagonal]
  apply Finset.sum_le_sum
  intro R _
  exact mul_le_mul_of_nonneg_left
    (support_det_le_line_det_exp hodd f (fun e => e ∈ R) hlam)
    (Finset.prod_nonneg fun e _ => ha e)

end Hypertrees.SupportGramComparison
