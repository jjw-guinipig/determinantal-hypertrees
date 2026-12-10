import Hypertrees.Homology
import Hypertrees.CompleteSkeleton
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Sigma

/-!
# Counting actual triangles and missing triangles

The increasing-triple type is counted by its largest vertex. This connects
the finite sampling population to the manuscript's binomial expressions.
-/

open scoped BigOperators

namespace Hypertrees

/-- A triangle is its largest vertex together with an edge below it. -/
def triangleEdgeSigmaEquiv (n : ℕ) : Triangle n ≃ Σ k : Fin n, Edge k.val where
  toFun t := ⟨t.val.2.2,
    ⟨(⟨t.val.1.val, lt_trans t.property.1 t.property.2⟩,
      ⟨t.val.2.1.val, t.property.2⟩), t.property.1⟩⟩
  invFun t := ⟨(⟨t.2.val.1.val, lt_trans t.2.val.1.isLt t.1.isLt⟩,
      ⟨t.2.val.2.val, lt_trans t.2.val.2.isLt t.1.isLt⟩, t.1),
    t.2.property, t.2.val.2.isLt⟩
  left_inv t := by cases t; rfl
  right_inv t := by rcases t with ⟨k, ⟨⟨i,j⟩, h⟩⟩; rfl

theorem card_triangle (n : ℕ) : Fintype.card (Triangle n) = n.choose 3 := by
  rw [Fintype.card_congr (triangleEdgeSigmaEquiv n), Fintype.card_sigma]
  simp_rw [card_edge]
  have hsum (m : ℕ) : (∑ k : Fin m, k.val.choose 2) = m.choose 3 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simpa [Nat.choose_succ_succ, Nat.add_comm] using congrArg (fun x => x + m.choose 2) ih
  exact hsum n

/-- The number of missing triangles of a complex with the hypertree face count. -/
theorem card_missing_triangles {n : ℕ} (hn : 1 ≤ n) (Y : Finset (Triangle n))
    (hY : Y.card = (n - 1).choose 2) :
    Fintype.card {t : Triangle n // t ∉ Y} = (n - 1).choose 3 := by
  classical
  rw [Fintype.card_subtype_compl]
  have hmem : Fintype.card {t : Triangle n // t ∈ Y} = Y.card :=
    Fintype.card_coe Y
  rw [hmem, card_triangle, hY]
  exact missing_triangle_count n hn

end Hypertrees

#print axioms Hypertrees.card_triangle
#print axioms Hypertrees.card_missing_triangles
