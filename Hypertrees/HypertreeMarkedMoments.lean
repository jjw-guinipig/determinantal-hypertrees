import Hypertrees.HypertreeLaw
import Hypertrees.FiniteKernel
import Hypertrees.CochainMarkedMoments

/-!
# The actual hypertree marked-moment / cochain identity

All outcomes in the probability space are genuine hypertrees and have finite
integral homology. The identity below is the finite equality preceding the
dense and exceptional asymptotic estimates of the manuscript.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees

namespace Hypertree

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

theorem expect_faces (n : ℕ) (F : Finset (Triangle (n+1)) → ℝ) :
    (law n).expect (fun T => F T.faces) = (BoundaryModel.law n).expect F := by
  rw [← map_faces_law, FiniteLaw.expect_map]

theorem face_count_lt_triangles (hn : 3 ≤ n) :
    n.choose 2 < Fintype.card (Triangle (n+1)) := by
  rw [card_triangle, Nat.choose_succ_succ n 2]
  exact Nat.lt_add_of_pos_right (Nat.choose_pos hn)

/-- The marked expectation in the actual hypertree model, expressed exactly
as the cochain sum appearing before Proposition C. This is a finite identity,
not an assumption of the limiting marked theorem. -/
theorem primary_marked_moment_eq_cochain_sum (hn : 3 ≤ n)
    {p : ℕ} [Fact p.Prime] (hG : IsAddPGroup p G) (F : FiniteLaw G → ℝ) :
    (law n).expect (fun T => CochainMarkedMoments.primaryMarkedSum T.faces hG F) =
      ∑ c : SurjectiveClass n G,
        CochainMoments.descentProbability (BoundaryModel.law n) c.val *
          F (CochainMarkedMoments.classLaw (BoundaryModel.law n) c.val) := by
  simp_rw [CochainMarkedMoments.primaryMarkedSum_eq_markedSum]
  rw [expect_faces n (fun Y => CochainMarkedMoments.markedSum Y F)]
  apply CochainMarkedMoments.marked_moment_eq_sum
  · intro Y hY
    exact ((BoundaryModel.positive_iff_isHypertree Y).1 hY).face_count
  · exact face_count_lt_triangles hn

/-- The paper's convention of summing only over positive descent weights. -/
theorem primary_marked_moment_eq_cochain_sum_positive (hn : 3 ≤ n)
    {p : ℕ} [Fact p.Prime] (hG : IsAddPGroup p G) (F : FiniteLaw G → ℝ) :
    (law n).expect (fun T => CochainMarkedMoments.primaryMarkedSum T.faces hG F) =
      ∑ c : SurjectiveClass n G,
        if 0 < CochainMoments.descentProbability (BoundaryModel.law n) c.val then
          CochainMoments.descentProbability (BoundaryModel.law n) c.val *
            F (CochainMarkedMoments.classLaw (BoundaryModel.law n) c.val)
        else 0 := by
  simp_rw [CochainMarkedMoments.primaryMarkedSum_eq_markedSum]
  rw [expect_faces n (fun Y => CochainMarkedMoments.markedSum Y F)]
  apply CochainMarkedMoments.marked_moment_eq_sum_positive
  · intro Y hY
    exact ((BoundaryModel.positive_iff_isHypertree Y).1 hY).face_count
  · exact face_count_lt_triangles hn

end Hypertree
end Hypertrees
