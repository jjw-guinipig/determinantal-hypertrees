import Hypertrees.CochainMarkedMoments
import Hypertrees.CharacterOperator

/-!
# Joining the marked boundary laws to the character-operator estimate

This identifies the independently constructed all-triangle law with the
one used in the cubic trace proof, and transfers its genuine operator-norm
bound to the missing-triangle law.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.CochainBoundaryLaw

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

theorem allLaw_eq_allTriangleLaw [Nonempty (Triangle (n+1))]
    (hn : 3 ≤ n+1) (c : CochainClass (n+1) G) :
    allLaw c = CochainClass.allTriangleLaw hn c := by
  refine Quotient.inductionOn c ?_
  intro f
  change allLaw (CochainClass.mk f) = CochainClass.allTriangleLaw hn (CochainClass.mk f)
  rw [CochainClass.allTriangleLaw_mk]
  unfold allLaw Cochain.allTriangleLaw
  rw [FiniteLaw.uniform_prod]
  congr 1
  funext x
  simp only [orientedValue, CochainClass.evaluate_mk, Triangle.boundary,
    CycleLattice.evaluate_triangle, Cochain.orientedValue]

/-- The explicit finite bound `3/N + (|G|-1) ω(f)` for missing triangles. -/
theorem missing_tv_uniform_le (Y : Finset (Triangle (n+1)))
    [Nonempty (MissingTriangle Y)] (hn : 5 ≤ n)
    (hcard : Y.card = n.choose 2) (c : CochainClass (n+1) G)
    (hY : Y ⊆ c.allowedTriangles) :
    FiniteLaw.tv (missingLaw Y c) FiniteLaw.uniform ≤
      3 / ((n : ℝ) + 1) +
        ((Fintype.card G - 1 : ℕ) : ℝ) * CochainClass.characterNorm c := by
  let := Cochain.triangle_nonempty (show 3 ≤ n+1 by omega)
  calc
    _ ≤ FiniteLaw.tv (missingLaw Y c) (allLaw c) +
        FiniteLaw.tv (allLaw c) FiniteLaw.uniform := FiniteLaw.tv_triangle _ _ _
    _ ≤ 3 / ((n : ℝ) + 1) +
        ((Fintype.card G - 1 : ℕ) : ℝ) * CochainClass.characterNorm c := by
      apply add_le_add
      · rw [FiniteLaw.tv_comm]
        exact tv_all_missing_le_three_div Y (by omega) hcard c hY
      · rw [allLaw_eq_allTriangleLaw (show 3 ≤ n+1 by omega)]
        exact CochainClass.tv_uniform_le_characterNorm c (by omega)

end Hypertrees.CochainBoundaryLaw
