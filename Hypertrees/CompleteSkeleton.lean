import Hypertrees.Cochains
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Complete-skeleton identities

The Hodge identity is proved in edge coordinates, before identifying those
coordinates with an orthonormal cycle basis. The counting identities give
the number of missing faces and the mass `3/n` of present triangles.
-/

open scoped BigOperators

namespace Hypertrees
namespace Cochain

variable {n : ℕ} {G : Type*} [AddCommGroup G]

/-- The incidence-kernel condition in antisymmetric edge coordinates. -/
def IsCycle (f : Cochain n G) : Prop := ∀ i, ∑ j, f i j = 0

/-- The complete two-skeleton identity in edge coordinates. -/
theorem complete_skeleton_hodge (f : Cochain n G) (i j : Fin n) :
    (∑ k, curl f i j k) + ((∑ k, f i k) - ∑ k, f j k) = n • f i j := by
  simp only [curl, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  abel

/-- On cycles the upper Laplacian is multiplication by `n`. -/
theorem upper_laplacian_on_cycles (f : Cochain n G) (hf : IsCycle f) (i j : Fin n) :
    ∑ k, curl f i j k = n • f i j := by
  simpa only [hf i, hf j, sub_self, add_zero] using complete_skeleton_hodge f i j

end Cochain

/-- A hypertree with the cycle-rank number of faces leaves this many missing
triangles. Here the assertion is purely the binomial counting identity. -/
theorem missing_triangle_count (n : ℕ) (hn : 1 ≤ n) :
    n.choose 3 - (n - 1).choose 2 = (n - 1).choose 3 := by
  have h := Nat.choose_succ_succ (n - 1) 2
  change (n - 1 + 1).choose 3 = (n - 1).choose 2 + (n - 1).choose 3 at h
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hn'] at h
  omega

/-- Exact present-face fraction, explaining the `3/n` coefficient. -/
theorem present_triangle_fraction (n : ℕ) (hn : 3 ≤ n) :
    ((n - 1).choose 2 : ℝ) / (n.choose 3 : ℝ) = 3 / (n : ℝ) := by
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have h := Nat.add_one_mul_choose_eq (n - 1) 2
  rw [hn1] at h
  have hR : (n : ℝ) * ((n - 1).choose 2 : ℝ) = (n.choose 3 : ℝ) * 3 := by
    exact_mod_cast h
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc0 : (n.choose 3 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hn).ne'
  apply (div_eq_div_iff hc0 hn0).2
  simpa only [mul_comm] using hR

end Hypertrees

#print axioms Hypertrees.Cochain.complete_skeleton_hodge
#print axioms Hypertrees.Cochain.upper_laplacian_on_cycles
#print axioms Hypertrees.present_triangle_fraction
