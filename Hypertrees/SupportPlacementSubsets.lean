import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Double counting ambient subsets containing a small support

Every support on at most `v` active vertices is contained in at least
`choose (n-v) (b-v)` subsets of size `b`.  The weighted form is used with the
actual support Gram determinants; it does not require choosing graph types.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.SupportPlacement

def vertexSubsets (n b : ℕ) : Finset (Finset (Fin n)) := Finset.univ.powersetCard b

@[simp] theorem mem_vertexSubsets {n b : ℕ} (O : Finset (Fin n)) :
    O ∈ vertexSubsets n b ↔ O.card=b := by simp [vertexSubsets]

@[simp] theorem card_vertexSubsets (n b : ℕ) : (vertexSubsets n b).card=n.choose b := by
  simp [vertexSubsets]

theorem count_containing (A : Finset (Fin n)) (b : ℕ) (hab : A.card ≤ b) :
    ((vertexSubsets n b).filter (A ⊆ ·)).card = (n-A.card).choose (b-A.card) := by
  simpa only [vertexSubsets,Finset.card_univ,Fintype.card_fin] using
    Finset.card_filter_powersetCard_subset A Finset.univ b (Finset.subset_univ _) hab

theorem count_containing_ge (A : Finset (Fin n)) {v b : ℕ}
    (hav : A.card ≤ v) (hvb : v ≤ b) (hbn : b ≤ n) :
    (n-v).choose (b-v) ≤ ((vertexSubsets n b).filter (A ⊆ ·)).card := by
  obtain ⟨B,hAB,_,hB⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ A)
    hav (show v ≤ (Finset.univ : Finset (Fin n)).card by simpa using hvb.trans hbn)
  have hbB : B.card ≤ b := by omega
  rw [← hB,count_containing B b hbB |>.symm]
  apply Finset.card_le_card
  intro O hO
  rcases Finset.mem_filter.mp hO with ⟨hO,hBO⟩
  exact Finset.mem_filter.mpr ⟨hO,hAB.trans hBO⟩

theorem sum_containing_const (A : Finset (Fin n)) (b : ℕ) (w : ℝ) :
    (∑ O ∈ vertexSubsets n b, if A ⊆ O then w else 0) =
      (((vertexSubsets n b).filter (A ⊆ ·)).card : ℝ)*w := by
  rw [← Finset.sum_filter]
  simp

/-- Weighted incidence double counting, with a bound only on nonzero-weight supports. -/
theorem weighted_containing_subsets {X : Type*} [Fintype X]
    (A : X → Finset (Fin n)) (w : X → ℝ) {v b : ℕ}
    (hvb : v ≤ b) (hbn : b ≤ n) (hw : ∀ x, 0 ≤ w x)
    (hactive : ∀ x, w x ≠ 0 → (A x).card ≤ v) :
    ((n-v).choose (b-v) : ℝ)*(∑ x, w x) ≤
      ∑ O ∈ vertexSubsets n b, ∑ x, if A x ⊆ O then w x else 0 := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ x, ∑ O ∈ vertexSubsets n b, if A x ⊆ O then w x else 0 := by
      apply Finset.sum_le_sum
      intro x _
      rw [sum_containing_const]
      by_cases hx : w x=0
      · simp [hx]
      · exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (count_containing_ge (A x) (hactive x hx) hvb hbn)) (hw x)
    _ = _ := by rw [Finset.sum_comm]

end Hypertrees.SupportPlacement
