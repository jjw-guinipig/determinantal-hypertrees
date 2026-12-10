import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting rooted connected-set candidates by plane trees

The recurrence describes a rooted plane forest by its first child-subtree
and the remaining forest.  It may produce the same vertex set more than
once, and may revisit vertices.  Those redundancies only increase the upper
bound.  With maximum degree at most `D`, there are at most `catalan m * D^m`
candidates for a connected set with `m+1` vertices containing a given root.
-/

open scoped BigOperators Classical
open SimpleGraph

noncomputable section

namespace Hypertrees.ConnectedSetCounting

variable {V : Type*} [Fintype V]

def rootedCandidates (G : SimpleGraph V) : ℕ → V → Finset (Finset V)
  | 0, r => {{r}}
  | m + 1, r =>
    (Finset.antidiagonal m).attach.biUnion fun ij =>
      (G.neighborFinset r).biUnion fun a =>
        (rootedCandidates G ij.val.1 a).biUnion fun A =>
          (rootedCandidates G ij.val.2 r).image fun B => A ∪ B
  decreasing_by
    · simp_wf
      have := Finset.mem_antidiagonal.mp ij.property
      omega
    · simp_wf
      have := Finset.mem_antidiagonal.mp ij.property
      omega

@[simp] theorem rootedCandidates_zero (G : SimpleGraph V) (r : V) :
    rootedCandidates G 0 r = {{r}} := by rw [rootedCandidates]

theorem rootedCandidates_succ (G : SimpleGraph V) (m : ℕ) (r : V) :
    rootedCandidates G (m+1) r =
      (Finset.antidiagonal m).biUnion fun ij =>
        (G.neighborFinset r).biUnion fun a =>
          (rootedCandidates G ij.1 a).biUnion fun A =>
            (rootedCandidates G ij.2 r).image fun B => A ∪ B := by
  rw [rootedCandidates]
  ext S
  simp

theorem mem_rootedCandidates_succ (G : SimpleGraph V) (m : ℕ) (r : V) (S : Finset V) :
    S ∈ rootedCandidates G (m+1) r ↔
      ∃ i j, i+j=m ∧ ∃ a, G.Adj r a ∧
        ∃ A ∈ rootedCandidates G i a, ∃ B ∈ rootedCandidates G j r, A ∪ B = S := by
  rw [rootedCandidates_succ]
  simp only [Finset.mem_biUnion,Finset.mem_antidiagonal,SimpleGraph.mem_neighborFinset,
    Finset.mem_image,Prod.exists]

theorem card_rootedCandidates_le (G : SimpleGraph V) (D : ℕ)
    (hdeg : ∀ v, G.degree v ≤ D) (m : ℕ) (r : V) :
    (rootedCandidates G m r).card ≤ catalan m * D^m := by
  induction m using Nat.strong_induction_on generalizing r with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [rootedCandidates_succ]
      calc
        _ ≤ ∑ ij ∈ Finset.antidiagonal m,
            ((G.neighborFinset r).biUnion fun a =>
              (rootedCandidates G ij.1 a).biUnion fun A =>
                (rootedCandidates G ij.2 r).image fun B => A ∪ B).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ ij ∈ Finset.antidiagonal m,
            D * ((catalan ij.1 * D^ij.1) * (catalan ij.2 * D^ij.2)) := by
          apply Finset.sum_le_sum
          intro ij hij
          have hijsum := Finset.mem_antidiagonal.mp hij
          calc
            _ ≤ ∑ a ∈ G.neighborFinset r,
                ((rootedCandidates G ij.1 a).biUnion fun A =>
                  (rootedCandidates G ij.2 r).image fun B => A ∪ B).card :=
              Finset.card_biUnion_le
            _ ≤ ∑ _a ∈ G.neighborFinset r,
                (catalan ij.1 * D^ij.1) * (catalan ij.2 * D^ij.2) := by
              apply Finset.sum_le_sum
              intro a _ha
              calc
                _ ≤ ∑ A ∈ rootedCandidates G ij.1 a,
                    ((rootedCandidates G ij.2 r).image fun B => A ∪ B).card :=
                  Finset.card_biUnion_le
                _ ≤ ∑ _A ∈ rootedCandidates G ij.1 a, catalan ij.2 * D^ij.2 := by
                  apply Finset.sum_le_sum
                  intro A _hA
                  exact Finset.card_image_le.trans (ih ij.2 (by omega) r)
                _ = (rootedCandidates G ij.1 a).card * (catalan ij.2 * D^ij.2) := by simp
                _ ≤ _ := Nat.mul_le_mul_right _ (ih ij.1 (by omega) a)
            _ = G.degree r * ((catalan ij.1 * D^ij.1) * (catalan ij.2 * D^ij.2)) := by
              simp only [Finset.sum_const,smul_eq_mul,SimpleGraph.card_neighborFinset_eq_degree]
            _ ≤ _ := Nat.mul_le_mul_right _ (hdeg r)
        _ = catalan (m+1) * D^(m+1) := by
          rw [catalan_succ']
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro ij hij
          have hijsum := Finset.mem_antidiagonal.mp hij
          rw [pow_succ,← hijsum,pow_add]
          ring

theorem card_rootedCandidates_le_pow (G : SimpleGraph V) (D : ℕ)
    (hdeg : ∀ v, G.degree v ≤ D) (m : ℕ) (r : V) :
    (rootedCandidates G m r).card ≤ (4*D)^m := by
  calc
    _ ≤ catalan m * D^m := card_rootedCandidates_le G D hdeg m r
    _ ≤ 4^m * D^m := by
      apply Nat.mul_le_mul_right
      rw [catalan_eq_centralBinom_div]
      exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow m)
    _ = _ := (mul_pow 4 D m).symm

end Hypertrees.ConnectedSetCounting

#print axioms Hypertrees.ConnectedSetCounting.card_rootedCandidates_le_pow
