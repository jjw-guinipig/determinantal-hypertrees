import Hypertrees.SparseMatrixTree
import Hypertrees.SparseForestCharge
import Mathlib.Analysis.Complex.Exponential

/-!
# Counting forests with marked roots and one weighted auxiliary root

This is the parent-assignment factor in the forest proof. There are `k`
unmarked vertices, `r` marked roots, and an auxiliary root of weight `β`.
The forest sum is bounded by `(k+r+β)^k`; division by the labeling factorial
gives precisely the exponential factor used in the manuscript.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.SparseForestCounting

open SparseMatrixTree

/-- Parent weight: ordinary vertices and marked roots have weight one. -/
def rootWeight {k r : ℕ} (β : ℝ) : Fin k ⊕ (Fin r ⊕ Unit) → ℝ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => β

theorem rootWeight_nonneg {k r : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (a : Fin k ⊕ (Fin r ⊕ Unit)) : 0 ≤ rootWeight β a := by
  rcases a with i | a
  · exact zero_le_one
  · rcases a with j | a
    · exact zero_le_one
    · exact hβ

theorem sum_rootWeight (k r : ℕ) (β : ℝ) :
    (∑ a : Fin k ⊕ (Fin r ⊕ Unit), rootWeight β a) = k+r+β := by
  simp [Fintype.sum_sum_type, rootWeight, add_assoc]

/-- The actual weighted rooted-forest count. -/
def forestCount (k r : ℕ) (β : ℝ) : ℝ :=
  ∑ p : Parent (Fin k) (Fin r ⊕ Unit),
    if IsForest p then ∏ i : Fin k, rootWeight β (p i) else 0

theorem forestCount_nonneg (k r : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ forestCount k r β := by
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact Finset.prod_nonneg fun i _ => rootWeight_nonneg hβ (p i)
  · exact le_rfl

/-- The unrestricted parent functions supply an upper bound for the forest count. -/
theorem forestCount_le (k r : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    forestCount k r β ≤ ((k : ℝ)+r+β)^k := by
  have h := forest_sum_le_all_parent_assignments
    (fun (_ : Fin k) (a : Fin k ⊕ (Fin r ⊕ Unit)) => rootWeight β a)
    (fun _ a => rootWeight_nonneg hβ a)
  simpa [forestCount, rootWeight, add_assoc] using h

/-- Division by the `k!` labelings gives the exponential forest factor. -/
theorem factorial_normalized_forestCount_le (k r : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    forestCount k r β / k.factorial ≤ (Real.exp 1)^k * Real.exp ((r : ℝ)+β) := by
  calc
    _ ≤ (((k : ℝ)+r+β)^k) / k.factorial :=
      div_le_div_of_nonneg_right (forestCount_le k r hβ) (by positivity)
    _ ≤ Real.exp ((k : ℝ)+r+β) := Real.pow_div_factorial_le_exp ((k : ℝ)+r+β) (by positivity) k
    _ = (Real.exp 1)^k * Real.exp ((r : ℝ)+β) := by
      rw [add_assoc, Real.exp_add]
      congr 1
      simp [← Real.exp_nat_mul]

/-- A cost `C` per unmarked edge gives `(e C)^k exp(r+β)`. -/
theorem cost_normalized_forestCount_le (k r : ℕ) {β C : ℝ}
    (hβ : 0 ≤ β) (hC : 0 ≤ C) :
    C^k * forestCount k r β / k.factorial ≤
      (Real.exp 1 * C)^k * Real.exp ((r : ℝ)+β) := by
  have h := mul_le_mul_of_nonneg_left (factorial_normalized_forestCount_le k r hβ)
    (pow_nonneg hC k)
  simpa only [← mul_div_assoc, mul_pow, mul_assoc, mul_left_comm, mul_comm] using h

/-- An actual rooted Laplacian with parent costs bounded by the forest model
inherits the same factorial-normalized bound. -/
theorem rootedLaplacian_det_le_forestCount {k r : ℕ} {β C : ℝ}
    (w : Fin k → Fin k ⊕ (Fin r ⊕ Unit) → ℝ)
    (hw : ∀ i a, 0 ≤ w i a)
    (hbound : ∀ i a, w i a ≤ C * rootWeight β a) :
    (rootedLaplacian w).det ≤ C^k * forestCount k r β := by
  rw [determinant_eq_forest_sum, forestCount, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  split_ifs
  · calc
      _ ≤ ∏ i : Fin k, (C * rootWeight β (p i)) :=
        Finset.prod_le_prod₀ (fun i _ => hw i (p i)) (fun i _ => hbound i (p i))
      _ = C^k * ∏ i : Fin k, rootWeight β (p i) := by
        rw [Finset.prod_mul_distrib]
        simp
  · simp

theorem rootedLaplacian_det_normalized_le {k r : ℕ} {β C : ℝ}
    (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (w : Fin k → Fin k ⊕ (Fin r ⊕ Unit) → ℝ)
    (hw : ∀ i a, 0 ≤ w i a)
    (hbound : ∀ i a, w i a ≤ C * rootWeight β a) :
    (rootedLaplacian w).det / k.factorial ≤
      (Real.exp 1 * C)^k * Real.exp ((r : ℝ)+β) := by
  calc
    _ ≤ C^k * forestCount k r β / k.factorial :=
      div_le_div_of_nonneg_right
        (rootedLaplacian_det_le_forestCount w hw hbound) (by positivity)
    _ ≤ _ := cost_normalized_forestCount_le k r hβ hC

end Hypertrees.SparseForestCounting
