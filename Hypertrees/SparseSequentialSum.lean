import Hypertrees.SparseForestOrder
import Hypertrees.SparseForestCharge
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite sums over sequential placements

Every factor can depend on the entire previously placed configuration.
The proof sums out the last choice and then inducts, so no independence
assumption on the successive graphs is involved.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.SparseSequentialSum

variable {X : Type*} [Fintype X]

/-- A product of weights evaluated on the successive actual prefixes. -/
def weight (w : (j : ℕ) → (Fin j → X) → X → ℝ) :
    (k : ℕ) → (Fin k → X) → ℝ
  | 0, _ => 1
  | k+1, x => weight w k (Fin.init x) * w k (Fin.init x) (x (Fin.last k))

/-- The actual initialSegment ending immediately before a specified position. -/
def initialSegment {k : ℕ} (x : Fin k → X) (j : Fin k) : Fin j.val → X :=
  fun i => x ⟨i.val, lt_trans i.is_lt j.is_lt⟩

theorem weight_eq_prod (w : (j : ℕ) → (Fin j → X) → X → ℝ)
    (k : ℕ) (x : Fin k → X) :
    weight w k x = ∏ j : Fin k, w j.val (initialSegment x j) (x j) := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [weight, ih, Fin.prod_univ_castSucc]
    rfl

@[simp] theorem weight_snoc (w : (j : ℕ) → (Fin j → X) → X → ℝ)
    (k : ℕ) (x : Fin k → X) (a : X) :
    weight w (k+1) (Fin.snoc x a) = weight w k x * w k x a := by
  simp [weight]

theorem weight_nonneg (w : (j : ℕ) → (Fin j → X) → X → ℝ)
    (hw : ∀ j x a, 0 ≤ w j x a) (k : ℕ) (x : Fin k → X) :
    0 ≤ weight w k x := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih => exact mul_nonneg (ih (Fin.init x)) (hw k _ _)

/-- Sum out the last placed edge, holding its entire initialSegment fixed. -/
theorem sum_weight_succ (w : (j : ℕ) → (Fin j → X) → X → ℝ) (k : ℕ) :
    (∑ x : Fin (k+1) → X, weight w (k+1) x) =
      ∑ x : Fin k → X, weight w k x * ∑ a : X, w k x a := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k+1) => X))]
  simp only [Fintype.sum_prod_type, Fin.snocEquiv_apply, weight_snoc]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- Local endpoint/label sums multiply even though each local kernel depends
on all previously placed edges. -/
theorem sum_weight_le_product (w : (j : ℕ) → (Fin j → X) → X → ℝ)
    (hw : ∀ j x a, 0 ≤ w j x a) (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    (k : ℕ) (hrow : ∀ j < k, ∀ x, (∑ a : X, w j x a) ≤ C j) :
    (∑ x : Fin k → X, weight w k x) ≤ ∏ j ∈ Finset.range k, C j := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [sum_weight_succ, Finset.prod_range_succ]
    calc
      _ ≤ ∑ x : Fin k → X, weight w k x * C k := by
        apply Finset.sum_le_sum
        intro x _
        exact mul_le_mul_of_nonneg_left (hrow k (by omega) x) (weight_nonneg w hw k x)
      _ = (∑ x : Fin k → X, weight w k x) * C k := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (ih (fun j hj => hrow j (by omega))) (hC k)

end Hypertrees.SparseSequentialSum
