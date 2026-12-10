import Hypertrees.SparseMomentReduction
import Hypertrees.Sampling
import Mathlib.Data.Fintype.Sigma

/-!
# Finite conditional kernels with varying state spaces

The extra triangles and their homology classes live in spaces depending on
the initial hypertree. A dependent finite law retains this dependence while
providing exact expectation and marginal identities.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.FiniteLaw

universe u v w

variable {α : Type u} [Fintype α]

/-- Sample an initial state and then its conditional finite state. -/
def sigma {β : α → Type v} [∀ a, Fintype (β a)]
    (μ : FiniteLaw α) (κ : (a : α) → FiniteLaw (β a)) : FiniteLaw (Sigma β) where
  mass s := μ s.1 * κ s.1 s.2
  nonneg s := mul_nonneg (μ.nonneg s.1) ((κ s.1).nonneg s.2)
  total := by
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum, (κ _).total, mul_one]
    exact μ.total

@[simp] theorem sigma_apply {β : α → Type v} [∀ a, Fintype (β a)]
    (μ : FiniteLaw α) (κ : (a : α) → FiniteLaw (β a)) (s : Sigma β) :
    sigma μ κ s = μ s.1 * κ s.1 s.2 := rfl

theorem expect_sigma {β : α → Type v} [∀ a, Fintype (β a)]
    (μ : FiniteLaw α) (κ : (a : α) → FiniteLaw (β a)) (f : Sigma β → ℝ) :
    (sigma μ κ).expect f = μ.expect (fun a => (κ a).expect (fun b => f ⟨a, b⟩)) := by
  unfold expect
  rw [Fintype.sum_sigma]
  simp only [sigma_apply, Finset.mul_sum, mul_assoc]

theorem expect_map {β : Type v} [Fintype β]
    (μ : FiniteLaw α) (f : α → β) (g : β → ℝ) :
    (map f μ).expect g = μ.expect (fun a => g (f a)) := by
  unfold expect
  simp_rw [map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ite_mul, zero_mul]
  simp

theorem prob_sigma {β : α → Type v} [∀ a, Fintype (β a)]
    (μ : FiniteLaw α) (κ : (a : α) → FiniteLaw (β a)) (P : Sigma β → Prop) :
    (sigma μ κ).prob P = μ.expect (fun a => (κ a).prob (fun b => P ⟨a, b⟩)) := by
  rw [← expect_indicator, expect_sigma]
  simp_rw [expect_indicator]

/-- The initial state keeps its original law after conditional sampling. -/
theorem map_fst_sigma {β : α → Type v} [∀ a, Fintype (β a)]
    (μ : FiniteLaw α) (κ : (a : α) → FiniteLaw (β a)) :
    map Sigma.fst (sigma μ κ) = μ := by
  apply ext
  intro a
  rw [← prob_eq, prob_map, prob_sigma]
  have hprob (b : α) : (κ b).prob (fun _ => b = a) = if b = a then 1 else 0 := by
    by_cases h : b = a <;> simp [prob, h, (κ b).total]
  simp_rw [hprob]
  rw [expect_indicator, prob_eq]

end Hypertrees.FiniteLaw
