import Hypertrees.FiniteLaw
import Mathlib.Tactic.FieldSimp

/-!
# Removing points whose observed value is fixed

Uniform sampling from a finite population splits into a point mass on a
removed subset and uniform sampling on its complement. This supplies the
exact all-triangle / missing-triangle comparison used in the manuscript.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.FiniteLaw

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]

/-- The law of `f` on the uniformly sampled complement of `s`. -/
def removedLaw (s : Finset α) [Nonempty {a : α // a ∉ s}]
    (f : α → β) : FiniteLaw β :=
  map (fun a : {a : α // a ∉ s} => f a.val) uniform

omit [DecidableEq α] in
theorem uniform_map_scaled [Nonempty α] (f : α → β) (b : β) :
    (Fintype.card α : ℝ) * map f uniform b =
      ∑ a, if f a = b then 1 else 0 := by
  have hm : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := α)
  rw [map_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : f a = b <;> simp [h, uniform, hm]

theorem card_removed_add (s : Finset α) :
    Fintype.card {a : α // a ∉ s} + s.card = Fintype.card α := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]
  exact Nat.sub_add_cancel (Finset.card_le_univ s)

/-- An exact mass identity before division by the population size. -/
theorem removedLaw_mass_identity [Nonempty α]
    (s : Finset α) [Nonempty {a : α // a ∉ s}]
    (f : α → β) (b₀ : β) (hf : ∀ a ∈ s, f a = b₀) (b : β) :
    (Fintype.card α : ℝ) * map f uniform b =
      (s.card : ℝ) * pure b₀ b +
        (Fintype.card {a : α // a ∉ s} : ℝ) * removedLaw s f b := by
  rw [uniform_map_scaled, removedLaw, uniform_map_scaled]
  rw [← Finset.sum_add_sum_compl s]
  congr 1
  · calc
      (∑ a ∈ s, if f a = b then (1 : ℝ) else 0) =
          ∑ _a ∈ s, if b₀ = b then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [hf a ha]
      _ = _ := by simp [pure, eq_comm]
  · exact Finset.sum_subtype sᶜ (by simp) (fun a => if f a = b then (1 : ℝ) else 0)

/-- Removing values equal to `b₀` gives precisely the stated mixture. -/
theorem map_uniform_eq_mix_removed [Nonempty α]
    (s : Finset α) [Nonempty {a : α // a ∉ s}]
    (f : α → β) (b₀ : β) (hf : ∀ a ∈ s, f a = b₀) :
    map f uniform =
      mix ((s.card : ℝ) / Fintype.card α)
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        ((div_le_one (by exact_mod_cast Fintype.card_pos (α := α))).2
          (by exact_mod_cast Finset.card_le_univ s))
        (pure b₀) (removedLaw s f) := by
  have hm : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := α)
  have hc : (Fintype.card {a : α // a ∉ s} : ℝ) + s.card = Fintype.card α := by
    exact_mod_cast card_removed_add s
  apply ext
  intro b
  have h := removedLaw_mass_identity s f b₀ hf b
  change map f uniform b =
    (s.card : ℝ) / Fintype.card α * pure b₀ b +
      (1 - (s.card : ℝ) / Fintype.card α) * removedLaw s f b
  have hk : (Fintype.card {a : α // a ∉ s} : ℝ) =
      (Fintype.card α : ℝ) - s.card := by linarith
  rw [hk] at h
  field_simp
  nlinarith

/-- The TV cost is at most the removed fraction. -/
theorem tv_removed_le [Nonempty α]
    (s : Finset α) [Nonempty {a : α // a ∉ s}]
    (f : α → β) (b₀ : β) (hf : ∀ a ∈ s, f a = b₀) :
    tv (map f uniform) (removedLaw s f) ≤ (s.card : ℝ) / Fintype.card α := by
  rw [map_uniform_eq_mix_removed s f b₀ hf]
  exact tv_mix_right_le _ _ _ _ _

/-- For a fixed observed function, removing the same number of points all
with the same value produces the same remaining law. -/
theorem removedLaw_eq_of_card_eq [Nonempty α]
    (s t : Finset α) [Nonempty {a : α // a ∉ s}] [Nonempty {a : α // a ∉ t}]
    (f : α → β) (b₀ : β) (hs : ∀ a ∈ s, f a = b₀)
    (ht : ∀ a ∈ t, f a = b₀) (hst : s.card = t.card) :
    removedLaw s f = removedLaw t f := by
  have hc : Fintype.card {a : α // a ∉ s} = Fintype.card {a : α // a ∉ t} := by
    have h₁ := card_removed_add s
    have h₂ := card_removed_add t
    omega
  have hn : (Fintype.card {a : α // a ∉ s} : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := {a : α // a ∉ s})
  apply ext
  intro b
  have h₁ := removedLaw_mass_identity s f b₀ hs b
  have h₂ := removedLaw_mass_identity t f b₀ ht b
  rw [← hst, ← hc] at h₂
  apply (mul_left_cancel₀ hn)
  linarith

end Hypertrees.FiniteLaw
