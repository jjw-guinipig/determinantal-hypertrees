import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Finite probability laws and total variation

This file contains finite-sum probability arguments used in the proof outline
of the hypertree manuscript. `FiniteLaw` is an actual normalized nonnegative
mass function; total variation is defined by the usual half-L¹ formula.
No asymptotic assertion or manuscript theorem is assumed here.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees

universe u v w

structure FiniteLaw (α : Type u) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace FiniteLaw

variable {α : Type u} {β : Type v} {Ω : Type w}
variable [Fintype α] [Fintype β] [Fintype Ω]

instance : CoeFun (FiniteLaw α) (fun _ => α → ℝ) := ⟨mass⟩

@[ext] theorem ext {μ ν : FiniteLaw α} (h : ∀ a, μ a = ν a) : μ = ν := by
  cases μ
  cases ν
  congr
  exact funext h

theorem mass_le_one (μ : FiniteLaw α) (a : α) : μ a ≤ 1 := by
  have h := Finset.single_le_sum (fun b (_ : b ∈ Finset.univ) => μ.nonneg b)
    (Finset.mem_univ a)
  simpa only [μ.total] using h

/-- The total variation distance, with the normalization used in the paper. -/
def tv (μ ν : FiniteLaw α) : ℝ := (∑ a, |μ a - ν a|) / 2

theorem tv_nonneg (μ ν : FiniteLaw α) : 0 ≤ tv μ ν := by
  exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

@[simp] theorem tv_self (μ : FiniteLaw α) : tv μ μ = 0 := by
  simp [tv]

theorem tv_comm (μ ν : FiniteLaw α) : tv μ ν = tv ν μ := by
  simp only [tv, abs_sub_comm]

theorem tv_triangle (μ ν κ : FiniteLaw α) : tv μ κ ≤ tv μ ν + tv ν κ := by
  have h : (∑ a, |μ a - κ a|) ≤ (∑ a, |μ a - ν a|) + ∑ a, |ν a - κ a| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => abs_sub_le (μ a) (ν a) (κ a)
  unfold tv
  linarith

theorem tv_le_one (μ ν : FiniteLaw α) : tv μ ν ≤ 1 := by
  have h : (∑ a, |μ a - ν a|) ≤ ∑ a, (μ a + ν a) := by
    apply Finset.sum_le_sum
    intro a _
    apply abs_le.mpr
    constructor <;> linarith [μ.nonneg a, ν.nonneg a]
  rw [Finset.sum_add_distrib, μ.total, ν.total] at h
  unfold tv
  linarith

/-- A convex mixture with weight `t` on its first argument. -/
def mix (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (μ ν : FiniteLaw α) : FiniteLaw α where
  mass a := t * μ a + (1 - t) * ν a
  nonneg a := add_nonneg (mul_nonneg ht0 (μ.nonneg a))
    (mul_nonneg (sub_nonneg.mpr ht1) (ν.nonneg a))
  total := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      μ.total, ν.total]
    ring

/-- The exact distance between a mixture and its second component. -/
theorem tv_mix_right (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (μ ν : FiniteLaw α) :
    tv (mix t ht0 ht1 μ ν) ν = t * tv μ ν := by
  have h (a : α) : |mix t ht0 ht1 μ ν a - ν a| = t * |μ a - ν a| := by
    change |t * μ a + (1 - t) * ν a - ν a| = _
    rw [show t * μ a + (1 - t) * ν a - ν a = t * (μ a - ν a) by ring,
      abs_mul, abs_of_nonneg ht0]
  unfold tv
  simp_rw [h]
  rw [← Finset.mul_sum]
  ring

/-- Used to compare all-triangle and missing-triangle boundary laws. -/
theorem tv_mix_right_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (μ ν : FiniteLaw α) : tv (mix t ht0 ht1 μ ν) ν ≤ t := by
  rw [tv_mix_right]
  simpa using mul_le_mul_of_nonneg_left (tv_le_one μ ν) ht0

/-- Point mass at `a`. -/
noncomputable def pure (a : α) : FiniteLaw α := by
  classical
  exact {
    mass := fun b => if b = a then 1 else 0
    nonneg := by intro b; split_ifs <;> norm_num
    total := by simp
  }

/-- Uniform law on a nonempty finite type. -/
def uniform [Nonempty α] : FiniteLaw α where
  mass _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := α))

/-- Pushforward of a finite law. -/
noncomputable def map (f : α → β) (μ : FiniteLaw α) : FiniteLaw β := by
  classical
  exact {
    mass := fun b => ∑ a, if f a = b then μ a else 0
    nonneg := by
      intro b
      exact Finset.sum_nonneg fun a _ => by split_ifs; exact μ.nonneg a; exact le_rfl
    total := by
      rw [Finset.sum_comm]
      simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using μ.total
  }

@[simp] theorem map_apply (f : α → β) (μ : FiniteLaw α) (b : β) :
    map f μ b = ∑ a, if f a = b then μ a else 0 := rfl

theorem tv_map_le (f : α → β) (μ ν : FiniteLaw α) :
    tv (map f μ) (map f ν) ≤ tv μ ν := by
  classical
  have h (b : β) :
      |map f μ b - map f ν b| ≤ ∑ a, if f a = b then |μ a - ν a| else 0 := by
    rw [map_apply, map_apply, ← Finset.sum_sub_distrib]
    calc
      |∑ a, ((if f a = b then μ a else 0) - (if f a = b then ν a else 0))|
          ≤ ∑ a, |(if f a = b then μ a else 0) - (if f a = b then ν a else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a, if f a = b then |μ a - ν a| else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        split_ifs <;> simp
  have hs := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => h b)
  rw [Finset.sum_comm] at hs
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hs
  unfold tv
  linarith

theorem map_equiv_apply (e : α ≃ β) (μ : FiniteLaw α) (b : β) :
    map e μ b = μ (e.symm b) := by
  classical
  rw [map_apply]
  simp_rw [← e.eq_symm_apply]
  simp

/-- Relabeling a finite state space preserves total variation exactly. -/
theorem tv_map_equiv (e : α ≃ β) (μ ν : FiniteLaw α) :
    tv (map e μ) (map e ν) = tv μ ν := by
  unfold tv
  simp_rw [map_equiv_apply]
  exact congrArg (fun t : ℝ => t / 2)
    (e.symm.sum_comp (fun a : α => |μ a - ν a|))

theorem map_uniform_equiv [Nonempty α] [Nonempty β] (e : α ≃ β) :
    map e (uniform : FiniteLaw α) = (uniform : FiniteLaw β) := by
  apply ext
  intro b
  rw [map_equiv_apply]
  change (Fintype.card α : ℝ)⁻¹ = (Fintype.card β : ℝ)⁻¹
  rw [Fintype.card_congr e]

/-- Product of two finite laws. -/
def prod (μ : FiniteLaw α) (ν : FiniteLaw β) : FiniteLaw (α × β) where
  mass x := μ x.1 * ν x.2
  nonneg x := mul_nonneg (μ.nonneg x.1) (ν.nonneg x.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ν.total, mul_one]
    exact μ.total

@[simp] theorem prod_apply (μ : FiniteLaw α) (ν : FiniteLaw β) (a : α) (b : β) :
    prod μ ν (a, b) = μ a * ν b := rfl

theorem tv_prod_right (μ ν : FiniteLaw α) (κ : FiniteLaw β) :
    tv (prod μ κ) (prod ν κ) = tv μ ν := by
  have h (a : α) (b : β) :
      |μ a * κ b - ν a * κ b| = |μ a - ν a| * κ b := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (κ.nonneg b)]
  unfold tv
  change (∑ x : α × β, |μ x.1 * κ x.2 - ν x.1 * κ x.2|) / 2 = _
  rw [Fintype.sum_prod_type]
  simp_rw [h, ← Finset.mul_sum, κ.total, mul_one]

theorem tv_prod_left (κ : FiniteLaw α) (μ ν : FiniteLaw β) :
    tv (prod κ μ) (prod κ ν) = tv μ ν := by
  have h (a : α) (b : β) :
      |κ a * μ b - κ a * ν b| = κ a * |μ b - ν b| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (κ.nonneg a)]
  unfold tv
  change (∑ x : α × β, |κ x.1 * μ x.2 - κ x.1 * ν x.2|) / 2 = _
  rw [Fintype.sum_prod_type]
  simp_rw [h, ← Finset.mul_sum, ← Finset.sum_mul, κ.total, one_mul]

theorem tv_prod_le (μ₁ μ₂ : FiniteLaw α) (ν₁ ν₂ : FiniteLaw β) :
    tv (prod μ₁ ν₁) (prod μ₂ ν₂) ≤ tv μ₁ μ₂ + tv ν₁ ν₂ := by
  calc
    tv (prod μ₁ ν₁) (prod μ₂ ν₂)
        ≤ tv (prod μ₁ ν₁) (prod μ₂ ν₁) + tv (prod μ₂ ν₁) (prod μ₂ ν₂) :=
      tv_triangle _ _ _
    _ = tv μ₁ μ₂ + tv ν₁ ν₂ := by rw [tv_prod_right, tv_prod_left]

/-- The independent law on `u` coordinates, constructed by adjoining a fresh coordinate. -/
noncomputable def iid (μ : FiniteLaw α) : (u : ℕ) → FiniteLaw (Fin u → α)
  | 0 => pure Fin.elim0
  | u + 1 => map (fun x : α × (Fin u → α) => Fin.cons x.1 x.2) (prod μ (iid μ u))

/-- The tensor-power estimate appearing in the proof of Theorem B. -/
theorem tv_iid_le (μ ν : FiniteLaw α) (u : ℕ) :
    tv (iid μ u) (iid ν u) ≤ (u : ℝ) * tv μ ν := by
  induction u with
  | zero => simp [iid]
  | succ u ih =>
    calc
      tv (iid μ (u + 1)) (iid ν (u + 1))
          ≤ tv (prod μ (iid μ u)) (prod ν (iid ν u)) := tv_map_le _ _ _
      _ ≤ tv μ ν + tv (iid μ u) (iid ν u) := tv_prod_le _ _ _ _
      _ ≤ tv μ ν + (u : ℝ) * tv μ ν := add_le_add le_rfl ih
      _ = ((u + 1 : ℕ) : ℝ) * tv μ ν := by push_cast; ring

/-- The mass of an event, written as a finite sum. -/
noncomputable def prob (μ : FiniteLaw α) (P : α → Prop) : ℝ := by
  classical
  exact ∑ a, if P a then μ a else 0

theorem prob_nonneg (μ : FiniteLaw α) (P : α → Prop) : 0 ≤ prob μ P := by
  classical
  exact Finset.sum_nonneg fun a _ => by split_ifs; exact μ.nonneg a; exact le_rfl

theorem prob_le_one (μ : FiniteLaw α) (P : α → Prop) : prob μ P ≤ 1 := by
  classical
  calc
    prob μ P ≤ ∑ a, μ a := by
      apply Finset.sum_le_sum
      intro a _
      split_ifs
      · exact le_rfl
      · exact μ.nonneg a
    _ = 1 := μ.total

theorem prob_not_add_prob (μ : FiniteLaw α) (P : α → Prop) :
    prob μ (fun a => ¬ P a) + prob μ P = 1 := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ a, μ a := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : P a <;> simp [h]
    _ = 1 := μ.total

/-- Total variation controls the difference of probabilities of every event. -/
theorem abs_prob_sub_le_tv (μ ν : FiniteLaw α) (P : α → Prop) :
    |prob μ P - prob ν P| ≤ tv μ ν := by
  have h (Q : α → Prop) :
      |prob μ Q - prob ν Q| ≤ ∑ a, if Q a then |μ a - ν a| else 0 := by
    unfold prob
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ a, |(if Q a then μ a else 0) - (if Q a then ν a else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases hQ : Q a <;> simp [hQ]
  have hs := add_le_add (h P) (h (fun a => ¬ P a))
  have hc : prob μ (fun a => ¬ P a) - prob ν (fun a => ¬ P a) =
      -(prob μ P - prob ν P) := by
    linarith [prob_not_add_prob μ P, prob_not_add_prob ν P]
  rw [hc, abs_neg] at hs
  have hr : (∑ a, @ite ℝ (P a) (Classical.propDecidable _) |μ a - ν a| 0) +
      (∑ a, @ite ℝ (¬ P a) (Classical.propDecidable _) |μ a - ν a| 0) =
      ∑ a, |μ a - ν a| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hP : P a <;> simp [hP]
  rw [hr] at hs
  unfold tv
  linarith

/-- Finite union bound. -/
theorem prob_exists_le_sum {ι : Type*} [Fintype ι]
    (μ : FiniteLaw α) (P : ι → α → Prop) :
    prob μ (fun a => ∃ i, P i a) ≤ ∑ i, prob μ (P i) := by
  classical
  unfold prob
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  by_cases hP : ∃ i, P i a
  · rw [ite_eq_left hP]
    obtain ⟨i, hi⟩ := hP
    have hh : (if P i a then μ a else 0) ≤ ∑ j, if P j a then μ a else 0 :=
      Finset.single_le_sum (f := fun j : ι => if P j a then μ a else 0)
        (fun j _ => by split_ifs; exact μ.nonneg a; exact le_rfl)
        (Finset.mem_univ i)
    simpa only [ite_eq_left hi] using hh
  · rw [ite_eq_right hP]
    exact Finset.sum_nonneg fun i _ => by split_ifs; exact μ.nonneg a; exact le_rfl

/-- A coupling on a common probability space bounds total variation by disagreement. -/
theorem tv_map_le_disagreement (μ : FiniteLaw Ω) (f g : Ω → α) :
    tv (map f μ) (map g μ) ≤ prob μ (fun x => f x ≠ g x) := by
  classical
  have hpoint (x : Ω) :
      (∑ a, |(if f x = a then μ x else 0) - (if g x = a then μ x else 0)|) =
        if f x = g x then 0 else 2 * μ x := by
    by_cases hfg : f x = g x
    · simp [hfg]
    · have h (a : α) :
          |(if f x = a then μ x else 0) - (if g x = a then μ x else 0)| =
          (if f x = a then μ x else 0) + (if g x = a then μ x else 0) := by
        by_cases hf : f x = a <;> by_cases hg : g x = a
        · exact (hfg (hf.trans hg.symm)).elim
        · simp [hf, hg, abs_of_nonneg (μ.nonneg x)]
        · simp [hf, hg, abs_of_nonneg (μ.nonneg x)]
        · simp [hf, hg]
      simp_rw [h]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ite_eq_right hfg]
      ring
  have h (a : α) :
      |map f μ a - map g μ a| ≤
        ∑ x, |(if f x = a then μ x else 0) - (if g x = a then μ x else 0)| := by
    rw [map_apply, map_apply, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hs := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => h a)
  rw [Finset.sum_comm] at hs
  simp_rw [hpoint] at hs
  have hr : (∑ x, if f x = g x then 0 else 2 * μ x) =
      2 * prob μ (fun x => f x ≠ g x) := by
    unfold prob
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hfg : f x = g x <;> simp [hfg]
  rw [hr] at hs
  unfold tv
  linarith

/-- The form used when the sampled tuples are coupled with independent draws. -/
theorem tv_to_iid_le_disagreement_add {k : ℕ} (μ : FiniteLaw Ω)
    (f g : Ω → (Fin k → α)) (ν : FiniteLaw α)
    (hg : map g μ = iid ν k) (κ : FiniteLaw α) :
    tv (map f μ) (iid κ k) ≤
      prob μ (fun x => f x ≠ g x) + (k : ℝ) * tv ν κ := by
  calc
    tv (map f μ) (iid κ k) ≤ tv (map f μ) (map g μ) + tv (map g μ) (iid κ k) :=
      tv_triangle _ _ _
    _ ≤ prob μ (fun x => f x ≠ g x) + (k : ℝ) * tv ν κ := by
      apply add_le_add
      · exact tv_map_le_disagreement μ f g
      · rw [hg]
        exact tv_iid_le ν κ k

end FiniteLaw
end Hypertrees

#print axioms Hypertrees.FiniteLaw.tv_prod_le
#print axioms Hypertrees.FiniteLaw.tv_mix_right_le
#print axioms Hypertrees.FiniteLaw.abs_prob_sub_le_tv
#print axioms Hypertrees.FiniteLaw.tv_iid_le
#print axioms Hypertrees.FiniteLaw.prob_exists_le_sum
#print axioms Hypertrees.FiniteLaw.tv_map_le_disagreement
#print axioms Hypertrees.FiniteLaw.tv_to_iid_le_disagreement_add
