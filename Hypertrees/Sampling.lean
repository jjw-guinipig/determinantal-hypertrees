import Hypertrees.FiniteLaw
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sampling with and without replacement

Conditioning is defined by normalized masses. A sample without replacement is
an independent uniform tuple conditioned to have distinct coordinates. The
conditioning event is proved to have positive probability when the sample size
does not exceed the size of the nonempty population. The birthday estimate and
the ensuing total-variation bounds are proved from finite sums.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.FiniteLaw

universe u v

variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]

theorem prob_congr (μ : FiniteLaw α) {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    prob μ P = prob μ Q := by
  unfold prob
  apply Finset.sum_congr rfl
  intro a _
  simp only [h a]

theorem prob_mono (μ : FiniteLaw α) {P Q : α → Prop} (h : ∀ a, P a → Q a) :
    prob μ P ≤ prob μ Q := by
  unfold prob
  apply Finset.sum_le_sum
  intro a _
  by_cases hP : P a <;> by_cases hQ : Q a
  · simp [hP, hQ]
  · exact (hQ (h a hP)).elim
  · simpa [hP, hQ] using μ.nonneg a
  · simp [hP, hQ]

theorem prob_or_le (μ : FiniteLaw α) (P Q : α → Prop) :
    prob μ (fun a => P a ∨ Q a) ≤ prob μ P + prob μ Q := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  by_cases hP : P a <;> by_cases hQ : Q a <;>
    simp [hP, hQ, μ.nonneg a]

theorem prob_map (f : α → β) (μ : FiniteLaw α) (P : β → Prop) :
    prob (map f μ) P = prob μ (fun a => P (f a)) := by
  unfold prob
  simp_rw [map_apply, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have h (b : β) :
      (if P b then (if f a = b then μ a else 0) else 0) =
      (if f a = b then (if P (f a) then μ a else 0) else 0) := by
    by_cases hb : f a = b
    · subst b
      simp
    · simp [hb]
  simp_rw [h]
  simp

theorem prob_prod_right (μ : FiniteLaw α) (ν : FiniteLaw β) (P : β → Prop) :
    prob (prod μ ν) (fun x => P x.2) = prob ν P := by
  unfold prob
  change (∑ x : α × β, if P x.2 then μ x.1 * ν x.2 else 0) = _
  rw [Fintype.sum_prod_type]
  have h (a : α) (b : β) :
      (if P b then μ a * ν b else 0) = μ a * (if P b then ν b else 0) := by
    by_cases hP : P b <;> simp [hP]
  simp_rw [h, ← Finset.mul_sum]
  rw [← Finset.sum_mul, μ.total, one_mul]

theorem prob_prod_and (μ : FiniteLaw α) (ν : FiniteLaw β)
    (P : α → Prop) (Q : β → Prop) :
    prob (prod μ ν) (fun x => P x.1 ∧ Q x.2) = prob μ P * prob ν Q := by
  unfold prob
  change (∑ x : α × β,
    @ite ℝ (P x.1 ∧ Q x.2) (Classical.propDecidable _) (μ x.1 * ν x.2) 0) = _
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ a, ∑ b, (if P a then μ a else 0) * (if Q b then ν b else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases hP : P a <;> by_cases hQ : Q b <;> simp [hP, hQ]
    _ = _ := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]

theorem prob_uniform_prod_eq [Nonempty α] (ν : FiniteLaw β) (f : β → α) :
    prob (prod (uniform : FiniteLaw α) ν) (fun x => x.1 = f x.2) =
      (Fintype.card α : ℝ)⁻¹ := by
  unfold prob
  change (∑ x : α × β,
    if x.1 = f x.2 then (Fintype.card α : ℝ)⁻¹ * ν x.2 else 0) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum, ν.total, mul_one]

theorem prob_pos_of_exists (μ : FiniteLaw α) (P : α → Prop)
    (h : ∃ a, P a ∧ 0 < μ a) : 0 < prob μ P := by
  obtain ⟨a, ha, hmass⟩ := h
  have hs := Finset.single_le_sum
    (f := fun b => if P b then μ b else 0)
    (fun b _ => by split_ifs; exact μ.nonneg b; exact le_rfl)
    (Finset.mem_univ a)
  have hle : μ a ≤ prob μ P := by simpa [prob, ha] using hs
  exact lt_of_lt_of_le hmass hle

/-- Conditioning on an event with positive probability. -/
def condition (μ : FiniteLaw α) (P : α → Prop) (hP : 0 < prob μ P) :
    FiniteLaw α where
  mass a := if P a then μ a / prob μ P else 0
  nonneg a := by
    split_ifs
    · exact div_nonneg (μ.nonneg a) hP.le
    · exact le_rfl
  total := by
    have h (a : α) :
        (if P a then μ a / prob μ P else 0) =
          (if P a then μ a else 0) / prob μ P := by
      by_cases ha : P a <;> simp [ha]
    simp_rw [h]
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ hP.ne'

@[simp] theorem condition_apply (μ : FiniteLaw α) (P : α → Prop)
    (hP : 0 < prob μ P) (a : α) :
    condition μ P hP a = if P a then μ a / prob μ P else 0 := rfl

/-- Conditioning changes a law by exactly the mass of the excluded event. -/
theorem tv_condition (μ : FiniteLaw α) (P : α → Prop) (hP : 0 < prob μ P) :
    tv (condition μ P hP) μ = prob μ (fun a => ¬ P a) := by
  have h (a : α) :
      |condition μ P hP a - μ a| =
        condition μ P hP a + μ a - 2 * (if P a then μ a else 0) := by
    by_cases ha : P a
    · have hmass : μ a ≤ μ a / prob μ P := by
        apply (le_div_iff₀ hP).mpr
        nlinarith [μ.nonneg a, prob_le_one μ P]
      simp only [condition_apply, ite_eq_left ha]
      rw [abs_of_nonneg (sub_nonneg.mpr hmass)]
      ring
    · simp [ha, abs_of_nonneg (μ.nonneg a)]
  unfold tv
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    (condition μ P hP).total, μ.total]
  change (1 + 1 - 2 * prob μ P) / 2 = _
  linarith [prob_not_add_prob μ P]

theorem iid_succ_apply (μ : FiniteLaw α) (k : ℕ) (x : Fin (k + 1) → α) :
    iid μ (k + 1) x = μ (x 0) * iid μ k (Fin.tail x) := by
  change map (Fin.consEquiv (fun _ : Fin (k + 1) => α)) (prod μ (iid μ k)) x = _
  rw [map_equiv_apply]
  rfl

/-- Independent coordinates satisfy a common event with the product probability. -/
theorem prob_iid_forall (μ : FiniteLaw α) (P : α → Prop) (k : ℕ) :
    prob (iid μ k) (fun x => ∀ i, P (x i)) = (prob μ P) ^ k := by
  induction k with
  | zero =>
    simpa only [prob, IsEmpty.forall_iff, ite_true, pow_zero] using (iid μ 0).total
  | succ k ih =>
    rw [iid, prob_map]
    have h (x : α × (Fin k → α)) :
        (∀ i : Fin (k + 1), P ((Fin.cons x.1 x.2 : Fin (k + 1) → α) i)) ↔
          P x.1 ∧ ∀ i, P (x.2 i) := by
      simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    rw [prob_congr _ h,
      prob_prod_and μ (iid μ k) P (fun x : Fin k → α => ∀ i, P (x i)), ih, pow_succ']

theorem prob_eq (μ : FiniteLaw α) (a : α) : prob μ (fun x => x = a) = μ a := by
  simp [prob]

/-- Coordinate-specific events under an independent sample factorize. -/
theorem prob_iid_pi (μ : FiniteLaw α) (k : ℕ) (P : Fin k → α → Prop) :
    prob (iid μ k) (fun x => ∀ i, P i (x i)) = ∏ i, prob μ (P i) := by
  induction k with
  | zero =>
    simpa only [prob, IsEmpty.forall_iff, ite_true, Fin.prod_univ_zero] using
      (iid μ 0).total
  | succ k ih =>
    rw [iid, prob_map]
    have h (x : α × (Fin k → α)) :
        (∀ i : Fin (k + 1), P i ((Fin.cons x.1 x.2 : Fin (k + 1) → α) i)) ↔
          P 0 x.1 ∧ ∀ i, P i.succ (x.2 i) := by
      simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    rw [prob_congr _ h,
      prob_prod_and μ (iid μ k) (P 0) (fun x : Fin k → α => ∀ i, P i.succ (x i)),
      ih, Fin.prod_univ_succ]

theorem iid_apply (μ : FiniteLaw α) (k : ℕ) (x : Fin k → α) :
    iid μ k x = ∏ i, μ (x i) := by
  calc
    _ = prob (iid μ k) (fun y => y = x) := (prob_eq _ _).symm
    _ = prob (iid μ k) (fun y => ∀ i, y i = x i) := by
      apply prob_congr
      intro y
      constructor
      · intro h i
        exact congrFun h i
      · exact funext
    _ = ∏ i, prob μ (fun a => a = x i) := prob_iid_pi μ k (fun i a => a = x i)
    _ = ∏ i, μ (x i) := by simp_rw [prob_eq]

theorem map_map {γ : Type*} [Fintype γ] (f : α → β) (g : β → γ)
    (μ : FiniteLaw α) : map g (map f μ) = map (fun a => g (f a)) μ := by
  apply ext
  intro c
  change prob (map f μ) (fun b => g b = c) = prob μ (fun a => g (f a) = c)
  exact prob_map f μ (fun b => g b = c)

/-- Taking a fixed statistic of each independent coordinate preserves independence. -/
theorem map_iid (μ : FiniteLaw α) (f : α → β) (k : ℕ) :
    map (fun x : Fin k → α => fun i => f (x i)) (iid μ k) = iid (map f μ) k := by
  apply ext
  intro x
  change prob (iid μ k) (fun y => (fun i => f (y i)) = x) = iid (map f μ) k x
  rw [iid_apply]
  calc
    _ = prob (iid μ k) (fun y => ∀ i, f (y i) = x i) := by
      apply prob_congr
      intro y
      constructor
      · intro h i
        exact congrFun h i
      · exact funext
    _ = ∏ i, prob μ (fun a => f a = x i) := prob_iid_pi μ k (fun i a => f a = x i)
    _ = ∏ i, map f μ (x i) := rfl

/-- Pairing two tuples coordinate by coordinate. -/
def tupleProdEquiv (k : ℕ) :
    ((Fin k → α) × (Fin k → β)) ≃ (Fin k → α × β) where
  toFun x i := (x.1 i, x.2 i)
  invFun x := (fun i => (x i).1, fun i => (x i).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Independent coordinate marks form independent pairs with the original sample. -/
theorem iid_prod (μ : FiniteLaw α) (ν : FiniteLaw β) (k : ℕ) :
    map (tupleProdEquiv k) (prod (iid μ k) (iid ν k)) = iid (prod μ ν) k := by
  apply ext
  intro x
  rw [map_equiv_apply]
  change iid μ k (fun i => (x i).1) * iid ν k (fun i => (x i).2) = _
  rw [iid_apply, iid_apply, iid_apply, ← Finset.prod_mul_distrib]
  rfl

/-- The common image event under a map, used for surjective homology moments. -/
theorem prob_iid_forall_image_eq (μ : FiniteLaw α) (f : α → β) (b : β) (k : ℕ) :
    prob (iid μ k) (fun x => ∀ i, f (x i) = b) = (map f μ b) ^ k := by
  rw [prob_iid_forall μ (fun a => f a = b) k]
  rfl

/-- Every independent uniform tuple has the same mass. -/
theorem iid_uniform_apply [Nonempty α] (k : ℕ) (x : Fin k → α) :
    iid (uniform : FiniteLaw α) k x = ((Fintype.card α : ℝ)⁻¹) ^ k := by
  induction k with
  | zero =>
    have hx : x = Fin.elim0 := Subsingleton.elim _ _
    simp [iid, pure, hx]
  | succ k ih =>
    rw [iid_succ_apply, ih]
    change (Fintype.card α : ℝ)⁻¹ * ((Fintype.card α : ℝ)⁻¹) ^ k = _
    rw [pow_succ']

theorem iid_uniform_pos [Nonempty α] (k : ℕ) (x : Fin k → α) :
    0 < iid (uniform : FiniteLaw α) k x := by
  rw [iid_uniform_apply]
  apply pow_pos
  apply inv_pos.mpr
  exact_mod_cast Fintype.card_pos (α := α)

/-- Birthday bound for independent uniform draws from a nonempty finite population. -/
theorem birthday_bound [Nonempty α] (k : ℕ) :
    prob (iid (uniform : FiniteLaw α) k) (fun x => ¬ Function.Injective x) ≤
      (k.choose 2 : ℝ) / Fintype.card α := by
  induction k with
  | zero =>
    have h (x : Fin 0 → α) : Function.Injective x := by
      intro i
      exact Fin.elim0 i
    simp [prob, h]
  | succ k ih =>
    let ν := iid (uniform : FiniteLaw α) k
    let μ := prod (uniform : FiniteLaw α) ν
    have hbad (x : α × (Fin k → α)) :
        ¬ Function.Injective (Fin.cons x.1 x.2) →
          (¬ Function.Injective x.2) ∨ ∃ i, x.1 = x.2 i := by
      intro hx
      by_cases ht : Function.Injective x.2
      · right
        by_contra hn
        apply hx
        apply Fin.cons_injective_of_injective _ ht
        rintro ⟨i, hi⟩
        exact hn ⟨i, hi.symm⟩
      · exact Or.inl ht
    have hex : prob μ (fun x => ∃ i, x.1 = x.2 i) ≤
        (k : ℝ) * (Fintype.card α : ℝ)⁻¹ := by
      have hcoord (i : Fin k) : prob μ (fun x => x.1 = x.2 i) =
          (Fintype.card α : ℝ)⁻¹ := by
        exact prob_uniform_prod_eq ν (fun x => x i)
      calc
        _ ≤ ∑ i : Fin k, prob μ (fun x => x.1 = x.2 i) :=
          prob_exists_le_sum μ (fun i x => x.1 = x.2 i)
        _ = (k : ℝ) * (Fintype.card α : ℝ)⁻¹ := by
          simp only [hcoord, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
    calc
      prob (iid (uniform : FiniteLaw α) (k + 1)) (fun x => ¬ Function.Injective x)
          = prob μ (fun x => ¬ Function.Injective (Fin.cons x.1 x.2)) := by
            rw [iid, prob_map]
      _ ≤ prob μ (fun x => (¬ Function.Injective x.2) ∨ ∃ i, x.1 = x.2 i) :=
        prob_mono μ hbad
      _ ≤ prob μ (fun x => ¬ Function.Injective x.2) +
          prob μ (fun x => ∃ i, x.1 = x.2 i) := prob_or_le _ _ _
      _ = prob ν (fun x => ¬ Function.Injective x) +
          prob μ (fun x => ∃ i, x.1 = x.2 i) := by
        have ht : prob μ (fun x => ¬ Function.Injective x.2) =
            prob ν (fun x => ¬ Function.Injective x) := by
          exact prob_prod_right (uniform : FiniteLaw α) ν
            (fun x : Fin k → α => ¬ Function.Injective x)
        rw [ht]
      _ ≤ (k.choose 2 : ℝ) / Fintype.card α +
          (k : ℝ) * (Fintype.card α : ℝ)⁻¹ := add_le_add ih hex
      _ = ((k + 1).choose 2 : ℝ) / Fintype.card α := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
        ring

theorem distinct_probability_pos [Nonempty α] (k : ℕ) (hk : k ≤ Fintype.card α) :
    0 < prob (iid (uniform : FiniteLaw α) k) Function.Injective := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin k) (β := α) (by simpa using hk)
  exact prob_pos_of_exists _ _ ⟨e, e.injective, iid_uniform_pos k e⟩

/-- Uniform ordered sampling without replacement, as conditioned uniform draws. -/
def withoutReplacement [Nonempty α] (k : ℕ) (hk : k ≤ Fintype.card α) :
    FiniteLaw (Fin k → α) :=
  condition (iid (uniform : FiniteLaw α) k) Function.Injective
    (distinct_probability_pos k hk)

theorem withoutReplacement_apply [Nonempty α] (k : ℕ) (hk : k ≤ Fintype.card α)
    (x : Fin k → α) :
    withoutReplacement k hk x =
      if Function.Injective x then
        ((Fintype.card α : ℝ)⁻¹) ^ k /
          prob (iid (uniform : FiniteLaw α) k) Function.Injective
      else 0 := by
  unfold withoutReplacement
  rw [condition_apply, iid_uniform_apply]
  by_cases hx : Function.Injective x <;> simp [hx]

/-- The precise replacement error is the collision probability. -/
theorem tv_withoutReplacement_iid [Nonempty α] (k : ℕ) (hk : k ≤ Fintype.card α) :
    tv (withoutReplacement k hk) (iid (uniform : FiniteLaw α) k) =
      prob (iid (uniform : FiniteLaw α) k) (fun x => ¬ Function.Injective x) :=
  tv_condition _ _ _

/-- The sampling estimate used for the added triangles in the manuscript. -/
theorem tv_withoutReplacement_iid_le [Nonempty α] (k : ℕ) (hk : k ≤ Fintype.card α) :
    tv (withoutReplacement k hk) (iid (uniform : FiniteLaw α) k) ≤
      (k.choose 2 : ℝ) / Fintype.card α := by
  rw [tv_withoutReplacement_iid]
  exact birthday_bound k

/-- Taking any statistic of the sampled tuple cannot increase the replacement error. -/
theorem tv_map_withoutReplacement_le [Nonempty α] (k : ℕ) (hk : k ≤ Fintype.card α)
    (f : (Fin k → α) → β) :
    tv (map f (withoutReplacement k hk)) (map f (iid (uniform : FiniteLaw α) k)) ≤
      (k.choose 2 : ℝ) / Fintype.card α :=
  (tv_map_le _ _ _).trans (tv_withoutReplacement_iid_le k hk)

/-- Independent marks, including uniform orientations, preserve the sampling bound. -/
theorem tv_marked_withoutReplacement_le {γ : Type*} [Fintype γ] [Nonempty α]
    (k : ℕ) (hk : k ≤ Fintype.card α) (marks : FiniteLaw β)
    (f : (Fin k → α) × β → γ) :
    tv (map f (prod (withoutReplacement k hk) marks))
        (map f (prod (iid (uniform : FiniteLaw α) k) marks)) ≤
      (k.choose 2 : ℝ) / Fintype.card α := by
  calc
    _ ≤ tv (prod (withoutReplacement k hk) marks)
        (prod (iid (uniform : FiniteLaw α) k) marks) := tv_map_le _ _ _
    _ = tv (withoutReplacement k hk) (iid (uniform : FiniteLaw α) k) :=
      tv_prod_right _ _ _
    _ ≤ _ := tv_withoutReplacement_iid_le k hk

/-- The boundary-value form: sample distinct objects, add independent marks, and apply a map.
The comparison law is proved to be the independent power of the single-draw image law. -/
theorem tv_sampled_marks_iid_le {γ : Type*} [Fintype γ] [Nonempty α]
    (k : ℕ) (hk : k ≤ Fintype.card α) (marks : FiniteLaw β) (f : α × β → γ) :
    tv (map (fun x : (Fin k → α) × (Fin k → β) => fun i => f (x.1 i, x.2 i))
        (prod (withoutReplacement k hk) (iid marks k)))
      (iid (map f (prod (uniform : FiniteLaw α) marks)) k) ≤
      (k.choose 2 : ℝ) / Fintype.card α := by
  have hi : map (fun x : (Fin k → α) × (Fin k → β) => fun i => f (x.1 i, x.2 i))
      (prod (iid (uniform : FiniteLaw α) k) (iid marks k)) =
      iid (map f (prod (uniform : FiniteLaw α) marks)) k := by
    calc
      _ = map (fun x : Fin k → α × β => fun i => f (x i))
          (map (tupleProdEquiv k) (prod (iid (uniform : FiniteLaw α) k) (iid marks k))) :=
        (map_map _ _ _).symm
      _ = map (fun x : Fin k → α × β => fun i => f (x i))
          (iid (prod (uniform : FiniteLaw α) marks) k) := by rw [iid_prod]
      _ = _ := map_iid _ _ _
  rw [← hi]
  exact tv_marked_withoutReplacement_le k hk (iid marks k) _

/-- The full finite sampling estimate underlying the marked homology theorem. -/
theorem tv_sampled_marks_iid_compare_le {γ : Type*} [Fintype γ] [Nonempty α]
    (k : ℕ) (hk : k ≤ Fintype.card α) (marks : FiniteLaw β) (f : α × β → γ)
    (κ : FiniteLaw γ) :
    tv (map (fun x : (Fin k → α) × (Fin k → β) => fun i => f (x.1 i, x.2 i))
        (prod (withoutReplacement k hk) (iid marks k))) (iid κ k) ≤
      (k.choose 2 : ℝ) / Fintype.card α +
        (k : ℝ) * tv (map f (prod (uniform : FiniteLaw α) marks)) κ := by
  exact (tv_triangle _ (iid (map f (prod (uniform : FiniteLaw α) marks)) k) _).trans
    (add_le_add (tv_sampled_marks_iid_le k hk marks f) (tv_iid_le _ κ k))

/-- The probability error for imposing the same relation in every sampled coordinate. -/
theorem sampled_marks_all_eq_error_le {γ : Type*} [Fintype γ] [Nonempty α]
    (k : ℕ) (hk : k ≤ Fintype.card α) (marks : FiniteLaw β) (f : α × β → γ) (b : γ) :
    |prob (map (fun x : (Fin k → α) × (Fin k → β) => fun i => f (x.1 i, x.2 i))
        (prod (withoutReplacement k hk) (iid marks k))) (fun x => ∀ i, x i = b) -
      (map f (prod (uniform : FiniteLaw α) marks) b) ^ k| ≤
      (k.choose 2 : ℝ) / Fintype.card α := by
  let ν := map f (prod (uniform : FiniteLaw α) marks)
  let sampleLaw := map (fun x : (Fin k → α) × (Fin k → β) => fun i => f (x.1 i, x.2 i))
    (prod (withoutReplacement k hk) (iid marks k))
  have h := abs_prob_sub_le_tv sampleLaw (iid ν k) (fun x => ∀ i, x i = b)
  rw [prob_iid_forall ν (fun a => a = b) k, prob_eq] at h
  exact h.trans (tv_sampled_marks_iid_le k hk marks f)

end Hypertrees.FiniteLaw

#print axioms Hypertrees.FiniteLaw.tv_condition
#print axioms Hypertrees.FiniteLaw.prob_iid_forall
#print axioms Hypertrees.FiniteLaw.prob_iid_forall_image_eq
#print axioms Hypertrees.FiniteLaw.map_iid
#print axioms Hypertrees.FiniteLaw.birthday_bound
#print axioms Hypertrees.FiniteLaw.distinct_probability_pos
#print axioms Hypertrees.FiniteLaw.tv_withoutReplacement_iid_le
#print axioms Hypertrees.FiniteLaw.tv_map_withoutReplacement_le
#print axioms Hypertrees.FiniteLaw.tv_marked_withoutReplacement_le
#print axioms Hypertrees.FiniteLaw.tv_sampled_marks_iid_le
#print axioms Hypertrees.FiniteLaw.tv_sampled_marks_iid_compare_le
#print axioms Hypertrees.FiniteLaw.sampled_marks_all_eq_error_le
