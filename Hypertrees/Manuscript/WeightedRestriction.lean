import Hypertrees.Manuscript.WeightedSampling

open scoped BigOperators Classical NNReal
noncomputable section

namespace Hypertrees.Manuscript

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Erasing other atoms can only increase the next-step probability of a survivor.
This also holds across the switch from positive weights to uniform fallback. -/
theorem drawStep_mono (w : α → ℝ≥0) {S U : Finset α} (h : S ⊆ U)
    {a : α} (ha : a ∈ S) :
    drawStep w U ⟨a, h ha⟩ a ≤ drawStep w S ⟨a, ha⟩ a := by
  let W := fun A : Finset α => ∑ t ∈ A, (w t : ℝ)
  have hn (A : Finset α) : 0 ≤ W A := Finset.sum_nonneg fun t _ => (w t).property
  have hle : W S ≤ W U :=
    Finset.sum_le_sum_of_subset_of_nonneg h (fun t _ _ => (w t).property)
  have hw : (w a : ℝ) ≤ W S :=
    Finset.single_le_sum (fun t _ => (w t).property) ha
  change (if a ∈ U then (if W U = 0 then (U.card : ℝ)⁻¹ else (w a : ℝ) / W U) else 0) ≤
    (if a ∈ S then (if W S = 0 then (S.card : ℝ)⁻¹ else (w a : ℝ) / W S) else 0)
  rw [if_pos (h ha), if_pos ha]
  by_cases hz : W U = 0
  · have hs : W S = 0 := le_antisymm (hle.trans_eq hz) (hn S)
    rw [if_pos hz, if_pos hs, ← one_div, ← one_div]
    apply one_div_le_one_div_of_le
    · exact_mod_cast (Finset.card_pos.mpr ⟨a, ha⟩)
    · exact_mod_cast Finset.card_le_card h
  · rw [if_neg hz]
    by_cases hs : W S = 0
    · have hwa : (w a : ℝ) = 0 := le_antisymm (hw.trans_eq hs) (w a).property
      rw [if_pos hs, hwa, zero_div]
      positivity
    · rw [if_neg hs]
      exact div_le_div_of_nonneg_left (w a).property (lt_of_le_of_ne (hn S) (Ne.symm hs)) hle

private theorem drawStep_out (w : α → ℝ≥0) {S : Finset α} (hS : S.Nonempty)
    {a : α} (ha : a ∉ S) : drawStep w S hS a = 0 := by
  simp [drawStep, ha]

private theorem weightedDraw_out (w : α → ℝ≥0) (u : ℕ) (A : Finset α)
    (hA : u ≤ A.card) (z : Fin u → α) (hb : ∃ j, z j ∉ A) :
    weightedDraw w u A hA z = 0 := by
  induction u generalizing A with
  | zero => obtain ⟨j, _⟩ := hb; exact Fin.elim0 j
  | succ l rec =>
    change drawStep w A _ (z 0) * weightedDraw w l (A.erase (z 0)) _ (Fin.tail z) = 0
    by_cases h0 : z 0 ∈ A
    · apply mul_eq_zero.mpr
      right
      apply rec
      obtain ⟨j, hj⟩ := hb
      cases j using Fin.cases with
      | zero => exact (hj h0).elim
      | succ j => exact ⟨j, fun ha => hj (Finset.mem_of_mem_erase ha)⟩
    · rw [drawStep_out _ _ h0, zero_mul]

/-- Along any tuple staying inside S, its sequential mass increases under U ↦ S.
Repeated draws have zero mass under both laws. -/
theorem weightedDraw_mono (w : α → ℝ≥0) (u : ℕ) {S U : Finset α} (h : S ⊆ U)
    (hs : u ≤ S.card) (hu : u ≤ U.card) (x : Fin u → α) (hx : ∀ i, x i ∈ S) :
    weightedDraw w u U hu x ≤ weightedDraw w u S hs x := by
  induction u generalizing S U with
  | zero => exact le_rfl
  | succ u ih =>
    change drawStep w U _ (x 0) * weightedDraw w u (U.erase (x 0)) _ (Fin.tail x) ≤
      drawStep w S _ (x 0) * weightedDraw w u (S.erase (x 0)) _ (Fin.tail x)
    by_cases hr : ∃ i : Fin u, Fin.tail x i = x 0
    · obtain ⟨i, hi⟩ := hr
      rw [weightedDraw_out w u (U.erase (x 0)) _ (Fin.tail x) ⟨i, by simp [hi]⟩,
        weightedDraw_out w u (S.erase (x 0)) _ (Fin.tail x) ⟨i, by simp [hi]⟩]
      simp
    · apply mul_le_mul (drawStep_mono w h (hx 0)) _ ((weightedDraw w u (U.erase (x 0)) _).nonneg _) ((drawStep w S _).nonneg _)
      apply ih (fun t ht => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht).1, h (Finset.mem_erase.mp ht).2⟩)
      intro i
      exact Finset.mem_erase.mpr ⟨fun he => hr ⟨i, he⟩, hx i.succ⟩

/-- One-sided agreement on an event controls TV by the reference law of its complement. -/
theorem tv_le_bad_mass {β : Type*} [Fintype β] (μ ν : FiniteLaw β)
    (bad : β → Prop) (h : ∀ x, ¬ bad x → ν x ≤ μ x) :
    FiniteLaw.tv μ ν ≤ ν.prob bad := by
  classical
  have hp (x : β) : |μ x - ν x| ≤ μ x - ν x + 2 * (if bad x then ν x else 0) := by
    by_cases hx : bad x
    · rw [if_pos hx]
      exact abs_le.mpr ⟨by linarith [μ.nonneg x], by linarith [ν.nonneg x]⟩
    · simp [hx, abs_of_nonneg (sub_nonneg.mpr (h x hx))]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset β)) fun x _ => hp x
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, μ.total, ν.total, ← Finset.mul_sum] at hs
  unfold FiniteLaw.tv FiniteLaw.prob
  linarith

/-- The error incurred by excluding faces is at most the unconditional chance that
the unrestricted sample uses one. No lower bound on the positive weights is needed. -/
theorem weightedDraw_restriction (w : α → ℝ≥0) (u : ℕ) {S U : Finset α}
    (h : S ⊆ U) (hs : u ≤ S.card) (hu : u ≤ U.card) :
    FiniteLaw.tv (weightedDraw w u S hs) (weightedDraw w u U hu) ≤
      (weightedDraw w u U hu).prob (fun x => ∃ i, x i ∉ S) := by
  apply tv_le_bad_mass
  intro x hx
  apply weightedDraw_mono w u h hs hu x
  intro i
  by_contra hi
  exact hx ⟨i, hi⟩

/-- On distinct tuples of remaining atoms the restricted sampler dominates IID proposals. -/
theorem iid_le_weightedDraw [Nonempty α] (w : α → ℝ≥0) (u : ℕ)
    (S : Finset α) (hs : u ≤ S.card) (x : Fin u → α)
    (hinj : Function.Injective x) (hx : ∀ i, x i ∈ S) :
    (nextFace w).iid u x ≤ weightedDraw w u S hs x := by
  induction u generalizing S with
  | zero => exact le_rfl
  | succ u ih =>
    rw [FiniteLaw.iid_succ_apply]
    change _ ≤ drawStep w S _ (x 0) * weightedDraw w u (S.erase (x 0)) _ (Fin.tail x)
    have huniv : nextFace w = drawStep w Finset.univ Finset.univ_nonempty := by
      unfold nextFace
      congr 1 <;> apply Subsingleton.elim
    refine mul_le_mul (show nextFace w (x 0) ≤ drawStep w S _ (x 0) by
      rw [huniv]; exact drawStep_mono w (Finset.subset_univ S) (hx 0)) ?_
      (((nextFace w).iid u).nonneg (Fin.tail x)) ((drawStep w S _).nonneg (x 0))
    apply ih
    · exact hinj.comp (Fin.succ_injective _)
    · intro i
      exact Finset.mem_erase.mpr ⟨fun he => Fin.succ_ne_zero i (hinj he), hx i.succ⟩

theorem weightedDraw_iid_error [Nonempty α] (w : α → ℝ≥0) (u : ℕ)
    (S : Finset α) (hs : u ≤ S.card) :
    FiniteLaw.tv (weightedDraw w u S hs) ((nextFace w).iid u) ≤
      ((nextFace w).iid u).prob (fun x => ¬ Function.Injective x ∨ ∃ i, x i ∉ S) := by
  apply tv_le_bad_mass
  intro x hx
  push_neg at hx
  exact iid_le_weightedDraw w u S hs x hx.1 hx.2

end Hypertrees.Manuscript
