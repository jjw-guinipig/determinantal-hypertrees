import Hypertrees.PGroupMomentCokernelCount

/-! # The exact fixed-group mass of a uniform finite-ring cokernel -/

noncomputable section
open scoped Classical BigOperators
attribute [local instance] Fintype.ofFinite
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.PGroupMoment

theorem uniform_expect_range {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite A] [Finite B] (F : AddSubgroup A → ℝ) :
    (FiniteLaw.uniform : FiniteLaw (B →+ A)).expect (fun f => F f.range) =
      (Nat.card (B →+ A) : ℝ)⁻¹ *
        ∑ S : AddSubgroup A, (Nat.card (Surjection B S) : ℝ) * F S := by
  simp only [FiniteLaw.expect, FiniteLaw.uniform]
  rw [← Finset.mul_sum, sum_hom_range]
  rw [Nat.card_eq_fintype_card]

variable {p : ℕ} [Fact p.Prime]

theorem uniform_cokernel_isoProb (a n u : ℕ) (H : Type*) [AddCommGroup H] [Finite H]
    (hH : IsAddPGroup p H) (hk : ∀ h : H, p ^ a • h = 0)
    (hn : primeRank (p := p) H ≤ n) :
    (FiniteLaw.uniform : FiniteLaw (FreeGroup p (a + 1) (n + u) →+ FreeGroup p (a + 1) n)).prob
      (fun f => Nonempty (FreeGroup p (a + 1) n ⧸ f.range ≃+ H)) =
    generatingFactor (p : ℝ) (primeRank (p := p) H) n *
      generatingFactor (p : ℝ) n (n + u) /
        ((Nat.card H : ℝ) ^ u * Nat.card (H ≃+ H)) := by
  let A := FreeGroup p (a + 1) n
  let B := FreeGroup p (a + 1) (n + u)
  let P : AddSubgroup A → Prop := fun S => Nonempty (A ⧸ S ≃+ H)
  let c : ℝ := Nat.card {S : AddSubgroup A // P S}
  let h : ℝ := Nat.card H
  let b : ℝ := Nat.card A
  let t : ℝ := Nat.card (H ≃+ H)
  have hh : 0 < h := by dsimp [h]; exact_mod_cast (Nat.card_pos (α := H))
  have hb : 0 < b := by dsimp [b]; exact_mod_cast (Nat.card_pos (α := A))
  have ht : 0 < t := by
    haveI : Nonempty (H ≃+ H) := ⟨AddEquiv.refl H⟩
    dsimp [t]
    exact_mod_cast (Nat.card_pos (α := H ≃+ H))
  have hHk : ∀ x : H, p ^ (a + 1) • x = 0 := by
    intro x
    rw [pow_succ, mul_nsmul, hk, nsmul_zero]
  have hcnt : c * t = h ^ n * generatingFactor (p : ℝ) (primeRank (p := p) H) n := by
    calc
      _ = (Nat.card (Surjection A H) : ℝ) := by
        dsimp [c, t, P]
        exact_mod_cast (card_surjection_eq_quotient_count_mul (A := A) (H := H)).symm
      _ = _ := card_surjection_free (a + 1) n H hH hHk hn
  have hc : c = h ^ n * generatingFactor (p : ℝ) (primeRank (p := p) H) n / t :=
    (eq_div_iff ht.ne').mpr hcnt
  have hterm (S : AddSubgroup A) :
      (Nat.card (Surjection B S) : ℝ) * (if P S then 1 else 0) =
        if P S then (b / h) ^ (n + u) * generatingFactor (p : ℝ) n (n + u) else 0 := by
    by_cases hS : P S
    · obtain ⟨e⟩ := hS
      rw [ite_eq_left ⟨e⟩, ite_eq_left ⟨e⟩, mul_one]
      have hr : primeRank (p := p) S = n := primeRank_subgroup_of_quotient_equiv a n H hk S e
      have hSk : ∀ x : S, p ^ (a + 1) • x = 0 :=
        fun x => Subtype.ext (freeGroup_killed (a + 1) n x.val)
      rw [card_surjection_free (a + 1) (n + u) S
        ((freeGroup_isAddPGroup (p := p) (a + 1) n).of_injective S.subtype S.subtype_injective)
        hSk (by rw [hr]; omega), hr]
      have hs : (Nat.card S : ℝ) = b / h := by
        apply (eq_div_iff hh.ne').mpr
        have hcard := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S
        rw [Nat.card_congr e.toEquiv] at hcard
        change (Nat.card S : ℝ) * (Nat.card H : ℝ) = (Nat.card A : ℝ)
        exact_mod_cast (show Nat.card S * Nat.card H = Nat.card A by
          simpa only [Nat.mul_comm] using hcard.symm)
      rw [hs]
    · simp [hS]
  have hsum : (∑ S : AddSubgroup A, (Nat.card (Surjection B S) : ℝ) *
      (if P S then 1 else 0)) =
      c * ((b / h) ^ (n + u) * generatingFactor (p : ℝ) n (n + u)) := by
    simp_rw [hterm]
    simp [c, Nat.card_eq_fintype_card, Finset.sum_ite, Fintype.card_subtype]
  rw [← FiniteLaw.expect_indicator,
    uniform_expect_range (A := A) (B := B) (fun S => if P S then 1 else 0)]
  change (Nat.card (B →+ A) : ℝ)⁻¹ *
    (∑ S : AddSubgroup A, (Nat.card (Surjection B S) : ℝ) * (if P S then 1 else 0)) = _
  rw [hsum, card_hom_free (a + 1) (n + u) A (freeGroup_killed (a + 1) n), Nat.cast_pow]
  change (b ^ (n + u))⁻¹ * (c * ((b / h) ^ (n + u) *
      generatingFactor (p : ℝ) n (n + u))) =
    generatingFactor (p : ℝ) (primeRank (p := p) H) n *
      generatingFactor (p : ℝ) n (n + u) / (h ^ u * t)
  rw [hc, div_pow, pow_add, pow_add]
  field_simp
  <;> ring

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.uniform_cokernel_isoProb
