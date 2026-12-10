import Hypertrees.PGroupMomentResidue

/-! # Columns of maps from a free group over a prime-power ring -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.PGroupMoment

variable {p : ℕ} [Fact p.Prime]

abbrev FreeGroup (p a n : ℕ) := Fin n → ZMod (p ^ a)

theorem freeGroup_isAddPGroup (a n : ℕ) : IsAddPGroup p (FreeGroup p a n) := by
  apply IsAddPGroup.of_card (n := a * n)
  simp [FreeGroup, Nat.card_fun, Nat.card_eq_fintype_card, ← pow_mul]

theorem freeGroup_killed (a n : ℕ) (x : FreeGroup p a n) : p ^ a • x = 0 := by
  funext i
  change p ^ a • x i = 0
  rw [nsmul_eq_mul]
  simp

def cyclicHomAllEquiv (m : ℕ) (G : Type*) [AddCommGroup G]
    (hG : ∀ x : G, m • x = 0) : (ZMod m →+ G) ≃ G :=
  (zmodHomKernelEquiv m G).trans
    { toFun := Subtype.val
      invFun := fun x => ⟨x, hG x⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }

def freeHomAllEquiv (a n : ℕ) (G : Type*) [AddCommGroup G]
    (hG : ∀ x : G, p ^ a • x = 0) :
    (FreeGroup p a n →+ G) ≃ (Fin n → G) :=
  (homFromProductEquiv (fun _ : Fin n => ZMod (p ^ a)) G).trans
    (Equiv.piCongrRight fun _ => cyclicHomAllEquiv (p ^ a) G hG)

@[simp] theorem freeHomAllEquiv_apply (a n : ℕ) (G : Type*) [AddCommGroup G]
    (hG : ∀ x : G, p ^ a • x = 0) (f : FreeGroup p a n →+ G) (i : Fin n) :
    freeHomAllEquiv a n G hG f i = f (Pi.single i 1) := by
  simp [freeHomAllEquiv, homFromProductEquiv, cyclicHomAllEquiv, zmodHomKernelEquiv]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h, Pi.single_eq_of_ne h]

theorem card_hom_free (a n : ℕ) (G : Type*) [AddCommGroup G] [Finite G]
    (hG : ∀ x : G, p ^ a • x = 0) :
    Nat.card (FreeGroup p a n →+ G) = Nat.card G ^ n := by
  rw [Nat.card_congr (freeHomAllEquiv a n G hG), Nat.card_fun]
  simp

def columns {a n : ℕ} {G : Type*} [AddCommGroup G] (f : FreeGroup p a n →+ G) :
    Fin n → G := fun i => f (Pi.single i 1)

theorem range_eq_relationSubgroup {a n : ℕ} {G : Type*} [AddCommGroup G]
    (f : FreeGroup p a n →+ G) : f.range = relationSubgroup (columns f) := by
  apply le_antisymm
  · have hz : (QuotientAddGroup.mk' (relationSubgroup (columns f))).comp f = 0 := by
      apply cyclicEvaluate_injective (fun _ : Fin n => a) (G ⧸ relationSubgroup (columns f))
      funext i
      simp only [cyclicEvaluate, AddMonoidHom.comp_apply, AddMonoidHom.zero_apply]
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      apply AddSubgroup.subset_closure
      refine ⟨i, ?_⟩
      unfold columns
      congr 1
      funext j
      by_cases h : j = i
      · subst j; simp
      · simp [h, Pi.single_eq_of_ne h]
    rintro y ⟨x, rfl⟩
    apply (QuotientAddGroup.eq_zero_iff (f x)).mp
    exact DFunLike.congr_fun hz x
  · rw [relationSubgroup, AddSubgroup.closure_le]
    rintro y ⟨i, rfl⟩
    exact ⟨Pi.single i 1, rfl⟩

def Generating (G : Type*) [AddCommGroup G] (n : ℕ) :=
  {x : Fin n → G // relationSubgroup x = ⊤}

def freeSurjectionEquiv (a n : ℕ) (G : Type*) [AddCommGroup G]
    (hG : ∀ x : G, p ^ a • x = 0) :
    Surjection (FreeGroup p a n) G ≃ Generating G n :=
  (freeHomAllEquiv a n G hG).subtypeEquiv (by
    intro f
    rw [← AddMonoidHom.range_eq_top, range_eq_relationSubgroup]
    have hcol : freeHomAllEquiv a n G hG f = columns f :=
      funext fun i => freeHomAllEquiv_apply a n G hG f i
    rw [hcol])

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.card_hom_free
#print axioms Hypertrees.PGroupMoment.freeSurjectionEquiv
