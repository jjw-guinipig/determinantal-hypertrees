import Hypertrees.PGroupMomentCyclic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.GroupTheory.Coset.Card

/-! # Residue spaces and Nakayama for finite abelian primary groups -/

noncomputable section
open scoped Classical BigOperators
open Module
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.PGroupMoment

variable {p : ℕ} [Fact p.Prime]

def multiples (p : ℕ) (G : Type*) [AddCommGroup G] : AddSubgroup G :=
  (nsmulAddMonoidHom p : G →+ G).range

abbrev Residue (p : ℕ) (G : Type*) [AddCommGroup G] := G ⧸ multiples p G

instance residueModule (G : Type*) [AddCommGroup G] : Module (ZMod p) (Residue p G) :=
  QuotientAddGroup.zmodModule (fun x => ⟨x, rfl⟩)

instance residueFintype (G : Type*) [AddCommGroup G] [Finite G] : Fintype (Residue p G) :=
  Fintype.ofFinite _

def residueMap (G : Type*) [AddCommGroup G] : G →+ Residue p G :=
  QuotientAddGroup.mk' _

theorem residueMap_surjective (G : Type*) [AddCommGroup G] :
    Function.Surjective (residueMap (p := p) G) := QuotientAddGroup.mk'_surjective _

def residueHomEquiv (G : Type*) [AddCommGroup G] :
    (Residue p G →+ ZMod p) ≃ (G →+ ZMod p) where
  toFun f := f.comp (residueMap G)
  invFun f := QuotientAddGroup.lift _ f (by
    rintro y ⟨x, rfl⟩
    change f (p • x) = 0
    rw [map_nsmul, nsmul_eq_mul]
    simp)
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl

theorem residue_finrank (G : Type*) [AddCommGroup G] [Finite G] :
    finrank (ZMod p) (Residue p G) = primeRank (p := p) G := by
  apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
  change p ^ finrank (ZMod p) (Residue p G) = p ^ primeRank (p := p) G
  rw [← hom_residue_card G, ← Nat.card_congr (residueHomEquiv G),
    Nat.card_congr (AddMonoidHom.toZModLinearMapEquiv p).toEquiv]
  letI : Finite (Residue p G →ₗ[ZMod p] ZMod p) :=
    Finite.of_injective (fun f : Residue p G →ₗ[ZMod p] ZMod p => (f : Residue p G → ZMod p))
      DFunLike.coe_injective
  letI : Fintype (Residue p G →ₗ[ZMod p] ZMod p) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card,
    Subspace.dual_finrank_eq]

theorem residue_card (G : Type*) [AddCommGroup G] [Finite G] :
    Nat.card (Residue p G) = p ^ primeRank (p := p) G := by
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, residue_finrank]

/-- A map to a finite primary group is onto as soon as it is onto modulo p. -/
theorem surjective_iff_residue (A G : Type*) [AddCommGroup A] [AddCommGroup G]
    [Finite G] (hG : IsAddPGroup p G) (f : A →+ G) :
    Function.Surjective f ↔ Function.Surjective ((residueMap (p := p) G).comp f) := by
  constructor
  · exact fun hf => (residueMap_surjective (p := p) G).comp hf
  · intro hf
    have hlift (g : G) : ∃ a : A, ∃ y : G, g = f a + p • y := by
      obtain ⟨a, ha⟩ := hf (residueMap G g)
      have hz : (QuotientAddGroup.mk (g - f a) : Residue p G) = 0 := by
        change residueMap G (g - f a) = 0
        rw [map_sub]
        change residueMap G g - ((residueMap G).comp f) a = 0
        rw [ha, sub_self]
      obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff (g - f a)).mp hz
      refine ⟨a, y, ?_⟩
      change p • y = g - f a at hy
      rw [hy]
      abel
    have hiter (k : ℕ) (g : G) : ∃ a : A, ∃ y : G, g = f a + p ^ k • y := by
      induction k with
      | zero => exact ⟨0, g, by simp⟩
      | succ k ih =>
        obtain ⟨a, y, hy⟩ := ih
        obtain ⟨b, z, hz⟩ := hlift y
        refine ⟨a + p ^ k • b, z, ?_⟩
        rw [hy, hz, nsmul_add, map_add, map_nsmul, pow_succ, mul_nsmul]
        rw [smul_comm (p ^ k) p z]
        abel
    obtain ⟨k, hk⟩ := hG.exists_card_eq
    intro g
    obtain ⟨a, y, hy⟩ := hiter k g
    refine ⟨a, ?_⟩
    rw [← hk, card_nsmul_eq_zero', add_zero] at hy
    exact hy.symm

theorem subgroup_eq_top_iff_residue (G : Type*) [AddCommGroup G] [Finite G]
    (hG : IsAddPGroup p G) (S : AddSubgroup G) :
    S = ⊤ ↔ S.map (residueMap (p := p) G) = ⊤ := by
  have h := surjective_iff_residue S G hG S.subtype
  rw [← AddMonoidHom.range_eq_top, ← AddMonoidHom.range_eq_top] at h
  simpa only [AddMonoidHom.range_comp, AddSubgroup.range_subtype] using h

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.surjective_iff_residue
#print axioms Hypertrees.PGroupMoment.residue_finrank
