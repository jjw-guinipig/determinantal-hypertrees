import Hypertrees.PGroupCyclicStructure
import Hypertrees.PGroupMomentRankTail
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.BigOperators.Pi

/-!
# Rank and polynomial growth of actual primary-group homomorphism counts

Rank is defined intrinsically as the dimension of the residue-field dual.
The cyclic decomposition then proves that a map to any finite target is
determined by at most this many generator images.
-/

noncomputable section
open scoped Classical BigOperators
open Module

namespace Hypertrees.PGroupMoment

variable {p : ℕ} [Fact p.Prime]

def primeRank (G : Type*) [AddCommGroup G] [Finite G] : ℕ :=
  finrank (ZMod p) (G →+ ZMod p)

theorem hom_residue_card (G : Type*) [AddCommGroup G] [Finite G] :
    Nat.card (G →+ ZMod p) = p ^ primeRank (p := p) G := by
  letI : Fintype (G →+ ZMod p) := Fintype.ofFinite _
  simpa [Nat.card_eq_fintype_card, primeRank] using
    Module.card_eq_pow_finrank (K := ZMod p) (V := G →+ ZMod p)

theorem primeRank_congr {G H : Type*} [AddCommGroup G] [Finite G]
    [AddCommGroup H] [Finite H] (e : G ≃+ H) :
    primeRank (p := p) G = primeRank (p := p) H := by
  apply (Nat.pow_right_injective (Fact.out : p.Prime).one_lt)
  change p ^ primeRank (p := p) G = p ^ primeRank (p := p) H
  rw [← hom_residue_card G, ← hom_residue_card H]
  exact Nat.card_congr e.addMonoidHomCongrLeft.toEquiv

theorem zmod_hom_ext {m : ℕ} {H : Type*} [AddCommGroup H]
    {f g : ZMod m →+ H} (h : f 1 = g 1) : f = g := by
  ext x
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [← zsmul_one z, map_zsmul, map_zsmul, h]

def cyclicEvaluate {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (H : Type*) [AddCommGroup H] :
    (((i : ι) → ZMod (p ^ a i)) →+ H) → (ι → H) :=
  fun f i => f (Pi.single i 1)

theorem cyclicEvaluate_injective {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (H : Type*) [AddCommGroup H] : Function.Injective (cyclicEvaluate (p := p) a H) := by
  intro f g h
  apply AddMonoidHom.functions_ext' H
  intro i
  apply zmod_hom_ext
  exact congrFun h i

private def cyclicCharacter {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (ha : ∀ i, 0 < a i) (y : ι → ZMod p) :
    ((i : ι) → ZMod (p ^ a i)) →+ ZMod p where
  toFun x := ∑ i, y i * ZMod.castHom
    (by simpa using Nat.pow_dvd_pow p (ha i)) (ZMod p) (x i)
  map_zero' := by simp
  map_add' _ _ := by simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

private theorem cyclicCharacter_evaluate {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (ha : ∀ i, 0 < a i) (y : ι → ZMod p) :
    cyclicEvaluate a (ZMod p) (cyclicCharacter a ha y) = y := by
  funext j
  change (∑ i, y i * ZMod.castHom (n := p ^ a i)
    (by simpa using Nat.pow_dvd_pow p (ha i)) (ZMod p)
      ((Pi.single j (1 : ZMod (p ^ a j)) : (i : ι) → ZMod (p ^ a i)) i)) = y j
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same, map_one, mul_one]
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

theorem cyclicEvaluate_bijective {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (ha : ∀ i, 0 < a i) : Function.Bijective (cyclicEvaluate (p := p) a (ZMod p)) :=
  ⟨cyclicEvaluate_injective a (ZMod p), fun y =>
    ⟨cyclicCharacter a ha y, cyclicCharacter_evaluate a ha y⟩⟩

theorem primeRank_cyclicProduct {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (ha : ∀ i, 0 < a i) :
    primeRank (p := p) ((i : ι) → ZMod (p ^ a i)) = Fintype.card ι := by
  letI (i : ι) : NeZero (p ^ a i) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
  change p ^ primeRank (p := p) ((i : ι) → ZMod (p ^ a i)) = p ^ Fintype.card ι
  rw [← hom_residue_card]
  simpa [Nat.card_fun, Nat.card_eq_fintype_card] using
    Nat.card_congr (Equiv.ofBijective (cyclicEvaluate a (ZMod p))
      (cyclicEvaluate_bijective a ha))

/-- Maps into a fixed finite target grow at most exponentially in the
intrinsic primary rank. -/
theorem hom_card_le_card_pow_rank (G H : Type*) [AddCommGroup G] [Finite G]
    [AddCommGroup H] [Fintype H] (hG : IsAddPGroup p G) :
    Nat.card (G →+ H) ≤ Fintype.card H ^ primeRank (p := p) G := by
  obtain ⟨ι, hι, a, ha, ⟨e⟩⟩ := pgroup_cyclic_decomposition G hG
  letI (i : ι) : NeZero (p ^ a i) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [primeRank_congr e, primeRank_cyclicProduct a ha,
    Nat.card_congr e.addMonoidHomCongrLeft.toEquiv]
  simpa [Nat.card_fun, Nat.card_eq_fintype_card] using
    Nat.card_le_card_of_injective (cyclicEvaluate a H) (cyclicEvaluate_injective a H)

def homPiEquiv (G H : Type*) [AddCommGroup G] [AddCommGroup H] (ι : Type*) :
    (G →+ (ι → H)) ≃ (ι → (G →+ H)) where
  toFun f i := (Pi.evalAddMonoidHom _ i).comp f
  invFun f := AddMonoidHom.pi f
  left_inv f := by ext x i; rfl
  right_inv f := by ext i x; rfl

theorem hom_elementary_card (G : Type*) [AddCommGroup G] [Finite G] (k : ℕ) :
    Nat.card (G →+ (Fin k → ZMod p)) = (p ^ primeRank (p := p) G) ^ k := by
  rw [Nat.card_congr (homPiEquiv G (ZMod p) (Fin k)), Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin, hom_residue_card]

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.hom_card_le_card_pow_rank
#print axioms Hypertrees.PGroupMoment.hom_elementary_card
