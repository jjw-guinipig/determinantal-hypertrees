import Hypertrees.PGroupCyclicStructure
import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# Homomorphism counts from primary groups

The number of maps into an arbitrary finite abelian p-group is controlled
by the number of maps into the residue field. This is the deterministic
counting input in the manuscript's exceptional-class moment bootstrap.
-/

open scoped Classical BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees

/-- An additive homomorphism from a finite cyclic ring is determined by 1. -/
theorem zmod_hom_eval_one_injective {m : ℕ} {G : Type*} [AddCommGroup G] :
    Function.Injective (fun f : ZMod m →+ G => f 1) := by
  intro f g h
  change f 1 = g 1 at h
  ext x
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [show (z : ZMod m) = z • (1 : ZMod m) by simp, map_zsmul, map_zsmul, h]

theorem card_zmod_hom_le (m : ℕ) [NeZero m] (G : Type*)
    [AddCommGroup G] [Finite G] : Nat.card (ZMod m →+ G) ≤ Nat.card G := by
  exact Nat.card_le_card_of_injective _ zmod_hom_eval_one_injective

/-- When `p` divides `m`, every residue-field value at 1 extends uniquely. -/
def zmodHomResidueEquiv {m p : ℕ} [NeZero p] (h : p ∣ m) :
    (ZMod m →+ ZMod p) ≃ ZMod p where
  toFun f := f 1
  invFun x := (AddMonoidHom.mulLeft x).comp (ZMod.castHom h (ZMod p)).toAddMonoidHom
  left_inv f := zmod_hom_eval_one_injective (by simp [ZMod.cast_one h])
  right_inv x := by simp [ZMod.cast_one h]

theorem card_zmod_hom_residue {m p : ℕ} [NeZero p] (h : p ∣ m) :
    Nat.card (ZMod m →+ ZMod p) = p := by
  rw [Nat.card_congr (zmodHomResidueEquiv h)]
  simp

theorem card_hom_cyclic_product_le {ι : Type*} [Fintype ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (G : Type*) [AddCommGroup G] [Finite G] :
    Nat.card (((i : ι) → ZMod (m i)) →+ G) ≤ (Nat.card G) ^ Fintype.card ι := by
  rw [Nat.card_congr (Pi.addMonoidHomAddEquiv (fun i => ZMod (m i)) G).toEquiv,
    Nat.card_pi]
  calc
    (∏ i, Nat.card (ZMod (m i) →+ G)) ≤ ∏ _i : ι, Nat.card G :=
      Finset.prod_le_prod (fun i _ => card_zmod_hom_le (m i) G)
    _ = _ := by simp

variable {p : ℕ} [Fact p.Prime]

theorem card_hom_residue_cyclic_product {ι : Type*} [Fintype ι]
    (a : ι → ℕ) (ha : ∀ i, 0 < a i) :
    Nat.card (((i : ι) → ZMod (p ^ a i)) →+ ZMod p) = p ^ Fintype.card ι := by
  rw [Nat.card_congr (Pi.addMonoidHomAddEquiv (fun i => ZMod (p ^ a i)) (ZMod p)).toEquiv,
    Nat.card_pi]
  have h (i : ι) : Nat.card (ZMod (p ^ a i) →+ ZMod p) = p :=
    card_zmod_hom_residue (by simpa using Nat.pow_dvd_pow p (ha i))
  simp only [h, Finset.prod_const, Finset.card_univ]

/-- Actual homomorphism bound, with `d` defined by `|G|=p^d`.
No generator-count assumption is present. -/
theorem card_hom_le_residue_card_pow
    (A G : Type*) [AddCommGroup A] [Finite A] [AddCommGroup G] [Finite G]
    (hA : IsAddPGroup p A) {d : ℕ} (hGcard : Nat.card G = p ^ d) :
    Nat.card (A →+ G) ≤ (Nat.card (A →+ ZMod p)) ^ d := by
  obtain ⟨ι, hι, a, ha, ⟨E⟩⟩ := pgroup_cyclic_decomposition A hA
  let (i : ι) : NeZero (p ^ a i) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hE : Nat.card (A →+ G) = Nat.card (((i : ι) → ZMod (p ^ a i)) →+ G) :=
    Nat.card_congr E.addMonoidHomCongrLeft.toEquiv
  have hEp : Nat.card (A →+ ZMod p) = p ^ Fintype.card ι := by
    rw [Nat.card_congr E.addMonoidHomCongrLeft.toEquiv]
    exact card_hom_residue_cyclic_product a ha
  rw [hE, hEp]
  calc
    _ ≤ (Nat.card G) ^ Fintype.card ι := card_hom_cyclic_product_le (fun i => p ^ a i) G
    _ = (p ^ Fintype.card ι) ^ d := by rw [hGcard, ← pow_mul, ← pow_mul, Nat.mul_comm]

end Hypertrees
