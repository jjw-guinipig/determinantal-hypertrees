import Hypertrees.QuotientRelations
import Hypertrees.FinitePGroupCode
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Group.Ext
import Mathlib.Data.Fintype.EquivFin

/-!
# Decomposing homomorphisms by their actual images

A homomorphism to a finite group is a surjection onto exactly one subgroup.
This supplies the finite conversion from surjection moments to ordinary
homomorphism moments, without a moment-determinacy assumption.
-/

open scoped Classical BigOperators
noncomputable section

namespace Hypertrees

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The image of a surjective map into a subgroup is that subgroup. -/
theorem range_subtype_comp_surjection (S : AddSubgroup B) (f : Surjection A S) :
    (S.subtype.comp f.val).range = S := by
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    exact (f.val a).property
  · intro hb
    obtain ⟨a, ha⟩ := f.property ⟨b, hb⟩
    exact ⟨a, congrArg Subtype.val ha⟩

/-- Actual image factorization, as a bijection of finite counting spaces. -/
def homImageEquiv : (A →+ B) ≃ Σ S : AddSubgroup B, Surjection A S := by
  apply Equiv.symm
  refine Equiv.ofBijective (fun s => s.1.subtype.comp s.2.val) ⟨?_, ?_⟩
  · rintro ⟨S, f⟩ ⟨T, g⟩ h
    change S.subtype.comp f.val = T.subtype.comp g.val at h
    have hST : S = T := by
      rw [← range_subtype_comp_surjection S f, ← range_subtype_comp_surjection T g, h]
    subst T
    have hfg : f = g := by
      apply Subtype.ext
      ext a
      exact DFunLike.congr_fun h a
    subst g
    rfl
  · intro f
    refine ⟨⟨f.range, ⟨f.rangeRestrict, f.rangeRestrict_surjective⟩⟩, ?_⟩
    ext a
    rfl

instance finite_addHom [Finite A] [Finite B] : Finite (A →+ B) :=
  Finite.of_injective (fun f : A →+ B => (f : A → B)) DFunLike.coe_injective

instance finite_addSubgroup [Finite B] : Finite (AddSubgroup B) :=
  Finite.of_injective (fun S : AddSubgroup B => (S : Set B)) SetLike.coe_injective

instance fintype_addSubgroup [Fintype B] : Fintype (AddSubgroup B) := Fintype.ofFinite _

/-- No multiplicity factor appears: each actual image subgroup is counted once. -/
theorem card_hom_eq_sum_surjection [Finite A] [Fintype B] :
    Nat.card (A →+ B) =
      ∑ S : AddSubgroup B, Nat.card (Surjection A S) := by
  exact (Nat.card_congr homImageEquiv).trans Nat.card_sigma

namespace FinitePGroupCode

/-- There are only finitely many group structures on a fixed finite set. -/
instance finite_group_structure (k : ℕ) : Finite (AddCommGroup (Fin k)) := by
  apply Finite.of_injective (fun S : AddCommGroup (Fin k) => S.add)
  intro S T h
  exact AddCommGroup.ext h

instance fintype_group_structure (k : ℕ) : Fintype (AddCommGroup (Fin k)) :=
  Fintype.ofFinite _

/-- A finite collection containing every group code of bounded order. -/
def boundedCodes (p B : ℕ) : Finset (FinitePGroupCode p) := by
  let all : Finset (Σ k : Fin (B+1), AddCommGroup (Fin k.val)) := Finset.univ
  let good := all.filter (fun s => @IsAddPGroup p (Fin s.1.val) s.2.toAddGroup)
  exact good.attach.image (fun s => by
    have hs : s.val ∈ all.filter (fun t =>
        @IsAddPGroup p (Fin t.1.val) t.2.toAddGroup) := s.property
    have hp := (Finset.mem_filter.mp hs).2
    exact { card := s.val.1.val, group := s.val.2, isP := hp })

theorem mem_boundedCodes {p B : ℕ} (C : FinitePGroupCode p) :
    C ∈ boundedCodes p B ↔ C.card ≤ B := by
  constructor
  · intro h
    unfold boundedCodes at h
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h
    exact Nat.le_of_lt_succ s.val.1.isLt
  · intro h
    let s : Σ k : Fin (B+1), AddCommGroup (Fin k.val) := ⟨⟨C.card, by omega⟩, C.group⟩
    have hs : s ∈ (Finset.univ.filter fun t :
        Σ k : Fin (B+1), AddCommGroup (Fin k.val) =>
        @IsAddPGroup p (Fin t.1.val) t.2.toAddGroup) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact C.isP
    unfold boundedCodes
    exact Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩

/-- Bounded-order groups have representatives in one actual finite set. -/
theorem exists_bounded_equiv {p B : ℕ} (G : Type*) [AddCommGroup G] [Fintype G]
    (hG : IsAddPGroup p G) (hcard : Fintype.card G ≤ B) :
    ∃ C ∈ boundedCodes p B, Nonempty (G ≃+ C.Carrier) := by
  obtain ⟨C, ⟨e⟩⟩ := exists_equiv G hG
  have hc : C.card = Fintype.card G := by
    have h := (Fintype.card_congr e.toEquiv).symm
    change Fintype.card (Fin C.card) = Fintype.card G at h
    simpa using h
  exact ⟨C, (mem_boundedCodes C).mpr (hc ▸ hcard), ⟨e⟩⟩

end FinitePGroupCode
end Hypertrees
