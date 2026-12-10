import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Order.Atoms.Finite

/-!
# Separating proper subgroups of finite abelian p-groups

This is the algebraic input to the assertion that every regular cochain class
induces a surjection onto its coefficient group. No separation hypothesis is
assumed: it is proved using a maximal subgroup and its simple quotient.
-/

namespace Hypertrees

theorem exists_surjective_zmod_killing_subgroup
    {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Finite G]
    (hG : IsAddPGroup p G) (K : AddSubgroup G) (hK : K ≠ ⊤) :
    ∃ π : G →+ ZMod p, Function.Surjective π ∧ K ≤ π.ker := by
  classical
  let : Finite (AddSubgroup G) :=
    Finite.of_injective (fun H : AddSubgroup G => (H : Set G)) SetLike.coe_injective
  obtain ⟨M, hM, hKM⟩ := (eq_top_or_exists_le_coatom K).resolve_left hK
  let : IsSimpleAddGroup (G ⧸ M) := AddGroup.isSimpleAddGroup_of_isCoatom hM
  have hQ : IsAddPGroup p (G ⧸ M) := hG.to_quotient M
  have hprime : (Nat.card (G ⧸ M)).Prime := IsSimpleAddGroup.prime_card
  have hdiv : p ∣ Nat.card (G ⧸ M) :=
    hQ.card_eq_or_dvd.resolve_left hprime.ne_one
  have hcard : Nat.card (G ⧸ M) = p :=
    ((Nat.prime_dvd_prime_iff_eq Fact.out hprime).mp hdiv).symm
  let e : (G ⧸ M) ≃+ ZMod p := by
    rw [← hcard]
    exact (zmodAddCyclicAddEquiv (G := G ⧸ M) inferInstance).symm
  let π : G →+ ZMod p := e.toAddMonoidHom.comp (QuotientAddGroup.mk' M)
  refine ⟨π, e.surjective.comp Quotient.mk''_surjective, ?_⟩
  intro x hx
  change e (QuotientAddGroup.mk x) = 0
  rw [(QuotientAddGroup.eq_zero_iff x).mpr (hKM hx), map_zero]

theorem surjective_iff_detected_by_zmod
    {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Finite G]
    (hG : IsAddPGroup p G) {A : Type*} [AddGroup A] (f : A →+ G) :
    Function.Surjective f ↔
      ∀ π : G →+ ZMod p, Function.Surjective π → π.comp f ≠ 0 := by
  constructor
  · intro hf π hπ hzero
    obtain ⟨a, ha⟩ := hπ.comp hf (1 : ZMod p)
    have hz : π (f a) = 0 := by
      change (π.comp f) a = 0
      rw [hzero]
      rfl
    exact one_ne_zero (ha.symm.trans hz)
  · intro hf
    by_contra hn
    have hproper : f.range ≠ ⊤ := fun h => hn (AddMonoidHom.range_eq_top.mp h)
    obtain ⟨π, hπ, hker⟩ := exists_surjective_zmod_killing_subgroup hG f.range hproper
    apply hf π hπ
    ext a
    exact hker ⟨a, rfl⟩

end Hypertrees

#print axioms Hypertrees.exists_surjective_zmod_killing_subgroup
#print axioms Hypertrees.surjective_iff_detected_by_zmod
