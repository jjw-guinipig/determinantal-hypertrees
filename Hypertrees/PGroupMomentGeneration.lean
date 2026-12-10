import Hypertrees.PGroupMomentFreeHom
import Hypertrees.PGroupMomentLinearCount

/-! # Exact generating-tuple counts in finite abelian primary groups -/

noncomputable section
open scoped Classical BigOperators
open Module
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.PGroupMoment

def predicateFiberEquiv {A B : Type*} (f : A → B) (P : B → Prop) :
    {a : A // P (f a)} ≃ Σ b : {b : B // P b}, {a : A // f a = b.val} where
  toFun a := ⟨⟨f a.val, a.property⟩, ⟨a.val, rfl⟩⟩
  invFun a := ⟨a.2.val, by rw [a.2.property]; exact a.1.property⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨b, hb⟩, ⟨a, ha⟩⟩; cases ha; rfl

def surjectivePredicateEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) (P : B → Prop) :
    {a : A // P (f a)} ≃ {b : B // P b} × f.ker :=
  (predicateFiberEquiv f P).trans (Equiv.sigmaEquivProdOfEquiv
    (fun b => AddMonoidHom.fiberEquivKerOfSurjective hf b.val))

theorem relationSubgroup_map {A B I : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (x : I → A) :
    (relationSubgroup x).map f = relationSubgroup (fun i => f (x i)) := by
  rw [relationSubgroup, AddMonoidHom.map_closure, ← Set.range_comp]
  rfl

variable {p : ℕ} [Fact p.Prime]

def residueTuple (G : Type*) [AddCommGroup G] (m : ℕ) :
    (Fin m → G) →+ (Fin m → Residue p G) where
  toFun x i := residueMap G (x i)
  map_zero' := by funext i; exact map_zero _
  map_add' x y := by funext i; exact map_add _ _ _

theorem residueTuple_surjective (G : Type*) [AddCommGroup G] (m : ℕ) :
    Function.Surjective (residueTuple (p := p) G m) := by
  intro y
  choose x hx using (fun i => residueMap_surjective (p := p) G (y i))
  exact ⟨x, funext hx⟩

theorem generating_iff_residue (G : Type*) [AddCommGroup G] [Finite G]
    (hG : IsAddPGroup p G) (m : ℕ) (x : Fin m → G) :
    relationSubgroup x = ⊤ ↔ relationSubgroup (residueTuple (p := p) G m x) = ⊤ := by
  rw [subgroup_eq_top_iff_residue G hG, relationSubgroup_map]
  rfl

theorem relationSubgroup_eq_span (V : Type*) [AddCommGroup V] [Module (ZMod p) V]
    {I : Type*} (x : I → V) :
    AddSubgroup.toZModSubmodule p (relationSubgroup x) =
      Submodule.span (ZMod p) (Set.range x) := by
  apply le_antisymm
  · change relationSubgroup x ≤ (Submodule.span (ZMod p) (Set.range x)).toAddSubgroup
    rw [relationSubgroup, AddSubgroup.closure_le]
    exact Submodule.subset_span
  · apply Submodule.span_le.mpr
    exact AddSubgroup.subset_closure

theorem generating_iff_span (V : Type*) [AddCommGroup V] [Module (ZMod p) V]
    {I : Type*} (x : I → V) :
    relationSubgroup x = ⊤ ↔ Submodule.span (ZMod p) (Set.range x) = ⊤ := by
  rw [← relationSubgroup_eq_span]
  constructor
  · intro h
    simp [h]
  · intro h
    apply (AddSubgroup.toZModSubmodule p).injective
    simpa using h

def generatingLinearEquiv (V : Type*) [AddCommGroup V] [Module (ZMod p) V] (m : ℕ) :
    Generating V m ≃ {f : (Fin m → ZMod p) →ₗ[ZMod p] V // Function.Surjective f} :=
  ((Pi.basisFun (ZMod p) (Fin m)).constr (ZMod p) (M' := V)).toEquiv.subtypeEquiv (by
    intro x
    rw [← LinearMap.range_eq_top]
    change relationSubgroup x = ⊤ ↔
      (((Pi.basisFun (ZMod p) (Fin m)).constr (ZMod p)) x).range = ⊤
    rw [Module.Basis.constr_range]
    exact generating_iff_span (p := p) V x)

theorem card_generating_residue (G : Type*) [AddCommGroup G] [Finite G]
    (m : ℕ) (hm : primeRank (p := p) G ≤ m) :
    Nat.card (Generating (Residue p G) m) =
      ∏ i : Fin (primeRank (p := p) G), (p ^ m - p ^ i.val) := by
  rw [Nat.card_congr (generatingLinearEquiv (p := p) (Residue p G) m),
    card_linearSurjection (ZMod p) (Fin m → ZMod p) (Residue p G)
      (by simpa only [residue_finrank, Module.finrank_pi, Module.finrank_self,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using hm)]
  rw [residue_finrank]
  simp only [Module.finrank_pi, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ZMod.card]

def generatingResidueEquiv (G : Type*) [AddCommGroup G] [Finite G]
    (hG : IsAddPGroup p G) (m : ℕ) :
    Generating G m ≃ Generating (Residue p G) m × (residueTuple (p := p) G m).ker :=
  (Equiv.subtypeEquivRight (fun x => generating_iff_residue G hG m x)).trans
    (surjectivePredicateEquiv (residueTuple G m) (residueTuple_surjective G m)
      (fun y => relationSubgroup y = ⊤))

/-- An exact integral identity, before dividing by the total number of tuples. -/
theorem card_generating_mul (G : Type*) [AddCommGroup G] [Finite G]
    (hG : IsAddPGroup p G) (m : ℕ) (hm : primeRank (p := p) G ≤ m) :
    Nat.card (Generating G m) * (p ^ primeRank (p := p) G) ^ m =
      Nat.card G ^ m * ∏ i : Fin (primeRank (p := p) G), (p ^ m - p ^ i.val) := by
  have hc := AddSubgroup.card_ker_mul_card_of_surjective
    (residueTuple_surjective (p := p) G m)
  simp only [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin,
    residue_card] at hc
  rw [Nat.card_congr (generatingResidueEquiv G hG m), Nat.card_prod,
    card_generating_residue G m hm]
  calc
    _ = (Nat.card (residueTuple (p := p) G m).ker *
          (p ^ primeRank (p := p) G) ^ m) *
        ∏ i : Fin (primeRank (p := p) G), (p ^ m - p ^ i.val) := by ring
    _ = _ := by rw [hc]

theorem card_surjection_free_mul (a m : ℕ) (G : Type*) [AddCommGroup G] [Finite G]
    (hG : IsAddPGroup p G) (hk : ∀ x : G, p ^ a • x = 0)
    (hm : primeRank (p := p) G ≤ m) :
    Nat.card (Surjection (FreeGroup p a m) G) * (p ^ primeRank (p := p) G) ^ m =
      Nat.card G ^ m * ∏ i : Fin (primeRank (p := p) G), (p ^ m - p ^ i.val) := by
  rw [Nat.card_congr (freeSurjectionEquiv a m G hk)]
  exact card_generating_mul G hG m hm

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.card_surjection_free_mul
