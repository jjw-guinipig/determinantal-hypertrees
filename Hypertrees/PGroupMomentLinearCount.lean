import Hypertrees.PGroupMomentRankCount
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Exact counts of surjective maps over a finite field -/

noncomputable section
open scoped Classical BigOperators
open Module
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.PGroupMoment

variable (K V W : Type*) [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [Finite V]
  [AddCommGroup W] [Module K W] [Finite W]

instance finite_linearMap : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective

theorem card_linearMap :
    Nat.card (V →ₗ[K] W) = Fintype.card K ^ (finrank K V * finrank K W) := by
  letI : Fintype W := Fintype.ofFinite W
  rw [← Nat.card_congr ((Module.finBasis K V).constr K (M' := W)).toEquiv,
    Nat.card_fun, Nat.card_eq_fintype_card (α := W),
    Module.card_eq_pow_finrank (K := K), Nat.card_eq_fintype_card (α := Fin _),
    Fintype.card_fin, ← pow_mul, Nat.mul_comm]

def linearDualEquiv : (V →ₗ[K] W) ≃ (Module.Dual K W →ₗ[K] Module.Dual K V) :=
  Equiv.ofBijective (fun f => f.dualMap) (by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    constructor
    · intro f g h
      apply (Module.dualMap_dualMap_eq_iff K V).mp
      exact congrArg LinearMap.dualMap h
    · rw [card_linearMap, card_linearMap, Subspace.dual_finrank_eq,
        Subspace.dual_finrank_eq, Nat.mul_comm])

def linearInjectionEquiv :
    {f : V →ₗ[K] W // Function.Injective f} ≃
      {v : Fin (finrank K V) → W // LinearIndependent K v} :=
  ((Module.finBasis K V).constr K (M' := W)).symm.toEquiv.subtypeEquiv (by
    intro f
    constructor
    · intro hf
      exact (Module.finBasis K V).linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf)
    · intro hf
      have h := (Module.finBasis K V).injective_constr_of_linearIndependent (R₂ := K) hf
      change Function.Injective (((Module.finBasis K V).constr K)
        (((Module.finBasis K V).constr K).symm f)) at h
      rw [LinearEquiv.apply_symm_apply] at h
      exact h)

theorem card_linearInjection (h : finrank K V ≤ finrank K W) :
    Nat.card {f : V →ₗ[K] W // Function.Injective f} =
      ∏ i : Fin (finrank K V), (Fintype.card K ^ finrank K W - Fintype.card K ^ i.val) := by
  rw [Nat.card_congr (linearInjectionEquiv K V W)]
  exact card_linearIndependent h

def linearSurjectionEquiv :
    {f : V →ₗ[K] W // Function.Surjective f} ≃
      {f : Module.Dual K W →ₗ[K] Module.Dual K V // Function.Injective f} :=
  (linearDualEquiv K V W).subtypeEquiv (by
    intro f
    exact LinearMap.dualMap_injective_iff.symm)

theorem card_linearSurjection (h : finrank K W ≤ finrank K V) :
    Nat.card {f : V →ₗ[K] W // Function.Surjective f} =
      ∏ i : Fin (finrank K W), (Fintype.card K ^ finrank K V - Fintype.card K ^ i.val) := by
  rw [Nat.card_congr (linearSurjectionEquiv K V W)]
  have h' : finrank K (Module.Dual K W) ≤ finrank K (Module.Dual K V) := by
    simpa only [Subspace.dual_finrank_eq] using h
  rw [card_linearInjection K (Module.Dual K W) (Module.Dual K V) h',
    Subspace.dual_finrank_eq, Subspace.dual_finrank_eq]

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.card_linearSurjection
