import Hypertrees.PGroupMomentTests

/-! # Polynomial isomorphism indicators on a fixed rank sector -/

noncomputable section
open scoped Classical BigOperators
open Polynomial Finset
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.PGroupMoment

variable {p : ℕ} [Fact p.Prime]

private def coordinateTest (H C : FinitePGroupCode p) : ℝ[X] :=
  Lagrange.basis (range (C.card ^ primeRank (p := p) H.Carrier + 1))
    (fun j : ℕ => (j : ℝ)) (Nat.card (H.Carrier →+ C.Carrier))

private theorem coordinateTest_eval (H C X : FinitePGroupCode p)
    (hr : primeRank (p := p) X.Carrier = primeRank (p := p) H.Carrier) :
    (coordinateTest H C).eval (homCount C X) =
      if Nat.card (X.Carrier →+ C.Carrier) = Nat.card (H.Carrier →+ C.Carrier)
        then 1 else 0 := by
  have hH := hom_card_le_card_pow_rank H.Carrier C.Carrier H.isAddPGroup
  have hX := hom_card_le_card_pow_rank X.Carrier C.Carrier X.isAddPGroup
  simp only [code_fintype_card, hr] at hH hX
  by_cases he : Nat.card (X.Carrier →+ C.Carrier) = Nat.card (H.Carrier →+ C.Carrier)
  · simp only [ite_eq_left he, homCount, he, coordinateTest]
    exact Lagrange.eval_basis_self Nat.cast_injective.injOn (by simpa using hH)
  · simp only [ite_eq_right he, homCount, coordinateTest]
    exact Lagrange.eval_basis_of_ne (Ne.symm he) (by simpa using hX)

theorem exists_isomorphism_indicator_test (H : FinitePGroupCode p) :
    ∃ f : FinitePGroupCode p → ℝ, f ∈ homTests ∧ ∀ X,
      (if primeRank (p := p) X.Carrier = primeRank (p := p) H.Carrier then f X else 0) =
        if Nonempty (X.Carrier ≃+ H.Carrier) then 1 else 0 := by
  obtain ⟨targets, htargets⟩ := exists_finite_hom_recognition H
  let f : FinitePGroupCode p → ℝ :=
    fun X => ∏ C ∈ targets, (coordinateTest H C).eval (homCount C X)
  have hf : f ∈ homTests := by
    have h := prod_mem_homTests targets
      (fun C X => (coordinateTest H C).eval (homCount C X))
      (fun C _ => eval_mem_homTests _ (homCount_mem C))
    convert h using 1
    funext X
    simp [f, Finset.prod_apply]
  refine ⟨f, hf, ?_⟩
  intro X
  by_cases hX : Nonempty (X.Carrier ≃+ H.Carrier)
  · obtain ⟨e⟩ := hX
    have hr := primeRank_congr (p := p) e
    rw [ite_eq_left hr, ite_eq_left ⟨e⟩]
    apply Finset.prod_eq_one
    intro C hC
    rw [coordinateTest_eval H C X hr]
    exact ite_eq_left ((htargets X).mpr ⟨e⟩ C hC)
  · rw [ite_eq_right hX]
    by_cases hr : primeRank (p := p) X.Carrier = primeRank (p := p) H.Carrier
    · rw [ite_eq_left hr]
      have hbad : ¬ ∀ C ∈ targets, Nat.card (X.Carrier →+ C.Carrier) =
          Nat.card (H.Carrier →+ C.Carrier) := fun h => hX ((htargets X).mp h)
      push_neg at hbad
      obtain ⟨C, hC, hne⟩ := hbad
      exact Finset.prod_eq_zero hC (by rw [coordinateTest_eval H C X hr, ite_eq_right hne])
    · rw [ite_eq_right hr]

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.exists_isomorphism_indicator_test
