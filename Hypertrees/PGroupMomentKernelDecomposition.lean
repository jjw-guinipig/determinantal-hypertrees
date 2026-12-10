import Hypertrees.PGroupMomentGeneration

/-! # Surjections, their kernels, and the automorphism factor -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.PGroupMoment

variable {A H : Type*} [AddCommGroup A] [AddCommGroup H]

instance finite_addEquiv [Finite A] [Finite H] : Finite (A ≃+ H) :=
  Finite.of_injective (fun e : A ≃+ H => (e : A → H)) DFunLike.coe_injective

theorem ker_quotient_equiv (S : AddSubgroup A) (e : A ⧸ S ≃+ H) :
    (e.toAddMonoidHom.comp (QuotientAddGroup.mk' S)).ker = S := by
  ext x
  change e (QuotientAddGroup.mk x) = 0 ↔ x ∈ S
  rw [e.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff]

def surjectionKernelEquiv : Surjection A H ≃ Σ S : AddSubgroup A, (A ⧸ S ≃+ H) := by
  apply Equiv.symm
  let F : (Σ S : AddSubgroup A, A ⧸ S ≃+ H) → Surjection A H :=
    fun s => ⟨s.2.toAddMonoidHom.comp (QuotientAddGroup.mk' s.1),
      s.2.surjective.comp (QuotientAddGroup.mk'_surjective _)⟩
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨S, e⟩ ⟨T, d⟩ h
    have hST : S = T := by
      have hk := congrArg (fun f : Surjection A H => f.val.ker) h
      simpa only [F, ker_quotient_equiv] using hk
    subst T
    suffices e = d by cases this; rfl
    apply AddEquiv.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective S q
    exact DFunLike.congr_fun (congrArg Subtype.val h) x
  · intro f
    refine ⟨⟨f.val.ker, QuotientAddGroup.liftEquiv _ f.property rfl⟩, ?_⟩
    apply Subtype.ext
    ext x
    rfl

def addEquivAutEquiv (e : A ≃+ H) : (A ≃+ H) ≃ (H ≃+ H) where
  toFun f := e.symm.trans f
  invFun f := e.trans f
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

theorem card_addEquiv_eq [Finite A] [Finite H] :
    Nat.card (A ≃+ H) = if Nonempty (A ≃+ H) then Nat.card (H ≃+ H) else 0 := by
  by_cases h : Nonempty (A ≃+ H)
  · rw [ite_eq_left h]
    exact Nat.card_congr (addEquivAutEquiv h.some)
  · rw [ite_eq_right h]
    letI : IsEmpty (A ≃+ H) := not_nonempty_iff.mp h
    simp [Nat.card_eq_fintype_card]

theorem card_surjection_eq_quotient_count_mul [Fintype A] [Finite H] :
    Nat.card (Surjection A H) =
      Nat.card {S : AddSubgroup A // Nonempty (A ⧸ S ≃+ H)} * Nat.card (H ≃+ H) := by
  rw [Nat.card_congr (surjectionKernelEquiv (A := A) (H := H)), Nat.card_sigma]
  conv_lhs => arg 2; ext S; rw [card_addEquiv_eq (A := A ⧸ S) (H := H)]
  simp [Nat.card_eq_fintype_card, Finset.sum_ite, Fintype.card_subtype]

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.card_surjection_eq_quotient_count_mul
