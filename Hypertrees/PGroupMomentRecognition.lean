import Hypertrees.PGroupMomentCyclic
import Hypertrees.MomentTightness

/-!
# A finite collection of homomorphism counts recognizes a fixed group

Two adjacent cyclic targets first determine the order. Equality of all
homomorphism counts to targets of at most that order then determines the
surjection count by induction on target order. This avoids choosing a
canonical partition representative for every primary-group isomorphism class.
-/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.PGroupMoment

variable {p : ℕ} [Fact p.Prime]

@[simp] theorem code_card (C : FinitePGroupCode p) : Nat.card C.Carrier = C.card := by
  simp [FinitePGroupCode.Carrier, Nat.card_eq_fintype_card]

@[simp] theorem code_fintype_card (C : FinitePGroupCode p) : Fintype.card C.Carrier = C.card := by
  simp [FinitePGroupCode.Carrier]

theorem surjection_card_eq_of_bounded_hom_eq (X Y : FinitePGroupCode p) (B : ℕ)
    (hhom : ∀ C : FinitePGroupCode p, C.card ≤ B →
      Nat.card (X.Carrier →+ C.Carrier) = Nat.card (Y.Carrier →+ C.Carrier))
    (C : FinitePGroupCode p) (hCB : C.card ≤ B) :
    Nat.card (Surjection X.Carrier C.Carrier) =
      Nat.card (Surjection Y.Carrier C.Carrier) := by
  have hmain : ∀ n : ℕ, ∀ D : FinitePGroupCode p, D.card = n → n ≤ B →
      Nat.card (Surjection X.Carrier D.Carrier) =
        Nat.card (Surjection Y.Carrier D.Carrier) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro D hDn hnB
      have hproper (S : AddSubgroup D.Carrier) (hS : S ≠ ⊤) :
          Nat.card (Surjection X.Carrier S) = Nat.card (Surjection Y.Carrier S) := by
        have hSP : IsAddPGroup p S := D.isAddPGroup.of_injective S.subtype Subtype.val_injective
        obtain ⟨E, ⟨e⟩⟩ := FinitePGroupCode.exists_equiv S hSP
        have hES : E.card = Nat.card S := by
          rw [← code_card E]
          exact (Nat.card_congr e.toEquiv).symm
        have hSn : E.card < n := by
          have hh := AddSubgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hS)
          simpa [hES, AddSubgroup.card_top, hDn] using hh
        have h := ih E.card hSn E rfl (hSn.le.trans hnB)
        rw [← Nat.card_congr (surjectionCodomainEquiv (A := X.Carrier) e),
          ← Nat.card_congr (surjectionCodomainEquiv (A := Y.Carrier) e)] at h
        exact h
      let f (S : AddSubgroup D.Carrier) := Nat.card (Surjection X.Carrier S)
      let g (S : AddSubgroup D.Carrier) := Nat.card (Surjection Y.Carrier S)
      have hsum : (∑ S, f S) = ∑ S, g S := by
        simpa only [card_hom_eq_sum_surjection] using hhom D (hDn ▸ hnB)
      have he : (∑ S ∈ Finset.univ.erase ⊤, f S) =
          ∑ S ∈ Finset.univ.erase ⊤, g S := by
        apply Finset.sum_congr rfl
        intro S hS
        exact hproper S (Finset.mem_erase.mp hS).1
      have hx := Finset.sum_erase_add Finset.univ f (Finset.mem_univ (⊤ : AddSubgroup D.Carrier))
      have hy := Finset.sum_erase_add Finset.univ g (Finset.mem_univ (⊤ : AddSubgroup D.Carrier))
      have htop : f ⊤ = g ⊤ := by omega
      let eTop : (⊤ : AddSubgroup D.Carrier) ≃+ D.Carrier := AddSubgroup.topEquiv
      exact (Nat.card_congr (surjectionCodomainEquiv (A := X.Carrier) eTop)).symm.trans
        (htop.trans (Nat.card_congr (surjectionCodomainEquiv (A := Y.Carrier) eTop)))
  exact hmain C.card C rfl hCB

theorem equiv_of_card_and_bounded_hom_eq (X H : FinitePGroupCode p)
    (hcard : X.card = H.card)
    (hhom : ∀ C ∈ FinitePGroupCode.boundedCodes p H.card,
      Nat.card (X.Carrier →+ C.Carrier) = Nat.card (H.Carrier →+ C.Carrier)) :
    Nonempty (X.Carrier ≃+ H.Carrier) := by
  have hs := surjection_card_eq_of_bounded_hom_eq X H H.card
    (fun C hC => hhom C ((FinitePGroupCode.mem_boundedCodes C).mpr hC)) H le_rfl
  letI : Nonempty (Surjection H.Carrier H.Carrier) :=
    ⟨⟨AddMonoidHom.id _, Function.surjective_id⟩⟩
  have hpos : 0 < Nat.card (Surjection X.Carrier H.Carrier) := by
    rw [hs]
    exact Nat.card_pos
  obtain ⟨f, hf⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨AddEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr
    ⟨hf, by simpa using hcard⟩)⟩

/-- A fixed finite group is recognized by finitely many actual target groups. -/
theorem exists_finite_hom_recognition (H : FinitePGroupCode p) :
    ∃ targets : Finset (FinitePGroupCode p), ∀ X : FinitePGroupCode p,
      (∀ C ∈ targets, Nat.card (X.Carrier →+ C.Carrier) =
        Nat.card (H.Carrier →+ C.Carrier)) ↔ Nonempty (X.Carrier ≃+ H.Carrier) := by
  obtain ⟨e, he, he'⟩ := exists_adjacent_hom_card H.Carrier H.isAddPGroup
  have hcyc (k : ℕ) : IsAddPGroup p (ZMod (p ^ k)) := by
    apply IsAddPGroup.of_card (n := k)
    simp [Nat.card_eq_fintype_card]
  obtain ⟨C, ⟨c⟩⟩ := FinitePGroupCode.exists_equiv (ZMod (p ^ e)) (hcyc e)
  obtain ⟨D, ⟨d⟩⟩ := FinitePGroupCode.exists_equiv (ZMod (p ^ (e + 1))) (hcyc (e + 1))
  refine ⟨insert C (insert D (FinitePGroupCode.boundedCodes p H.card)), ?_⟩
  intro X
  constructor
  · intro hall
    have hC := hall C (by simp)
    have hD := hall D (by simp)
    rw [← Nat.card_congr c.addMonoidHomCongrRight.toEquiv,
      ← Nat.card_congr c.addMonoidHomCongrRight.toEquiv, he] at hC
    rw [← Nat.card_congr d.addMonoidHomCongrRight.toEquiv,
      ← Nat.card_congr d.addMonoidHomCongrRight.toEquiv, he'] at hD
    have hcard : X.card = H.card := by
      have h := card_eq_hom_of_adjacent_equal X.Carrier X.isAddPGroup e (hC.trans hD.symm)
      rw [hC] at h
      simpa using h
    exact equiv_of_card_and_bounded_hom_eq X H hcard
      (fun E hE => hall E (by simp [hE]))
  · rintro ⟨a⟩ C _
    exact Nat.card_congr a.addMonoidHomCongrLeft.toEquiv

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.exists_finite_hom_recognition
