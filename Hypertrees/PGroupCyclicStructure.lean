import Hypertrees.HomImage
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Fintype.Pi

/-!
# Cyclic coordinates and finite detection of large primary groups

This specializes the finite abelian structure theorem to the fixed prime.
The ensuing size bounds use actual homomorphisms and surjections, so that
moment bounds imply tightness without assuming Wood's theorem.
-/

open scoped Classical BigOperators DirectSum
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees

variable {p : ℕ} [Fact p.Prime]

theorem pgroup_cyclic_decomposition (G : Type*) [AddCommGroup G] [Finite G]
    (hG : IsAddPGroup p G) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℕ), (∀ i, 0 < a i) ∧
      Nonempty (G ≃+ ((i : ι) → ZMod (p ^ a i))) := by
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let E : G ≃+ ((i : ι) → ZMod (n i)) := e.trans (DirectSum.addEquivProd _)
  let (i : ι) : NeZero (n i) := ⟨by have := hn i; omega⟩
  let π (i : ι) : G →+ ZMod (n i) := (Pi.evalAddMonoidHom _ i).comp E.toAddMonoidHom
  have hπ (i : ι) : Function.Surjective (π i) := by
    intro y
    exact ⟨E.symm (Pi.single i y), by simp [π]⟩
  have ha (i : ι) : ∃ k : ℕ, n i = p ^ k := by
    obtain ⟨k, hk⟩ := (hG.of_surjective (π i) (hπ i)).exists_card_eq
    exact ⟨k, by simpa [Nat.card_eq_fintype_card] using hk⟩
  choose a ha using ha
  refine ⟨ι, hι, a, ?_, ⟨E.trans (AddEquiv.piCongrRight
    (fun i => (ZMod.ringEquivCongr (ha i)).toAddEquiv))⟩⟩
  intro i
  by_contra! hz
  have hz' : a i = 0 := by omega
  have hi := hn i
  rw [ha i, hz', pow_zero] at hi
  omega

/-- Postcomposition of one surjection with distinct units gives distinct
surjections. This retains the full Euler-totient multiplicity. -/
theorem totient_le_card_surjection {A : Type*} [AddCommGroup A] [Finite A]
    {m : ℕ} [NeZero m] (π : A →+ ZMod m) (hπ : Function.Surjective π) :
    m.totient ≤ Nat.card (Surjection A (ZMod m)) := by
  let f : (ZMod m)ˣ → Surjection A (ZMod m) := fun u =>
    ⟨(AddMonoidHom.mulLeft (u : ZMod m)).comp π, by
      intro y
      obtain ⟨x, hx⟩ := hπ ((↑u⁻¹ : ZMod m) * y)
      refine ⟨x, ?_⟩
      simp [hx]⟩
  have hf : Function.Injective f := by
    intro u v huv
    obtain ⟨x, hx⟩ := hπ 1
    have h := DFunLike.congr_fun (congrArg Subtype.val huv) x
    have hv : (u : ZMod m) = (v : ZMod m) := by simpa [f, hx] using h
    exact Units.ext hv
  let : Fintype (Surjection A (ZMod m)) := Fintype.ofFinite _
  simpa [ZMod.card_units_eq_totient, Nat.card_eq_fintype_card]
    using Fintype.card_le_of_injective f hf

/-- A projection onto a cyclic factor, followed by the actual reduction map. -/
def cyclicProjection {ι : Type*} [Fintype ι] (a : ι → ℕ) {k : ℕ}
    (i : ι) (hki : k ≤ a i) : ((j : ι) → ZMod (p ^ a j)) →+ ZMod (p ^ k) :=
  (ZMod.castHom (Nat.pow_dvd_pow p hki) (ZMod (p ^ k))).toAddMonoidHom.comp
    (Pi.evalAddMonoidHom _ i)

omit [Fact p.Prime] in
theorem cyclicProjection_surjective {ι : Type*} [Fintype ι] (a : ι → ℕ) {k : ℕ}
    (i : ι) (hki : k ≤ a i) : Function.Surjective (cyclicProjection (p := p) a i hki) := by
  intro y
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective (Nat.pow_dvd_pow p hki) y
  exact ⟨Pi.single i x, by simpa [cyclicProjection] using hx⟩

/-- Distinct cyclic factors give distinct homomorphisms to the residue field. -/
theorem card_factors_le_card_hom {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (ha : ∀ i, 0 < a i) :
    Fintype.card ι ≤ Nat.card (((j : ι) → ZMod (p ^ a j)) →+ ZMod p) := by
  let (i : ι) : NeZero (p ^ a i) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let π : ι → (((j : ι) → ZMod (p ^ a j)) →+ ZMod p) := fun i =>
    (ZMod.castHom (by simpa using Nat.pow_dvd_pow p (ha i)) (ZMod p)).toAddMonoidHom.comp
      (Pi.evalAddMonoidHom _ i)
  have hπ : Function.Injective π := by
    intro i j hij
    by_contra hne
    have h := DFunLike.congr_fun hij (Pi.single i 1)
    have hd : p ∣ p ^ a i := by simpa using Nat.pow_dvd_pow p (ha i)
    have hz : (1 : ZMod p) = 0 := by
      simpa [π, hne, Ne.symm hne, ZMod.cast_one hd] using h
    exact one_ne_zero hz
  let : Fintype (((j : ι) → ZMod (p ^ a j)) →+ ZMod p) := Fintype.ofFinite _
  simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective π hπ

/-- A group with neither many residue-field homomorphisms nor a large cyclic
quotient has bounded order. Both alternatives are finite measurable events. -/
theorem card_le_of_hom_le_of_no_cyclic_surjection
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsAddPGroup p G)
    (k R : ℕ) (hhom : Nat.card (G →+ ZMod p) ≤ R)
    (hcyc : ¬ Nonempty (Surjection G (ZMod (p ^ k)))) :
    Nat.card G ≤ (p ^ k) ^ R := by
  obtain ⟨ι, hι, a, ha, ⟨E⟩⟩ := pgroup_cyclic_decomposition G hG
  let (i : ι) : NeZero (p ^ a i) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hak (i : ι) : a i < k := by
    by_contra! h
    exact hcyc ⟨⟨(cyclicProjection a i h).comp E.toAddMonoidHom,
      (cyclicProjection_surjective a i h).comp E.surjective⟩⟩
  have hc : Fintype.card ι ≤ R := by
    have heq : Nat.card (G →+ ZMod p) =
        Nat.card (((j : ι) → ZMod (p ^ a j)) →+ ZMod p) :=
      Nat.card_congr E.addMonoidHomCongrLeft.toEquiv
    rw [heq] at hhom
    exact (card_factors_le_card_hom a ha).trans hhom
  calc
    Nat.card G = ∏ i, p ^ a i := by
      rw [Nat.card_congr E.toEquiv, Nat.card_pi]
      apply Finset.prod_congr rfl
      intro i _
      simp [Nat.card_eq_fintype_card]
    _ ≤ ∏ _i : ι, p ^ k := Finset.prod_le_prod (fun i _ =>
      Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hak i).le)
    _ = (p ^ k) ^ Fintype.card ι := by simp
    _ ≤ (p ^ k) ^ R := Nat.pow_le_pow_right (Nat.pow_pos (Fact.out : p.Prime).pos) hc

end Hypertrees
