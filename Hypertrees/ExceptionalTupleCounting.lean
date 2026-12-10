import Hypertrees.CochainClassProducts
import Hypertrees.PGroupMomentGeneration

/-! Actual finite tuple counting behind the exceptional moment bootstrap.
A surjective linear form has equally sized fibers on the space of group
homomorphisms; no independence assumption on the tuple is used. -/

open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section

namespace Hypertrees.ExceptionalCounting

open PGroupMoment

variable {p : ℕ} [Fact p.Prime]
variable (A : Type*) [AddCommGroup A] [Finite A]

def homPiEquiv (k : ℕ) :
    (A →+ (Fin k → ZMod p)) ≃ (Fin k → (A →+ ZMod p)) where
  toFun f i := (Pi.evalAddMonoidHom (fun _ : Fin k => ZMod p) i).comp f
  invFun f := AddMonoidHom.pi f
  left_inv f := by ext a i; rfl
  right_inv f := by funext i; ext a; rfl

theorem homPi_card (k : ℕ) :
    Nat.card (A →+ (Fin k → ZMod p))=(Nat.card (A →+ ZMod p))^k := by
  rw [Nat.card_congr (homPiEquiv (p := p) A k),Nat.card_fun]
  simp

def postHom {k : ℕ} (π : (Fin k → ZMod p) →+ ZMod p) :
    (A →+ (Fin k → ZMod p)) →+ (A →+ ZMod p) where
  toFun f := π.comp f
  map_zero' := by ext a; simp
  map_add' f g := by ext a; simp

theorem postHom_surjective {k : ℕ} (π : (Fin k → ZMod p) →+ ZMod p)
    (hπ : Function.Surjective π) : Function.Surjective (postHom A π) := by
  let L := (AddMonoidHom.toZModLinearMapEquiv p) π
  have hL : LinearMap.range L=⊤ := LinearMap.range_eq_top.mpr hπ
  obtain ⟨s,hs⟩ := L.exists_rightInverse_of_surjective hL
  intro f
  refine ⟨s.toAddMonoidHom.comp f,?_⟩
  ext a
  exact congrArg (fun t : ZMod p →ₗ[ZMod p] ZMod p => t (f a)) hs

theorem postHom_ker_card {k : ℕ} (hk : 0 < k)
    (π : (Fin k → ZMod p) →+ ZMod p) (hπ : Function.Surjective π) :
    Nat.card (postHom A π).ker=(Nat.card (A →+ ZMod p))^(k-1) := by
  let f := postHom A π
  have hf := postHom_surjective A π hπ
  let e : (A →+ (Fin k → ZMod p)) ≃ (A →+ ZMod p) × f.ker :=
    (Equiv.sigmaFiberEquiv f).symm.trans
      (Equiv.sigmaEquivProdOfEquiv (fun b => AddMonoidHom.fiberEquivKerOfSurjective hf b))
  have hcard := Nat.card_congr e
  rw [Nat.card_prod,homPi_card] at hcard
  have hD : 0 < Nat.card (A →+ ZMod p) := Finite.card_pos
  apply Nat.eq_of_mul_eq_mul_left hD
  calc
    Nat.card (A →+ ZMod p)*Nat.card f.ker = (Nat.card (A →+ ZMod p))^k := hcard.symm
    _ = _ := by rw [← pow_succ']; congr 1; omega

theorem postHom_predicate_card {k : ℕ} (hk : 0 < k)
    (π : (Fin k → ZMod p) →+ ZMod p) (hπ : Function.Surjective π)
    (P : (A →+ ZMod p) → Prop) :
    Nat.card {f : A →+ (Fin k → ZMod p) // P (π.comp f)} =
      Nat.card {g : A →+ ZMod p // P g}*(Nat.card (A →+ ZMod p))^(k-1) := by
  change Nat.card {f : A →+ (Fin k → ZMod p) // P (postHom A π f)}=_
  rw [Nat.card_congr (surjectivePredicateEquiv (postHom A π)
    (postHom_surjective A π hπ) P),Nat.card_prod,postHom_ker_card A hk π hπ]

theorem linear_forms_card (k : ℕ) :
    Nat.card ((Fin k → ZMod p) →+ ZMod p)=p^k := by
  rw [Nat.card_congr (AddMonoidHom.toZModLinearMapEquiv p).toEquiv,
    card_linearMap (ZMod p) (Fin k → ZMod p) (ZMod p)]
  simp

theorem surjective_linear_forms_card_le (k : ℕ) :
    Nat.card (Surjection (Fin k → ZMod p) (ZMod p)) ≤ p^k := by
  calc
    _ ≤ Nat.card ((Fin k → ZMod p) →+ ZMod p) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = _ := linear_forms_card k

/-- Counting all omitted tuples by a witnessing nonzero linear form. -/
theorem bad_tuple_card_le {k : ℕ} (hk : 0 < k)
    (P : (A →+ ZMod p) → Prop) (R : (A →+ (Fin k → ZMod p)) → Prop)
    (hbad : ∀ f, ¬ R f → ∃ π : Surjection (Fin k → ZMod p) (ZMod p), P (π.val.comp f)) :
    Nat.card {f : A →+ (Fin k → ZMod p) // ¬ R f} ≤
      p^k * Nat.card {g : A →+ ZMod p // P g} * (Nat.card (A →+ ZMod p))^(k-1) := by
  letI : Fintype (Surjection (Fin k → ZMod p) (ZMod p)) := Fintype.ofFinite _
  have hc (π : Surjection (Fin k → ZMod p) (ZMod p)) :
      Nat.card {f : A →+ (Fin k → ZMod p) // P (π.val.comp f)} =
        Nat.card {g : A →+ ZMod p // P g}*(Nat.card (A →+ ZMod p))^(k-1) :=
    postHom_predicate_card A hk π.val π.property P
  let witness (f : {f : A →+ (Fin k → ZMod p) // ¬ R f}) :=
    Classical.choose (hbad f.val f.property)
  let enc : {f : A →+ (Fin k → ZMod p) // ¬ R f} →
      (π : Surjection (Fin k → ZMod p) (ZMod p)) ×
        {f : A →+ (Fin k → ZMod p) // P (π.val.comp f)} :=
    fun f => ⟨witness f,⟨f.val,Classical.choose_spec (hbad f.val f.property)⟩⟩
  have hinj : Function.Injective enc := by
    intro f g h
    apply Subtype.ext
    exact congrArg (fun x => x.2.val) h
  calc
    _ ≤ Nat.card ((π : Surjection (Fin k → ZMod p) (ZMod p)) ×
        {f : A →+ (Fin k → ZMod p) // P (π.val.comp f)}) :=
      Nat.card_le_card_of_injective enc hinj
    _ = Nat.card (Surjection (Fin k → ZMod p) (ZMod p)) *
        (Nat.card {g : A →+ ZMod p // P g} * (Nat.card (A →+ ZMod p))^(k-1)) := by
      rw [Nat.card_sigma]
      simp_rw [hc]
      simp [Nat.card_eq_fintype_card]
    _ ≤ _ := by
      have h := Nat.mul_le_mul_right
        (Nat.card {g : A →+ ZMod p // P g} * (Nat.card (A →+ ZMod p))^(k-1))
        (surjective_linear_forms_card_le (p := p) k)
      simpa only [Nat.mul_assoc] using h

end Hypertrees.ExceptionalCounting
