import Hypertrees.PGroupMomentKernelRank
import Hypertrees.PGroupMomentGeneratingFactor
import Hypertrees.SparseMomentReduction

/-! # Exact moments of uniform finite-ring matrix cokernels -/

noncomputable section
open scoped Classical BigOperators
attribute [local instance] Fintype.ofFinite
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.PGroupMoment

variable {A B G : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup G]

def quotientRangeSurEquiv (f : B →+ A) :
    Surjection (A ⧸ f.range) G ≃ {φ : Surjection A G // φ.val.comp f = 0} where
  toFun ψ := ⟨⟨ψ.val.comp (QuotientAddGroup.mk' f.range),
    ψ.property.comp (QuotientAddGroup.mk'_surjective _)⟩, by
      ext b
      change ψ.val (QuotientAddGroup.mk (f b)) = 0
      have hz : (QuotientAddGroup.mk (f b) : A ⧸ f.range) = 0 :=
        (QuotientAddGroup.eq_zero_iff (f b)).mpr ⟨b, rfl⟩
      rw [hz, map_zero]⟩
  invFun φ := ⟨QuotientAddGroup.lift _ φ.val.val (by
      rintro y ⟨b, rfl⟩
      exact DFunLike.congr_fun φ.property b),
    QuotientAddGroup.lift_surjective_of_surjective _ φ.val.val φ.val.property _⟩
  left_inv ψ := by apply Subtype.ext; ext x; rfl
  right_inv φ := by apply Subtype.ext; apply Subtype.ext; ext x; rfl

def homKillEquiv (φ : A →+ G) :
    {f : B →+ A // φ.comp f = 0} ≃ (B →+ φ.ker) where
  toFun f := f.val.codRestrict φ.ker (fun b => DFunLike.congr_fun f.property b)
  invFun f := ⟨φ.ker.subtype.comp f, by ext b; exact (f b).property⟩
  left_inv f := by apply Subtype.ext; ext b; rfl
  right_inv f := by ext b; rfl

def cokernelPairEquiv :
    (Σ f : B →+ A, Surjection (A ⧸ f.range) G) ≃
      Σ φ : Surjection A G, (B →+ φ.val.ker) :=
  (Equiv.sigmaCongrRight fun f => quotientRangeSurEquiv f).trans <|
    (show (Σ f : B →+ A, {φ : Surjection A G // φ.val.comp f = 0}) ≃
      (Σ φ : Surjection A G, {f : B →+ A // φ.val.comp f = 0}) from
      { toFun := fun x => ⟨x.2.val, ⟨x.1, x.2.property⟩⟩
        invFun := fun x => ⟨x.2.val, ⟨x.1, x.2.property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans
      (Equiv.sigmaCongrRight fun φ => homKillEquiv φ.val)

theorem sum_cokernel_surjections [Finite A] [Finite B] [Finite G] :
    (∑ f : B →+ A, Nat.card (Surjection (A ⧸ f.range) G)) =
      ∑ φ : Surjection A G, Nat.card (B →+ φ.val.ker) := by
  have h := Nat.card_congr (cokernelPairEquiv (A := A) (B := B) (G := G))
  simpa only [Nat.card_sigma] using h

theorem sum_hom_range [Finite A] [Finite B] (F : AddSubgroup A → ℝ) :
    (∑ f : B →+ A, F f.range) =
      ∑ S : AddSubgroup A, (Nat.card (Surjection B S) : ℝ) * F S := by
  have h := (homImageEquiv (A := B) (B := A)).symm.sum_comp (fun f => F f.range)
  have heq (s : Σ S : AddSubgroup A, Surjection B S) :
      F ((homImageEquiv (A := B) (B := A)).symm s).range = F s.1 := by
    change F (s.1.subtype.comp s.2.val).range = F s.1
    rw [range_subtype_comp_surjection]
  simp_rw [heq] at h
  simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card] using h.symm

variable {p : ℕ} [Fact p.Prime]

theorem sum_cokernel_surjections_mul (a m : ℕ) [Finite A] [Finite G]
    (hA : ∀ x : A, p ^ a • x = 0) :
    (∑ f : FreeGroup p a m →+ A, Nat.card (Surjection (A ⧸ f.range) G)) *
        Nat.card G ^ m = Nat.card (Surjection A G) * Nat.card A ^ m := by
  rw [sum_cokernel_surjections, Finset.sum_mul]
  calc
    _ = ∑ φ : Surjection A G, Nat.card A ^ m := by
      apply Finset.sum_congr rfl
      intro φ _
      rw [card_hom_free a m φ.val.ker (fun x => Subtype.ext (hA x.val)),
        ← mul_pow, AddSubgroup.card_ker_mul_card_of_surjective φ.property]
    _ = _ := by simp [Nat.card_eq_fintype_card]

theorem uniform_cokernel_moment (a m : ℕ) [Finite A] [Finite G]
    (hA : ∀ x : A, p ^ a • x = 0) :
    (FiniteLaw.uniform : FiniteLaw (FreeGroup p a m →+ A)).expect
        (fun f => (Nat.card (Surjection (A ⧸ f.range) G) : ℝ)) =
      (Nat.card (Surjection A G) : ℝ) / (Nat.card G : ℝ) ^ m := by
  let S := ∑ f : FreeGroup p a m →+ A, Nat.card (Surjection (A ⧸ f.range) G)
  have he : (FiniteLaw.uniform : FiniteLaw (FreeGroup p a m →+ A)).expect
      (fun f => (Nat.card (Surjection (A ⧸ f.range) G) : ℝ)) =
      (Nat.card (FreeGroup p a m →+ A) : ℝ)⁻¹ * S := by
    simp [FiniteLaw.expect, FiniteLaw.uniform, S, Nat.card_eq_fintype_card,
      Nat.cast_sum, Finset.mul_sum]
  have hApos : 0 < (Nat.card A : ℝ) := by exact_mod_cast (Nat.card_pos (α := A))
  have hGpos : 0 < (Nat.card G : ℝ) := by exact_mod_cast (Nat.card_pos (α := G))
  rw [he, card_hom_free a m A hA, Nat.cast_pow]
  apply (eq_div_iff (by positivity)).mpr
  have hs : (S : ℝ) * (Nat.card G : ℝ) ^ m =
      (Nat.card (Surjection A G) : ℝ) * (Nat.card A : ℝ) ^ m := by
    exact_mod_cast sum_cokernel_surjections_mul (G := G) a m hA
  calc
    _ = ((Nat.card A : ℝ) ^ m)⁻¹ * ((S : ℝ) * (Nat.card G : ℝ) ^ m) := by ring
    _ = ((Nat.card A : ℝ) ^ m)⁻¹ *
        ((Nat.card (Surjection A G) : ℝ) * (Nat.card A : ℝ) ^ m) := by rw [hs]
    _ = _ := by field_simp

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.uniform_cokernel_moment
