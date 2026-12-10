import Hypertrees.PGroupMomentKernelDecomposition
import Mathlib.Algebra.Group.Subgroup.Finite

/-! # The rank of a kernel inside a free prime-power group -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.PGroupMoment

variable {p : ℕ} [Fact p.Prime]

theorem card_prime_torsion (G : Type*) [AddCommGroup G] [Finite G] :
    Nat.card (nsmulAddMonoidHom p : G →+ G).ker = p ^ primeRank (p := p) G := by
  have h₁ := AddSubgroup.card_ker_mul_card_range (nsmulAddMonoidHom p : G →+ G)
  have h₂ := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (multiples p G)
  rw [← residue_card G]
  apply mul_right_cancel₀ (show Nat.card (multiples p G) ≠ 0 from Nat.card_pos.ne')
  exact h₁.trans h₂

theorem scalar_torsion_lift (a : ℕ) (x : ZMod (p ^ (a + 1))) (hx : p • x = 0) :
    ∃ y : ZMod (p ^ (a + 1)), p ^ a • y = x := by
  let R := ZMod (p ^ (a + 1))
  have hle : (nsmulAddMonoidHom (p ^ a) : R →+ R).range ≤
      (nsmulAddMonoidHom p : R →+ R).ker := by
    rintro y ⟨z, rfl⟩
    change p • (p ^ a • z) = 0
    rw [← mul_nsmul, ← pow_succ, nsmul_eq_mul]
    simp [R]
  have hker : Nat.card (nsmulAddMonoidHom p : R →+ R).ker = p := by
    rw [IsAddCyclic.card_nsmulAddMonoidHom_ker]
    simp only [R, Nat.card_eq_fintype_card, ZMod.card]
    exact Nat.gcd_eq_right (dvd_pow_self p (by omega : a + 1 ≠ 0))
  have hrange : Nat.card (nsmulAddMonoidHom (p ^ a) : R →+ R).range = p := by
    rw [IsAddCyclic.card_nsmulAddMonoidHom_range]
    simp only [R, Nat.card_eq_fintype_card, ZMod.card]
    rw [Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega : a ≤ a + 1)), pow_succ]
    exact Nat.mul_div_cancel_left p (Nat.pow_pos (Fact.out : p.Prime).pos)
  have heq := AddSubgroup.eq_of_le_of_card_ge hle (by rw [hker, hrange])
  have hm : x ∈ (nsmulAddMonoidHom (p ^ a) : R →+ R).range := by
    rw [heq]
    exact hx
  exact hm

def subgroupTorsionEquiv {A : Type*} [AddCommGroup A] (S : AddSubgroup A)
    (hS : (nsmulAddMonoidHom p : A →+ A).ker ≤ S) :
    (nsmulAddMonoidHom p : S →+ S).ker ≃+ (nsmulAddMonoidHom p : A →+ A).ker where
  toFun x := ⟨x.val.val, congrArg Subtype.val x.property⟩
  invFun x := ⟨⟨x.val, hS x.property⟩, Subtype.ext x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem rank_subgroup_of_contains_torsion {A : Type*} [AddCommGroup A] [Finite A]
    (S : AddSubgroup A) (hS : (nsmulAddMonoidHom p : A →+ A).ker ≤ S) :
    primeRank (p := p) S = primeRank (p := p) A := by
  apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
  change p ^ primeRank (p := p) S = p ^ primeRank (p := p) A
  rw [← card_prime_torsion S, ← card_prime_torsion A]
  exact Nat.card_congr (subgroupTorsionEquiv S hS).toEquiv

theorem primeRank_freeGroup (a n : ℕ) : primeRank (p := p) (FreeGroup p (a + 1) n) = n := by
  simpa only [Fintype.card_fin] using
    primeRank_cyclicProduct (p := p) (fun _ : Fin n => a + 1) (fun _ => by omega)

theorem primeRank_kernel_free (a n : ℕ) (H : Type*) [AddCommGroup H]
    (hH : ∀ h : H, p ^ a • h = 0) (f : FreeGroup p (a + 1) n →+ H) :
    primeRank (p := p) f.ker = n := by
  have hker : (nsmulAddMonoidHom p : FreeGroup p (a + 1) n →+ _).ker ≤ f.ker := by
    intro x hx
    have hx' (i : Fin n) : p • x i = 0 := congrFun hx i
    choose y hy using (fun i => scalar_torsion_lift a (x i) (hx' i))
    have heq : p ^ a • y = x := funext hy
    change f x = 0
    rw [← heq, map_nsmul, hH]
  rw [rank_subgroup_of_contains_torsion f.ker hker, primeRank_freeGroup]

theorem primeRank_subgroup_of_quotient_equiv (a n : ℕ) (H : Type*) [AddCommGroup H]
    (hH : ∀ h : H, p ^ a • h = 0) (S : AddSubgroup (FreeGroup p (a + 1) n))
    (e : FreeGroup p (a + 1) n ⧸ S ≃+ H) : primeRank (p := p) S = n := by
  have h := primeRank_kernel_free a n H hH
    (e.toAddMonoidHom.comp (QuotientAddGroup.mk' S))
  rw [ker_quotient_equiv] at h
  exact h

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.primeRank_kernel_free
