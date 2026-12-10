import Hypertrees.PGroupMomentRank

/-! # Two adjacent cyclic targets detect the order of a primary group -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.PGroupMoment

private theorem zmod_lift_one (m : ℕ) {H : Type*} [AddCommGroup H]
    (g : {f : ℤ →+ H // f m = 0}) : ZMod.lift m g 1 = g.val 1 := by
  simpa only [Int.cast_one] using ZMod.lift_coe m g (1 : ℤ)

def zmodHomKernelEquiv (m : ℕ) (H : Type*) [AddCommGroup H] :
    (ZMod m →+ H) ≃ (nsmulAddMonoidHom m : H →+ H).ker where
  toFun f := ⟨f 1, by
    change m • f 1 = 0
    rw [← map_nsmul, nsmul_eq_mul]
    simp⟩
  invFun y := ZMod.lift m ⟨zmultiplesHom H y.val, by
    change (m : ℤ) • y.val = 0
    have hy : m • y.val = 0 := y.property
    simpa only [natCast_zsmul] using hy⟩
  left_inv f := by
    apply zmod_hom_ext
    change ZMod.lift m _ (1 : ZMod m) = f 1
    rw [zmod_lift_one]
    simp
  right_inv y := by
    apply Subtype.ext
    change ZMod.lift m _ (1 : ZMod m) = y.val
    rw [zmod_lift_one]
    simp

theorem card_hom_zmod (m n : ℕ) [NeZero n] :
    Nat.card (ZMod m →+ ZMod n) = n.gcd m := by
  rw [Nat.card_congr (zmodHomKernelEquiv m (ZMod n)),
    IsAddCyclic.card_nsmulAddMonoidHom_ker]
  simp [Nat.card_eq_fintype_card]

def homFromProductEquiv {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i, AddCommGroup (A i)] (H : Type*) [AddCommGroup H] :
    ((∀ i, A i) →+ H) ≃ (∀ i, A i →+ H) where
  toFun f i := f.comp (AddMonoidHom.single A i)
  invFun f :=
    { toFun := fun x => ∑ i, f i (x i)
      map_zero' := by simp
      map_add' := by intros; simp only [Pi.add_apply, map_add, Finset.sum_add_distrib] }
  left_inv f := by
    apply AddMonoidHom.ext
    intro x
    change (∑ i, f (Pi.single i (x i))) = f x
    rw [← map_sum, Finset.univ_sum_single]
  right_inv f := by
    funext i
    apply AddMonoidHom.ext
    intro x
    change (∑ j, (f j) (Pi.single i x j)) = f i x
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp

variable {p : ℕ} [Fact p.Prime]

theorem card_hom_cyclic_powers (a e : ℕ) :
    Nat.card (ZMod (p ^ a) →+ ZMod (p ^ e)) = p ^ min a e := by
  rw [card_hom_zmod]
  rcases le_total a e with h | h
  · rw [min_eq_left h, Nat.gcd_eq_right (Nat.pow_dvd_pow p h)]
  · rw [min_eq_right h, Nat.gcd_eq_left (Nat.pow_dvd_pow p h)]

theorem card_hom_cyclicProduct {ι : Type*} [Fintype ι] (a : ι → ℕ) (e : ℕ) :
    Nat.card (((i : ι) → ZMod (p ^ a i)) →+ ZMod (p ^ e)) =
      p ^ (∑ i, min (a i) e) := by
  rw [Nat.card_congr (homFromProductEquiv (fun i => ZMod (p ^ a i)) (ZMod (p ^ e))),
    Nat.card_pi]
  simp_rw [card_hom_cyclic_powers]
  exact Finset.prod_pow_eq_pow_sum Finset.univ _ p

theorem card_cyclicProduct {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    Nat.card ((i : ι) → ZMod (p ^ a i)) = p ^ (∑ i, a i) := by
  rw [Nat.card_pi]
  simp_rw [Nat.card_eq_fintype_card, ZMod.card]
  exact Finset.prod_pow_eq_pow_sum Finset.univ _ p

/-- Equal counts at two consecutive exponents force all cyclic factors
below the lower exponent; the common count is the order of the group. -/
theorem card_eq_hom_of_adjacent_equal (G : Type*) [AddCommGroup G] [Finite G]
    (hG : IsAddPGroup p G) (e : ℕ)
    (heq : Nat.card (G →+ ZMod (p ^ e)) = Nat.card (G →+ ZMod (p ^ (e + 1)))) :
    Nat.card G = Nat.card (G →+ ZMod (p ^ e)) := by
  obtain ⟨ι, hι, a, _, ⟨E⟩⟩ := pgroup_cyclic_decomposition G hG
  have hc (k : ℕ) : Nat.card (G →+ ZMod (p ^ k)) = p ^ (∑ i, min (a i) k) := by
    rw [Nat.card_congr E.addMonoidHomCongrLeft.toEquiv, card_hom_cyclicProduct]
  rw [hc e, hc (e + 1)] at heq
  have hsum : (∑ i, min (a i) e) = ∑ i, min (a i) (e + 1) :=
    Nat.pow_right_injective (Fact.out : p.Prime).one_lt heq
  have ha (i : ι) : a i ≤ e := by
    by_contra hi
    have hs : (∑ j, min (a j) e) < ∑ j, min (a j) (e + 1) := by
      apply Finset.sum_lt_sum (fun j _ => min_le_min_left (a j) (by omega))
      refine ⟨i, Finset.mem_univ _, ?_⟩
      omega
    omega
  rw [Nat.card_congr E.toEquiv, card_cyclicProduct, hc e]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (min_eq_left (ha i)).symm

theorem exists_adjacent_hom_card (G : Type*) [AddCommGroup G] [Finite G]
    (hG : IsAddPGroup p G) :
    ∃ e : ℕ, Nat.card (G →+ ZMod (p ^ e)) = Nat.card G ∧
      Nat.card (G →+ ZMod (p ^ (e + 1))) = Nat.card G := by
  obtain ⟨ι, hι, a, _, ⟨E⟩⟩ := pgroup_cyclic_decomposition G hG
  let e := Finset.univ.sup a
  have ha (i : ι) : a i ≤ e := Finset.le_sup (f := a) (Finset.mem_univ i)
  have hc (k : ℕ) (hk : e ≤ k) : Nat.card (G →+ ZMod (p ^ k)) = Nat.card G := by
    rw [Nat.card_congr E.addMonoidHomCongrLeft.toEquiv, card_hom_cyclicProduct,
      Nat.card_congr E.toEquiv, card_cyclicProduct]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => min_eq_left ((ha i).trans hk))
  exact ⟨e, hc e le_rfl, hc (e + 1) (by omega)⟩

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.card_eq_hom_of_adjacent_equal
#print axioms Hypertrees.PGroupMoment.exists_adjacent_hom_card
