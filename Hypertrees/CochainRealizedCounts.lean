import Hypertrees.CochainClassProducts
import Hypertrees.DenseRegularMass

/-! Realized cochain counts and exact weighted expectations. -/

open scoped BigOperators Classical Topology
open Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

namespace Hypertrees.CochainClass

variable {n : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]

theorem minSupport_eq_zero_iff (c : CochainClass (n+1) G) :
    minSupport c=0 ↔ c=mk 0 := by
  constructor
  · induction c using Quotient.inductionOn with
    | h f =>
      intro h
      obtain ⟨b,hb⟩ := Cochain.minSupport_eq_zero_iff_gauge f |>.mp h
      exact Quotient.sound ⟨b,hb.symm⟩
  · intro h
    rw [h,minSupport_mk,Cochain.minSupport_zero]

def homClass (Y : Set (Triangle (n+1))) (φ : FirstHomology Y →+ G) :
    CochainClass (n+1) G := (FirstHomology.homEquiv Y φ).val

theorem homClass_descends (Y : Set (Triangle (n+1))) (φ : FirstHomology Y →+ G) :
    Descends Y (homClass Y φ) := (FirstHomology.homEquiv Y φ).property

theorem evaluate_homClass (Y : Set (Triangle (n+1))) (φ : FirstHomology Y →+ G) :
    evaluate (homClass Y φ)=φ.comp (QuotientAddGroup.mk' (boundarySubgroup Y)) := by
  exact (homEquiv n G).apply_symm_apply _

theorem homClass_postcompose (Y : Set (Triangle (n+1))) (π : G →+ H)
    (φ : FirstHomology Y →+ G) : homClass Y (π.comp φ)=postcompose π (homClass Y φ) := by
  apply (homEquiv n H).injective
  change evaluate (homClass Y (π.comp φ))=evaluate (postcompose π (homClass Y φ))
  rw [evaluate_homClass,evaluate_postcompose,evaluate_homClass]
  rfl

theorem homClass_injective (Y : Set (Triangle (n+1))) :
    Function.Injective (homClass (G := G) Y) := by
  intro φ ψ h
  apply (FirstHomology.homEquiv Y).injective
  exact Subtype.ext h

@[simp] theorem homClass_zero (Y : Set (Triangle (n+1))) :
    homClass Y (0 : FirstHomology Y →+ G)=mk 0 := by
  apply (homEquiv n G).injective
  change evaluate (homClass Y 0)=evaluate (mk 0)
  rw [evaluate_homClass,evaluate_mk]
  ext z
  simp [CycleLattice.evaluate,Cochain.curl]

theorem homClass_surjective_iff (Y : Set (Triangle (n+1))) (φ : FirstHomology Y →+ G) :
    Surjective (homClass Y φ) ↔ Function.Surjective φ := by
  unfold Surjective
  rw [evaluate_homClass]
  constructor
  · intro h g
    obtain ⟨z,hz⟩ := h g
    exact ⟨QuotientAddGroup.mk' (boundarySubgroup Y) z,hz⟩
  · exact fun h => h.comp (QuotientAddGroup.mk'_surjective _)

end Hypertrees.CochainClass

namespace Hypertrees.CochainRealized

open CochainClass

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

def count (Y : Set (Triangle (n+1))) (P : CochainClass (n+1) G → Prop) : ℕ :=
  (Finset.univ.filter fun c => Descends Y c ∧ P c).card

theorem count_eq_card (Y : Set (Triangle (n+1))) (P : CochainClass (n+1) G → Prop) :
    count Y P=Nat.card {c : CochainClass (n+1) G // Descends Y c ∧ P c} := by
  simp only [count,Nat.card_eq_fintype_card,Fintype.card_subtype]

def homPredicateEquiv (Y : Set (Triangle (n+1))) (P : CochainClass (n+1) G → Prop) :
    {φ : FirstHomology Y →+ G // P (homClass Y φ)} ≃
      {c : CochainClass (n+1) G // Descends Y c ∧ P c} where
  toFun φ := ⟨homClass Y φ.val,homClass_descends Y φ.val,φ.property⟩
  invFun c := ⟨(FirstHomology.homEquiv Y).symm ⟨c.val,c.property.1⟩,by
    simpa only [homClass,Equiv.apply_symm_apply] using c.property.2⟩
  left_inv φ := by apply Subtype.ext; exact (FirstHomology.homEquiv Y).symm_apply_apply φ.val
  right_inv c := by
    apply Subtype.ext
    exact congrArg (fun x : {c : CochainClass (n+1) G // Descends Y c} => x.val)
      ((FirstHomology.homEquiv Y).apply_symm_apply ⟨c.val,c.property.1⟩)

theorem homPredicate_card (Y : Set (Triangle (n+1))) (P : CochainClass (n+1) G → Prop) :
    Nat.card {φ : FirstHomology Y →+ G // P (homClass Y φ)}=count Y P := by
  rw [count_eq_card]
  exact Nat.card_congr (homPredicateEquiv Y P)

theorem count_mono (Y : Set (Triangle (n+1)))
    {P Q : CochainClass (n+1) G → Prop} (h : ∀ c, P c → Q c) : count Y P ≤ count Y Q := by
  apply Finset.card_le_card
  intro c hc
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hc ⊢
  exact ⟨hc.1,h c hc.2⟩

theorem expectation_count (μ : FiniteLaw (Finset (Triangle (n+1))))
    (P : CochainClass (n+1) G → Prop) :
    μ.expect (fun Y => (count (Y : Set (Triangle (n+1))) P : ℝ)) =
      ∑ c : CochainClass (n+1) G, if P c then CochainMoments.descentProbability μ c else 0 := by
  unfold FiniteLaw.expect count
  simp_rw [Finset.card_filter,Nat.cast_sum]
  simp only [apply_ite,Nat.cast_one,Nat.cast_zero,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  unfold CochainMoments.descentProbability FiniteLaw.prob
  by_cases hP : P c
  · simp only [hP,and_true,ite_true]
    apply Finset.sum_congr rfl
    intro Y _
    rw [CochainClass.descends_iff_subset_allowed]
    split_ifs <;> simp
  · simp [hP]

theorem hypertree_expectation_count (P : CochainClass (n+1) G → Prop) :
    (Hypertree.law n).expect (fun T => (count (T.faces : Set (Triangle (n+1))) P : ℝ)) =
      ∑ c : CochainClass (n+1) G, if P c then
        CochainMoments.descentProbability (BoundaryModel.law n) c else 0 := by
  rw [Hypertree.expect_faces n (fun Y => (count (Y : Set (Triangle (n+1))) P : ℝ))]
  exact expectation_count _ P

end Hypertrees.CochainRealized
