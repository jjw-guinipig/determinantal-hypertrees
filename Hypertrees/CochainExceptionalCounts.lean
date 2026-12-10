import Hypertrees.CochainTupleBootstrap
import Hypertrees.PGroupHomBounds

/-! Every actual exceptional surjection witnesses a nonzero small residue map. -/

open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section

namespace Hypertrees.CochainRealized

open CochainClass

variable {n p : ℕ} [Fact p.Prime]
variable {G : Type*} [AddCommGroup G] [Fintype G]

def exceptionalCount (Y : Set (Triangle (n+1))) (p : ℕ) (ρ : ℝ)
    (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  count Y (fun c : CochainClass (n+1) G => Surjective c ∧ ¬ Regular p ρ c)

theorem count_le_hom (Y : Set (Triangle (n+1)))
    [Finite (FirstHomology Y)] (P : CochainClass (n+1) G → Prop) :
    count Y P ≤ Nat.card (FirstHomology Y →+ G) := by
  rw [← homPredicate_card]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem smallCount_gt_one_of_exceptional (Y : Set (Triangle (n+1)))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (c : CochainClass (n+1) G)
    (hc : Descends Y c) (hS : Surjective c) (hR : ¬ Regular p ρ c) :
    1 < smallCount (G := ZMod p) Y (ρ*((n+1 : ℕ) : ℝ)^2) := by
  rw [regular_iff_postcompose] at hR
  push Not at hR
  obtain ⟨π,hπ,hs⟩ := hR
  let d := postcompose π c
  have hD : Descends Y d := postcompose_descends π hc
  have hSd : Surjective d := by
    change Function.Surjective (evaluate (postcompose π c))
    rw [evaluate_postcompose]
    exact hπ.comp hS
  have hdne : d ≠ mk 0 := by
    intro heq
    obtain ⟨z,hz⟩ := hSd 1
    rw [heq,evaluate_mk] at hz
    simpa [CycleLattice.evaluate,Cochain.curl] using hz
  let z : CochainClass (n+1) (ZMod p) := mk 0
  let S := Finset.univ.filter (fun c : CochainClass (n+1) (ZMod p) =>
    Descends Y c ∧ (minSupport c : ℝ) ≤ ρ*((n+1 : ℕ) : ℝ)^2)
  have hz : z ∈ S := by
    have hz0 : minSupport z=0 := Cochain.minSupport_zero
    have hdz : Descends Y z := descends_zero Y
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨hdz,by rw [hz0,Nat.cast_zero]; positivity⟩
  have hd : d ∈ S := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨hD,hs⟩
  have hsub : {z,d} ⊆ S := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hz
    · exact hd
  have hh := Finset.card_le_card hsub
  have hzd : z ≠ d := Ne.symm hdne
  have ht : 2 ≤ S.card := by simpa [hzd] using hh
  change 1 < S.card
  omega

theorem exceptionalCount_eq_zero_of_smallCount_le_one (Y : Set (Triangle (n+1)))
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hL : smallCount (G := ZMod p) Y (ρ*((n+1 : ℕ) : ℝ)^2) ≤ 1) :
    exceptionalCount Y p ρ G=0 := by
  unfold exceptionalCount count
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hc
  have h := smallCount_gt_one_of_exceptional Y hρ c hc.1 hc.2.1 hc.2.2
  omega

theorem residue_isAddPGroup (p : ℕ) [Fact p.Prime] : IsAddPGroup p (ZMod p) := by
  apply IsAddPGroup.of_card (n := 1)
  simp [Nat.card_eq_fintype_card]

theorem residueTuple_isAddPGroup (p k : ℕ) [Fact p.Prime] :
    IsAddPGroup p (Fin k → ZMod p) := by
  apply IsAddPGroup.of_card (n := k)
  simp [Nat.card_fun,Nat.card_eq_fintype_card]

theorem homCount_le_residue_pow (Y : Set (Triangle (n+1)))
    [Finite (FirstHomology Y)] (hG : IsAddPGroup p G) {d : ℕ}
    (hd : Nat.card G=p^d) :
    Nat.card (FirstHomology Y →+ G) ≤ (residueCount Y p)^d := by
  rw [PrimaryComponent.card_hom hG]
  have hh := card_hom_le_residue_card_pow (PrimaryPart (FirstHomology Y) p) G
    (PrimaryComponent.isAddPGroup _ p) hd
  rw [← PrimaryComponent.card_hom (H := FirstHomology Y) (residue_isAddPGroup p)] at hh
  exact hh

theorem exceptionalCount_le_indicator (Y : Set (Triangle (n+1)))
    [Finite (FirstHomology Y)] (hG : IsAddPGroup p G) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {d : ℕ} (hd : Nat.card G=p^d) :
    exceptionalCount Y p ρ G ≤
      if 1 < smallCount (G := ZMod p) Y (ρ*((n+1 : ℕ) : ℝ)^2)
      then (residueCount Y p)^d else 0 := by
  split_ifs with h
  · exact (count_le_hom Y _).trans (homCount_le_residue_pow Y hG hd)
  · rw [exceptionalCount_eq_zero_of_smallCount_le_one Y hρ (Nat.le_of_not_gt h)]

end Hypertrees.CochainRealized
