import Hypertrees.CochainRealizedCounts

/-! Actual small cochain tuples, with the zero class counted exactly once. -/

open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

namespace Hypertrees.CochainRealized

open CochainClass

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

theorem descends_zero (Y : Set (Triangle (n+1))) :
    Descends Y (mk (0 : Cochain (n+1) G)) := by
  rw [← homClass_zero Y]
  exact homClass_descends Y 0

def smallCount (Y : Set (Triangle (n+1))) (a : ℝ) : ℕ :=
  count (G := G) Y (fun c => (minSupport c : ℝ) ≤ a)

def positiveSmallCount (Y : Set (Triangle (n+1))) (a : ℝ) : ℕ :=
  count (G := G) Y (fun c => 0 < minSupport c ∧ (minSupport c : ℝ) ≤ a)

theorem smallCount_eq_one_add (Y : Set (Triangle (n+1))) {a : ℝ} (ha : 0 ≤ a) :
    smallCount (G := G) Y a=1+positiveSmallCount (G := G) Y a := by
  let z : CochainClass (n+1) G := mk 0
  have hz : minSupport z=0 := Cochain.minSupport_zero
  have hf : (Finset.univ.filter fun c : CochainClass (n+1) G =>
      Descends Y c ∧ (minSupport c : ℝ) ≤ a) =
      insert z (Finset.univ.filter fun c : CochainClass (n+1) G =>
        Descends Y c ∧ 0 < minSupport c ∧ (minSupport c : ℝ) ≤ a) := by
    ext c
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    by_cases hc : c=z
    · subst c
      have hd : Descends Y z := descends_zero Y
      simp [hz,hd,ha]
    · have hp : 0 < minSupport c := by
        apply Nat.pos_of_ne_zero
        exact mt (minSupport_eq_zero_iff c).mp hc
      simp [hc,hp]
  have hzn : z ∉ Finset.univ.filter (fun c : CochainClass (n+1) G =>
      Descends Y c ∧ 0 < minSupport c ∧ (minSupport c : ℝ) ≤ a) := by simp [hz]
  unfold smallCount positiveSmallCount count
  rw [hf,Finset.card_insert_of_notMem hzn,Nat.add_comm]
  apply congrArg (fun s : Finset (CochainClass (n+1) G) => 1+s.card)
  ext c
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

theorem one_le_smallCount (Y : Set (Triangle (n+1))) {a : ℝ} (ha : 0 ≤ a) :
    1 ≤ smallCount (G := G) Y a := by
  rw [smallCount_eq_one_add Y ha]
  omega

theorem small_tuple_count_le (Y : Set (Triangle (n+1))) (a : ℝ) (k : ℕ) :
    (smallCount (G := G) Y a)^k ≤
      smallCount (G := Fin k → G) Y (k*a) := by
  let S := {c : CochainClass (n+1) G // Descends Y c ∧ (minSupport c : ℝ) ≤ a}
  let U := {c : CochainClass (n+1) (Fin k → G) //
    Descends Y c ∧ (minSupport c : ℝ) ≤ k*a}
  let enc : (Fin k → S) → U := fun f =>
    ⟨combine (fun i => (f i).val),
      (descends_combine_iff Y _).mpr (fun i => (f i).property.1),by
      have h : (minSupport (combine (fun i => (f i).val)) : ℝ) ≤
          ∑ i, (minSupport (f i).val : ℝ) := by
        exact_mod_cast minSupport_combine_le (fun i => (f i).val)
      calc
        _ ≤ ∑ i, (minSupport (f i).val : ℝ) := h
        _ ≤ ∑ _ : Fin k, a := Finset.sum_le_sum fun i _ => (f i).property.2
        _ = _ := by simp⟩
  have hinj : Function.Injective enc := by
    intro f g h
    have hv := congrArg Subtype.val h
    have ht := (combineEquiv (n := n) (G := G) (Fin k)).injective hv
    funext i
    exact Subtype.ext (congrFun ht i)
  have hcard := Nat.card_le_card_of_injective enc hinj
  change Nat.card (Fin k → S) ≤ Nat.card U at hcard
  rw [Nat.card_fun,Nat.card_fin] at hcard
  simpa only [S,U,← count_eq_card,smallCount] using hcard

end Hypertrees.CochainRealized
