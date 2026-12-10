import Hypertrees.ConnectedSetCandidates
import Hypertrees.ConnectedSetSplit

/-! # Uniform enumeration of actual connected vertex sets -/

open scoped BigOperators Classical
open SimpleGraph

noncomputable section

namespace Hypertrees.ConnectedSetCounting

variable {V : Type*} [Fintype V]

/-- Every actual connected set has a plane-tree candidate representation. -/
theorem mem_rootedCandidates_of_connected (G : SimpleGraph V) (S : Finset V)
    (r : V) (hr : r ∈ S) (hS : (G.induce (↑S : Set V)).Connected) :
    S ∈ rootedCandidates G (S.card-1) r := by
  generalize hcard : S.card = k
  induction k using Nat.strong_induction_on generalizing S r with
  | ind k ih =>
    have hk : 0 < k := by rw [← hcard]; exact Finset.card_pos.mpr ⟨r,hr⟩
    by_cases hkone : k = 1
    · have hsingle : S = {r} := by
        have hsubset : ({r} : Finset V) ⊆ S := Finset.singleton_subset_iff.mpr hr
        exact (Finset.eq_of_subset_of_card_le hsubset (by simp [hcard,hkone])).symm
      subst S
      simp [hkone]
    · have hlarge : 1 < S.card := by omega
      obtain ⟨a,A,B,hra,haA,hrB,hd,hunion,hA,hB,hAc,hBc⟩ :=
        ConnectedSetSplit.split G S r hr hS hlarge
      have hApos : 0 < A.card := Finset.card_pos.mpr ⟨a,haA⟩
      have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨r,hrB⟩
      have hsum : A.card + B.card = k := by
        rw [← Finset.card_union_of_disjoint hd,hunion,hcard]
      have hAcand := ih A.card (by omega) A a haA hA rfl
      have hBcand := ih B.card (by omega) B r hrB hB rfl
      have hkform : k-1 = (k-2)+1 := by omega
      rw [hkform,mem_rootedCandidates_succ]
      exact ⟨A.card-1,B.card-1,by omega,a,hra,A,hAcand,B,hBcand,hunion⟩

def allCandidates (G : SimpleGraph V) (m : ℕ) : Finset (Finset V) :=
  Finset.univ.biUnion (fun r => rootedCandidates G m r)

theorem card_allCandidates_le (G : SimpleGraph V) (D : ℕ)
    (hdeg : ∀ v, G.degree v ≤ D) (m : ℕ) :
    (allCandidates G m).card ≤ Fintype.card V * (4*D)^m := by
  calc
    _ ≤ ∑ r : V, (rootedCandidates G m r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r : V, (4*D)^m :=
      Finset.sum_le_sum (fun r _ => card_rootedCandidates_le_pow G D hdeg m r)
    _ = _ := by simp

def connectedSets (G : SimpleGraph V) (k : ℕ) : Finset (Finset V) :=
  Finset.univ.filter (fun S => S.card = k ∧ (G.induce (↑S : Set V)).Connected)

@[simp] theorem mem_connectedSets (G : SimpleGraph V) (k : ℕ) (S : Finset V) :
    S ∈ connectedSets G k ↔ S.card = k ∧ (G.induce (↑S : Set V)).Connected := by
  simp [connectedSets]

theorem connectedSets_subset_allCandidates (G : SimpleGraph V) (k : ℕ) :
    connectedSets G k ⊆ allCandidates G (k-1) := by
  intro S hS
  obtain ⟨hcard,hconn⟩ := (mem_connectedSets G k S).mp hS
  obtain ⟨r⟩ := hconn.nonempty
  apply Finset.mem_biUnion.mpr
  refine ⟨r.val,Finset.mem_univ _,?_⟩
  rw [← hcard]
  exact mem_rootedCandidates_of_connected G S r.val r.property hconn

/-- The standard connected-set bound, proved for actual induced subgraphs. -/
theorem card_connectedSets_le (G : SimpleGraph V) (D : ℕ)
    (hdeg : ∀ v, G.degree v ≤ D) (k : ℕ) :
    (connectedSets G k).card ≤ Fintype.card V * (4*D)^(k-1) :=
  (Finset.card_le_card (connectedSets_subset_allCandidates G k)).trans
    (card_allCandidates_le G D hdeg (k-1))

end Hypertrees.ConnectedSetCounting

#print axioms Hypertrees.ConnectedSetCounting.card_connectedSets_le
