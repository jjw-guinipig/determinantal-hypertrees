import Hypertrees.SpanningTreeExchange
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Splitting a rooted connected vertex set

Deleting a root-incident edge of a spanning tree splits a nontrivial connected
set into two smaller connected sets. This is the concrete decomposition used
in the Catalan recurrence for connected-set enumeration.
-/

open scoped Classical
open SimpleGraph
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.ConnectedSetSplit

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem connected_reachable_filter (H : SimpleGraph V) (r : V) :
    (H.induce (↑(Finset.univ.filter (H.Reachable r)) : Set V)).Connected := by
  have heq : (↑(Finset.univ.filter (H.Reachable r)) : Set V) =
      (H.connectedComponentMk r).supp := by
    ext v
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact SimpleGraph.reachable_comm
  rw [heq]
  exact (H.connectedComponentMk r).connected_toSimpleGraph

omit [Fintype V] [DecidableEq V] in
/-- The two sides of a deleted tree edge exhaust the vertex set. -/
theorem reachable_either_of_delete_edge {T : SimpleGraph V} (hT : T.Connected)
    (r a : V) (v : V) :
    (T.deleteEdges {s(r,a)}).Reachable r v ∨ (T.deleteEdges {s(r,a)}).Reachable a v := by
  let H := T.deleteEdges {s(r,a)}
  let P := fun v => H.Reachable r v ∨ H.Reachable a v
  have hstep (u v : V) (huv : T.Adj u v) : P u → P v := by
    intro hu
    by_cases he : s(u,v) = s(r,a)
    · have hh : (u = r ∧ v = a) ∨ (u = a ∧ v = r) := by simpa using he
      rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr .rfl
      · exact Or.inl .rfl
    · have hh : H.Adj u v := by simpa only [H, deleteEdges_adj, Set.mem_singleton_iff] using ⟨huv,he⟩
      exact hu.elim (fun h => Or.inl (h.trans hh.reachable))
        (fun h => Or.inr (h.trans hh.reachable))
  have hwalk {u v : V} (p : T.Walk u v) : P u → P v := by
    induction p with
    | nil => exact id
    | @cons u w v huw p ih => exact fun hu => ih (hstep u w huw hu)
  obtain ⟨p⟩ := hT.preconnected r v
  exact hwalk p (Or.inl .rfl)

/-- A connected finite graph has a split across a root-incident tree edge. -/
theorem split_univ (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hcard : 1 < Fintype.card V) :
    ∃ (a : V) (A B : Finset V), G.Adj r a ∧ a ∈ A ∧ r ∈ B ∧
      Disjoint A B ∧ A ∪ B = Finset.univ ∧
      (G.induce (A : Set V)).Connected ∧ (G.induce (B : Set V)).Connected ∧
      A.card < Fintype.card V ∧ B.card < Fintype.card V := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨T,hTG,hT⟩ := hG.exists_isTree_le
  obtain ⟨v,hvr⟩ := exists_ne r
  obtain ⟨a,hra,_⟩ := SpanningTreeExchange.exists_first_edge_toward hT.connected hvr.symm
  let H := T.deleteEdges {s(r,a)}
  let A := Finset.univ.filter (H.Reachable a)
  let B := Finset.univ.filter (H.Reachable r)
  have hnot : ¬H.Reachable r a :=
    SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hra)
  have ha : a ∈ A := by simp only [A,Finset.mem_filter,Finset.mem_univ,true_and]; exact .rfl
  have hr : r ∈ B := by simp only [B,Finset.mem_filter,Finset.mem_univ,true_and]; exact .rfl
  have hra' : r ∉ A := by
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and]
    exact fun h => hnot h.symm
  have hab' : a ∉ B := by simpa only [B,Finset.mem_filter,Finset.mem_univ,true_and] using hnot
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    exact hnot ((Finset.mem_filter.mp hxB).2.trans (Finset.mem_filter.mp hxA).2.symm)
  have hu : A ∪ B = Finset.univ := by
    ext x
    simp only [Finset.mem_union,Finset.mem_univ,iff_true]
    have h := reachable_either_of_delete_edge hT.connected r a x
    simpa only [A,B,H,Finset.mem_filter,Finset.mem_univ,true_and,or_comm] using h
  have hHG : H ≤ G := (T.deleteEdges_le _).trans hTG
  have hA : (G.induce (A : Set V)).Connected :=
    (connected_reachable_filter H a).mono (fun _ _ h => hHG h)
  have hB : (G.induce (B : Set V)).Connected :=
    (connected_reachable_filter H r).mono (fun _ _ h => hHG h)
  have hAc : A.card < Fintype.card V := by
    have hs : A ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _,fun h => hra' (h.symm ▸ Finset.mem_univ r)⟩
    simpa only [Finset.card_univ] using Finset.card_lt_card hs
  have hBc : B.card < Fintype.card V := by
    have hs : B ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _,fun h => hab' (h.symm ▸ Finset.mem_univ a)⟩
    simpa only [Finset.card_univ] using Finset.card_lt_card hs
  exact ⟨a,A,B,hTG hra,ha,hr,hd,hu,hA,hB,hAc,hBc⟩

omit [Fintype V] in
/-- Induced connectivity transfers back from a subset's vertex subtype. -/
theorem connected_image (G : SimpleGraph V) (S : Finset V) (A : Finset S)
    (hA : ((G.induce (S : Set V)).induce (A : Set S)).Connected) :
    (G.induce (↑(A.image Subtype.val) : Set V)).Connected := by
  let φ : ((G.induce (S : Set V)).induce (A : Set S)) →g
      (G.induce (↑(A.image Subtype.val) : Set V)) := {
    toFun := fun x => ⟨x.val.val, Finset.mem_image.mpr ⟨x.val,x.property,rfl⟩⟩
    map_rel' := fun h => h
  }
  have hsur : Function.Surjective φ := by
    rintro ⟨x,hx⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨a,ha⟩,rfl⟩
  exact hA.map φ hsur

omit [Fintype V] in
/-- Every rooted connected vertex set of size greater than one splits into
smaller connected sets joined by an edge incident to the root. -/
theorem split (G : SimpleGraph V) (S : Finset V) (r : V) (hr : r ∈ S)
    (hS : (G.induce (S : Set V)).Connected) (hcard : 1 < S.card) :
    ∃ (a : V) (A B : Finset V), G.Adj r a ∧ a ∈ A ∧ r ∈ B ∧
      Disjoint A B ∧ A ∪ B = S ∧
      (G.induce (A : Set V)).Connected ∧ (G.induce (B : Set V)).Connected ∧
      A.card < S.card ∧ B.card < S.card := by
  let H : SimpleGraph S := G.induce (S : Set V)
  obtain ⟨a,A,B,hadj,ha,hrB,hd,hu,hA,hB,hAc,hBc⟩ :=
    split_univ (V := S) H (show H.Connected from hS) ⟨r,hr⟩
      (by simpa only [Fintype.card_coe] using hcard)
  let A' := A.image Subtype.val
  let B' := B.image Subtype.val
  have hd' : Disjoint A' B' := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    obtain ⟨a,ha,heqa⟩ := Finset.mem_image.mp hxA
    obtain ⟨b,hb,heqb⟩ := Finset.mem_image.mp hxB
    have heq : a = b := Subtype.ext (heqa.trans heqb.symm)
    subst b
    exact Finset.disjoint_left.mp hd ha hb
  have hu' : A' ∪ B' = S := by
    change A.image Subtype.val ∪ B.image Subtype.val = S
    rw [← Finset.image_union]
    have h := congrArg (fun C : Finset S => C.image Subtype.val) hu
    simpa using h
  have hAc' : A'.card = A.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hBc' : B'.card = B.card := Finset.card_image_of_injective _ Subtype.val_injective
  refine ⟨a.val,A',B',hadj,Finset.mem_image.mpr ⟨a,ha,rfl⟩,
    Finset.mem_image.mpr ⟨⟨r,hr⟩,hrB,rfl⟩,hd',hu',connected_image G S A hA,
    connected_image G S B hB,?_,?_⟩
  · simpa only [hAc',Fintype.card_coe] using hAc
  · simpa only [hBc',Fintype.card_coe] using hBc

end Hypertrees.ConnectedSetSplit
