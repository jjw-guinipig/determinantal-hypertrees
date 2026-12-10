import Hypertrees.SpanningTreeExchange

/-!
# Two exchanges and the weak spanning-tree leaf bound

The vertices of degree two whose tree-neighbors also have degree two inject
into the leaf set of a maximum-leaf spanning tree. The injection is enforced
by actual edge exchanges. This is the combinatorial ingredient for a weaker
linear leaf bound than the sharp bound cited in the manuscript.
-/

open scoped BigOperators Classical
open SimpleGraph

noncomputable section

namespace Hypertrees.SpanningTreeExchange

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- A parent edge points one step toward the chosen root and may be exchanged
for a direct edge to that root. -/
theorem exists_parent {T : SimpleGraph V} (hT : T.IsTree) (root : V) {u : V}
    (hur : u ≠ root) :
    ∃ w, T.Adj u w ∧ T.dist root u = T.dist root w + 1 ∧
      (T.deleteEdges {s(u,w)}).Reachable w root := by
  obtain ⟨p,hp,hplen⟩ := hT.connected.exists_path_of_dist u root
  cases p with
  | nil => exact (hur rfl).elim
  | @cons u w root huw p =>
    have hdist := T.dist_le p
    have hdiff := hT.dist_eq_dist_add_one_of_adj root huw
    rw [SimpleGraph.dist_comm] at hdist
    rw [SimpleGraph.Walk.length_cons,SimpleGraph.dist_comm] at hplen
    refine ⟨w,huw,by omega,?_⟩
    exact SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr
      ⟨p,(SimpleGraph.Walk.isTrail_cons huw p).mp hp.isTrail |>.2⟩

theorem other_neighbor_at_degree_two {T : SimpleGraph V} {w u z v : V}
    (hw : T.degree w = 2) (hwu : T.Adj w u) (hwz : T.Adj w z)
    (huz : u ≠ z) (hwv : T.Adj w v) (hvu : v ≠ u) : v = z := by
  by_contra hvz
  have hs : ({u,z,v} : Finset V) ⊆ T.neighborFinset w := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simpa using hwu
    · simpa using hwz
    · simpa using hwv
  have hcard := Finset.card_le_card hs
  rw [SimpleGraph.card_neighborFinset_eq_degree,hw] at hcard
  simp [huz,Ne.symm hvu,Ne.symm hvz] at hcard

/-- A degree-two parent has no other neighbor at the same or a greater depth
than its child. -/
theorem not_adj_parent_of_depth_le {T : SimpleGraph V} (hT : T.IsTree)
    {root u w v : V} (huw : T.Adj u w) (hw : T.degree w = 2)
    (hwr : w ≠ root) (hparent : T.dist root u = T.dist root w + 1)
    (huv : u ≠ v) (hdepth : T.dist root u ≤ T.dist root v) : ¬T.Adj v w := by
  intro hvw
  obtain ⟨z,hwz,hz,_⟩ := exists_parent hT root hwr
  have huz : u ≠ z := by intro h; subst z; omega
  have hvz := other_neighbor_at_degree_two hw huw.symm hwz huz hvw.symm huv.symm
  subst v
  omega

/-- Exchanging a leaf for the parent of an interior degree-two vertex
preserves exactly the number of leaves. -/
theorem leaves_card_exchange_leaf {T : SimpleGraph V} {u w root : V}
    (huw : T.Adj u w) (hur : u ≠ root) (hwr : w ≠ root)
    (hnur : ¬T.Adj u root) (hu : T.degree u = 2) (hw : T.degree w = 2)
    (hr : T.degree root = 1) :
    (leaves (exchange T u w root)).card = (leaves T).card := by
  have hdu := degree_exchange_left huw hur hnur
  have hdw := degree_exchange_removed huw hwr
  have hdr := degree_exchange_added hur.symm hwr.symm hnur
  have hset : leaves (exchange T u w root) = insert w ((leaves T).erase root) := by
    ext x
    by_cases hxu : x = u
    · subst x
      simp [hdu,hu,huw.ne,hur]
    by_cases hxw : x = w
    · subst x
      have : (exchange T u w root).degree w = 1 := by omega
      simp [this]
    by_cases hxr : x = root
    · subst x
      simp [hdr,hr,Ne.symm hwr]
    simp [hxw,hxr,degree_exchange_other hxu hxw hxr]
  rw [hset,Finset.card_insert_of_notMem]
  · exact Finset.card_erase_add_one ((mem_leaves T root).mpr hr)
  · simp [hw]

theorem interior_neighbors_leaf_eq_of_depth_le {G T : SimpleGraph V}
    (hmax : MaximumLeafTree G T) {root u v : V}
    (hr : T.degree root = 1) (hu : InteriorTwo T u) (hv : InteriorTwo T v)
    (hurG : G.Adj u root) (hvrG : G.Adj v root)
    (hdepth : T.dist root u ≤ T.dist root v) : u = v := by
  by_contra huv
  have hdu := hu.1
  have hdv := hv.1
  have hnur : ¬T.Adj u root := by intro h; have := hu.2 root h; omega
  have hnvr : ¬T.Adj v root := by intro h; have := hv.2 root h; omega
  obtain ⟨w,huw,hparent,hfar⟩ := exists_parent hmax.2.1 root hurG.ne
  have hdw := hu.2 w huw
  have hwr : w ≠ root := by intro h; subst w; omega
  have hvw : v ≠ w := by intro h; subst v; omega
  have hnvw := not_adj_parent_of_depth_le hmax.2.1 huw hdw hwr hparent huv hdepth
  let T' := exchange T u w root
  have hT' : T'.IsTree := exchange_isTree hmax.2.1 huw hurG.ne hfar
  have hle : T' ≤ G := exchange_le hmax.1 hurG
  have hcard : (leaves T').card = (leaves T).card :=
    leaves_card_exchange_leaf huw hurG.ne hwr hnur hdu hdw hr
  have hmax' : MaximumLeafTree G T' := by
    refine ⟨hle,hT',?_⟩
    intro U hUG hU
    rw [hcard]
    exact hmax.2.2 U hUG hU
  have hv' : InteriorTwo T' v := by
    refine ⟨(degree_exchange_other (Ne.symm huv) hvw hvrG.ne).trans hdv,?_⟩
    intro x hvx
    have hvxT : T.Adj v x := by
      have hmem : x ∈ T'.neighborFinset v := (T'.mem_neighborFinset v x).mpr hvx
      rw [neighborFinset_exchange_other (Ne.symm huv) hvw hvrG.ne] at hmem
      exact (T.mem_neighborFinset v x).mp hmem
    have hdx := hv.2 x hvxT
    by_cases hxu : x = u
    · subst x
      exact (degree_exchange_left huw hurG.ne hnur).trans hdu
    have hxw : x ≠ w := by intro h; subst x; exact hnvw hvxT
    have hxr : x ≠ root := by intro h; subst x; omega
    exact (degree_exchange_other hxu hxw hxr).trans hdx
  have hnvr' : ¬T'.Adj v root := by
    rw [exchange_adj]
    simp [hnvr,Ne.symm huv,hurG.ne.symm,hvrG.ne]
  have hroot := extra_neighbor_of_interiorTwo_is_leaf hmax' hv' hvrG hnvr'
  have hdr := degree_exchange_added hurG.ne.symm hwr.symm hnur
  change T'.degree root = T.degree root + 1 at hdr
  omega

/-- Distinct interior degree-two vertices cannot share an ambient neighbor
that is a leaf of the maximum-leaf tree. -/
theorem interior_neighbors_leaf_unique {G T : SimpleGraph V}
    (hmax : MaximumLeafTree G T) {root u v : V}
    (hr : T.degree root = 1) (hu : InteriorTwo T u) (hv : InteriorTwo T v)
    (hurG : G.Adj u root) (hvrG : G.Adj v root) : u = v := by
  rcases le_total (T.dist root u) (T.dist root v) with h | h
  · exact interior_neighbors_leaf_eq_of_depth_le hmax hr hu hv hurG hvrG h
  · exact (interior_neighbors_leaf_eq_of_depth_le hmax hr hv hu hvrG hurG h).symm

end Hypertrees.SpanningTreeExchange

#print axioms Hypertrees.SpanningTreeExchange.interior_neighbors_leaf_unique
