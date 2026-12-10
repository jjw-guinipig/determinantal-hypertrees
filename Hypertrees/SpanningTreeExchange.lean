import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Concrete edge exchanges in spanning trees

The intended weak leaf estimate uses a maximum-leaf spanning tree. An interior
degree-two vertex (both of its tree-neighbors also have degree two) cannot have
a non-tree edge to a nonleaf: insert the edge and remove the first tree edge
on the path to its other endpoint. This creates one leaf and loses none.

For the later two-exchange argument, root at a leaf `l` and choose the nearer
of two such vertices adjacent to `l` in the ambient graph. Exchanging the
edge to its parent for the edge to `l` swaps one leaf for another. The second
vertex remains an interior degree-two vertex, and `l` is now a nonleaf. The
first exchange argument then gives a contradiction. Together with the tree
degree sum, this yields a weaker linear leaf bound sufficient for coefficient
enumeration; that final bound is not asserted until these steps are proved.
-/

open scoped Classical
open SimpleGraph

noncomputable section

namespace Hypertrees.SpanningTreeExchange

variable {V : Type*} [Fintype V]

/-- Remove `uw` and add `uv`. -/
def exchange (T : SimpleGraph V) (u w v : V) : SimpleGraph V :=
  T.deleteEdges {s(u,w)} ⊔ SimpleGraph.edge u v

omit [Fintype V] in
theorem exchange_adj (T : SimpleGraph V) (u w v a b : V) :
    (exchange T u w v).Adj a b ↔
      (T.Adj a b ∧ s(a,b) ≠ s(u,w)) ∨
        ((a = u ∧ b = v ∨ a = v ∧ b = u) ∧ a ≠ b) := by
  simp [exchange,SimpleGraph.sup_adj,SimpleGraph.deleteEdges_adj,SimpleGraph.edge_adj]

omit [Fintype V] in
theorem exchange_le {G T : SimpleGraph V} (hTG : T ≤ G) {u w v : V}
    (huv : G.Adj u v) : exchange T u w v ≤ G := by
  apply sup_le
  · exact le_trans (T.deleteEdges_le _) hTG
  · exact (SimpleGraph.edge_le_iff (G := G)).mpr (Or.inr huv)

omit [Fintype V] in
/-- If the new endpoint is on the far side of the deleted tree edge, the exchange is connected. -/
theorem exchange_connected {T : SimpleGraph V} (hT : T.Connected) {u w v : V}
    (huv : u ≠ v) (hfar : (T.deleteEdges {s(u,w)}).Reachable w v) :
    (exchange T u w v).Connected := by
  have hnew : (exchange T u w v).Reachable u v :=
    (show (exchange T u w v).Adj u v from
      (exchange_adj T u w v u v).mpr (Or.inr ⟨Or.inl ⟨rfl,rfl⟩,huv⟩)).reachable
  have hold : (T.deleteEdges {s(u,w)}).Reachable w v →
      (exchange T u w v).Reachable w v := fun h => h.mono le_sup_left
  have hremoved : (exchange T u w v).Reachable u w := hnew.trans (hold hfar).symm
  have hstep : ∀ a b : V, T.Adj a b → (exchange T u w v).Reachable a b := by
    intro a b hab
    by_cases he : s(a,b) = s(u,w)
    · have he' : (a = u ∧ b = w) ∨ (a = w ∧ b = u) := by simpa using he
      rcases he' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hremoved
      · exact hremoved.symm
    · exact ((exchange_adj T u w v a b).mpr (Or.inl ⟨hab,he⟩)).reachable
  refine {preconnected := ?_,nonempty := hT.nonempty}
  intro a b
  obtain ⟨p⟩ := hT.preconnected a b
  induction p with
  | nil => exact .rfl
  | @cons a b c hab p ih => exact (hstep a b hab).trans ih

omit [Fintype V] in
/-- The same concrete exchange preserves the tree property. -/
theorem exchange_isTree {T : SimpleGraph V} (hT : T.IsTree) {u w v : V}
    (huw : T.Adj u w) (huv : u ≠ v)
    (hfar : (T.deleteEdges {s(u,w)}).Reachable w v) :
    (exchange T u w v).IsTree := by
  have hbridge : T.IsBridge s(u,w) :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) huw
  have hnot : ¬ (T.deleteEdges {s(u,w)}).Reachable u v := by
    intro h
    exact (SimpleGraph.isBridge_iff.mp hbridge) (h.trans hfar.symm)
  refine ⟨exchange_connected hT.connected huv hfar,?_⟩
  exact (hT.isAcyclic.anti (T.deleteEdges_le _)).sup_edge_of_not_reachable hnot

theorem neighborFinset_exchange_left {T : SimpleGraph V} {u w v : V}
    (huw : T.Adj u w) (huv : u ≠ v) :
    (exchange T u w v).neighborFinset u = insert v ((T.neighborFinset u).erase w) := by
  ext x
  simp only [SimpleGraph.mem_neighborFinset,exchange_adj,Finset.mem_insert,Finset.mem_erase]
  have huwn : u ≠ w := huw.ne
  constructor
  · rintro (⟨hx,hneq⟩ | ⟨hx,hux⟩)
    · right
      refine ⟨?_,hx⟩
      intro heq
      subst x
      exact hneq rfl
    · rcases hx with ⟨_,rfl⟩ | ⟨h, _⟩
      · exact Or.inl rfl
      · exact (huv h).elim
  · rintro (rfl | ⟨hxw,hx⟩)
    · simp [huv]
    · left
      refine ⟨hx,?_⟩
      intro heq
      have : x = w := by simpa [huwn] using heq
      exact hxw this

theorem neighborFinset_exchange_removed {T : SimpleGraph V} {u w v : V}
    (huw : T.Adj u w) (hwv : w ≠ v) :
    (exchange T u w v).neighborFinset w = (T.neighborFinset w).erase u := by
  ext x
  simp only [SimpleGraph.mem_neighborFinset,exchange_adj,Finset.mem_erase]
  have hwu : w ≠ u := huw.ne.symm
  constructor
  · rintro (⟨hx,hneq⟩ | ⟨hx,_⟩)
    · refine ⟨?_,hx⟩
      intro heq
      subst x
      exact hneq Sym2.eq_swap
    · rcases hx with ⟨h,_⟩ | ⟨h,_⟩
      · exact (hwu h).elim
      · exact (hwv h).elim
  · rintro ⟨hxu,hx⟩
    left
    refine ⟨hx,?_⟩
    intro heq
    have : x = u := by simpa [hwu] using heq
    exact hxu this

theorem neighborFinset_exchange_added {T : SimpleGraph V} {u w v : V}
    (hvu : v ≠ u) (hvw : v ≠ w) :
    (exchange T u w v).neighborFinset v = insert u (T.neighborFinset v) := by
  ext x
  simp only [SimpleGraph.mem_neighborFinset,exchange_adj,Finset.mem_insert]
  have hneq (x : V) : s(v,x) ≠ s(u,w) := by simp [hvu,hvw]
  by_cases hx : x = u <;> simp [hneq,hvu,hx]

theorem neighborFinset_exchange_other {T : SimpleGraph V} {u w v x : V}
    (hxu : x ≠ u) (hxw : x ≠ w) (hxv : x ≠ v) :
    (exchange T u w v).neighborFinset x = T.neighborFinset x := by
  ext y
  simp only [SimpleGraph.mem_neighborFinset,exchange_adj]
  have hneq (y : V) : s(x,y) ≠ s(u,w) := by simp [hxu,hxw]
  simp [hneq,hxu,hxv]

theorem degree_exchange_removed {T : SimpleGraph V} {u w v : V}
    (huw : T.Adj u w) (hwv : w ≠ v) :
    (exchange T u w v).degree w + 1 = T.degree w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,neighborFinset_exchange_removed huw hwv]
  exact Finset.card_erase_add_one ((T.mem_neighborFinset w u).mpr huw.symm)

theorem degree_exchange_other {T : SimpleGraph V} {u w v x : V}
    (hxu : x ≠ u) (hxw : x ≠ w) (hxv : x ≠ v) :
    (exchange T u w v).degree x = T.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,neighborFinset_exchange_other hxu hxw hxv,
    SimpleGraph.card_neighborFinset_eq_degree]

theorem degree_exchange_left {T : SimpleGraph V} {u w v : V}
    (huw : T.Adj u w) (huv : u ≠ v) (hnuv : ¬T.Adj u v) :
    (exchange T u w v).degree u = T.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,neighborFinset_exchange_left huw huv]
  have hv : v ∉ (T.neighborFinset u).erase w := by simp [hnuv]
  rw [Finset.card_insert_of_notMem hv]
  exact Finset.card_erase_add_one ((T.mem_neighborFinset u w).mpr huw)

theorem degree_exchange_added {T : SimpleGraph V} {u w v : V}
    (hvu : v ≠ u) (hvw : v ≠ w) (hnuv : ¬T.Adj u v) :
    (exchange T u w v).degree v = T.degree v + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,neighborFinset_exchange_added hvu hvw]
  have hu : u ∉ T.neighborFinset v := by simpa [SimpleGraph.adj_comm] using hnuv
  rw [Finset.card_insert_of_notMem hu,SimpleGraph.card_neighborFinset_eq_degree]

omit [Fintype V] in
/-- The first edge on a simple path leaves its remaining endpoint on the far side. -/
theorem exists_first_edge_toward {T : SimpleGraph V} (hT : T.Connected) {u v : V}
    (huv : u ≠ v) :
    ∃ w, T.Adj u w ∧ (T.deleteEdges {s(u,w)}).Reachable w v := by
  obtain ⟨p,hp⟩ := hT.exists_isPath u v
  cases p with
  | nil => exact (huv rfl).elim
  | @cons u w v huw p =>
    refine ⟨w,huw,?_⟩
    exact SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr
      ⟨p,(SimpleGraph.Walk.isTrail_cons huw p).mp hp.isTrail |>.2⟩

/-- Vertices of degree one in a finite graph. -/
def leaves (T : SimpleGraph V) : Finset V := Finset.univ.filter fun v => T.degree v = 1

@[simp] theorem mem_leaves (T : SimpleGraph V) (v : V) :
    v ∈ leaves T ↔ T.degree v = 1 := by simp [leaves]

/-- A spanning tree maximizing the actual number of degree-one vertices. -/
def MaximumLeafTree (G T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsTree ∧ ∀ T' : SimpleGraph V, T' ≤ G → T'.IsTree →
    (leaves T').card ≤ (leaves T).card

theorem exists_maximumLeafTree {G : SimpleGraph V} (hG : G.Connected) :
    ∃ T, MaximumLeafTree G T := by
  let F : Finset (SimpleGraph V) := Finset.univ.filter fun T => T ≤ G ∧ T.IsTree
  obtain ⟨T,hTG,hT⟩ := hG.exists_isTree_le
  have hF : F.Nonempty := ⟨T,by simp [F,hTG,hT]⟩
  obtain ⟨T,hT,hmax⟩ := F.exists_max_image (fun T => (leaves T).card) hF
  refine ⟨T,?_,?_,?_⟩
  · exact (Finset.mem_filter.mp hT).2.1
  · exact (Finset.mem_filter.mp hT).2.2
  · intro T' hle htree
    exact hmax T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hle,htree⟩)

/-- A degree-two vertex whose two tree-neighbors also have degree two. -/
def InteriorTwo (T : SimpleGraph V) (u : V) : Prop :=
  T.degree u = 2 ∧ ∀ w, T.Adj u w → T.degree w = 2

/-- The single-exchange obstruction in a maximum-leaf spanning tree. -/
theorem extra_neighbor_of_interiorTwo_is_leaf {G T : SimpleGraph V}
    (hmax : MaximumLeafTree G T) {u v : V} (hu : InteriorTwo T u)
    (huv : G.Adj u v) (hnuv : ¬ T.Adj u v) : T.degree v = 1 := by
  by_contra hv
  obtain ⟨w,huw,hfar⟩ := exists_first_edge_toward hmax.2.1.connected huv.ne
  have hwv : w ≠ v := fun h => hnuv (h ▸ huw)
  have hw : T.degree w = 2 := hu.2 w huw
  have hudeg : T.degree u = 2 := hu.1
  let T' := exchange T u w v
  have hT' : T'.IsTree := exchange_isTree hmax.2.1 huw huv.ne hfar
  have hle : T' ≤ G := exchange_le hmax.1 huv
  have hw' : T'.degree w = 1 := by
    have h := degree_exchange_removed huw hwv
    change T'.degree w + 1 = T.degree w at h
    omega
  have hsub : leaves T ⊆ leaves T' := by
    intro x hx
    have hx' := (mem_leaves T x).mp hx
    have hxu : x ≠ u := by intro h; subst x; omega
    have hxw : x ≠ w := by intro h; subst x; omega
    have hxv : x ≠ v := by intro h; subst x; exact hv hx'
    apply (mem_leaves T' x).mpr
    exact (degree_exchange_other hxu hxw hxv).trans hx'
  have hstrict : leaves T ⊂ leaves T' := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub,?_⟩
    intro heq
    have hwm : w ∈ leaves T' := (mem_leaves T' w).mpr hw'
    rw [← heq] at hwm
    have := (mem_leaves T w).mp hwm
    omega
  exact (not_lt_of_ge (hmax.2.2 T' hle hT')) (Finset.card_lt_card hstrict)

end Hypertrees.SpanningTreeExchange

#print axioms Hypertrees.SpanningTreeExchange.exchange_isTree
#print axioms Hypertrees.SpanningTreeExchange.extra_neighbor_of_interiorTwo_is_leaf
