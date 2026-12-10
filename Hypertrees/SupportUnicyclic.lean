import Hypertrees.SupportSplitCounting
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! A connected graph with at most as many edges as vertices has at most
one triangle. The proof deletes two distinct cycle edges and uses the
elementary connected-graph edge bound. -/

open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace Hypertrees.SupportUnicyclic

open SimpleGraph

variable {V : Type*} [Fintype V] {S : SimpleGraph V}

theorem not_bridge_of_triangle {a b c : V}
    (hab : S.Adj a b) (hac : S.Adj a c) (hbc : S.Adj b c) :
    ¬ S.IsBridge s(a,b) := by
  rw [SimpleGraph.isBridge_iff]
  intro h
  apply h
  have h1 : (S.deleteEdges {s(a,b)}).Adj a c := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hac,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    aesop
  have h2 : (S.deleteEdges {s(a,b)}).Adj c b := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hbc.symm,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    aesop
  exact h1.reachable.trans h2.reachable

theorem triangle_at_vertex {t : Finset V} (ht : S.IsNClique 3 t)
    {a : V} (ha : a ∈ t) :
    ∃ b c, S.Adj a b ∧ S.Adj a c ∧ S.Adj b c := by
  have hc : (t.erase a).card=2 := by
    rw [Finset.card_erase_of_mem ha,ht.card_eq]
  obtain ⟨b,c,hbc,hset⟩ := Finset.card_eq_two.mp hc
  have hb : b ∈ t.erase a := by rw [hset]; simp
  have hc' : c ∈ t.erase a := by rw [hset]; simp
  obtain ⟨hba,hbt⟩ := Finset.mem_erase.mp hb
  obtain ⟨hca,hct⟩ := Finset.mem_erase.mp hc'
  exact ⟨b,c,ht.isClique ha hbt hba.symm,ht.isClique ha hct hca.symm,
    ht.isClique hbt hct hbc⟩

theorem clique_delete_of_vertex_not_mem {t : Finset V} {a b : V}
    (ht : S.IsNClique 3 t) (ha : a ∉ t) :
    (S.deleteEdges {s(a,b)}).IsNClique 3 t := by
  refine ⟨?_,ht.card_eq⟩
  intro x hx y hy hxy
  apply SimpleGraph.deleteEdges_adj.mpr
  refine ⟨ht.isClique hx hy hxy,?_⟩
  simp only [Set.mem_singleton_iff,Sym2.eq_iff]
  rintro (⟨hxa,_⟩ | ⟨_,hya⟩)
  · exact ha (hxa ▸ hx)
  · exact ha (hya ▸ hy)

theorem delete_card_add_one {a b : V} (hab : S.Adj a b) :
    Nat.card (S.deleteEdges {s(a,b)}).edgeSet+1=Nat.card S.edgeSet := by
  simp only [Nat.card_coe_set_eq,SimpleGraph.edgeSet_deleteEdges]
  have h := Set.ncard_sdiff_add_ncard_of_subset
    (show ({s(a,b)} : Set (Sym2 V)) ⊆ S.edgeSet from Set.singleton_subset_iff.mpr hab)
  simpa using h

theorem card_vertices_add_one_le_edges_of_two_triangles
    (hS : S.Connected) {t u : Finset V} (ht : S.IsNClique 3 t)
    (hu : S.IsNClique 3 u) (htu : t ≠ u) :
    Nat.card V+1 ≤ Nat.card S.edgeSet := by
  have hnot : ¬ t ⊆ u := by
    intro h
    exact htu (Finset.eq_of_subset_of_card_le h (by rw [ht.card_eq,hu.card_eq]))
  obtain ⟨a,hat,hau⟩ := Finset.not_subset.mp hnot
  obtain ⟨b,c,hab,hac,hbc⟩ := triangle_at_vertex ht hat
  let S' := S.deleteEdges {s(a,b)}
  have hS' : S'.Connected :=
    hS.preconnected.connected_deleteEdges_of_not_isBridge
      (not_bridge_of_triangle hab hac hbc)
  have hu' : S'.IsNClique 3 u := clique_delete_of_vertex_not_mem hu hau
  obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := SimpleGraph.is3Clique_iff.mp hu'
  have hS'' := hS'.preconnected.connected_deleteEdges_of_not_isBridge
    (not_bridge_of_triangle hxy hxz hyz)
  have he1 := delete_card_add_one hab
  have he2 := delete_card_add_one hxy
  have hv := hS''.card_vert_le_card_edgeSet_add_one
  change Nat.card S'.edgeSet+1=Nat.card S.edgeSet at he1
  omega

theorem triangle_unique_of_edges_le_vertices (hS : S.Connected)
    (hsize : Nat.card S.edgeSet ≤ Nat.card V)
    {t u : Finset V} (ht : S.IsNClique 3 t) (hu : S.IsNClique 3 u) : t=u := by
  by_contra hne
  have h := card_vertices_add_one_le_edges_of_two_triangles hS ht hu hne
  omega

end Hypertrees.SupportUnicyclic
