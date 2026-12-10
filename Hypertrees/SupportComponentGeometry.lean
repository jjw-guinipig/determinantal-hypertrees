import Hypertrees.SupportComponent

/-! Positive Gram determinant excludes every tree or unicyclic support
component. The actual component restriction is used throughout. -/

open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

namespace Hypertrees.SupportSplit

open SupportGram SparseForestCharge SimpleGraph

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

theorem component_nontrivial_of_edge_card_pos (f : Cochain n G)
    (C : (supportGraph f).ConnectedComponent)
    (hpos : 0 < Nat.card C.toSimpleGraph.edgeSet) : Nontrivial C := by
  obtain ⟨⟨e,he⟩⟩ := Finite.card_pos_iff.mp hpos
  induction e using Sym2.inductionOn with
  | hf i j =>
    change C.toSimpleGraph.Adj i j at he
    exact ⟨i,j,he.ne⟩

theorem component_has_neighbor (f : Cochain n G)
    (C : (supportGraph f).ConnectedComponent)
    (hpos : 0 < Nat.card C.toSimpleGraph.edgeSet)
    {i : Fin n} (hi : i ∈ C) : ∃ j, j ∈ C ∧ f i j ≠ 0 := by
  letI := component_nontrivial_of_edge_card_pos f C hpos
  obtain ⟨j,hj⟩ := C.connected_toSimpleGraph.preconnected.exists_adj_of_nontrivial ⟨i,hi⟩
  exact ⟨j.val,j.property,hj⟩

theorem active_component_iff (f : Cochain n G)
    (C : (supportGraph f).ConnectedComponent)
    (hpos : 0 < Nat.card C.toSimpleGraph.edgeSet) (i : Fin n) :
    i ∈ active (componentCochain f C) ↔ i ∈ C := by
  rw [mem_active]
  constructor
  · rintro ⟨j,hj⟩
    exact ((component_nonzero f C i j).mp hj).1
  · intro hi
    obtain ⟨j,hj,hf⟩ := component_has_neighbor f C hpos hi
    exact ⟨j,(component_nonzero f C i j).mpr ⟨hi,hf⟩⟩

def componentActiveEquiv (f : Cochain n G)
    (C : (supportGraph f).ConnectedComponent)
    (hpos : 0 < Nat.card C.toSimpleGraph.edgeSet) :
    active (componentCochain f C) ≃ C where
  toFun i := ⟨i.val,(active_component_iff f C hpos i.val).mp i.property⟩
  invFun i := ⟨i.val,(active_component_iff f C hpos i.val).mpr i.property⟩

def componentActiveIso (f : Cochain n G)
    (C : (supportGraph f).ConnectedComponent)
    (hpos : 0 < Nat.card C.toSimpleGraph.edgeSet) :
    activeGraph (componentCochain f C) ≃g C.toSimpleGraph where
  toEquiv := componentActiveEquiv f C hpos
  map_rel_iff' := by
    intro i j
    change (f i.val j.val ≠ 0) ↔ (componentCochain f C i.val j.val ≠ 0)
    rw [component_nonzero]
    simp only [(active_component_iff f C hpos i.val).mp i.property,true_and]

theorem active_component_card (f : Cochain n G)
    (C : (supportGraph f).ConnectedComponent)
    (hpos : 0 < Nat.card C.toSimpleGraph.edgeSet) :
    (active (componentCochain f C)).card=Nat.card C := by
  rw [← Nat.card_congr (componentActiveEquiv f C hpos),
    Nat.card_eq_fintype_card,Fintype.card_coe]

theorem support_component_card (f : Cochain n G)
    (C : (supportGraph f).ConnectedComponent)
    (hpos : 0 < Nat.card C.toSimpleGraph.edgeSet) :
    Cochain.supportCard (componentCochain f C)=Nat.card C.toSimpleGraph.edgeSet := by
  rw [← active_edge_card]
  exact Nat.card_congr (componentActiveIso f C hpos).mapEdgeSet

theorem component_vertices_lt_edges_of_gram_ne_zero
    (hodd : Odd (Fintype.card G)) (f : Cochain n G)
    (hdet : (gram f).det ≠ 0) (C : (supportGraph f).ConnectedComponent)
    (hpos : 0 < Nat.card C.toSimpleGraph.edgeSet) :
    Nat.card C < Nat.card C.toSimpleGraph.edgeSet := by
  by_contra h
  have hsize : Cochain.supportCard (componentCochain f C) ≤
      (active (componentCochain f C)).card := by
    rw [support_component_card f C hpos,active_component_card f C hpos]
    exact le_of_not_gt h
  have hs : 0 < Cochain.supportCard (componentCochain f C) := by
    rwa [support_component_card f C hpos]
  have hc : (activeGraph (componentCochain f C)).Connected :=
    SimpleGraph.Connected.map (componentActiveIso f C hpos).symm.toHom
      (componentActiveIso f C hpos).symm.surjective C.connected_toSimpleGraph
  exact hdet (gram_singular_of_component f C
    (gram_singular_of_connected_sparse hodd (componentCochain f C) hc hsize hs))

end Hypertrees.SupportSplit
