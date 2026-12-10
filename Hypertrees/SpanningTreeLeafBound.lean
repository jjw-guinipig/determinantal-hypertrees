import Hypertrees.SpanningTreeLeaves
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# A linear leaf bound proved by exchanges

A connected graph of minimum degree at least three has a spanning tree
with at least one seventh of its vertices leaves.  The numerical constant
is deliberately weaker than the sharp Kleitman--West bound: only a positive
constant is needed for the uniform coefficient estimate.
-/

open scoped BigOperators Classical
open SimpleGraph

noncomputable section

namespace Hypertrees.SpanningTreeExchange

variable {V : Type*} [Fintype V]

def interiorVertices (T : SimpleGraph V) : Finset V :=
  Finset.univ.filter (InteriorTwo T)

def degreeTwoVertices (T : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun v => T.degree v = 2)

def nonTwoVertices (T : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun v => T.degree v ≠ 2)

def outerTwoVertices (T : SimpleGraph V) : Finset V :=
  (degreeTwoVertices T).filter (fun v => ¬InteriorTwo T v)

@[simp] theorem mem_interiorVertices (T : SimpleGraph V) (v : V) :
    v ∈ interiorVertices T ↔ InteriorTwo T v := by simp [interiorVertices]

@[simp] theorem mem_degreeTwoVertices (T : SimpleGraph V) (v : V) :
    v ∈ degreeTwoVertices T ↔ T.degree v = 2 := by simp [degreeTwoVertices]

@[simp] theorem mem_nonTwoVertices (T : SimpleGraph V) (v : V) :
    v ∈ nonTwoVertices T ↔ T.degree v ≠ 2 := by simp [nonTwoVertices]

@[simp] theorem mem_outerTwoVertices (T : SimpleGraph V) (v : V) :
    v ∈ outerTwoVertices T ↔ T.degree v = 2 ∧ ¬InteriorTwo T v := by
  simp [outerTwoVertices]

theorem exists_extra_neighbor {G T : SimpleGraph V} {v : V}
    (hdeg : T.degree v < G.degree v) : ∃ w, G.Adj v w ∧ ¬T.Adj v w := by
  by_contra h
  have hsub : G.neighborFinset v ⊆ T.neighborFinset v := by
    intro w hw
    have hgw : G.Adj v w := by simpa using hw
    have htw : T.Adj v w := by by_contra hn; exact h ⟨w,hgw,hn⟩
    simpa using htw
  have hc := Finset.card_le_card hsub
  simp only [SimpleGraph.card_neighborFinset_eq_degree] at hc
  omega

/-- The two exchange obstructions give an actual injection into the leaves. -/
theorem card_interior_le_card_leaves {G T : SimpleGraph V}
    (hmax : MaximumLeafTree G T) (hdeg : ∀ v, 3 ≤ G.degree v) :
    (interiorVertices T).card ≤ (leaves T).card := by
  have hex : ∀ u : interiorVertices T,
      ∃ root : leaves T, G.Adj u.val root.val := by
    intro u
    have hu := (mem_interiorVertices T u.val).mp u.property
    obtain ⟨root,hur,hnur⟩ := exists_extra_neighbor (G := G) (T := T) (v := u.val)
      (by have := hdeg u.val; have := hu.1; omega)
    exact ⟨⟨root,(mem_leaves T root).mpr
      (extra_neighbor_of_interiorTwo_is_leaf hmax hu hur hnur)⟩,hur⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    have hr := (mem_leaves T (f u).val).mp (f u).property
    have hv := hf v
    rw [← h] at hv
    exact interior_neighbors_leaf_unique hmax hr
      ((mem_interiorVertices T u.val).mp u.property)
      ((mem_interiorVertices T v.val).mp v.property) (hf u) hv
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

theorem card_degree_partition (T : SimpleGraph V) :
    (degreeTwoVertices T).card + (nonTwoVertices T).card = Fintype.card V := by
  simpa [degreeTwoVertices,nonTwoVertices] using
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun v => T.degree v = 2))

theorem card_degreeTwo_partition (T : SimpleGraph V) :
    (interiorVertices T).card + (outerTwoVertices T).card =
      (degreeTwoVertices T).card := by
  have hfilter : (degreeTwoVertices T).filter (InteriorTwo T) = interiorVertices T := by
    ext v
    simp only [Finset.mem_filter,mem_degreeTwoVertices,mem_interiorVertices]
    exact ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩
  simpa [hfilter,outerTwoVertices] using
    (Finset.card_filter_add_card_filter_not (s := degreeTwoVertices T) (InteriorTwo T))

theorem outerTwo_subset_neighbors_nonTwo (T : SimpleGraph V) :
    outerTwoVertices T ⊆ (nonTwoVertices T).biUnion (fun w => T.neighborFinset w) := by
  intro v hv
  obtain ⟨hv,hnv⟩ := (mem_outerTwoVertices T v).mp hv
  have hex : ∃ w, T.Adj v w ∧ T.degree w ≠ 2 := by
    by_contra h
    apply hnv
    refine ⟨hv,?_⟩
    intro w hvw
    by_contra hw
    exact h ⟨w,hvw,hw⟩
  obtain ⟨w,hvw,hw⟩ := hex
  exact Finset.mem_biUnion.mpr ⟨w,by simpa using hw,by simpa using hvw.symm⟩

theorem card_outerTwo_le_sum_degrees_nonTwo (T : SimpleGraph V) :
    (outerTwoVertices T).card ≤ ∑ v ∈ nonTwoVertices T, T.degree v := by
  calc
    _ ≤ ((nonTwoVertices T).biUnion (fun w => T.neighborFinset w)).card :=
      Finset.card_le_card (outerTwo_subset_neighbors_nonTwo T)
    _ ≤ ∑ v ∈ nonTwoVertices T, (T.neighborFinset v).card := Finset.card_biUnion_le
    _ = _ := by simp only [SimpleGraph.card_neighborFinset_eq_degree]

theorem sum_degrees_partition (T : SimpleGraph V) :
    2 * (degreeTwoVertices T).card + (∑ v ∈ nonTwoVertices T, T.degree v) =
      ∑ v, T.degree v := by
  have htwo : (∑ v ∈ degreeTwoVertices T, T.degree v) =
      2 * (degreeTwoVertices T).card := by
    calc
      _ = ∑ _v ∈ degreeTwoVertices T, 2 := Finset.sum_congr rfl (by
        intro v hv; exact (mem_degreeTwoVertices T v).mp hv)
      _ = _ := by simp [Nat.mul_comm]
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v => T.degree v = 2) (fun v => T.degree v)
  change (∑ v ∈ degreeTwoVertices T, T.degree v) +
    (∑ v ∈ nonTwoVertices T, T.degree v) = _ at h
  rwa [htwo] at h

theorem three_card_nonTwo_le_degrees_add_leaves [Nontrivial V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    3 * (nonTwoVertices T).card ≤
      (∑ v ∈ nonTwoVertices T, T.degree v) + 2 * (leaves T).card := by
  have hleaf : (nonTwoVertices T).filter (fun v => T.degree v = 1) = leaves T := by
    ext v
    simp only [Finset.mem_filter,mem_nonTwoVertices,mem_leaves]
    omega
  have hle : (∑ _v ∈ nonTwoVertices T, 3) ≤
      ∑ v ∈ nonTwoVertices T, (T.degree v + if T.degree v = 1 then 2 else 0) := by
    apply Finset.sum_le_sum
    intro v hv
    have hne := (mem_nonTwoVertices T v).mp hv
    have hpos := hT.connected.preconnected.degree_pos_of_nontrivial v
    split_ifs <;> omega
  simpa [Finset.sum_add_distrib,← Finset.sum_filter,hleaf,Nat.mul_comm] using hle

/-- Counting vertices after suppressing paths of degree-two vertices. -/
theorem card_vertices_le_six_leaves_add_interior [Nontrivial V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    Fintype.card V ≤ 6 * (leaves T).card + (interiorVertices T).card := by
  have hpart := card_degree_partition T
  have htwo := card_degreeTwo_partition T
  have houter := card_outerTwo_le_sum_degrees_nonTwo T
  have hsum := sum_degrees_partition T
  have hdeg := T.sum_degrees_eq_twice_card_edges
  have hedge := hT.card_edgeFinset
  have hthree := three_card_nonTwo_le_degrees_add_leaves hT
  omega

/-- A fully proved, weaker replacement for the sharp spanning-tree leaf bound. -/
theorem exists_spanningTree_many_leaves {G : SimpleGraph V}
    (hG : G.Connected) (hdeg : ∀ v, 3 ≤ G.degree v) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      Fintype.card V ≤ 7 * (leaves T).card := by
  let : Nonempty V := hG.nonempty
  let v := Classical.choice (inferInstance : Nonempty V)
  have hcard : 1 < Fintype.card V := by
    have h := G.degree_lt_card_verts v
    have hd := hdeg v
    omega
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨T,hT⟩ := exists_maximumLeafTree hG
  refine ⟨T,hT.1,hT.2.1,?_⟩
  have hcount := card_vertices_le_six_leaves_add_interior hT.2.1
  have hinj := card_interior_le_card_leaves hT hdeg
  omega

end Hypertrees.SpanningTreeExchange

#print axioms Hypertrees.SpanningTreeExchange.exists_spanningTree_many_leaves
