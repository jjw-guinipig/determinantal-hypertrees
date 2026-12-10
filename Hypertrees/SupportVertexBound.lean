import Hypertrees.SupportComponentGeometry

/-! The odd-order support obstruction: a nonzero support determinant with
s positive edges uses at most s-1 vertices. -/

open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

namespace Hypertrees.SupportSplit

open SupportGram SparseForestCharge SimpleGraph

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable instance originalComponentFintype (f : Cochain n G) :
    Fintype (supportGraph f).ConnectedComponent := Fintype.ofFinite _

def componentActiveCount (f : Cochain n G) (C : (supportGraph f).ConnectedComponent) : ℕ :=
  ∑ i : C, if i.val ∈ active f then 1 else 0

theorem componentActiveCount_le (f : Cochain n G)
    (C : (supportGraph f).ConnectedComponent) : componentActiveCount f C ≤ Nat.card C := by
  unfold componentActiveCount
  rw [Nat.card_eq_fintype_card]
  calc
    _ ≤ ∑ i : C, (1 : ℕ) := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
    _ = _ := by simp

theorem component_edge_card_pos_of_active (f : Cochain n G)
    (C : (supportGraph f).ConnectedComponent) {i : Fin n}
    (hi : i ∈ C) (ha : i ∈ active f) : 0 < Nat.card C.toSimpleGraph.edgeSet := by
  obtain ⟨j,hj⟩ := (mem_active f i).mp ha
  have hjC : j ∈ C := C.mem_supp_of_adj_mem_supp hi hj
  let a : C := ⟨i,hi⟩
  let b : C := ⟨j,hjC⟩
  let e : C.toSimpleGraph.edgeSet := ⟨s(a,b),hj⟩
  letI : Nonempty C.toSimpleGraph.edgeSet := ⟨e⟩
  exact Finite.card_pos

theorem componentActiveCount_zero_of_no_edges (f : Cochain n G)
    (C : (supportGraph f).ConnectedComponent)
    (he : Nat.card C.toSimpleGraph.edgeSet=0) : componentActiveCount f C=0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply if_neg
  intro hi
  have h := component_edge_card_pos_of_active f C i.property hi
  omega

theorem active_card_eq_sum_components (f : Cochain n G) :
    (active f).card=∑ C : (supportGraph f).ConnectedComponent, componentActiveCount f C := by
  have h := (supportGraph f).verticesEquivSigmaConnectedComponent.sum_comp
    (fun x : (C : (supportGraph f).ConnectedComponent) × C =>
      if x.2.val ∈ active f then (1 : ℕ) else 0)
  simp only [Fintype.sum_sigma] at h
  have hleft : (∑ i : Fin n, if i ∈ active f then (1 : ℕ) else 0)=(active f).card := by
    simp
  convert h using 1
  · exact hleft.symm
  · rfl

theorem active_card_lt_support_of_gram_ne_zero (hodd : Odd (Fintype.card G))
    (f : Cochain n G) (hdet : (gram f).det ≠ 0) (hs : 0 < Cochain.supportCard f) :
    (active f).card < Cochain.supportCard f := by
  have hle (C : (supportGraph f).ConnectedComponent) :
      componentActiveCount f C ≤ Nat.card C.toSimpleGraph.edgeSet := by
    by_cases hpos : 0 < Nat.card C.toSimpleGraph.edgeSet
    · exact (componentActiveCount_le f C).trans
        (component_vertices_lt_edges_of_gram_ne_zero hodd f hdet C hpos).le
    · have he : Nat.card C.toSimpleGraph.edgeSet=0 := by omega
      rw [he,componentActiveCount_zero_of_no_edges f C he]
  have hsome : ∃ C : (supportGraph f).ConnectedComponent,
      componentActiveCount f C < Nat.card C.toSimpleGraph.edgeSet := by
    have he : Nonempty (SupportEdge f) := by
      apply Fintype.card_pos_iff.mp
      simpa only [card_supportEdge] using hs
    obtain ⟨e⟩ := he
    let C := (supportGraph f).connectedComponentMk e.val.val.1
    have hmem : e.val.val.1 ∈ C := rfl
    have hactive : e.val.val.1 ∈ active f :=
      (mem_active f _).mpr ⟨e.val.val.2,e.property⟩
    have hp := component_edge_card_pos_of_active f C hmem hactive
    exact ⟨C,(componentActiveCount_le f C).trans_lt
      (component_vertices_lt_edges_of_gram_ne_zero hodd f hdet C hp)⟩
  obtain ⟨C,hC⟩ := hsome
  have hsum := Finset.sum_lt_sum (fun C (_ : C ∈
      (Finset.univ : Finset (supportGraph f).ConnectedComponent)) => hle C)
    ⟨C,Finset.mem_univ C,hC⟩
  rw [← active_card_eq_sum_components] at hsum
  have heq : (∑ C : (supportGraph f).ConnectedComponent,
      Nat.card C.toSimpleGraph.edgeSet)=Cochain.supportCard f := by
    rw [← original_edge_card f]
    simp only [Nat.card_coe_set_eq,SimpleGraph.sum_connectedComponent_ncard_edgeSet]
  rwa [heq] at hsum

/-- The support-placement exponent saving used in the manuscript. -/
theorem active_card_le_support_sub_one (hodd : Odd (Fintype.card G))
    (f : Cochain n G) (hdet : (gram f).det ≠ 0) (hs : 1 ≤ Cochain.supportCard f) :
    (active f).card ≤ Cochain.supportCard f-1 := by
  have h := active_card_lt_support_of_gram_ne_zero hodd f hdet hs
  omega

end Hypertrees.SupportSplit
