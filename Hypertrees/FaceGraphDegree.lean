import Hypertrees.CoefficientIncidence

/-! # A linear degree bound for the ambient face adjacency graph -/

open scoped BigOperators Classical
open SimpleGraph

noncomputable section

namespace Hypertrees.CochainCoefficients

variable {n : ℕ}

def ambientFaceGraph (n : ℕ) : SimpleGraph (Triangle n) where
  Adj a b := a ≠ b ∧ ∃ e : Edge n, ContainsEdge a e ∧ ContainsEdge b e
  symm := ⟨by rintro a b ⟨hab,e,hae,hbe⟩; exact ⟨Ne.symm hab,e,hbe,hae⟩⟩
  loopless := ⟨by intro a ha; exact ha.1 rfl⟩

theorem faceGraph_eq_induce (S : Finset (Triangle n)) :
    faceGraph S = (ambientFaceGraph n).induce (↑S : Set (Triangle n)) := by
  ext a b
  simp only [faceGraph_adj_iff,SimpleGraph.induce_adj,ambientFaceGraph]
  exact and_congr (not_congr Subtype.ext_iff) Iff.rfl

theorem card_firstEdge_fiber_le (e : Edge n) :
    (Finset.univ.filter fun t : Triangle n => firstEdge t = e).card ≤ n := by
  let S := Finset.univ.filter fun t : Triangle n => firstEdge t = e
  let f : S → Fin n := fun t => t.val.val.2.2
  have hinj : Function.Injective f := by
    intro a b h
    have ha := (Finset.mem_filter.mp a.property).2
    have hb := (Finset.mem_filter.mp b.property).2
    have he := ha.trans hb.symm
    have h1 := congrArg (fun x : Edge n => x.val.1) he
    have h2 := congrArg (fun x : Edge n => x.val.2) he
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext h1 (Prod.ext h2 h)
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hinj

theorem card_lastEdge_fiber_le (e : Edge n) :
    (Finset.univ.filter fun t : Triangle n => lastEdge t = e).card ≤ n := by
  let S := Finset.univ.filter fun t : Triangle n => lastEdge t = e
  let f : S → Fin n := fun t => t.val.val.1
  have hinj : Function.Injective f := by
    intro a b h
    have ha := (Finset.mem_filter.mp a.property).2
    have hb := (Finset.mem_filter.mp b.property).2
    have he := ha.trans hb.symm
    have h1 := congrArg (fun x : Edge n => x.val.1) he
    have h2 := congrArg (fun x : Edge n => x.val.2) he
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext h (Prod.ext h1 h2)
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hinj

theorem card_outerEdge_fiber_le (e : Edge n) :
    (Finset.univ.filter fun t : Triangle n => outerEdge t = e).card ≤ n := by
  let S := Finset.univ.filter fun t : Triangle n => outerEdge t = e
  let f : S → Fin n := fun t => t.val.val.2.1
  have hinj : Function.Injective f := by
    intro a b h
    have ha := (Finset.mem_filter.mp a.property).2
    have hb := (Finset.mem_filter.mp b.property).2
    have he := ha.trans hb.symm
    have h1 := congrArg (fun x : Edge n => x.val.1) he
    have h2 := congrArg (fun x : Edge n => x.val.2) he
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext h1 (Prod.ext h h2)
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hinj

def trianglesThrough (e : Edge n) : Finset (Triangle n) :=
  Finset.univ.filter (fun t => ContainsEdge t e)

@[simp] theorem mem_trianglesThrough (e : Edge n) (t : Triangle n) :
    t ∈ trianglesThrough e ↔ ContainsEdge t e := by simp [trianglesThrough]

theorem card_trianglesThrough_le (e : Edge n) : (trianglesThrough e).card ≤ 3*n := by
  have heq : trianglesThrough e =
      (Finset.univ.filter fun t : Triangle n => firstEdge t = e) ∪
        ((Finset.univ.filter fun t : Triangle n => lastEdge t = e) ∪
          (Finset.univ.filter fun t : Triangle n => outerEdge t = e)) := by
    ext t
    rw [mem_trianglesThrough]
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
      ContainsEdge,eq_comm]
  rw [heq]
  have hfirst := card_firstEdge_fiber_le e
  have hlast := card_lastEdge_fiber_le e
  have houter := card_outerEdge_fiber_le e
  exact (Finset.card_union_le _ _).trans (by
    have h := Finset.card_union_le
      (Finset.univ.filter fun t : Triangle n => lastEdge t = e)
      (Finset.univ.filter fun t : Triangle n => outerEdge t = e)
    omega)

/-- A coarse constant is sufficient: every triangle has at most `9n` neighbors. -/
theorem ambientFaceGraph_degree_le (t : Triangle n) :
    (ambientFaceGraph n).degree t ≤ 9*n := by
  have hsub : (ambientFaceGraph n).neighborFinset t ⊆
      (triangleEdges t).biUnion trianglesThrough := by
    intro u hu
    have hu' : (ambientFaceGraph n).Adj t u := by simpa using hu
    obtain ⟨_,e,hte,hue⟩ := hu'
    exact Finset.mem_biUnion.mpr ⟨e,by simpa using hte,by simpa using hue⟩
  calc
    _ = ((ambientFaceGraph n).neighborFinset t).card := by simp
    _ ≤ ((triangleEdges t).biUnion trianglesThrough).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ triangleEdges t, (trianglesThrough e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ triangleEdges t, 3*n :=
      Finset.sum_le_sum (fun e _ => card_trianglesThrough_le e)
    _ = _ := by simp; omega

end Hypertrees.CochainCoefficients

#print axioms Hypertrees.CochainCoefficients.ambientFaceGraph_degree_le
