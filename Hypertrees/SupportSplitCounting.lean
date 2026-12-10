import Hypertrees.SupportSplitGraph

/-!
# Counting the vertices and edges of the split support graph

Splitting changes the vertex set but preserves the actual support edges.
The elementary component Euler bound gives the lower bound on independent
component-constant vectors used by the odd-order argument.
-/

open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace Hypertrees.SupportSplit

open SupportGram SupportLaplacian SupportGramComparison

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

def edgeMap (f : Cochain n G) (e : SupportEdge f) : (graph f).edgeSet :=
  ⟨s(firstVertex f e,lastVertex f e),edge_adj f e⟩

theorem edgeMap_injective (f : Cochain n G) : Function.Injective (edgeMap f) := by
  intro e d h
  have hpair := congrArg Subtype.val h
  have hends :
      (firstVertex f e=firstVertex f d ∧ lastVertex f e=lastVertex f d) ∨
      (firstVertex f e=lastVertex f d ∧ lastVertex f e=firstVertex f d) := by
    simpa only [edgeMap,Sym2.eq_iff] using hpair
  rcases hends with ⟨hfirst,hlast⟩ | ⟨hfirst,hlast⟩
  · apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (congrArg (fun v : Vertex f => v.val.1) hfirst)
      (congrArg (fun v : Vertex f => v.val.1) hlast)
  · have h1 := congrArg (fun v : Vertex f => v.val.1) hfirst
    have h2 := congrArg (fun v : Vertex f => v.val.1) hlast
    have he := e.val.property
    have hd := d.val.property
    change e.val.val.1=d.val.val.2 at h1
    change e.val.val.2=d.val.val.1 at h2
    omega

theorem edgeMap_surjective (f : Cochain n G) : Function.Surjective (edgeMap f) := by
  rintro ⟨s,hs⟩
  induction s using Sym2.inductionOn with
  | hf x y =>
    change (graph f).Adj x y at hs
    have hne : x.val.1 ≠ y.val.1 := by
      intro h
      apply x.property.1
      rw [← hs.1,h,Cochain.apply_self]
    have hf : f x.val.1 y.val.1 ≠ 0 := by rw [hs.1]; exact x.property.1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let e : SupportEdge f := ⟨⟨(x.val.1,y.val.1),hlt⟩,hf⟩
      have hfirst : firstVertex f e=x := Subtype.ext (Prod.ext rfl hs.1)
      have hlast : lastVertex f e=y := Subtype.ext (Prod.ext rfl hs.2)
      refine ⟨e,?_⟩
      apply Subtype.ext
      simp only [edgeMap,hfirst,hlast]
    · let e : SupportEdge f := ⟨⟨(y.val.1,x.val.1),hgt⟩,
        by simpa only [Cochain.apply_reverse f x.val.1 y.val.1,neg_ne_zero] using hf⟩
      have hfirst : firstVertex f e=y := Subtype.ext (Prod.ext rfl hs.2)
      have hlast : lastVertex f e=x := Subtype.ext (Prod.ext rfl hs.1)
      refine ⟨e,?_⟩
      apply Subtype.ext
      simp only [edgeMap,hfirst,hlast,Sym2.eq_swap]

def edgeEquiv (f : Cochain n G) : SupportEdge f ≃ (graph f).edgeSet :=
  Equiv.ofBijective (edgeMap f) ⟨edgeMap_injective f,edgeMap_surjective f⟩

theorem card_supportEdge (f : Cochain n G) :
    Fintype.card (SupportEdge f)=Cochain.supportCard f := by
  unfold Cochain.supportCard Cochain.support
  rw [Finset.card_filter]
  rw [Fintype.card_subtype,Finset.card_filter]
  change (∑ e : {e : Fin n × Fin n // e.1 < e.2}, if f e.val.1 e.val.2 ≠ 0 then 1 else 0)=_
  rw [← Finset.sum_subtype (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2))
    (by simp) (fun e => if f e.1 e.2 ≠ 0 then (1 : ℕ) else 0)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp_all

theorem card_graph_edgeSet (f : Cochain n G) :
    Nat.card (graph f).edgeSet=Cochain.supportCard f := by
  rw [← Nat.card_congr (edgeEquiv f),Nat.card_eq_fintype_card,card_supportEdge]

/-- The elementary Euler inequality, valid without acyclicity. -/
theorem card_vertices_le_edges_add_components {V : Type*} [Fintype V]
    (S : SimpleGraph V) [Fintype S.ConnectedComponent] :
    Nat.card V ≤ Nat.card S.edgeSet+Fintype.card S.ConnectedComponent := by
  have h := Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset S.ConnectedComponent)) =>
    c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one)
  change (∑ c : S.ConnectedComponent, c.supp.ncard) ≤
    ∑ c : S.ConnectedComponent, (c.toSimpleGraph.edgeSet.ncard+1) at h
  simpa only [SimpleGraph.sum_connectedComponent_ncard_supp,
    Finset.sum_add_distrib,SimpleGraph.sum_connectedComponent_ncard_edgeSet,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Nat.card_coe_set_eq] using h

theorem card_vertices_le_support_add_components (f : Cochain n G) :
    Fintype.card (Vertex f) ≤ Cochain.supportCard f+Fintype.card (graph f).ConnectedComponent := by
  have h := card_vertices_le_edges_add_components (graph f)
  rw [card_graph_edgeSet,Nat.card_eq_fintype_card] at h
  exact h

end Hypertrees.SupportSplit
