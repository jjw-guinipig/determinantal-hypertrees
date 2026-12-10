import Hypertrees.CoefficientCycleRank

/-!
# Vertex bounds for arbitrary contributing face families

Actual face-graph connected components inherit edge sharing and boundary
independence. Summing their cycle-rank inequalities gives `4 v ≤ 3 k` without
a connectivity hypothesis. This is useful for fixed coefficient degrees.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.CochainCoefficients

variable {n : ℕ}

/-- The original triangles belonging to one actual face-graph component. -/
def componentFamily (S : Finset (Triangle n)) (C : (faceGraph S).ConnectedComponent) :
    Finset (Triangle n) :=
  Finset.univ.image fun t : C => t.val.val

theorem mem_componentFamily (S : Finset (Triangle n))
    (C : (faceGraph S).ConnectedComponent) (t : Triangle n) :
    t ∈ componentFamily S C ↔ ∃ a : C, a.val.val = t := by
  simp [componentFamily]

theorem componentFamily_subset (S : Finset (Triangle n))
    (C : (faceGraph S).ConnectedComponent) : componentFamily S C ⊆ S := by
  intro t ht
  obtain ⟨a,rfl⟩ := (mem_componentFamily S C t).mp ht
  exact a.val.property

theorem componentFamily_nonempty (S : Finset (Triangle n))
    (C : (faceGraph S).ConnectedComponent) : (componentFamily S C).Nonempty := by
  obtain ⟨a,ha⟩ := C.nonempty_supp
  exact ⟨a.val,(mem_componentFamily S C a.val).mpr ⟨⟨a,ha⟩,rfl⟩⟩

/-- The component graph maps onto the face graph of its original triangle set. -/
def componentFaceHom (S : Finset (Triangle n))
    (C : (faceGraph S).ConnectedComponent) :
    C.toSimpleGraph →g faceGraph (componentFamily S C) where
  toFun t := ⟨t.val.val,(mem_componentFamily S C t.val.val).mpr ⟨t,rfl⟩⟩
  map_rel' := by
    intro a b hab
    have hab' : (faceGraph S).Adj a.val b.val := hab
    refine ⟨?_,hab'.2⟩
    intro h
    apply hab'.1
    exact Subtype.ext (congrArg (fun t : componentFamily S C => t.val) h)

theorem componentFaceHom_surjective (S : Finset (Triangle n))
    (C : (faceGraph S).ConnectedComponent) : Function.Surjective (componentFaceHom S C) := by
  intro t
  obtain ⟨a,ha⟩ := (mem_componentFamily S C t.val).mp t.property
  exact ⟨a,Subtype.ext ha⟩

theorem componentFamily_connected (S : Finset (Triangle n))
    (C : (faceGraph S).ConnectedComponent) :
    (faceGraph (componentFamily S C)).Connected :=
  C.connected_toSimpleGraph.map (componentFaceHom S C) (componentFaceHom_surjective S C)

theorem adjacent_mem_componentFamily (S : Finset (Triangle n))
    (C : (faceGraph S).ConnectedComponent) (a : C) (b : S)
    (hab : (faceGraph S).Adj a.val b) : b.val ∈ componentFamily S C := by
  apply (mem_componentFamily S C b.val).mpr
  exact ⟨⟨b,(C.mem_supp_congr_adj hab).mp a.property⟩,rfl⟩

theorem componentFamily_shared (S : Finset (Triangle n))
    (hshare : ∀ t₀ : S, ∀ e : Edge n, ContainsEdge t₀.val e →
      ∃ t : S, t ≠ t₀ ∧ ContainsEdge t.val e)
    (C : (faceGraph S).ConnectedComponent)
    (t : componentFamily S C) (e : Edge n) (hte : ContainsEdge t.val e) :
    ∃ u : componentFamily S C, u ≠ t ∧ ContainsEdge u.val e := by
  obtain ⟨a,ha⟩ := (mem_componentFamily S C t.val).mp t.property
  have hae : ContainsEdge a.val.val e := ha.symm ▸ hte
  obtain ⟨b,hba,hbe⟩ := hshare a.val e hae
  have hb : b.val ∈ componentFamily S C :=
    adjacent_mem_componentFamily S C a b ⟨Ne.symm hba,e,hae,hbe⟩
  refine ⟨⟨b.val,hb⟩,?_,hbe⟩
  intro h
  apply hba
  exact Subtype.ext ((congrArg Subtype.val h).trans ha.symm)

theorem componentFamily_independent (S : Finset (Triangle n))
    (hlin : LinearIndependent ℝ (fun t : S => fun e : Edge n =>
      BoundaryMatrices.triangleBoundary n e t.val))
    (C : (faceGraph S).ConnectedComponent) :
    LinearIndependent ℝ (fun t : componentFamily S C => fun e : Edge n =>
      BoundaryMatrices.triangleBoundary n e t.val) := by
  let f : componentFamily S C → S := fun t => ⟨t.val,componentFamily_subset S C t.property⟩
  have hf : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (congrArg (fun t : S => t.val) hab)
  exact hlin.comp f hf

theorem componentFamily_card (S : Finset (Triangle n))
    (C : (faceGraph S).ConnectedComponent) :
    (componentFamily S C).card = Fintype.card C := by
  unfold componentFamily
  rw [Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro a b hab
    exact Subtype.ext (Subtype.ext hab)

theorem sum_componentFamily_card (S : Finset (Triangle n)) :
    ∑ C : (faceGraph S).ConnectedComponent, (componentFamily S C).card = S.card := by
  simp_rw [componentFamily_card]
  rw [← Fintype.card_sigma]
  rw [← Fintype.card_congr (faceGraph S).verticesEquivSigmaConnectedComponent]
  exact Fintype.card_coe S

theorem card_vertices_le_sum_components (S : Finset (Triangle n)) :
    (familyVertices S).card ≤
      ∑ C : (faceGraph S).ConnectedComponent, (familyVertices (componentFamily S C)).card := by
  have hsub : familyVertices S ⊆ Finset.univ.biUnion
      (fun C : (faceGraph S).ConnectedComponent => familyVertices (componentFamily S C)) := by
    intro v hv
    obtain ⟨t,ht,hvt⟩ := (mem_familyVertices S v).mp hv
    let a : S := ⟨t,ht⟩
    let C := (faceGraph S).connectedComponentMk a
    refine Finset.mem_biUnion.mpr ⟨C,Finset.mem_univ _,?_⟩
    apply (mem_familyVertices _ v).mpr
    refine ⟨t,?_,hvt⟩
    exact (mem_componentFamily S C t).mpr
      ⟨⟨a,SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩,rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Any family with independent boundary columns and no singly incident edge
uses at most three quarters as many vertices as faces. -/
theorem vertices_bound_of_shared_independent (S : Finset (Triangle n))
    (hshare : ∀ t₀ : S, ∀ e : Edge n, ContainsEdge t₀.val e →
      ∃ t : S, t ≠ t₀ ∧ ContainsEdge t.val e)
    (hlin : LinearIndependent ℝ (fun t : S => fun e : Edge n =>
      BoundaryMatrices.triangleBoundary n e t.val)) :
    4 * (familyVertices S).card ≤ 3 * S.card := by
  have hcomp (C : (faceGraph S).ConnectedComponent) :
      4 * (familyVertices (componentFamily S C)).card ≤ 3 * (componentFamily S C).card := by
    have hs := componentFamily_shared S hshare C
    have hfour := four_le_card_of_no_unique_edge (componentFamily S C)
      (componentFamily_nonempty S C) hs
    have hcycle := connected_cycle_rank_bound (componentFamily S C)
      (componentFamily_connected S C) (componentFamily_independent S hlin C)
    have hinc := twice_card_edges_le_of_shared (componentFamily S C) hs
    omega
  calc
    _ ≤ 4 * ∑ C : (faceGraph S).ConnectedComponent,
        (familyVertices (componentFamily S C)).card := Nat.mul_le_mul_left 4 (card_vertices_le_sum_components S)
    _ = ∑ C : (faceGraph S).ConnectedComponent,
        4 * (familyVertices (componentFamily S C)).card := Finset.mul_sum _ _ _
    _ ≤ ∑ C : (faceGraph S).ConnectedComponent, 3 * (componentFamily S C).card :=
      Finset.sum_le_sum fun C _ => hcomp C
    _ = 3 * S.card := by rw [← Finset.mul_sum, sum_componentFamily_card]

theorem nonzero_summand_vertices_bound {G : Type*} [AddCommGroup G] [Fintype G]
    (S : Finset (Triangle n))
    (h : (n : ℝ)⁻¹ ^ S.card *
      ((Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).transpose *
        Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) S).det *
          (assignmentCount (G := G) S : ℝ) ≠ 0) :
    4 * (familyVertices S).card ≤ 3 * S.card :=
  vertices_bound_of_shared_independent S (nonzero_summand_has_second_face S h)
    (nonzero_summand_boundary_independent S h)

end Hypertrees.CochainCoefficients

#print axioms Hypertrees.CochainCoefficients.vertices_bound_of_shared_independent
#print axioms Hypertrees.CochainCoefficients.nonzero_summand_vertices_bound
