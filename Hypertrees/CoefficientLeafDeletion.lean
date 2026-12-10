import Hypertrees.CoefficientIncidence
import Hypertrees.SpanningTreeLeafBound

/-!
# Deleting many leaves while preserving the edge support

Choose a maximal set of deletable leaves.  Every leaf still retained has a
private edge among the retained faces.  Since every original edge is shared,
that edge lies in a deleted face.  Distinct retained leaves have distinct
private edges, so there are at most three of them per deleted face.
-/

open scoped BigOperators Classical
open SimpleGraph

noncomputable section

namespace Hypertrees.CochainCoefficients

variable {n : ℕ}

theorem familyEdges_mono {S T : Finset (Triangle n)} (h : S ⊆ T) :
    familyEdges S ⊆ familyEdges T := by
  intro e he
  obtain ⟨t,ht,hte⟩ := (mem_familyEdges S e).mp he
  exact (mem_familyEdges T e).mpr ⟨t,h ht,hte⟩

theorem card_familyEdges_le (S : Finset (Triangle n)) :
    (familyEdges S).card ≤ 3 * S.card := by
  calc
    _ ≤ ∑ t ∈ S, (triangleEdges t).card := Finset.card_biUnion_le
    _ = _ := by simp [Nat.mul_comm]

def deletableFamilies (S L : Finset (Triangle n)) : Finset (Finset (Triangle n)) :=
  L.powerset.filter (fun R => familyEdges (S \ R) = familyEdges S)

@[simp] theorem mem_deletableFamilies (S L R : Finset (Triangle n)) :
    R ∈ deletableFamilies S L ↔ R ⊆ L ∧ familyEdges (S \ R) = familyEdges S := by
  simp [deletableFamilies]

theorem maximal_deletion_private_edge (S L R : Finset (Triangle n))
    (hLS : L ⊆ S) (hR : R ∈ deletableFamilies S L)
    (hmax : ∀ R' ∈ deletableFamilies S L, R'.card ≤ R.card)
    (hshare : ∀ t₀ : S, ∀ e : Edge n, ContainsEdge t₀.val e →
      ∃ t : S, t ≠ t₀ ∧ ContainsEdge t.val e)
    {t : Triangle n} (ht : t ∈ L \ R) :
    ∃ e ∈ familyEdges R, ContainsEdge t e ∧
      ∀ u ∈ S \ R, ContainsEdge u e → u = t := by
  have htL := (Finset.mem_sdiff.mp ht).1
  have htR := (Finset.mem_sdiff.mp ht).2
  obtain ⟨hRL,hcover⟩ := (mem_deletableFamilies S L R).mp hR
  have hne : familyEdges (S \ insert t R) ≠ familyEdges S := by
    intro heq
    have hin : insert t R ∈ deletableFamilies S L :=
      (mem_deletableFamilies S L _).mpr ⟨Finset.insert_subset htL hRL,heq⟩
    have hc := hmax _ hin
    rw [Finset.card_insert_of_notMem htR] at hc
    omega
  have hnot : ¬familyEdges S ⊆ familyEdges (S \ insert t R) := by
    intro h
    exact hne (Finset.Subset.antisymm (familyEdges_mono Finset.sdiff_subset) h)
  obtain ⟨e,he,hen⟩ := Finset.not_subset.mp hnot
  have hprivate : ∀ u ∈ S \ R, ContainsEdge u e → u = t := by
    intro u hu hue
    by_contra hut
    apply hen
    exact (mem_familyEdges _ e).mpr ⟨u,by simpa [hut] using hu,hue⟩
  have hte : ContainsEdge t e := by
    rw [← hcover] at he
    obtain ⟨u,hu,hue⟩ := (mem_familyEdges _ e).mp he
    simpa [hprivate u hu hue] using hue
  obtain ⟨u,hut,hue⟩ := hshare ⟨t,hLS htL⟩ e hte
  have huR : u.val ∈ R := by
    by_contra huR
    have hu := hprivate u.val (Finset.mem_sdiff.mpr ⟨u.property,huR⟩) hue
    exact hut (Subtype.ext hu)
  exact ⟨e,(mem_familyEdges R e).mpr ⟨u.val,huR,hue⟩,hte,hprivate⟩

/-- At least one fourth of any specified face set can be removed without
changing the union of the edges, provided every edge is shared originally. -/
theorem exists_large_deletable_family (S L : Finset (Triangle n))
    (hLS : L ⊆ S)
    (hshare : ∀ t₀ : S, ∀ e : Edge n, ContainsEdge t₀.val e →
      ∃ t : S, t ≠ t₀ ∧ ContainsEdge t.val e) :
    ∃ R ⊆ L, familyEdges (S \ R) = familyEdges S ∧ L.card ≤ 4 * R.card := by
  have hnonempty : (deletableFamilies S L).Nonempty := by
    refine ⟨∅,?_⟩
    simp
  obtain ⟨R,hR,hmax⟩ := Finset.exists_max_image (deletableFamilies S L) Finset.card hnonempty
  obtain ⟨hRL,hcover⟩ := (mem_deletableFamilies S L R).mp hR
  have hex : ∀ t : ↥(L \ R), ∃ e : familyEdges R,
      ContainsEdge t.val e.val ∧ ∀ u ∈ S \ R, ContainsEdge u e.val → u = t.val := by
    intro t
    obtain ⟨e,he,hte,hprivate⟩ := maximal_deletion_private_edge S L R hLS hR hmax hshare t.property
    exact ⟨⟨e,he⟩,hte,hprivate⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro t u h
    apply Subtype.ext
    have ht := (hf t).1
    rw [h] at ht
    exact (hf u).2 t.val
      (Finset.mem_sdiff.mpr ⟨hLS (Finset.mem_sdiff.mp t.property).1,
        (Finset.mem_sdiff.mp t.property).2⟩) ht
  have hcard : (L \ R).card ≤ (familyEdges R).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  have hsplit := Finset.card_sdiff_add_card_eq_card hRL
  have hedge := card_familyEdges_le R
  exact ⟨R,hRL,hcover,by omega⟩

def leafFaces (S : Finset (Triangle n)) (T : SimpleGraph S) : Finset (Triangle n) :=
  (SpanningTreeExchange.leaves T).image Subtype.val

@[simp] theorem mem_leafFaces (S : Finset (Triangle n)) (T : SimpleGraph S)
    (t : Triangle n) : t ∈ leafFaces S T ↔ ∃ ht : t ∈ S, T.degree ⟨t,ht⟩ = 1 := by
  simp [leafFaces,SpanningTreeExchange.mem_leaves]

theorem leafFaces_subset (S : Finset (Triangle n)) (T : SimpleGraph S) :
    leafFaces S T ⊆ S := by
  intro t ht
  obtain ⟨ht,_⟩ := (mem_leafFaces S T t).mp ht
  exact ht

theorem card_leafFaces (S : Finset (Triangle n)) (T : SimpleGraph S) :
    (leafFaces S T).card = (SpanningTreeExchange.leaves T).card :=
  Finset.card_image_of_injective _ Subtype.val_injective

def retainedFaceHom (S R : Finset (Triangle n)) (T : SimpleGraph S)
    (hle : T ≤ faceGraph S) : (T.induce {t : S | t.val ∉ R}) →g faceGraph (S \ R) where
  toFun t := ⟨t.val.val,Finset.mem_sdiff.mpr ⟨t.val.property,t.property⟩⟩
  map_rel' := by
    intro a b hab
    have hab' := hle (show T.Adj a.val b.val from hab)
    refine ⟨?_,hab'.2⟩
    intro h
    apply hab'.1
    exact Subtype.ext (congrArg (fun t : ↥(S \ R) => t.val) h)

theorem retainedFaceHom_surjective (S R : Finset (Triangle n))
    (T : SimpleGraph S) (hle : T ≤ faceGraph S) :
    Function.Surjective (retainedFaceHom S R T hle) := by
  intro t
  obtain ⟨htS,htR⟩ := Finset.mem_sdiff.mp t.property
  exact ⟨⟨⟨t.val,htS⟩,htR⟩,Subtype.ext rfl⟩

/-- Deleting any set of tree leaves preserves face-graph connectivity. -/
theorem faceGraph_connected_after_leaf_deletion (S R : Finset (Triangle n))
    (T : SimpleGraph S) (hT : T.IsTree) (hle : T ≤ faceGraph S)
    (hR : R ⊆ leafFaces S T) (hnonempty : (S \ R).Nonempty) :
    (faceGraph (S \ R)).Connected := by
  have hpre : (T.induce {t : S | t.val ∉ R}).Preconnected :=
    hT.connected.preconnected.induce_of_degree_eq_one (by
      intro t ht
      have htR : t.val ∈ R := by simpa using ht
      obtain ⟨hmem,hdeg⟩ := (mem_leafFaces S T t.val).mp (hR htR)
      simp [← Set.ncard_le_one_iff_subsingleton,SimpleGraph.ncard_neighborSet,hdeg])
  obtain ⟨t,ht⟩ := hnonempty
  let : Nonempty ↥(S \ R) := ⟨⟨t,ht⟩⟩
  exact ⟨hpre.map (retainedFaceHom S R T hle) (retainedFaceHom_surjective S R T hle)⟩

theorem nonempty_of_familyEdges_eq (S T : Finset (Triangle n))
    (hS : S.Nonempty) (hedge : familyEdges T = familyEdges S) : T.Nonempty := by
  obtain ⟨t,ht⟩ := hS
  have he : firstEdge t ∈ familyEdges T := by
    rw [hedge]
    exact (mem_familyEdges S _).mpr ⟨t,ht,Or.inl rfl⟩
  obtain ⟨u,hu,_⟩ := (mem_familyEdges T _).mp he
  exact ⟨u,hu⟩

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A contributing connected family admits deletion of a linear number of
faces, preserving both connectivity and the entire original edge support. -/
theorem exists_connected_large_deletion (S : Finset (Triangle n))
    (hconn : (faceGraph S).Connected) (hcount : assignmentCount (G := G) S ≠ 0) :
    ∃ R ⊆ S, familyEdges (S \ R) = familyEdges S ∧
      (faceGraph (S \ R)).Connected ∧ S.card ≤ 28 * R.card := by
  obtain ⟨T,hle,hT,hleaf⟩ := SpanningTreeExchange.exists_spanningTree_many_leaves hconn
    (three_le_faceGraph_degree S hcount)
  obtain ⟨R,hR,hcover,hcard⟩ := exists_large_deletable_family S (leafFaces S T)
    (leafFaces_subset S T) (assignmentCount_ne_zero_has_second_face S hcount)
  have hS : S.Nonempty := by
    obtain ⟨t⟩ := hconn.nonempty
    exact ⟨t.val,t.property⟩
  have hret := nonempty_of_familyEdges_eq S (S \ R) hS hcover
  refine ⟨R,hR.trans (leafFaces_subset S T),hcover,
    faceGraph_connected_after_leaf_deletion S R T hT hle hR hret,?_⟩
  rw [card_leafFaces] at hcard
  rw [Fintype.card_coe] at hleaf
  omega

/-- The deletions may be prescribed at every smaller size; this is the form
used to encode a family by a connected core and the deleted triangles. -/
theorem exists_connected_deletion_of_card_le (S : Finset (Triangle n))
    (hconn : (faceGraph S).Connected) (hcount : assignmentCount (G := G) S ≠ 0)
    (b : ℕ) (hb : b ≤ S.card / 28) :
    ∃ R ⊆ S, R.card = b ∧ familyEdges (S \ R) = familyEdges S ∧
      (faceGraph (S \ R)).Connected := by
  obtain ⟨T,hle,hT,hleaf⟩ := SpanningTreeExchange.exists_spanningTree_many_leaves hconn
    (three_le_faceGraph_degree S hcount)
  obtain ⟨D,hD,hcover,hcard⟩ := exists_large_deletable_family S (leafFaces S T)
    (leafFaces_subset S T) (assignmentCount_ne_zero_has_second_face S hcount)
  have hbD : b ≤ D.card := by
    rw [card_leafFaces] at hcard
    rw [Fintype.card_coe] at hleaf
    omega
  obtain ⟨R,hRD,hRb⟩ := Finset.exists_subset_card_eq hbD
  have hRS := hRD.trans (hD.trans (leafFaces_subset S T))
  have hcover' : familyEdges (S \ R) = familyEdges S := by
    apply Finset.Subset.antisymm (familyEdges_mono Finset.sdiff_subset)
    rw [← hcover]
    apply familyEdges_mono
    intro t ht
    obtain ⟨htS,htD⟩ := Finset.mem_sdiff.mp ht
    exact Finset.mem_sdiff.mpr ⟨htS,fun htR => htD (hRD htR)⟩
  have hS : S.Nonempty := by
    obtain ⟨t⟩ := hconn.nonempty
    exact ⟨t.val,t.property⟩
  exact ⟨R,hRS,hRb,hcover',faceGraph_connected_after_leaf_deletion S R T hT hle
    (hRD.trans hD) (nonempty_of_familyEdges_eq S (S \ R) hS hcover')⟩

end Hypertrees.CochainCoefficients

#print axioms Hypertrees.CochainCoefficients.exists_connected_large_deletion
