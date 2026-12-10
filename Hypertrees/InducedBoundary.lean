import Hypertrees.SparseHighLowData
import Hypertrees.SupportLineComparison

/-!
# Ordered induced vertex sets and boundary coordinates

Increasing vertex enumeration preserves the edge and triangle
orientations. A triangle containing two different induced edges lies
entirely in the induced vertex set.
-/

open scoped BigOperators Classical

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SparseHighLow

open SupportGram CochainCoefficients

variable {n : ℕ} {G : Type*} [AddCommGroup G]

def edgeEmbedding (O : Finset (Fin n)) : Edge O.card ↪ Edge n where
  toFun e := ⟨(orderedVertices O e.val.1, orderedVertices O e.val.2),
    (orderedVertices O).strictMono e.property⟩
  inj' := by
    intro e d h
    apply Subtype.ext
    apply Prod.ext
    · exact (orderedVertices O).injective (congrArg (fun e : Edge n => e.val.1) h)
    · exact (orderedVertices O).injective (congrArg (fun e : Edge n => e.val.2) h)

def triangleEmbedding (O : Finset (Fin n)) : Triangle O.card ↪ Triangle n where
  toFun t := ⟨(orderedVertices O t.val.1, orderedVertices O t.val.2.1,
    orderedVertices O t.val.2.2),
    (orderedVertices O).strictMono t.property.1,
    (orderedVertices O).strictMono t.property.2⟩
  inj' := by
    intro s t h
    apply Subtype.ext
    apply Prod.ext
    · exact (orderedVertices O).injective (congrArg (fun t : Triangle n => t.val.1) h)
    · apply Prod.ext
      · exact (orderedVertices O).injective (congrArg (fun t : Triangle n => t.val.2.1) h)
      · exact (orderedVertices O).injective (congrArg (fun t : Triangle n => t.val.2.2) h)

def supportEmbedding (f : Cochain n G) (O : Finset (Fin n)) :
    SupportEdge (restrictTo f O) ↪ SupportEdge f where
  toFun e := ⟨edgeEmbedding O e.val, e.property⟩
  inj' := by
    intro e d h
    exact Subtype.ext ((edgeEmbedding O).injective (congrArg Subtype.val h))

theorem mem_range_supportEmbedding (f : Cochain n G) (O : Finset (Fin n))
    (e : SupportEdge f) :
    e ∈ Set.range (supportEmbedding f O) ↔ e.val.val.1 ∈ O ∧ e.val.val.2 ∈ O := by
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨orderedVertices_mem O _, orderedVertices_mem O _⟩
  · rintro ⟨hu,hv⟩
    let u := (O.orderIsoOfFin rfl).symm ⟨e.val.val.1,hu⟩
    let v := (O.orderIsoOfFin rfl).symm ⟨e.val.val.2,hv⟩
    have heu : orderedVertices O u = e.val.val.1 :=
      congrArg Subtype.val ((O.orderIsoOfFin rfl).apply_symm_apply ⟨e.val.val.1,hu⟩)
    have hev : orderedVertices O v = e.val.val.2 :=
      congrArg Subtype.val ((O.orderIsoOfFin rfl).apply_symm_apply ⟨e.val.val.2,hv⟩)
    have huv : u < v := (orderedVertices O).lt_iff_lt.mp (by rw [heu,hev]; exact e.val.property)
    let d : SupportEdge (restrictTo f O) := ⟨⟨(u,v),huv⟩,by
      change f (orderedVertices O u) (orderedVertices O v) ≠ 0
      rw [heu,hev]
      exact e.property⟩
    refine ⟨d,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext heu hev

theorem not_mem_range_low_support (f : Cochain n G) (H : Finset (Fin n))
    (e : SupportEdge f) :
    e ∉ Set.range (supportEmbedding f (lowVertices H)) ↔
      e.val.val.1 ∈ H ∨ e.val.val.2 ∈ H := by
  rw [mem_range_supportEmbedding]
  simp only [lowVertices,Finset.mem_compl,not_and_or,not_not]

@[simp] theorem boundary_embedding (O : Finset (Fin n))
    (e : Edge O.card) (t : Triangle O.card) :
    BoundaryMatrices.triangleBoundary n (edgeEmbedding O e) (triangleEmbedding O t) =
      BoundaryMatrices.triangleBoundary O.card e t := by
  simp only [BoundaryMatrices.triangleBoundary, edgeEmbedding, triangleEmbedding,
    Function.Embedding.coeFn_mk, (orderedVertices O).injective.eq_iff]

@[simp] theorem curl_triangleEmbedding (f : Cochain n G) (O : Finset (Fin n))
    (t : Triangle O.card) :
    Cochain.curl f (triangleEmbedding O t).val.1 (triangleEmbedding O t).val.2.1
      (triangleEmbedding O t).val.2.2 =
        Cochain.curl (restrictTo f O) t.val.1 t.val.2.1 t.val.2.2 := rfl

def TriangleIn (O : Finset (Fin n)) (t : Triangle n) : Prop :=
  t.val.1 ∈ O ∧ t.val.2.1 ∈ O ∧ t.val.2.2 ∈ O

theorem triangleEmbedding_in (O : Finset (Fin n)) (t : Triangle O.card) :
    TriangleIn O (triangleEmbedding O t) :=
  ⟨orderedVertices_mem O _, orderedVertices_mem O _, orderedVertices_mem O _⟩

def containedTriangleMap (O : Finset (Fin n)) (t : Triangle O.card) :
    {t : Triangle n // TriangleIn O t} :=
  ⟨triangleEmbedding O t, triangleEmbedding_in O t⟩

theorem containedTriangleMap_bijective (O : Finset (Fin n)) :
    Function.Bijective (containedTriangleMap O) := by
  constructor
  · intro s t h
    exact (triangleEmbedding O).injective (congrArg Subtype.val h)
  · rintro ⟨t, ha, hb, hc⟩
    let a := (O.orderIsoOfFin rfl).symm ⟨t.val.1, ha⟩
    let b := (O.orderIsoOfFin rfl).symm ⟨t.val.2.1, hb⟩
    let c := (O.orderIsoOfFin rfl).symm ⟨t.val.2.2, hc⟩
    have hea : orderedVertices O a = t.val.1 := by
      exact congrArg Subtype.val ((O.orderIsoOfFin rfl).apply_symm_apply ⟨t.val.1, ha⟩)
    have heb : orderedVertices O b = t.val.2.1 := by
      exact congrArg Subtype.val ((O.orderIsoOfFin rfl).apply_symm_apply ⟨t.val.2.1, hb⟩)
    have hec : orderedVertices O c = t.val.2.2 := by
      exact congrArg Subtype.val ((O.orderIsoOfFin rfl).apply_symm_apply ⟨t.val.2.2, hc⟩)
    have hab : a < b := (orderedVertices O).lt_iff_lt.mp (by rw [hea, heb]; exact t.property.1)
    have hbc : b < c := (orderedVertices O).lt_iff_lt.mp (by rw [heb, hec]; exact t.property.2)
    refine ⟨⟨(a,b,c),hab,hbc⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext hea (Prod.ext heb hec)

def containedTriangleEquiv (O : Finset (Fin n)) :
    Triangle O.card ≃ {t : Triangle n // TriangleIn O t} :=
  Equiv.ofBijective (containedTriangleMap O) (containedTriangleMap_bijective O)

theorem sum_triangles_induced (O : Finset (Fin n)) (F : Triangle n → ℝ)
    (hzero : ∀ t, ¬ TriangleIn O t → F t = 0) :
    (∑ t : Triangle n, F t) = ∑ t : Triangle O.card, F (triangleEmbedding O t) := by
  have h := Fintype.sum_subtype_add_sum_subtype (TriangleIn O) F
  have hz : (∑ t : {t : Triangle n // ¬ TriangleIn O t}, F t.val) = 0 :=
    Finset.sum_eq_zero (fun t _ => hzero t.val t.property)
  rw [hz, add_zero] at h
  calc
    _ = ∑ t : {t : Triangle n // TriangleIn O t}, F t.val := h.symm
    _ = _ := ((containedTriangleEquiv O).sum_comp (fun t => F t.val)).symm

theorem sum_orderedVertices (O : Finset (Fin n)) (F : Fin n → ℝ) :
    (∑ i : Fin O.card, F (orderedVertices O i)) = ∑ i ∈ O, F i := by
  calc
    _ = ∑ i : O, F i.val := (O.orderIsoOfFin rfl).toEquiv.sum_comp (fun i => F i.val)
    _ = _ := Finset.sum_attach O F

theorem triangleIn_of_two_edges (O : Finset (Fin n)) (t : Triangle n)
    (e d : Edge n) (hed : e ≠ d) (he : ContainsEdge t e) (hd : ContainsEdge t d)
    (he₁ : e.val.1 ∈ O) (he₂ : e.val.2 ∈ O)
    (hd₁ : d.val.1 ∈ O) (hd₂ : d.val.2 ∈ O) : TriangleIn O t := by
  rcases he with he | he | he <;> rcases hd with hd | hd | hd
  all_goals
    subst e
    subst d
    simp only [firstEdge, lastEdge, outerEdge] at he₁ he₂ hd₁ hd₂
  all_goals first | exact False.elim (hed rfl) | exact ⟨he₁, he₂, hd₂⟩ |
    exact ⟨hd₁, he₁, he₂⟩ | exact ⟨he₁, hd₁, he₂⟩ | exact ⟨hd₁, hd₂, he₂⟩

theorem boundary_ne_zero_contains (e : Edge n) (t : Triangle n)
    (h : BoundaryMatrices.triangleBoundary n e t ≠ 0) : ContainsEdge t e := by
  by_contra hn
  have hz := boundaryCoefficient_eq_zero_of_not_contains hn
  exact h (by rw [triangleBoundary_entry, hz, Int.cast_zero])

theorem boundary_product_zero_outside (O : Finset (Fin n))
    (e d : Edge O.card) (hed : e ≠ d) (t : Triangle n) (ht : ¬ TriangleIn O t) :
    BoundaryMatrices.triangleBoundary n (edgeEmbedding O e) t *
      BoundaryMatrices.triangleBoundary n (edgeEmbedding O d) t = 0 := by
  by_contra hn
  have he := boundary_ne_zero_contains _ _ (mul_ne_zero_iff.mp hn).1
  have hd := boundary_ne_zero_contains _ _ (mul_ne_zero_iff.mp hn).2
  exact ht (triangleIn_of_two_edges O t _ _
    (fun h => hed ((edgeEmbedding O).injective h)) he hd
    (orderedVertices_mem O _) (orderedVertices_mem O _)
    (orderedVertices_mem O _) (orderedVertices_mem O _))

end Hypertrees.SparseHighLow
