import Hypertrees.CoefficientIncidence
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The cycle-rank constraint on connected contributing families

The faces in the coefficient expansion have actual boundary columns. Their
linear independence imposes a cycle-rank restriction on the edges and vertices
they use.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.CochainCoefficients

variable {n : ℕ}

def triangleVertices (t : Triangle n) : Finset (Fin n) :=
  {t.val.1,t.val.2.1,t.val.2.2}

def familyVertices (S : Finset (Triangle n)) : Finset (Fin n) :=
  S.biUnion triangleVertices

theorem mem_familyVertices (S : Finset (Triangle n)) (v : Fin n) :
    v ∈ familyVertices S ↔ ∃ t ∈ S,
      v = t.val.1 ∨ v = t.val.2.1 ∨ v = t.val.2.2 := by
  simp [familyVertices, triangleVertices]

theorem first_vertex_mem (S : Finset (Triangle n)) (t : S) :
    t.val.val.1 ∈ familyVertices S :=
  (mem_familyVertices S _).mpr ⟨t.val,t.property,Or.inl rfl⟩

theorem middle_vertex_mem (S : Finset (Triangle n)) (t : S) :
    t.val.val.2.1 ∈ familyVertices S :=
  (mem_familyVertices S _).mpr ⟨t.val,t.property,Or.inr (Or.inl rfl)⟩

theorem last_vertex_mem (S : Finset (Triangle n)) (t : S) :
    t.val.val.2.2 ∈ familyVertices S :=
  (mem_familyVertices S _).mpr ⟨t.val,t.property,Or.inr (Or.inr rfl)⟩

theorem edge_left_mem_vertices (S : Finset (Triangle n)) (e : familyEdges S) :
    e.val.val.1 ∈ familyVertices S := by
  obtain ⟨t,ht,he⟩ := (mem_familyEdges S e.val).mp e.property
  rcases he with he | he | he <;> rw [he]
  · exact first_vertex_mem S ⟨t,ht⟩
  · exact middle_vertex_mem S ⟨t,ht⟩
  · exact first_vertex_mem S ⟨t,ht⟩

theorem edge_right_mem_vertices (S : Finset (Triangle n)) (e : familyEdges S) :
    e.val.val.2 ∈ familyVertices S := by
  obtain ⟨t,ht,he⟩ := (mem_familyEdges S e.val).mp e.property
  rcases he with he | he | he <;> rw [he]
  · exact middle_vertex_mem S ⟨t,ht⟩
  · exact last_vertex_mem S ⟨t,ht⟩
  · exact last_vertex_mem S ⟨t,ht⟩

def leftVertex (S : Finset (Triangle n)) (e : familyEdges S) : familyVertices S :=
  ⟨e.val.val.1,edge_left_mem_vertices S e⟩

def rightVertex (S : Finset (Triangle n)) (e : familyEdges S) : familyVertices S :=
  ⟨e.val.val.2,edge_right_mem_vertices S e⟩

/-- Vertex potentials mapped to their oriented edge differences. -/
def familyGradient (S : Finset (Triangle n)) :
    (familyVertices S → ℝ) →ₗ[ℝ] (familyEdges S → ℝ) where
  toFun b e := b (rightVertex S e) - b (leftVertex S e)
  map_add' b c := by ext e; simp; ring
  map_smul' c b := by ext e; simp; ring

theorem familyGradient_apply (S : Finset (Triangle n))
    (b : familyVertices S → ℝ) (e : familyEdges S) :
    familyGradient S b e = b (rightVertex S e) - b (leftVertex S e) := rfl

theorem gradient_zero_eq_on_triangle (S : Finset (Triangle n))
    (b : familyVertices S → ℝ) (hb : familyGradient S b = 0) (t : S) :
    b ⟨t.val.val.1,first_vertex_mem S t⟩ =
      b ⟨t.val.val.2.1,middle_vertex_mem S t⟩ ∧
    b ⟨t.val.val.2.1,middle_vertex_mem S t⟩ =
      b ⟨t.val.val.2.2,last_vertex_mem S t⟩ := by
  have h₁ := congrFun hb (⟨firstEdge t.val,
    (mem_familyEdges S _).mpr ⟨t.val,t.property,Or.inl rfl⟩⟩ : familyEdges S)
  have h₂ := congrFun hb (⟨lastEdge t.val,
    (mem_familyEdges S _).mpr ⟨t.val,t.property,Or.inr (Or.inl rfl)⟩⟩ : familyEdges S)
  change b ⟨t.val.val.2.1,_⟩ - b ⟨t.val.val.1,_⟩ = 0 at h₁
  change b ⟨t.val.val.2.2,_⟩ - b ⟨t.val.val.2.1,_⟩ = 0 at h₂
  exact ⟨(sub_eq_zero.mp h₁).symm,(sub_eq_zero.mp h₂).symm⟩

theorem gradient_zero_value_on_incident_edge (S : Finset (Triangle n))
    (b : familyVertices S → ℝ) (hb : familyGradient S b = 0)
    (t : S) (e : familyEdges S) (he : ContainsEdge t.val e.val) :
    b (leftVertex S e) = b ⟨t.val.val.1,first_vertex_mem S t⟩ := by
  obtain ⟨h₁,h₂⟩ := gradient_zero_eq_on_triangle S b hb t
  rcases he with he | he | he
  · congr 1
    apply Subtype.ext
    exact congrArg (fun x : Edge n => x.val.1) he
  · change b ⟨e.val.val.1,_⟩ = _
    have hval : e.val.val.1 = t.val.val.2.1 := congrArg (fun x : Edge n => x.val.1) he
    calc
      _ = b ⟨t.val.val.2.1,middle_vertex_mem S t⟩ := congrArg b (Subtype.ext hval)
      _ = _ := h₁.symm
  · congr 1
    apply Subtype.ext
    exact congrArg (fun x : Edge n => x.val.1) he

theorem gradient_zero_value_adjacent (S : Finset (Triangle n))
    (b : familyVertices S → ℝ) (hb : familyGradient S b = 0)
    (a t : S) (hat : (faceGraph S).Adj a t) :
    b ⟨a.val.val.1,first_vertex_mem S a⟩ =
      b ⟨t.val.val.1,first_vertex_mem S t⟩ := by
  obtain ⟨_,e,ha,ht⟩ := hat
  let e' : familyEdges S := ⟨e,(mem_familyEdges S e).mpr ⟨a.val,a.property,ha⟩⟩
  exact (gradient_zero_value_on_incident_edge S b hb a e' ha).symm.trans
    (gradient_zero_value_on_incident_edge S b hb t e' ht)

theorem gradient_zero_value_reachable (S : Finset (Triangle n))
    (b : familyVertices S → ℝ) (hb : familyGradient S b = 0)
    (a t : S) (hat : (faceGraph S).Reachable a t) :
    b ⟨a.val.val.1,first_vertex_mem S a⟩ =
      b ⟨t.val.val.1,first_vertex_mem S t⟩ := by
  obtain ⟨w⟩ := hat
  induction w with
  | nil => rfl
  | @cons a c t hac w ih => exact (gradient_zero_value_adjacent S b hb a c hac).trans ih

/-- A potential with zero edge differences is constant on a connected face family. -/
theorem gradient_zero_constant (S : Finset (Triangle n))
    (hconn : (faceGraph S).Connected) (b : familyVertices S → ℝ)
    (hb : familyGradient S b = 0) : ∃ c : ℝ, ∀ v, b v = c := by
  obtain ⟨t⟩ := hconn.nonempty
  refine ⟨b ⟨t.val.val.1,first_vertex_mem S t⟩,?_⟩
  intro v
  obtain ⟨a,ha,hv⟩ := (mem_familyVertices S v.val).mp v.property
  let a' : S := ⟨a,ha⟩
  have hbase := gradient_zero_value_reachable S b hb a' t (hconn.preconnected a' t)
  obtain ⟨h₁,h₂⟩ := gradient_zero_eq_on_triangle S b hb a'
  rcases hv with hv | hv | hv
  · exact (congrArg b (Subtype.ext hv)).trans hbase
  · exact (congrArg b (Subtype.ext hv)).trans (h₁.symm.trans hbase)
  · exact (congrArg b (Subtype.ext hv)).trans (h₂.symm.trans (h₁.symm.trans hbase))

/-- The only kernel of the incidence gradient on a connected family is the constant line. -/
theorem finrank_gradient_ker (S : Finset (Triangle n))
    (hconn : (faceGraph S).Connected) :
    Module.finrank ℝ (LinearMap.ker (familyGradient S)) = 1 := by
  obtain ⟨t⟩ := hconn.nonempty
  let oneKer : LinearMap.ker (familyGradient S) :=
    ⟨fun _ => 1,by ext e; simp [familyGradient]⟩
  apply finrank_eq_one oneKer
  · intro h
    have hv := congrArg (fun x : LinearMap.ker (familyGradient S) =>
      x.val ⟨t.val.val.1,first_vertex_mem S t⟩) h
    norm_num [oneKer] at hv
  · intro b
    obtain ⟨c,hc⟩ := gradient_zero_constant S hconn b.val b.property
    refine ⟨c,?_⟩
    apply Subtype.ext
    ext v
    simpa [oneKer] using (hc v).symm

/-- The oriented incidence gradient in the actual support coordinates. -/
def familyGradientMatrix (S : Finset (Triangle n)) :
    Matrix (familyEdges S) (familyVertices S) ℝ := fun e v =>
  (if v = rightVertex S e then 1 else 0) - (if v = leftVertex S e then 1 else 0)

theorem familyGradientMatrix_mulVec (S : Finset (Triangle n))
    (b : familyVertices S → ℝ) :
    (familyGradientMatrix S).mulVec b = familyGradient S b := by
  ext e
  simp [Matrix.mulVec, dotProduct, familyGradientMatrix, sub_mul,
    Finset.sum_sub_distrib, familyGradient]

theorem familyGradientMatrix_mulVecLin (S : Finset (Triangle n)) :
    (familyGradientMatrix S).mulVecLin = familyGradient S := by
  apply LinearMap.ext
  intro b
  exact familyGradientMatrix_mulVec S b

theorem familyGradientMatrix_rank (S : Finset (Triangle n))
    (hconn : (faceGraph S).Connected) :
    (familyGradientMatrix S).rank + 1 = (familyVertices S).card := by
  have h := (familyGradient S).finrank_range_add_finrank_ker
  rw [finrank_gradient_ker S hconn, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at h
  rw [Matrix.rank, familyGradientMatrix_mulVecLin]
  exact h

/-- The triangle boundary matrix with all unused rows removed. -/
def familyBoundaryMatrix (S : Finset (Triangle n)) : Matrix (familyEdges S) S ℝ :=
  (BoundaryMatrices.triangleBoundary n).submatrix Subtype.val Subtype.val

theorem boundary_zero_off_familyEdges (S : Finset (Triangle n)) (t : S) (e : Edge n)
    (he : e ∉ familyEdges S) : BoundaryMatrices.triangleBoundary n e t.val = 0 := by
  rw [triangleBoundary_entry, boundaryCoefficient_eq_zero_of_not_contains]
  · rfl
  · intro ht
    exact he ((mem_familyEdges S e).mpr ⟨t.val,t.property,ht⟩)

theorem sum_familyEdges_eq (S : Finset (Triangle n)) (f : Edge n → ℝ)
    (hf : ∀ e, e ∉ familyEdges S → f e = 0) :
    (∑ e : familyEdges S, f e.val) = ∑ e : Edge n, f e := by
  calc
    _ = ∑ e ∈ familyEdges S, f e :=
      (Finset.sum_subtype (familyEdges S) (by intro e; rfl) f).symm
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun e _ he => hf e he)

theorem gradientMatrix_entry (S : Finset (Triangle n))
    (e : familyEdges S) (v : familyVertices S) :
    familyGradientMatrix S e v = BoundaryMatrices.edgeBoundary n v.val e.val := by
  simp only [familyGradientMatrix, BoundaryMatrices.edgeBoundary, leftVertex, rightVertex,
    Subtype.ext_iff]

/-- Triangle boundaries have zero boundary, including after restriction to their support. -/
theorem familyGradient_transpose_mul_boundary (S : Finset (Triangle n)) :
    (familyGradientMatrix S).transpose * familyBoundaryMatrix S = 0 := by
  ext v t
  change (∑ e : familyEdges S, familyGradientMatrix S e v *
    BoundaryMatrices.triangleBoundary n e.val t.val) = 0
  simp_rw [gradientMatrix_entry]
  calc
    _ = ∑ e : Edge n, BoundaryMatrices.edgeBoundary n v.val e *
        BoundaryMatrices.triangleBoundary n e t.val :=
      sum_familyEdges_eq S _ (by
        intro e he
        rw [boundary_zero_off_familyEdges S t e he, mul_zero])
    _ = 0 := congrFun₂ BoundaryMatrices.edgeBoundary_mul_triangleBoundary v.val t.val

/-- Deleting unused rows preserves independence of the actual boundary columns. -/
theorem familyBoundary_independent (S : Finset (Triangle n))
    (hlin : LinearIndependent ℝ (fun t : S => fun e : Edge n =>
      BoundaryMatrices.triangleBoundary n e t.val)) :
    LinearIndependent ℝ (familyBoundaryMatrix S).col := by
  apply Matrix.mulVec_injective_iff.mp
  intro a b hab
  apply Matrix.mulVec_injective_iff.mpr hlin
  ext e
  by_cases he : e ∈ familyEdges S
  · exact congrFun hab ⟨e,he⟩
  · change (∑ t : S, BoundaryMatrices.triangleBoundary n e t.val * a t) =
      ∑ t : S, BoundaryMatrices.triangleBoundary n e t.val * b t
    have hz : ∀ t : S, BoundaryMatrices.triangleBoundary n e t.val = 0 :=
      fun t => boundary_zero_off_familyEdges S t e he
    simp only [hz, zero_mul, Finset.sum_const_zero]

theorem familyBoundary_rank (S : Finset (Triangle n))
    (hlin : LinearIndependent ℝ (fun t : S => fun e : Edge n =>
      BoundaryMatrices.triangleBoundary n e t.val)) :
    (familyBoundaryMatrix S).rank = S.card := by
  have hinj := Matrix.mulVec_injective_iff.mpr (familyBoundary_independent S hlin)
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- Independent triangle boundaries lie in the cycle space of their connected support graph. -/
theorem connected_cycle_rank_bound (S : Finset (Triangle n))
    (hconn : (faceGraph S).Connected)
    (hlin : LinearIndependent ℝ (fun t : S => fun e : Edge n =>
      BoundaryMatrices.triangleBoundary n e t.val)) :
    S.card + (familyVertices S).card ≤ (familyEdges S).card + 1 := by
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero
    (familyGradient_transpose_mul_boundary S)
  rw [Matrix.rank_transpose, familyBoundary_rank S hlin, Fintype.card_coe] at h
  have hr := familyGradientMatrix_rank S hconn
  omega

/-- The support-vertex inequality used for each fixed coefficient degree. -/
theorem connected_contributing_vertices_bound {G : Type*} [AddCommGroup G] [Fintype G]
    (S : Finset (Triangle n)) (hconn : (faceGraph S).Connected)
    (hcount : assignmentCount (G := G) S ≠ 0)
    (hlin : LinearIndependent ℝ (fun t : S => fun e : Edge n =>
      BoundaryMatrices.triangleBoundary n e t.val)) :
    2 * (familyVertices S).card ≤ S.card + 2 := by
  have hcycle := connected_cycle_rank_bound S hconn hlin
  have hinc := twice_card_edges_le_three_card_faces S hcount
  omega

theorem connected_contributing_vertices_le_half {G : Type*} [AddCommGroup G] [Fintype G]
    (S : Finset (Triangle n)) (hconn : (faceGraph S).Connected)
    (hcount : assignmentCount (G := G) S ≠ 0)
    (hlin : LinearIndependent ℝ (fun t : S => fun e : Edge n =>
      BoundaryMatrices.triangleBoundary n e t.val)) :
    (familyVertices S).card ≤ 1 + S.card / 2 := by
  have h := connected_contributing_vertices_bound S hconn hcount hlin
  omega

end Hypertrees.CochainCoefficients

#print axioms Hypertrees.CochainCoefficients.finrank_gradient_ker
#print axioms Hypertrees.CochainCoefficients.connected_cycle_rank_bound
#print axioms Hypertrees.CochainCoefficients.connected_contributing_vertices_bound
