import Hypertrees.CoordinateLawIdentification
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Existence of orthonormal cycle coordinates

The integral star columns are linearly independent over the reals. Their
span inherits the Euclidean inner product and has an orthonormal basis of
the same cardinality. This supplies the coordinate matrices used by the
coordinate-free containment formula without an existence assumption.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.BoundaryMatrices

/-- Star cycle vectors in the Euclidean edge space. -/
def starVector (n : ℕ) (d : Edge n) : EuclideanSpace ℝ (Edge (n + 1)) :=
  WithLp.toLp 2 (fun e => starBasisMatrix n e d)

@[simp] theorem starVector_liftEdge (n : ℕ) (d e : Edge n) :
    starVector n d (liftEdge e) = if e = d then 1 else 0 := by
  have h := congrFun₂ (BoundaryModel.star_minor n) e d
  rw [star_matrix_eq_submatrix] at h
  simpa [starVector, starBasisMatrix, Matrix.submatrix_apply, Matrix.one_apply] using h

/-- Independence of the star cycle columns follows from their identity restriction. -/
theorem starVector_linearIndependent (n : ℕ) : LinearIndependent ℝ (starVector n) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha d
  have h := congrArg (fun x : EuclideanSpace ℝ (Edge (n + 1)) => x (liftEdge d)) ha
  simpa using h

/-- The incidence linear map on Euclidean edge coordinates. -/
def euclideanVertexBoundary (n : ℕ) :
    EuclideanSpace ℝ (Edge (n + 1)) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  (edgeBoundary (n + 1)).mulVecLin.comp
    (WithLp.linearEquiv 2 ℝ (Edge (n + 1) → ℝ)).toLinearMap

/-- The star span is a subspace of the actual incidence kernel. -/
theorem star_span_le_kernel (n : ℕ) :
    Submodule.span ℝ (Set.range (starVector n)) ≤ LinearMap.ker (euclideanVertexBoundary n) := by
  rw [Submodule.span_le]
  rintro _ ⟨d, rfl⟩
  change euclideanVertexBoundary n (starVector n d) = 0
  funext i
  exact congrFun₂ (edgeBoundary_mul_triangleBoundary (n := n + 1)) i
    (BoundaryModel.starTriangle d)

/-- The star vectors span exactly the real cycle space. -/
theorem star_span_eq_kernel (n : ℕ) :
    Submodule.span ℝ (Set.range (starVector n)) = LinearMap.ker (euclideanVertexBoundary n) := by
  apply le_antisymm (star_span_le_kernel n)
  intro x hx
  have hx' : (edgeBoundary (n + 1)).mulVec (fun e => x e) = 0 := hx
  obtain ⟨a, ha⟩ := exists_star_coordinates (fun e => x e) hx'
  have hxsum : (∑ d, a d • starVector n d) = x := by
    ext e
    have he := congrFun ha e
    simpa [Matrix.mulVec, dotProduct, starVector, mul_comm] using he
  rw [← hxsum]
  apply Submodule.sum_mem
  intro d _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self d))

/-- A full orthonormal system of cycles exists, with exactly the cycle rank many columns. -/
theorem exists_orthonormal_cycle_basis (n : ℕ) :
    ∃ B : Matrix (Edge (n + 1)) (Edge n) ℝ,
      B.transpose * B = 1 ∧ edgeBoundary (n + 1) * B = 0 ∧
      ∀ x : Edge (n + 1) → ℝ, (edgeBoundary (n + 1)).mulVec x = 0 →
        ∃ a : Edge n → ℝ, B.mulVec a = x := by
  let P := Submodule.span ℝ (Set.range (starVector n))
  have hdim : Module.finrank ℝ P = Fintype.card (Edge n) :=
    Module.finrank_eq_card_basis (Module.Basis.span (starVector_linearIndependent n))
  let e : Fin (Module.finrank ℝ P) ≃ Edge n :=
    Fintype.equivOfCardEq (by simpa using hdim)
  let b : OrthonormalBasis (Edge n) ℝ P := (stdOrthonormalBasis ℝ P).reindex e
  let B : Matrix (Edge (n + 1)) (Edge n) ℝ := fun i j => (b j : EuclideanSpace ℝ (Edge (n + 1))) i
  refine ⟨B, ?_, ?_, ?_⟩
  · ext i j
    have h := b.inner_eq_ite i j
    have h' : (∑ k, B k j * B k i) = if i = j then 1 else 0 := h
    change (∑ k, B k i * B k j) = if i = j then 1 else 0
    calc
      _ = ∑ k, B k j * B k i := Finset.sum_congr rfl (fun k _ => mul_comm _ _)
      _ = _ := h'
  · ext i j
    have hmem := star_span_le_kernel n (b j).property
    exact congrFun (LinearMap.mem_ker.mp hmem) i
  · intro x hx
    have hxmem : WithLp.toLp 2 x ∈ P := by
      rw [show P = LinearMap.ker (euclideanVertexBoundary n) from star_span_eq_kernel n]
      exact hx
    let z : P := ⟨WithLp.toLp 2 x, hxmem⟩
    refine ⟨fun j => b.repr z j, ?_⟩
    funext i
    have h := congrArg (fun y : P => (y : EuclideanSpace ℝ (Edge (n + 1))) i) (b.sum_repr z)
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    have h' : (∑ j, b.repr z j * B i j) = x i := h
    change (∑ j, B i j * b.repr z j) = x i
    calc
      _ = ∑ j, b.repr z j * B i j := Finset.sum_congr rfl (fun j _ => mul_comm _ _)
      _ = _ := h'

/-- Existence in the matrix form used by the containment theorem. -/
theorem exists_orthonormal_cycle_matrix (n : ℕ) :
    ∃ B : Matrix (Edge (n + 1)) (Edge n) ℝ,
      B.transpose * B = 1 ∧ edgeBoundary (n + 1) * B = 0 := by
  obtain ⟨B, hB, hD, _⟩ := exists_orthonormal_cycle_basis n
  exact ⟨B, hB, hD⟩

end Hypertrees.BoundaryMatrices

#print axioms Hypertrees.BoundaryMatrices.exists_orthonormal_cycle_matrix
#print axioms Hypertrees.BoundaryMatrices.exists_orthonormal_cycle_basis
