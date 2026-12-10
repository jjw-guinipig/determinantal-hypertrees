import Hypertrees.KalaiNormalizer
import Hypertrees.CoordinateInvariance

/-!
# The determinantal law in orthonormal cycle coordinates

The star triangles give an actual basis matrix `S`, and every triangle
boundary satisfies `J = S C` in its integral star coordinates `C`. Any
orthonormal system of cycles of the full cycle rank therefore defines the
same determinantal law. Nonsingularity of the coordinate change is proved,
not assumed.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.BoundaryMatrices

/-- The real columns of the integral star basis. -/
def starBasisMatrix (n : ℕ) : Matrix (Edge (n + 1)) (Edge n) ℝ :=
  (triangleBoundary (n + 1)).submatrix id BoundaryModel.starTriangle

/-- All actual triangle boundaries expand in the star basis. -/
theorem triangleBoundary_eq_star_mul (n : ℕ) :
    triangleBoundary (n + 1) = starBasisMatrix n * BoundaryModel.matrix n := by
  ext e t
  have h := congrArg (fun z : CycleLattice (n + 1) =>
    (z.val e.val.1 e.val.2 : ℝ)) (CycleLattice.star_expansion t.boundary)
  rw [triangleBoundary_eq_integral]
  rw [h]
  change ((cycleSubgroup (n + 1)).subtype
    (∑ d : Edge n, (CycleLattice.starCoordinates n t.boundary d) •
      CycleLattice.triangle 0 d.val.1.succ d.val.2.succ) e.val.1 e.val.2 : ℝ) = _
  simp only [map_sum, map_zsmul, Finset.sum_apply,
    zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply, Int.cast_sum, Int.cast_mul, Matrix.mul_apply,
    starBasisMatrix, Matrix.submatrix_apply, id_eq, BoundaryModel.matrix]
  apply Finset.sum_congr rfl
  intro d _
  rw [triangleBoundary_eq_integral]
  simp only [BoundaryModel.starTriangle, Triangle.boundary]
  simp [mul_comm]

/-- The actual orthonormal coordinates differ from the integral coordinates by a square matrix. -/
theorem cycleBoundary_eq_change_mul {n : ℕ}
    (B : Matrix (Edge (n + 1)) (Edge n) ℝ) :
    cycleBoundary B = (B.transpose * starBasisMatrix n) * BoundaryModel.matrix n := by
  unfold cycleBoundary
  rw [triangleBoundary_eq_star_mul, Matrix.mul_assoc]

/-- Every real cycle has coordinates in the actual star basis. -/
theorem exists_star_coordinates {n : ℕ} (x : Edge (n + 1) → ℝ)
    (hx : (edgeBoundary (n + 1)).mulVec x = 0) :
    ∃ a : Edge n → ℝ, (starBasisMatrix n).mulVec a = x := by
  have hcycle := (isCycle_iff_incidence_kernel x).2 hx
  obtain ⟨y, hy⟩ := (isCycle_iff_exists_triangle_boundary (Nat.succ_pos n) x).1 hcycle
  refine ⟨(BoundaryModel.matrix n).mulVec y, ?_⟩
  rw [Matrix.mulVec_mulVec, ← triangleBoundary_eq_star_mul]
  exact hy

/-- A full orthonormal cycle basis reconstructs the original boundary matrix. -/
theorem triangleBoundary_eq_cycle_mul {n : ℕ}
    (B : Matrix (Edge (n + 1)) (Edge n) ℝ)
    (hB : B.transpose * B = 1)
    (hspan : ∀ x : Edge (n + 1) → ℝ, (edgeBoundary (n + 1)).mulVec x = 0 →
      ∃ a : Edge n → ℝ, B.mulVec a = x) :
    triangleBoundary (n + 1) = B * cycleBoundary B := by
  ext e t
  have hx : (edgeBoundary (n + 1)).mulVec (fun e => triangleBoundary (n + 1) e t) = 0 := by
    funext i
    exact congrFun₂ (edgeBoundary_mul_triangleBoundary (n := n + 1)) i t
  obtain ⟨a, ha⟩ := hspan _ hx
  have hproject : B.mulVec (B.transpose.mulVec
      (fun e => triangleBoundary (n + 1) e t)) =
      fun e => triangleBoundary (n + 1) e t := by
    rw [← ha, Matrix.mulVec_mulVec a B.transpose B, hB, Matrix.one_mulVec]
  exact (congrFun hproject e).symm

/-- For a full-rank orthonormal cycle system the coordinate change is nonsingular. -/
theorem cycle_change_det_ne_zero {n : ℕ}
    (B : Matrix (Edge (n + 1)) (Edge n) ℝ)
    (hB : B.transpose * B = 1)
    (hD : edgeBoundary (n + 1) * B = 0) :
    (B.transpose * starBasisMatrix n).det ≠ 0 := by
  have hcycles : ∀ j, Cochain.IsCycle (cochainOfEdges (fun e => B e j)) := by
    intro j
    apply (isCycle_iff_incidence_kernel _).2
    funext i
    exact congrFun₂ hD i j
  have hpos := cycleBoundary_gram_det_pos (Nat.succ_pos n) B hB hcycles
  rw [cycleBoundary_eq_change_mul, Determinantal.gram_det_mul_left] at hpos
  intro h
  rw [h, zero_pow (by decide : 2 ≠ 0), zero_mul] at hpos
  exact lt_irrefl 0 hpos

/-- The normalized subset law in orthonormal cycle coordinates is the actual hypertree law. -/
theorem cycleBoundary_subsetLaw {n : ℕ}
    (B : Matrix (Edge (n + 1)) (Edge n) ℝ)
    (hB : B.transpose * B = 1)
    (hD : edgeBoundary (n + 1) * B = 0)
    (hpos : 0 < (cycleBoundary B * (cycleBoundary B).transpose).det) :
    Determinantal.subsetLaw (cycleBoundary B) hpos = BoundaryModel.law n := by
  have heq := cycleBoundary_eq_change_mul B
  have hU := cycle_change_det_ne_zero B hB hD
  simpa only [← heq, BoundaryModel.law] using
    Determinantal.subsetLaw_mul_left _ hU _ (BoundaryModel.gram_det_pos n)

/-- The paper's determinant containment formula for the actual hypertree law. -/
theorem hypertree_containment_orthonormal {n : ℕ}
    (B : Matrix (Edge (n + 1)) (Edge n) ℝ)
    (hB : B.transpose * B = 1)
    (hD : edgeBoundary (n + 1) * B = 0)
    (Y : Finset (Triangle (n + 1))) :
    (BoundaryModel.law n).prob (fun T => T ⊆ Y) =
      (((n : ℝ) + 1)⁻¹ •
        (Determinantal.restrictColumns (cycleBoundary B) Y *
          (Determinantal.restrictColumns (cycleBoundary B) Y).transpose)).det := by
  have hcycles : ∀ j, Cochain.IsCycle (cochainOfEdges (fun e => B e j)) := by
    intro j
    apply (isCycle_iff_incidence_kernel _).2
    funext i
    exact congrFun₂ hD i j
  have hpos := cycleBoundary_gram_det_pos (Nat.succ_pos n) B hB hcycles
  rw [← cycleBoundary_subsetLaw B hB hD hpos]
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] using
    cycleBoundary_containment (Nat.succ_pos n) B hB hcycles Y

end Hypertrees.BoundaryMatrices

#print axioms Hypertrees.BoundaryMatrices.hypertree_containment_orthonormal
