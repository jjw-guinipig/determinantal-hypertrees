import Hypertrees.MatrixHadamardFischer
import Hypertrees.SupportGram

/-!
# Removing the cut-space completion on support coordinates

A concrete congruence replaces the lower boundary projection by its
restriction to the zero edges. Its determinant is the squared determinant
of the complement of the normalized support Laplacian.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.SupportProjection

section Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem completion_congruence
    (C D Q : Matrix ι ι ℝ) (hD : D.transpose = D) (hQ : Q.transpose = Q)
    (hDD : D * D = D) (hDC : D * C = 0) (hCD : C * D = 0) :
    (1 - Q * D) * (C + D) * (1 - Q * D).transpose =
      C + (1 - Q) * D * (1 - Q) := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hD, hQ]
  have hleft : (1 - Q * D) * (C + D) = C + D - Q * D := by
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_assoc,
      hDC, hDD, Matrix.mul_zero]
    abel
  rw [hleft]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.add_mul, Matrix.mul_assoc, ← Matrix.mul_assoc C D Q, hCD,
    Matrix.zero_mul, ← Matrix.mul_assoc D D Q, hDD]
  noncomm_ring

theorem det_completion_congruence
    (C D Q : Matrix ι ι ℝ) (hD : D.transpose = D) (hQ : Q.transpose = Q)
    (hDD : D * D = D) (hDC : D * C = 0) (hCD : C * D = 0) :
    (C + (1 - Q) * D * (1 - Q)).det =
      (1 - Q * D).det ^ 2 * (C + D).det := by
  rw [← completion_congruence C D Q hD hQ hDD hDC hCD]
  simp only [Matrix.det_mul, Matrix.det_transpose]
  ring

end Algebra

variable {n : ℕ} {G : Type*} [AddCommGroup G]

/-- Orthogonal projection onto the real cut space of the complete graph. -/
def cutProjection (n : ℕ) : Matrix (Edge (n+1)) (Edge (n+1)) ℝ :=
  ((n : ℝ) + 1)⁻¹ •
    ((BoundaryMatrices.edgeBoundary (n+1)).transpose *
      BoundaryMatrices.edgeBoundary (n+1))

/-- Projection onto the coordinates of the nonzero increasing edges. -/
def supportProjection (f : Cochain n G) : Matrix (Edge n) (Edge n) ℝ :=
  Matrix.diagonal (fun e => if f e.val.1 e.val.2 ≠ 0 then 1 else 0)

/-- The normalized allowed upper boundary Gram matrix. -/
def upperMatrix (Y : Finset (Triangle (n+1))) :
    Matrix (Edge (n+1)) (Edge (n+1)) ℝ :=
  ((n : ℝ) + 1)⁻¹ •
    (Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary (n+1)) Y *
      (Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary (n+1)) Y).transpose)

theorem cutProjection_transpose (n : ℕ) : (cutProjection n).transpose = cutProjection n := by
  simp [cutProjection, Matrix.transpose_mul]

theorem supportProjection_transpose (f : Cochain n G) :
    (supportProjection f).transpose = supportProjection f := by
  simp [supportProjection]

theorem upperMatrix_transpose (Y : Finset (Triangle (n+1))) :
    (upperMatrix Y).transpose = upperMatrix Y := by
  simp [upperMatrix, Matrix.transpose_mul]

theorem edgeBoundary_mul_restrict (Y : Finset (Triangle n)) :
    BoundaryMatrices.edgeBoundary n *
      Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary n) Y = 0 := by
  ext i t
  exact congrFun (congrFun (BoundaryMatrices.edgeBoundary_mul_triangleBoundary (n := n)) i) t.val

theorem cutProjection_mul_upperMatrix (Y : Finset (Triangle (n+1))) :
    cutProjection n * upperMatrix Y = 0 := by
  unfold cutProjection upperMatrix
  rw [Matrix.smul_mul, Matrix.mul_smul]
  have hz : (BoundaryMatrices.edgeBoundary (n+1)).transpose *
      BoundaryMatrices.edgeBoundary (n+1) *
        (Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary (n+1)) Y *
          (Determinantal.restrictColumns (BoundaryMatrices.triangleBoundary (n+1)) Y).transpose) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (BoundaryMatrices.edgeBoundary (n+1)),
      edgeBoundary_mul_restrict, Matrix.zero_mul, Matrix.mul_zero]
  rw [hz, smul_zero, smul_zero]

theorem upperMatrix_mul_cutProjection (Y : Finset (Triangle (n+1))) :
    upperMatrix Y * cutProjection n = 0 := by
  have h := congrArg Matrix.transpose (cutProjection_mul_upperMatrix Y)
  simpa only [Matrix.transpose_mul, cutProjection_transpose, upperMatrix_transpose,
    Matrix.transpose_zero] using h

theorem cutProjection_idempotent (n : ℕ) :
    cutProjection n * cutProjection n = cutProjection n := by
  let C : Matrix (Edge (n+1)) (Edge (n+1)) ℝ :=
    ((n : ℝ) + 1)⁻¹ • (BoundaryMatrices.triangleBoundary (n+1) *
      (BoundaryMatrices.triangleBoundary (n+1)).transpose)
  have hCD : cutProjection n * C = 0 := by
    unfold cutProjection C
    rw [Matrix.smul_mul, Matrix.mul_smul]
    have hz : (BoundaryMatrices.edgeBoundary (n+1)).transpose *
        BoundaryMatrices.edgeBoundary (n+1) *
          (BoundaryMatrices.triangleBoundary (n+1) *
            (BoundaryMatrices.triangleBoundary (n+1)).transpose) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (BoundaryMatrices.edgeBoundary (n+1)),
        BoundaryMatrices.edgeBoundary_mul_triangleBoundary, Matrix.zero_mul, Matrix.mul_zero]
    rw [hz, smul_zero, smul_zero]
  have hone : C + cutProjection n = 1 := by
    dsimp only [C]
    rw [cutProjection, ← smul_add, BoundaryMatrices.complete_boundary_hodge,
      Nat.cast_add, Nat.cast_one, smul_smul, inv_mul_cancel₀ (by positivity :
        (n : ℝ) + 1 ≠ 0), one_smul]
  have h := congrArg (fun M => cutProjection n * M) hone
  simpa only [Matrix.mul_add, hCD, zero_add, Matrix.mul_one] using h

theorem upper_add_cut_eq_completed (Y : Finset (Triangle (n+1))) :
    upperMatrix Y + cutProjection n = BoundaryMatrices.completedMatrix Y := by
  simp only [upperMatrix, cutProjection, BoundaryMatrices.completedMatrix, smul_add]

/-- The support graph Laplacian, formed from the actual incidence columns. -/
def supportLaplacian (f : Cochain n G) : Matrix (Fin n) (Fin n) ℝ :=
  BoundaryMatrices.edgeBoundary n * supportProjection f *
    (BoundaryMatrices.edgeBoundary n).transpose

theorem det_cut_complement (f : Cochain (n+1) G) :
    (1 - supportProjection f * cutProjection n).det =
      (1 - ((n : ℝ) + 1)⁻¹ • supportLaplacian f).det := by
  let A := ((n : ℝ) + 1)⁻¹ •
    (supportProjection f * (BoundaryMatrices.edgeBoundary (n+1)).transpose)
  let B := BoundaryMatrices.edgeBoundary (n+1)
  have hAB : A * B = supportProjection f * cutProjection n := by
    simp only [A, B, cutProjection, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hBA : B * A = ((n : ℝ) + 1)⁻¹ • supportLaplacian f := by
    simp only [A, B, supportLaplacian, Matrix.mul_smul, Matrix.mul_assoc]
  rw [← hAB, Matrix.det_one_sub_mul_comm, hBA]

end Hypertrees.SupportProjection
