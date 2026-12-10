import Hypertrees.SupportProjectionDeterminant

/-!
# The actual support-block weight

The support principal block is the restricted boundary Gram matrix.
Hadamard--Fischer therefore bounds the descent probability times the
squared support-Laplacian determinant by the paper's weight `W_N(f)`.
-/

open scoped BigOperators Classical

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.SupportProjection

open SupportGram

variable {n : ℕ} {G : Type*} [AddCommGroup G]

theorem card_supportEdge (f : Cochain n G) :
    Fintype.card (SupportEdge f) = Cochain.supportCard f := by
  unfold Cochain.supportCard Cochain.support
  rw [Finset.card_filter, Fintype.card_subtype, Finset.card_filter]
  change (∑ e : {e : Fin n × Fin n // e.1 < e.2}, if f e.val.1 e.val.2 ≠ 0 then 1 else 0) = _
  rw [← Finset.sum_subtype (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2))
    (by simp) (fun e => if f e.1 e.2 ≠ 0 then (1 : ℕ) else 0), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp_all

@[simp] theorem mem_allowed_mk (f : Cochain (n+1) G) (t : Triangle (n+1)) :
    t ∈ (CochainClass.mk f).allowedTriangles ↔
      Cochain.curl f t.val.1 t.val.2.1 t.val.2.2 = 0 := by
  simp only [CochainClass.mem_allowedTriangles, CochainClass.evaluate_mk,
    Triangle.boundary, CycleLattice.evaluate_triangle]

def allowedEquiv (f : Cochain (n+1) G) :
    AllowedTriangle f ≃ (CochainClass.mk f).allowedTriangles :=
  Equiv.subtypeEquivRight (fun t => (mem_allowed_mk f t).symm)

theorem upper_support_block (f : Cochain (n+1) G) :
    (upperMatrix (CochainClass.mk f).allowedTriangles).submatrix
      (Subtype.val : SupportEdge f → Edge (n+1)) Subtype.val =
        ((n : ℝ) + 1)⁻¹ • gram f := by
  ext e d
  simp only [upperMatrix, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
    gram, Matrix.mul_apply, Matrix.transpose_apply]
  congr 1
  exact ((allowedEquiv f).sum_comp (fun t =>
    BoundaryMatrices.triangleBoundary (n+1) e.val t.val *
      BoundaryMatrices.triangleBoundary (n+1) d.val t.val)).symm

theorem zeroProjection_eq (f : Cochain n G) :
    1 - supportProjection f =
      Matrix.diagonal (fun e : Edge n => if f e.val.1 e.val.2 = 0 then 1 else 0) := by
  ext e d
  by_cases hed : e = d
  · subst d
    by_cases he : f e.val.1 e.val.2 = 0 <;>
      simp [supportProjection, he]
  · simp [supportProjection, hed]

/-- The completed upper matrix after deleting its lower completion on support rows. -/
def restrictedCompletion (f : Cochain (n+1) G) :
    Matrix (Edge (n+1)) (Edge (n+1)) ℝ :=
  upperMatrix (CochainClass.mk f).allowedTriangles +
    (1 - supportProjection f) * cutProjection n * (1 - supportProjection f)

theorem restrictedCompletion_posSemidef (f : Cochain (n+1) G) :
    (restrictedCompletion f).PosSemidef := by
  have h := (BoundaryMatrices.completedMatrix_posSemidef
    (CochainClass.mk f).allowedTriangles).mul_mul_conjTranspose_same
      (1 - supportProjection f * cutProjection n)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,
    ← upper_add_cut_eq_completed] at h
  rw [completion_congruence _ _ _ (cutProjection_transpose n)
    (supportProjection_transpose f) (cutProjection_idempotent n)
    (cutProjection_mul_upperMatrix _) (upperMatrix_mul_cutProjection _)] at h
  exact h

theorem restrictedCompletion_support (f : Cochain (n+1) G) :
    (restrictedCompletion f).submatrix
      (Subtype.val : SupportEdge f → Edge (n+1)) Subtype.val =
        ((n : ℝ) + 1)⁻¹ • gram f := by
  rw [← upper_support_block f]
  ext e d
  simp only [restrictedCompletion, Matrix.submatrix_apply, Matrix.add_apply,
    zeroProjection_eq, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp [e.property]

theorem restrictedCompletion_zero_diag (f : Cochain (n+1) G) (e : Edge (n+1))
    (he : f e.val.1 e.val.2 = 0) :
    restrictedCompletion f e e =
      ((BoundaryMatrices.triangleDegree (CochainClass.mk f).allowedTriangles e : ℝ) + 2) /
        ((n : ℝ) + 1) := by
  rw [← BoundaryMatrices.completedMatrix_diag, ← upper_add_cut_eq_completed]
  simp only [restrictedCompletion, zeroProjection_eq, Matrix.add_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp [he]

/-- The paper's auxiliary support weight, with `n+1` vertices. -/
def weight (f : Cochain (n+1) G) : ℝ :=
  ((n : ℝ) + 1)⁻¹ ^ Cochain.supportCard f * (gram f).det *
    ∏ e : {e : Edge (n+1) // f e.val.1 e.val.2 = 0},
      ((BoundaryMatrices.triangleDegree (CochainClass.mk f).allowedTriangles e.val : ℝ) + 2) /
        ((n : ℝ) + 1)

theorem weight_nonneg (f : Cochain (n+1) G) : 0 ≤ weight f := by
  unfold weight
  apply mul_nonneg
  · exact mul_nonneg (by positivity) (gram_det_nonneg f)
  · exact Finset.prod_nonneg (fun e _ => by positivity)

theorem det_restrictedCompletion_le_weight (f : Cochain (n+1) G) :
    (restrictedCompletion f).det ≤ weight f := by
  have h := MatrixHadamardFischer.det_le_principal_mul_prod
    (restrictedCompletion f) (restrictedCompletion_posSemidef f)
      (fun e => f e.val.1 e.val.2 ≠ 0)
  rw [restrictedCompletion_support, Matrix.det_smul, card_supportEdge] at h
  have hprod : (∏ e : {e : Edge (n+1) // ¬ f e.val.1 e.val.2 ≠ 0},
      restrictedCompletion f e.val e.val) =
      ∏ e : {e : Edge (n+1) // f e.val.1 e.val.2 = 0},
        ((BoundaryMatrices.triangleDegree (CochainClass.mk f).allowedTriangles e.val : ℝ) + 2) /
          ((n : ℝ) + 1) := by
    let e : {e : Edge (n+1) // ¬ f e.val.1 e.val.2 ≠ 0} ≃
        {e : Edge (n+1) // f e.val.1 e.val.2 = 0} :=
      Equiv.subtypeEquivRight (fun e => not_not)
    apply Fintype.prod_equiv e
    intro d
    exact restrictedCompletion_zero_diag f d.val (not_not.mp d.property)
  rw [hprod] at h
  exact h

/-- The exact determinant loss in restricting to the support block. -/
theorem descent_mul_support_laplacian_det_sq_le (f : Cochain (n+1) G) :
    CochainMoments.descentProbability (BoundaryModel.law n) (CochainClass.mk f) *
      (1 - ((n : ℝ) + 1)⁻¹ • supportLaplacian f).det ^ 2 ≤ weight f := by
  have heq := det_completion_congruence
    (upperMatrix (CochainClass.mk f).allowedTriangles) (cutProjection n)
    (supportProjection f) (cutProjection_transpose n) (supportProjection_transpose f)
    (cutProjection_idempotent n) (cutProjection_mul_upperMatrix _)
    (upperMatrix_mul_cutProjection _)
  rw [upper_add_cut_eq_completed, det_cut_complement,
    ← BoundaryMatrices.containment_eq_completed_det] at heq
  change (restrictedCompletion f).det =
    (1 - ((n : ℝ) + 1)⁻¹ • supportLaplacian f).det ^ 2 *
      CochainMoments.descentProbability (BoundaryModel.law n) (CochainClass.mk f) at heq
  rw [mul_comm, ← heq]
  exact det_restrictedCompletion_le_weight f

end Hypertrees.SupportProjection
