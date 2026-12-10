import Hypertrees.BoundaryMatrices
import Hypertrees.BoundaryModel
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Kalai's normalizing constant in the integral star coordinates

We compute the Gram determinant of the actual triangle boundary matrix. The
complete-graph incidence identity reduces it to a determinant of size `n`,
which is evaluated using the matrix determinant lemma.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees
namespace BoundaryMatrices

/-- An edge among the vertices other than the anchor. -/
def liftEdge {n : ℕ} (e : Edge n) : Edge (n + 1) :=
  ⟨(e.val.1.succ, e.val.2.succ), Fin.succ_lt_succ_iff.mpr e.property⟩

theorem liftEdge_injective {n : ℕ} : Function.Injective (@liftEdge n) := by
  intro e d h
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  apply Prod.ext
  · exact Fin.succ_injective _ (congrArg Prod.fst h')
  · exact Fin.succ_injective _ (congrArg Prod.snd h')

/-- Integral star coordinates are restriction to the non-anchor edges. -/
theorem star_matrix_eq_submatrix (n : ℕ) :
    BoundaryModel.matrix n = (triangleBoundary (n + 1)).submatrix liftEdge id := by
  ext e t
  rw [Matrix.submatrix_apply, triangleBoundary_eq_integral]
  rfl

/-- The vertex Gram matrix of the complete graph. -/
theorem vertex_gram (n : ℕ) :
    edgeBoundary n * (edgeBoundary n).transpose =
      (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.of (fun _ _ => 1) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro y
  have hdy : (edgeBoundary n).transpose.mulVec y = edgeValues (Cochain.gauge 0 y) := by
    funext e
    rw [transpose_edgeBoundary_mulVec]
    simp [edgeValues]
  rw [← Matrix.mulVec_mulVec, hdy, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  funext i
  rw [edgeBoundary_mulVec]
  simp only [Cochain.gauge_apply, Cochain.zero_apply, zero_add,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.of_apply, one_mul]
  ring_nf

/-- The Hodge identity restricted to the non-anchor edge coordinates. -/
theorem star_gram_hodge (n : ℕ) :
    BoundaryModel.matrix n * (BoundaryModel.matrix n).transpose +
      (edgeBoundary n).transpose * edgeBoundary n =
      ((n : ℝ) + 1) • (1 : Matrix (Edge n) (Edge n) ℝ) := by
  ext e d
  have h := congrFun₂ (complete_boundary_hodge (n := n + 1)) (liftEdge e) (liftEdge d)
  have hlow : ((edgeBoundary (n + 1)).transpose * edgeBoundary (n + 1))
      (liftEdge e) (liftEdge d) = ((edgeBoundary n).transpose * edgeBoundary n) e d := by
    change (∑ i : Fin (n + 1), edgeBoundary (n + 1) i (liftEdge e) *
      edgeBoundary (n + 1) i (liftEdge d)) =
      ∑ i : Fin n, edgeBoundary n i e * edgeBoundary n i d
    rw [Fin.sum_univ_succ]
    simp [edgeBoundary, liftEdge, Ne.symm (Fin.succ_ne_zero e.val.1),
      Ne.symm (Fin.succ_ne_zero e.val.2)]
  have hone : (1 : Matrix (Edge (n + 1)) (Edge (n + 1)) ℝ) (liftEdge e) (liftEdge d) =
      (1 : Matrix (Edge n) (Edge n) ℝ) e d := by
    simp only [Matrix.one_apply, liftEdge_injective.eq_iff]
  have hupper : (BoundaryModel.matrix n * (BoundaryModel.matrix n).transpose) e d =
      (triangleBoundary (n + 1) * (triangleBoundary (n + 1)).transpose)
        (liftEdge e) (liftEdge d) := by
    rw [star_matrix_eq_submatrix]
    rfl
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_add,
    Nat.cast_one, hlow, hone, hupper] using h

/-- Determinant of the identity plus the constant-one matrix. -/
theorem det_one_add_ones (n : ℕ) :
    (1 + Matrix.of (fun (_ _ : Fin n) => (1 : ℝ))).det = (n : ℝ) + 1 := by
  have hmul : Matrix.replicateCol Unit (fun (_ : Fin n) => (1 : ℝ)) *
      Matrix.replicateRow Unit (fun (_ : Fin n) => (1 : ℝ)) =
      Matrix.of (fun (_ _ : Fin n) => (1 : ℝ)) := by
    ext i j
    simp [Matrix.mul_apply]
  have h := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit)
    (fun (_ : Fin n) => (1 : ℝ)) (fun (_ : Fin n) => (1 : ℝ))
  simpa [hmul, dotProduct, add_comm] using h

end BoundaryMatrices

namespace BoundaryModel

/-- The Gram normalizer of the integral boundary matrix. -/
theorem gram_det (n : ℕ) :
    (matrix n * (matrix n).transpose).det = ((n : ℝ) + 1) ^ ((n - 1).choose 2) := by
  let c : ℝ := (n : ℝ) + 1
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hg : matrix n * (matrix n).transpose =
      c • (1 : Matrix (Edge n) (Edge n) ℝ) -
        (BoundaryMatrices.edgeBoundary n).transpose * BoundaryMatrices.edgeBoundary n :=
    eq_sub_iff_add_eq.mpr (BoundaryMatrices.star_gram_hodge n)
  have hscale : c • (1 : Matrix (Edge n) (Edge n) ℝ) -
      (BoundaryMatrices.edgeBoundary n).transpose * BoundaryMatrices.edgeBoundary n =
      c • (1 - (c⁻¹ • (BoundaryMatrices.edgeBoundary n).transpose) *
        BoundaryMatrices.edgeBoundary n) := by
    rw [Matrix.smul_mul, smul_sub, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hrest : (1 : Matrix (Fin n) (Fin n) ℝ) -
      c⁻¹ • ((n : ℝ) • 1 - Matrix.of (fun _ _ => 1)) =
      c⁻¹ • (1 + Matrix.of (fun _ _ => 1)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.of_apply, smul_eq_mul]
    dsimp [c]
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
    ring_nf
  rw [hg, hscale, Matrix.det_smul, Matrix.det_one_sub_mul_comm,
    Matrix.mul_smul, BoundaryMatrices.vertex_gram, hrest, Matrix.det_smul,
    BoundaryMatrices.det_one_add_ones, Fintype.card_fin, card_edge]
  change c ^ n.choose 2 * (c⁻¹ ^ n * c) = c ^ (n - 1).choose 2
  cases n with
  | zero => norm_num
  | succ k =>
      have hexp : (k + 1).choose 2 + 1 = (k + 1) + k.choose 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
        change k + k.choose 2 + 1 = k + 1 + k.choose 2
        omega
      calc
        c ^ (k + 1).choose 2 * (c⁻¹ ^ (k + 1) * c) =
            c ^ ((k + 1).choose 2 + 1) * (c ^ (k + 1))⁻¹ := by
              rw [pow_add, pow_one, inv_pow]
              ring_nf
        _ = c ^ ((k + 1) + k.choose 2) * (c ^ (k + 1))⁻¹ := by rw [hexp]
        _ = c ^ k.choose 2 := by
          rw [pow_add]
          field_simp [hc]
        _ = c ^ ((k + 1 - 1).choose 2) := by simp

end BoundaryModel
end Hypertrees

#print axioms Hypertrees.BoundaryModel.gram_det
