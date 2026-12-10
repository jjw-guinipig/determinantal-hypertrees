import Hypertrees.OrthonormalCycleBasis
import Hypertrees.WeightedGramExpansion
import Hypertrees.UniformCochains

/-!
# The actual cochain determinant polynomial

The polynomial is formed on the full edge space from the genuine triangle
boundary columns. Its value at one is the normalized determinantal descent
weight, and uniform edge-label sampling turns class sums into expectations.
-/

open scoped BigOperators Classical
open Polynomial

noncomputable section

namespace Hypertrees

namespace WeightedGram

/-- On a coordinate space where the unweighted Gram matrix is `a I`,
centering subtracts the identity at evaluation point one. -/
theorem eval_centered_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (J : Matrix ι κ ℝ) (Y : Finset κ) (q a : ℝ) (ha : a ≠ 0)
    (hgram : J * J.transpose = a • (1 : Matrix ι ι ℝ)) :
    (polynomial J (fun t => a⁻¹ * (q * (if t ∈ Y then 1 else 0) - 1))).eval 1 =
      q ^ Fintype.card ι *
        (a⁻¹ • (Determinantal.restrictColumns J Y *
          (Determinantal.restrictColumns J Y).transpose)).det := by
  rw [eval_polynomial, one_smul, matrix_smul, matrix_centered_indicator, hgram]
  have hm : (1 : Matrix ι ι ℝ) +
      a⁻¹ • (q • (Determinantal.restrictColumns J Y *
        (Determinantal.restrictColumns J Y).transpose) - a • 1) =
      q • (a⁻¹ • (Determinantal.restrictColumns J Y *
        (Determinantal.restrictColumns J Y).transpose)) := by
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ ha, one_smul]
    rw [mul_comm a⁻¹ q]
    abel
  rw [hm, Matrix.det_smul]

end WeightedGram

namespace CochainWeightPolynomial

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- The centered indicator of an allowed triangle. -/
def weight (c : CochainClass (n+1) G) (t : Triangle (n+1)) : ℝ :=
  (Fintype.card G : ℝ) * (if t ∈ c.allowedTriangles then 1 else 0) - 1

/-- The actual centered upper Gram matrix on the full edge space. -/
def centeredMatrix (c : CochainClass (n+1) G) : Matrix (Edge (n+1)) (Edge (n+1)) ℝ :=
  ((n : ℝ) + 1)⁻¹ • WeightedGram.matrix
    (BoundaryMatrices.triangleBoundary (n+1)) (weight c)

/-- The determinant polynomial `D_f(z) = det(I + z H_f)`. -/
def polynomial (c : CochainClass (n+1) G) : ℝ[X] :=
  WeightedGram.polynomial (BoundaryMatrices.triangleBoundary (n+1))
    (fun t => ((n : ℝ) + 1)⁻¹ * weight c t)

theorem eval_eq_det (c : CochainClass (n+1) G) (z : ℝ) :
    (polynomial c).eval z = (1 + z • centeredMatrix c).det := by
  rw [polynomial, WeightedGram.eval_polynomial, WeightedGram.matrix_smul]
  rfl

@[simp] theorem eval_zero (c : CochainClass (n+1) G) : (polynomial c).eval 0 = 1 := by
  simp [eval_eq_det]

/-- The full-edge determinant polynomial has the exact value `q^r P_n(f)`.
The reduction to cycle coordinates uses a proved full orthonormal basis. -/
theorem eval_one (c : CochainClass (n+1) G) :
    (polynomial c).eval 1 = (Fintype.card G : ℝ) ^ n.choose 2 *
      CochainMoments.descentProbability (BoundaryModel.law n) c := by
  obtain ⟨B, hB, hD, hspan⟩ := BoundaryMatrices.exists_orthonormal_cycle_basis n
  unfold polynomial
  rw [BoundaryMatrices.triangleBoundary_eq_cycle_mul B hB hspan,
    WeightedGram.polynomial_orthonormal_embedding B hB]
  have hgram : BoundaryMatrices.cycleBoundary B * (BoundaryMatrices.cycleBoundary B).transpose =
      ((n : ℝ) + 1) • (1 : Matrix (Edge n) (Edge n) ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      BoundaryMatrices.cycleBoundary_gram_of_incidence B hB hD
  unfold weight
  rw [WeightedGram.eval_centered_one _ _ _ _ (by positivity) hgram, card_edge]
  congr 1
  exact (BoundaryMatrices.hypertree_containment_orthonormal B hB hD c.allowedTriangles).symm

/-- Nonnegativity at the probability specialization is a consequence of the
actual containment law. It is not asserted for arbitrary real evaluation points. -/
theorem eval_one_nonneg (c : CochainClass (n+1) G) : 0 ≤ (polynomial c).eval 1 := by
  rw [eval_one]
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    ((BoundaryModel.law n).prob_nonneg _)

/-- The class-sum/independent-edge expectation identity of the paper. -/
theorem weighted_class_sum (F : CochainClass (n+1) G → ℝ) :
    (∑ c : CochainClass (n+1) G,
      CochainMoments.descentProbability (BoundaryModel.law n) c * F c) =
      (UniformCochains.law (n+1) G).expect
        (fun f => (polynomial (CochainClass.mk f)).eval 1 * F (CochainClass.mk f)) := by
  simp_rw [eval_one, mul_assoc]
  rw [FiniteLaw.expect_const_mul]
  exact UniformCochains.sum_class_statistic n G
    (fun c => CochainMoments.descentProbability (BoundaryModel.law n) c * F c)

/-- In particular, the total descent weight of any collection of classes is
an expectation of the actual determinant polynomial. -/
theorem class_weight_eq_expect (C : Set (CochainClass (n+1) G)) :
    (∑ c : CochainClass (n+1) G,
      if c ∈ C then CochainMoments.descentProbability (BoundaryModel.law n) c else 0) =
      (UniformCochains.law (n+1) G).expect
        (fun f => if CochainClass.mk f ∈ C then
          (polynomial (CochainClass.mk f)).eval 1 else 0) := by
  simpa only [mul_ite, mul_one, mul_zero] using
    weighted_class_sum (n := n) (G := G) (fun c => if c ∈ C then 1 else 0)

end CochainWeightPolynomial
end Hypertrees
