import Hypertrees.CochainWeightSpectrum
import Hypertrees.HermitianDeterminantBound
import Hypertrees.DescentHadamard
import Hypertrees.PolynomialCauchyBound
import Hypertrees.SparseMomentReduction

/-!
# Complex evaluation bounds for the actual cochain polynomial

The polynomial here is the same full-edge determinant used in the exact
coefficient identity and in `D_f(1) = q^r P_n(f)`.
The probability/Laplace estimates are not assumed or asserted in this file.
-/

open scoped BigOperators Classical
open Polynomial

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees.CochainWeightPolynomial

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- Complex evaluation of the actual real-coefficient determinant polynomial. -/
theorem eval₂_eq_det (c : CochainClass (n+1) G) (z : ℂ) :
    (polynomial c).eval₂ Complex.ofRealHom z =
      (1 + z • (centeredMatrix c).map Complex.ofRealHom).det := by
  have hpoly : polynomial c =
      (1 + (X : ℝ[X]) • (centeredMatrix c).map C).det := by
    unfold polynomial WeightedGram.polynomial centeredMatrix
    rw [WeightedGram.matrix_smul]
  rw [hpoly]
  change (Polynomial.eval₂RingHom Complex.ofRealHom z)
    (1 + (X : ℝ[X]) • (centeredMatrix c).map C).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change Polynomial.eval₂ Complex.ofRealHom z
    ((1 + (X : ℝ[X]) • (centeredMatrix c).map C) i j) = _
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_C, apply_ite,
    Polynomial.eval₂_one, Polynomial.eval₂_zero]

/-- The pointwise exponential trace bound, for the actual `D_f`. -/
theorem norm_eval₂_le_exp_trace (c : CochainClass (n+1) G) (z : ℂ) :
    ‖(polynomial c).eval₂ Complex.ofRealHom z‖ ≤
      Real.exp (z.re * (centeredMatrix c).trace +
        ‖z‖ ^ 2 * (centeredMatrix c ^ 2).trace / 2) := by
  rw [eval₂_eq_det]
  exact HermitianDeterminant.norm_det_one_add_smul_real_le
    (centeredMatrix c) (centeredMatrix_isHermitian c) z

/-- The radius-two bound used for the Cauchy coefficient estimate. -/
theorem norm_eval₂_circle_two_le (c : CochainClass (n+1) G) (z : ℂ) (hz : ‖z‖ = 2) :
    ‖(polynomial c).eval₂ Complex.ofRealHom z‖ ≤
      Real.exp (2 * |(centeredMatrix c).trace| + 2 * (centeredMatrix c ^ 2).trace) := by
  rw [eval₂_eq_det]
  exact HermitianDeterminant.norm_det_circle_two_le
    (centeredMatrix c) (centeredMatrix_isHermitian c) z hz

/-- Cauchy's estimate for each coefficient of the actual determinant polynomial. -/
theorem abs_coeff_le_trace_bound (c : CochainClass (n+1) G) (k : ℕ) :
    |(polynomial c).coeff k| ≤
      Real.exp (2 * |(centeredMatrix c).trace| + 2 * (centeredMatrix c ^ 2).trace) /
        (2 : ℝ) ^ k := by
  exact PolynomialCauchy.abs_real_coeff_le (polynomial c) k (by norm_num)
    (fun z hz => norm_eval₂_circle_two_le c z hz)

/-- Restricting to any collection of cochain classes and averaging preserves
the Cauchy bound. This is a finite inequality, with no tail estimate assumed. -/
theorem restricted_coefficient_bound (U : Set (CochainClass (n+1) G)) (k : ℕ) :
    |(UniformCochains.law (n+1) G).expect
      (fun f => if CochainClass.mk f ∈ U then (polynomial (CochainClass.mk f)).coeff k else 0)| ≤
    (UniformCochains.law (n+1) G).expect
      (fun f => if CochainClass.mk f ∈ U then
        Real.exp (2 * |(centeredMatrix (CochainClass.mk f)).trace| +
          2 * (centeredMatrix (CochainClass.mk f) ^ 2).trace) else 0) / (2 : ℝ) ^ k := by
  let μ := UniformCochains.law (n+1) G
  calc
    _ ≤ μ.expect (fun f => |if CochainClass.mk f ∈ U then
        (polynomial (CochainClass.mk f)).coeff k else 0|) := FiniteLaw.abs_expect_le _ _
    _ ≤ μ.expect (fun f => (if CochainClass.mk f ∈ U then
        Real.exp (2 * |(centeredMatrix (CochainClass.mk f)).trace| +
          2 * (centeredMatrix (CochainClass.mk f) ^ 2).trace) else 0) / (2 : ℝ) ^ k) := by
      apply FiniteLaw.expect_mono
      intro f
      by_cases hf : CochainClass.mk f ∈ U
      · simpa only [hf, ite_true] using abs_coeff_le_trace_bound (CochainClass.mk f) k
      · simp only [hf, ite_false, abs_zero, zero_div, le_refl]
    _ = _ := by
      simp only [FiniteLaw.expect, mul_div_assoc, Finset.sum_div, μ]

/-- The exact diagonal of the centered matrix records the number of allowed
triangles through the edge. -/
theorem centeredMatrix_diag (c : CochainClass (n+1) G) (e : Edge (n+1)) :
    centeredMatrix c e e =
      ((Fintype.card G : ℝ) *
        (BoundaryMatrices.triangleDegree c.allowedTriangles e : ℝ) -
          ((n : ℝ) - 1)) / ((n : ℝ) + 1) := by
  have hh := congrFun₂ (BoundaryMatrices.complete_boundary_hodge (n := n+1)) e e
  simp only [Matrix.add_apply, BoundaryMatrices.lower_gram_diag,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one] at hh
  have hdiag : (BoundaryMatrices.triangleBoundary (n+1) *
      (BoundaryMatrices.triangleBoundary (n+1)).transpose) e e = (n : ℝ) - 1 := by
    linarith
  rw [centeredMatrix_eq]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    BoundaryMatrices.restricted_gram_diag, hdiag]
  rw [div_eq_mul_inv, mul_comm]

omit [Fintype G] in
/-- The actual cochain descent probability obeys the entropy-proof product bound. -/
theorem descent_le_product_degrees (c : CochainClass (n+1) G) :
    CochainMoments.descentProbability (BoundaryModel.law n) c ≤
      ∏ e : Edge (n+1),
        ((BoundaryMatrices.triangleDegree c.allowedTriangles e : ℝ) + 2) / ((n : ℝ) + 1) :=
  BoundaryMatrices.containment_le_product_degrees c.allowedTriangles

end Hypertrees.CochainWeightPolynomial
