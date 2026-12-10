import Hypertrees.DenseLogApproximation
import Hypertrees.DenseTraceFunctional

/-!
# Hadamard's bound in the actual smoothed logarithmic functional

The product over increasing edges is compared to the normalized kernel
pairing. Uniform diagonal completion contributes only an explicit linear
error, so the estimate is attached directly to the cochain polynomial.
-/

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees
namespace FiniteCochainKernel

variable {n : ℕ} [NeZero n] {G : Type*} [AddCommGroup G] [Fintype G]

/-- The coarse log factor on an off-diagonal cochain edge. -/
def offDiagonalLog (f : Cochain n G) (a : ℝ) (i j : Fin n) : ℝ :=
  if i=j then 0 else Real.log ((Fintype.card G : ℝ)*(square (uniformDiagonal f) i j (f i j)+a))

theorem offDiagonalLog_symmetric (f : Cochain n G) (a : ℝ) (i j : Fin n) :
    offDiagonalLog f a i j = offDiagonalLog f a j i := by
  by_cases hij : i=j
  · subst j; rfl
  · have h := boundaryDiagonal_symmetric f i j
    simp only [boundaryDiagonal, hij, Ne.symm hij, ite_false,
      convolutionFluctuation_eq] at h
    have hq : (Fintype.card G : ℝ) ≠ 0 := by positivity
    have hh : square (uniformDiagonal f) i j (f i j) =
        square (uniformDiagonal f) j i (f j i) := by
      apply mul_left_cancel₀ hq
      linarith
    simp only [offDiagonalLog, hij, Ne.symm hij, ite_false, hh]

/-- Every cell's smoothed log mean is bounded below by the smoothing floor. -/
theorem cell_smoothedLog_ge (W : FiniteCochainKernel n G) {a : ℝ} (ha : 0 < a)
    (i j : Fin n) :
    Real.log ((Fintype.card G : ℝ)*a) ≤
      ∑ g, W i j g * Real.log ((Fintype.card G : ℝ)*(square W i j g+a)) := by
  calc
    _ = (∑ g, W i j g) * Real.log ((Fintype.card G : ℝ)*a) := by rw [FiniteLaw.total, one_mul]
    _ = ∑ g, W i j g * Real.log ((Fintype.card G : ℝ)*a) := Finset.sum_mul _ _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro g _
      apply mul_le_mul_of_nonneg_left _ ((W i j).nonneg g)
      apply Real.log_le_log (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith [(square W i j).nonneg g]) (by positivity)

/-- The logarithmic increasing-edge sum differs from its kernel pairing only
by a bounded diagonal term. -/
theorem sum_edge_log_le (f : Cochain n G) {a : ℝ} (ha : 0 < a) :
    (∑ e : Edge n, Real.log ((Fintype.card G : ℝ)*
      (square (uniformDiagonal f) e.val.1 e.val.2 (f e.val.1 e.val.2)+a))) ≤
    (n : ℝ)^2/2 * smoothedLogFunctional (uniformDiagonal f) a +
      (n : ℝ)/2 * |Real.log ((Fintype.card G : ℝ)*a)| := by
  let W := uniformDiagonal f
  let z : ℝ := |Real.log ((Fintype.card G : ℝ)*a)|
  have hcell (i j : Fin n) : offDiagonalLog f a i j - (if i=j then z else 0) ≤
      ∑ g, W i j g * Real.log ((Fintype.card G : ℝ)*(square W i j g+a)) := by
    by_cases hij : i=j
    · subst j
      have h := cell_smoothedLog_ge W ha i i
      have hh := neg_abs_le (Real.log ((Fintype.card G : ℝ)*a))
      simp only [offDiagonalLog, ite_true, zero_sub]
      exact hh.trans h
    · simp [W, uniformDiagonal, offDiagonalLog, hij, FiniteLaw.pure]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hcell i j))
  simp only [Finset.sum_sub_distrib] at hsum
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, if i=j then z else 0) = (n : ℝ)*z := by simp
  rw [hdiag, CharacterConcentration.sum_symmetric_zero_diag (offDiagonalLog f a)
    (offDiagonalLog_symmetric f a) (by intro i; simp [offDiagonalLog])] at hsum
  have hedge (e : Edge n) : offDiagonalLog f a e.val.1 e.val.2 =
      Real.log ((Fintype.card G : ℝ)*(square W e.val.1 e.val.2 (f e.val.1 e.val.2)+a)) := by
    simp only [offDiagonalLog, ne_of_lt e.property, ite_false, W]
  simp_rw [hedge] at hsum
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmean : (n : ℝ)^2 * smoothedLogFunctional W a =
      ∑ i, ∑ j, ∑ g, W i j g * Real.log ((Fintype.card G : ℝ)*(square W i j g+a)) := by
    unfold smoothedLogFunctional FiniteKernelEnergy.pairing
    field_simp
  rw [← hmean] at hsum
  change 2 * (∑ e : Edge n, Real.log ((Fintype.card G : ℝ)*
      (square (uniformDiagonal f) e.val.1 e.val.2 (f e.val.1 e.val.2)+a))) -
      (n : ℝ)*|Real.log ((Fintype.card G : ℝ)*a)| ≤
      (n : ℝ)^2 * smoothedLogFunctional (uniformDiagonal f) a at hsum
  nlinarith

end FiniteCochainKernel

namespace CochainWeightPolynomial

open FiniteCochainKernel BoundaryMatrices

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- The actual Hadamard product is controlled by the normalized, smoothed
kernel logarithm and an explicit linear correction. -/
theorem eval_one_le_smoothedLog (f : Cochain (n+1) G) {a : ℝ} (ha : 0 < a)
    (hna : 2/((n : ℝ)+1) ≤ a) :
    (polynomial (CochainClass.mk f)).eval 1 ≤
      Real.exp (((n : ℝ)+1)^2/2 * smoothedLogFunctional (uniformDiagonal f) a +
        ((n : ℝ)+1)/2 * |Real.log ((Fintype.card G : ℝ)*a)|) := by
  let q : ℝ := Fintype.card G
  let N : ℝ := (n : ℝ)+1
  let W := uniformDiagonal f
  let d : Edge (n+1) → ℝ := fun e =>
    ((triangleDegree (CochainClass.mk f).allowedTriangles e : ℝ)+2)/N
  let t : Edge (n+1) → ℝ := fun e => square W e.val.1 e.val.2 (f e.val.1 e.val.2)+a
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast Fintype.card_pos
  have hN : 0 < N := by dsimp [N]; positivity
  have ht (e : Edge (n+1)) : 0 < t e := by
    change 0 < square W e.val.1 e.val.2 (f e.val.1 e.val.2)+a
    exact add_pos_of_nonneg_of_pos ((square W e.val.1 e.val.2).nonneg _) ha
  have hd (e : Edge (n+1)) : d e ≤ t e := by
    have hs := square_uniformDiagonal_offdiag f e.val.1 e.val.2 (ne_of_lt e.property)
    rw [← allowedDegree_third_vertex f e] at hs
    simp only [Nat.cast_add, Nat.cast_one] at hs
    change square W e.val.1 e.val.2 (f e.val.1 e.val.2) =
      N⁻¹*(2*q⁻¹+(triangleDegree (CochainClass.mk f).allowedTriangles e : ℝ)) at hs
    have hbase : ((triangleDegree (CochainClass.mk f).allowedTriangles e : ℝ))/N ≤
        square W e.val.1 e.val.2 (f e.val.1 e.val.2) := by
      rw [hs, div_eq_mul_inv, mul_comm _ N⁻¹]
      exact mul_le_mul_of_nonneg_left (by linarith [inv_nonneg.mpr (show 0 ≤ q by positivity)])
        (inv_nonneg.mpr hN.le)
    change ((triangleDegree (CochainClass.mk f).allowedTriangles e : ℝ)+2)/N ≤ _
    rw [add_div]
    exact add_le_add hbase hna
  have hprob := containment_le_product_degrees (CochainClass.mk f).allowedTriangles
  have hprob' : CochainMoments.descentProbability (BoundaryModel.law n) (CochainClass.mk f) ≤
      ∏ e, d e := hprob
  have hpow : q^n.choose 2 ≤ q^(n+1).choose 2 :=
    pow_le_pow_right₀ hq (Nat.choose_le_choose 2 (Nat.le_succ n))
  calc
    _ = q^n.choose 2 * CochainMoments.descentProbability (BoundaryModel.law n) (CochainClass.mk f) :=
      eval_one _
    _ ≤ q^(n+1).choose 2 * ∏ e, d e := mul_le_mul hpow hprob'
      ((BoundaryModel.law n).prob_nonneg _) (pow_nonneg (by positivity) _)
    _ = ∏ e : Edge (n+1), q*d e := by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const, Finset.card_univ, card_edge]
    _ ≤ ∏ e : Edge (n+1), q*t e := by
      apply Finset.prod_le_prod₀
      · intro e _; dsimp [d]; positivity
      · intro e _; exact mul_le_mul_of_nonneg_left (hd e) (by positivity)
    _ = Real.exp (∑ e : Edge (n+1), Real.log (q*t e)) := by
      rw [Real.exp_sum]
      apply Finset.prod_congr rfl
      intro e _
      exact (Real.exp_log (mul_pos (by positivity) (ht e))).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      simpa only [Nat.cast_add, Nat.cast_one] using sum_edge_log_le f ha

end CochainWeightPolynomial
end Hypertrees
