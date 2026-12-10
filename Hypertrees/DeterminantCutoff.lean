import Hypertrees.SpectralCoefficientBound
import Hypertrees.CochainCoefficientBridge
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# A finite coefficient cutoff for the actual determinant weight

The total error is split into the nonconstant averaged low coefficients,
the probability cost of the discarded event, and a Cauchy high-degree tail.
Every quantity is attached to the same actual cochain polynomial.
-/

open scoped BigOperators Classical
open Polynomial

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Hypertrees
namespace FiniteLaw

variable {Ω I : Type*} [Fintype Ω]

theorem expect_finset_sum (μ : FiniteLaw Ω) (S : Finset I) (f : I → Ω → ℝ) :
    μ.expect (fun ω => ∑ i ∈ S, f i ω) = ∑ i ∈ S, μ.expect (f i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

end FiniteLaw

namespace CochainWeightPolynomial

variable {n : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

/-- The determinant degree is bounded by the full edge dimension. -/
theorem natDegree_le_edgeCard (c : CochainClass (n+1) G) (hq : 2 ≤ Fintype.card G) :
    (polynomial c).natDegree ≤ Fintype.card (Edge (n+1)) := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have h := abs_coeff_le_binomial c hq k
  rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

@[simp] theorem coefficient_zero (c : CochainClass (n+1) G) :
    (polynomial c).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero]

/-- The actual restricted expected coefficient. -/
def restrictedCoefficient (U : Set (CochainClass (n+1) G)) (k : ℕ) : ℝ :=
  (UniformCochains.law (n+1) G).expect (fun f =>
    if CochainClass.mk f ∈ U then (polynomial (CochainClass.mk f)).coeff k else 0)

/-- The actual unrestricted averaged coefficient. -/
def meanCoefficient (n k : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] : ℝ :=
  (UniformCochains.law (n+1) G).expect
    (fun f => (polynomial (CochainClass.mk f)).coeff k)

/-- The exact exponential envelope which remains to be estimated on U. -/
def analyticEnvelope (U : Set (CochainClass (n+1) G)) : ℝ :=
  (UniformCochains.law (n+1) G).expect (fun f =>
    if CochainClass.mk f ∈ U then
      Real.exp (2 * |(centeredMatrix (CochainClass.mk f)).trace| +
        2 * (centeredMatrix (CochainClass.mk f) ^ 2).trace) else 0)

theorem analyticEnvelope_nonneg (U : Set (CochainClass (n+1) G)) :
    0 ≤ analyticEnvelope U := by
  apply FiniteLaw.expect_nonneg
  intro f
  split_ifs <;> positivity

/-- The expectation at one is the finite sum of the expected coefficients. -/
theorem restricted_eval_one_eq_sum
    (U : Set (CochainClass (n+1) G)) (hq : 2 ≤ Fintype.card G) (M : ℕ)
    (hM : Fintype.card (Edge (n+1)) ≤ M) :
    (UniformCochains.law (n+1) G).expect (fun f =>
      if CochainClass.mk f ∈ U then (polynomial (CochainClass.mk f)).eval 1 else 0) =
      ∑ k ∈ Finset.range (M+1), restrictedCoefficient U k := by
  have he (f : Cochain (n+1) G) :
      (if CochainClass.mk f ∈ U then (polynomial (CochainClass.mk f)).eval 1 else 0) =
      ∑ k ∈ Finset.range (M+1),
        if CochainClass.mk f ∈ U then (polynomial (CochainClass.mk f)).coeff k else 0 := by
    by_cases hf : CochainClass.mk f ∈ U
    · simp only [hf, ite_true]
      simpa only [one_pow, mul_one] using Polynomial.eval_eq_sum_range'
        (lt_of_le_of_lt ((natDegree_le_edgeCard (CochainClass.mk f) hq).trans hM)
          (Nat.lt_succ_self M)) (1 : ℝ)
    · simp only [hf, ite_false, Finset.sum_const_zero]
  simp_rw [he]
  exact FiniteLaw.expect_finset_sum _ _ _

/-- Cauchy's geometric tail above any finite cutoff. -/
theorem restricted_high_coefficients_le
    (U : Set (CochainClass (n+1) G)) (K M : ℕ) :
    |∑ k ∈ Finset.Ico (K+1) (M+1), restrictedCoefficient U k| ≤
      analyticEnvelope U / (2 : ℝ)^K := by
  have hgeo := geom_sum_Ico_le_of_lt_one (m := K+1) (n := M+1)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (1/2 : ℝ) < 1 by norm_num)
  have hgeo' : (∑ k ∈ Finset.Ico (K+1) (M+1), (1/2 : ℝ)^k) ≤ 1/(2 : ℝ)^K := by
    convert hgeo using 1
    rw [pow_succ, one_div_pow]
    field_simp
    norm_num
  calc
    _ ≤ ∑ k ∈ Finset.Ico (K+1) (M+1), |restrictedCoefficient U k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Ico (K+1) (M+1), analyticEnvelope U / (2 : ℝ)^k :=
      Finset.sum_le_sum (fun k _ => restricted_coefficient_bound U k)
    _ = analyticEnvelope U * ∑ k ∈ Finset.Ico (K+1) (M+1), (1/2 : ℝ)^k := by
      simp only [Finset.mul_sum, div_eq_mul_inv, one_mul, inv_pow]
    _ ≤ analyticEnvelope U * (1/(2 : ℝ)^K) :=
      mul_le_mul_of_nonneg_left hgeo' (analyticEnvelope_nonneg U)
    _ = _ := by ring

/-- The complete finite cutoff error, with no asymptotic input suppressed. -/
theorem restricted_weight_error
    (U : Set (CochainClass (n+1) G)) (hq : 2 ≤ Fintype.card G) (K : ℕ) :
    |(∑ c : CochainClass (n+1) G,
      if c ∈ U then CochainMoments.descentProbability (BoundaryModel.law n) c else 0) - 1| ≤
      (∑ k ∈ Finset.Ico 1 (K+1), meanCoefficient n k G) +
      (UniformCochains.law (n+1) G).prob (fun f => CochainClass.mk f ∉ U) *
        (∑ k ∈ Finset.range (K+1),
          ((Fintype.card (Edge (n+1))).choose k : ℝ) * ((Fintype.card G : ℝ)-1)^k) +
      analyticEnvelope U / (2 : ℝ)^K := by
  let μ := UniformCochains.law (n+1) G
  let b := restrictedCoefficient U
  let c := fun k => meanCoefficient n k G
  let B := fun k => ((Fintype.card (Edge (n+1))).choose k : ℝ) * ((Fintype.card G : ℝ)-1)^k
  let P := μ.prob (fun f => CochainClass.mk f ∉ U)
  let M := max K (Fintype.card (Edge (n+1)))
  have hK : K + 1 ≤ M + 1 := Nat.add_le_add_right (le_max_left _ _) _
  have heval := restricted_eval_one_eq_sum U hq M (le_max_right _ _)
  have hsplit := Finset.sum_range_add_sum_Ico b hK
  have hdiff : |(∑ k ∈ Finset.range (K+1), b k) - ∑ k ∈ Finset.range (K+1), c k| ≤
      P * ∑ k ∈ Finset.range (K+1), B k := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k ∈ Finset.range (K+1), |b k - c k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (K+1), B k * P :=
        Finset.sum_le_sum (fun k _ => restricted_coefficient_error_bound U hq k)
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
  have hc0 : c 0 = 1 := by simp [c, meanCoefficient, coefficient_zero]
  have hc : (∑ k ∈ Finset.range (K+1), c k) - 1 =
      ∑ k ∈ Finset.Ico 1 (K+1), c k := by
    have h := Finset.sum_range_add_sum_Ico c (show 1 ≤ K+1 by omega)
    simp only [Finset.sum_range_one, hc0] at h
    linarith
  have hcnonneg : 0 ≤ ∑ k ∈ Finset.Ico 1 (K+1), c k :=
    Finset.sum_nonneg (fun k _ => expected_coefficient_nonneg k)
  have htail := restricted_high_coefficients_le U K M
  rw [class_weight_eq_expect, heval, ← hsplit]
  have heq : (∑ k ∈ Finset.range (K+1), b k) +
      (∑ k ∈ Finset.Ico (K+1) (M+1), b k) - 1 =
      ((∑ k ∈ Finset.range (K+1), b k) - ∑ k ∈ Finset.range (K+1), c k) +
        (∑ k ∈ Finset.Ico 1 (K+1), c k) + ∑ k ∈ Finset.Ico (K+1) (M+1), b k := by
    linarith [hc]
  rw [heq]
  have h1 := abs_add_le
    (((∑ k ∈ Finset.range (K+1), b k) - ∑ k ∈ Finset.range (K+1), c k) +
      ∑ k ∈ Finset.Ico 1 (K+1), c k) (∑ k ∈ Finset.Ico (K+1) (M+1), b k)
  have h2 := abs_add_le
    ((∑ k ∈ Finset.range (K+1), b k) - ∑ k ∈ Finset.range (K+1), c k)
      (∑ k ∈ Finset.Ico 1 (K+1), c k)
  rw [abs_of_nonneg hcnonneg] at h2
  change _ ≤ (∑ k ∈ Finset.Ico 1 (K+1), c k) + P * (∑ k ∈ Finset.range (K+1), B k) + _
  linarith

end CochainWeightPolynomial
end Hypertrees
