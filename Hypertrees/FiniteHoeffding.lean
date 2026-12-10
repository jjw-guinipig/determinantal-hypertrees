import Hypertrees.FiniteKernel
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Hoeffding bounds for finite probability laws

The moment generating function is an actual finite expectation. The proof
uses the exponential chord inequality and the bound on cosh, then factors
independent coordinates explicitly. No independence or concentration estimate
is represented by an axiom.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.FiniteLaw

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]

/-- The moment generating function of a real statistic under a finite law. -/
def mgf (μ : FiniteLaw Ω) (X : Ω → ℝ) (t : ℝ) : ℝ :=
  μ.expect (fun x => Real.exp (t * X x))

/-- Hoeffding's lemma for a centered statistic bounded by `a` in absolute value. -/
theorem mgf_le_exp_of_centered_bound (μ : FiniteLaw Ω) (X : Ω → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hX : ∀ x, |X x| ≤ a) (hmean : μ.expect X = 0) (t : ℝ) :
    μ.mgf X t ≤ Real.exp (t ^ 2 * a ^ 2 / 2) := by
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · have hzero (x : Ω) : X x = 0 := abs_eq_zero.mp (le_antisymm (by simpa [← ha0] using hX x)
        (abs_nonneg _))
    simp [mgf, hzero, ← ha0]
  · have hp (x : Ω) : Real.exp (t * X x) ≤
        Real.cosh (t * a) + (Real.sinh (t * a) / a) * X x := by
      have hxa : |X x / a| ≤ 1 := by
        rw [abs_div, abs_of_pos ha0]
        exact (div_le_one ha0).2 (hX x)
      have he := Real.exp_mul_le_cosh_add_mul_sinh hxa (t * a)
      have hleft : (X x / a) * (t * a) = t * X x := by field_simp
      rw [hleft] at he
      convert he using 1
      ring
    calc
      μ.mgf X t ≤ μ.expect (fun x => Real.cosh (t * a) + (Real.sinh (t * a) / a) * X x) :=
        expect_mono μ hp
      _ = Real.cosh (t * a) := by
        rw [expect_add, expect_const, expect_const_mul, hmean, mul_zero, add_zero]
      _ ≤ Real.exp ((t * a)^2 / 2) := Real.cosh_le_exp_half_sq _
      _ = _ := by congr 1; ring

/-- Actual independent coordinates with their prescribed finite laws. -/
def independentProduct (μ : ι → FiniteLaw Ω) : FiniteLaw (ι → Ω) where
  mass x := ∏ i, μ i (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (μ i).nonneg (x i)
  total := by
    rw [← Fintype.prod_sum]
    simp only [FiniteLaw.total, Finset.prod_const_one]

/-- Products of coordinate statistics have factorized expectations. -/
theorem expect_independentProduct (μ : ι → FiniteLaw Ω) (f : ι → Ω → ℝ) :
    (independentProduct μ).expect (fun x => ∏ i, f i (x i)) =
      ∏ i, (μ i).expect (f i) := by
  unfold expect independentProduct
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => μ i x * f i x)).symm

/-- The MGF of a sum of independent coordinates factors exactly. -/
theorem mgf_independentProduct_sum (μ : ι → FiniteLaw Ω) (X : ι → Ω → ℝ) (t : ℝ) :
    (independentProduct μ).mgf (fun x => ∑ i, X i (x i)) t =
      ∏ i, (μ i).mgf (X i) t := by
  unfold mgf
  simp only [Finset.mul_sum, Real.exp_sum]
  exact expect_independentProduct μ (fun i x => Real.exp (t * X i x))

/-- The actual independent-sum MGF bound with the sum of squared coordinate bounds. -/
theorem mgf_sum_le (μ : ι → FiniteLaw Ω) (X : ι → Ω → ℝ)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hX : ∀ i x, |X i x| ≤ a i)
    (hmean : ∀ i, (μ i).expect (X i) = 0) (t : ℝ) :
    (independentProduct μ).mgf (fun x => ∑ i, X i (x i)) t ≤
      Real.exp (t ^ 2 * (∑ i, a i ^ 2) / 2) := by
  rw [mgf_independentProduct_sum]
  calc
    _ ≤ ∏ i, Real.exp (t ^ 2 * a i ^ 2 / 2) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact Finset.sum_nonneg fun x _ => mul_nonneg ((μ i).nonneg x) (Real.exp_pos _).le
      · intro i _
        exact mgf_le_exp_of_centered_bound (μ i) (X i) (ha i) (hX i) (hmean i) t
    _ = _ := by rw [← Real.exp_sum]; congr 1; simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]

/-- Chernoff's inequality in the actual finite-law model. -/
theorem prob_ge_le_exp_mul_mgf (μ : FiniteLaw Ω) (X : Ω → ℝ)
    (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.prob (fun x => s ≤ X x) ≤ Real.exp (-t * s) * μ.mgf X t := by
  rw [← expect_indicator]
  have hp (x : Ω) : (if s ≤ X x then (1 : ℝ) else 0) ≤
      Real.exp (-t * s) * Real.exp (t * X x) := by
    by_cases hx : s ≤ X x
    · rw [ite_eq_left hx, ← Real.exp_add]
      exact Real.one_le_exp_iff.mpr (by nlinarith)
    · rw [ite_eq_right hx]
      positivity
  exact (expect_mono μ hp).trans_eq (expect_const_mul μ _ _)

/-- Hoeffding's upper-tail estimate for the constructed independent product law. -/
theorem prob_sum_ge_le (μ : ι → FiniteLaw Ω) (X : ι → Ω → ℝ)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hX : ∀ i x, |X i x| ≤ a i)
    (hmean : ∀ i, (μ i).expect (X i) = 0)
    {s : ℝ} (hs : 0 ≤ s) (hvar : 0 < ∑ i, a i ^ 2) :
    (independentProduct μ).prob (fun x => s ≤ ∑ i, X i (x i)) ≤
      Real.exp (-s ^ 2 / (2 * ∑ i, a i ^ 2)) := by
  let v : ℝ := ∑ i, a i ^ 2
  have hv : 0 < v := hvar
  have hc := prob_ge_le_exp_mul_mgf (independentProduct μ)
    (fun x => ∑ i, X i (x i)) s (div_nonneg hs hv.le)
  have hm := mgf_sum_le μ X a ha hX hmean (s / v)
  calc
    _ ≤ Real.exp (-(s / v) * s) * Real.exp ((s / v) ^ 2 * v / 2) :=
      hc.trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      dsimp [v]
      field_simp; ring

/-- Uniform independent coordinates are exactly the uniform function law. -/
theorem independentProduct_uniform [Nonempty Ω] :
    independentProduct (fun _ : ι => (uniform : FiniteLaw Ω)) =
      (uniform : FiniteLaw (ι → Ω)) := by
  apply ext
  intro x
  simp only [independentProduct, uniform, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, Nat.cast_pow, inv_pow]

/-- A deterministic upper bound for the sum of squared coordinate bounds may
be used even when the actual sum vanishes. -/
theorem prob_sum_ge_le_of_sq_sum_le (μ : ι → FiniteLaw Ω) (X : ι → Ω → ℝ)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hX : ∀ i x, |X i x| ≤ a i)
    (hmean : ∀ i, (μ i).expect (X i) = 0)
    {s V : ℝ} (hs : 0 ≤ s) (hV : 0 < V) (hvar : ∑ i, a i ^ 2 ≤ V) :
    (independentProduct μ).prob (fun x => s ≤ ∑ i, X i (x i)) ≤
      Real.exp (-s ^ 2 / (2 * V)) := by
  have hc := prob_ge_le_exp_mul_mgf (independentProduct μ)
    (fun x => ∑ i, X i (x i)) s (div_nonneg hs hV.le)
  have hm := mgf_sum_le μ X a ha hX hmean (s / V)
  have hExp : (independentProduct μ).mgf (fun x => ∑ i, X i (x i)) (s / V) ≤
      Real.exp ((s / V)^2 * V / 2) := hm.trans (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvar (sq_nonneg _)) (by norm_num)))
  calc
    _ ≤ Real.exp (-(s / V) * s) * Real.exp ((s / V)^2 * V / 2) :=
      hc.trans (mul_le_mul_of_nonneg_left hExp (Real.exp_pos _).le)
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring

/-- The two-sided Hoeffding bound for the actual independent product law. -/
theorem prob_abs_sum_ge_le (μ : ι → FiniteLaw Ω) (X : ι → Ω → ℝ)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hX : ∀ i x, |X i x| ≤ a i)
    (hmean : ∀ i, (μ i).expect (X i) = 0)
    {s V : ℝ} (hs : 0 ≤ s) (hV : 0 < V) (hvar : ∑ i, a i ^ 2 ≤ V) :
    (independentProduct μ).prob (fun x => s ≤ |∑ i, X i (x i)|) ≤
      2 * Real.exp (-s ^ 2 / (2 * V)) := by
  have hnmean (i : ι) : (μ i).expect (fun x => -X i x) = 0 := by
    simp only [expect, mul_neg, Finset.sum_neg_distrib]
    exact neg_eq_zero.mpr (hmean i)
  have hplus := prob_sum_ge_le_of_sq_sum_le μ X a ha hX hmean hs hV hvar
  have hminus := prob_sum_ge_le_of_sq_sum_le μ (fun i x => -X i x) a ha
    (fun i x => by simpa only [abs_neg] using hX i x) hnmean hs hV hvar
  have hbound := prob_or_le (independentProduct μ)
    (fun x => s ≤ ∑ i, X i (x i)) (fun x => s ≤ ∑ i, -X i (x i))
  have hmono : (independentProduct μ).prob (fun x => s ≤ |∑ i, X i (x i)|) ≤
      (independentProduct μ).prob (fun x =>
        (s ≤ ∑ i, X i (x i)) ∨ (s ≤ ∑ i, -X i (x i))) := by
    apply prob_mono
    intro x hx
    by_cases hx0 : 0 ≤ ∑ i, X i (x i)
    · left; simpa only [abs_of_nonneg hx0] using hx
    · right; simpa only [Finset.sum_neg_distrib, abs_of_neg (lt_of_not_ge hx0)] using hx
  linarith

end Hypertrees.FiniteLaw
