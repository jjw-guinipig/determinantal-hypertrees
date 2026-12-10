import Hypertrees.CoefficientUniformCounting
import Mathlib.Analysis.Complex.Exponential

/-! # Scalar normalization of the actual connected coefficient bound -/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.CochainCoefficients

theorem factorial_ratio_bound (k b : ℕ) (hkb : k ≤ 56*b) :
    (((3*k : ℝ) * Real.sqrt (3*k : ℝ))^b / b.factorial) ≤
      ((336 * Real.exp 1) * Real.sqrt (k : ℝ))^b := by
  have hsqrt : Real.sqrt (3*k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
    calc
      _ ≤ Real.sqrt (4*k : ℝ) := Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show (4 : ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hbase : (3*k : ℝ) * Real.sqrt (3*k : ℝ) ≤
      (336 * Real.sqrt (k : ℝ)) * b := by
    calc
      _ ≤ (3*k : ℝ) * (2 * Real.sqrt (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = (6*k : ℝ) * Real.sqrt (k : ℝ) := by ring
      _ ≤ (336*b : ℝ) * Real.sqrt (k : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show 6*k ≤ 336*b by omega))
          (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hexp : (b : ℝ)^b / b.factorial ≤ (Real.exp 1)^b := by
    simpa only [← Real.exp_nat_mul, mul_one] using
      (Real.pow_div_factorial_le_exp (x := (b : ℝ)) (by positivity) b)
  calc
    _ ≤ ((336 * Real.sqrt (k : ℝ)) * b)^b / b.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase b) (by positivity)
    _ = (336 * Real.sqrt (k : ℝ))^b * ((b : ℝ)^b / b.factorial) := by
      rw [mul_pow]; ring
    _ ≤ (336 * Real.sqrt (k : ℝ))^b * (Real.exp 1)^b :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

theorem core_bound_factorization (x q a y : ℝ) (hx : x ≠ 0) (e b : ℕ) :
    x^3 * (36*x)^e * (a*y)^b * (3*q/x)^(e+b+1) =
      x^2 * 36^e * (3*q)^(e+b+1) * a^b * (y/x)^b := by
  simp only [mul_pow,div_pow,pow_add,pow_succ]
  field_simp

def coefficientConstant (G : Type*) [Fintype G] : ℝ :=
  108 * ((Fintype.card G : ℝ)+1) * (336 * Real.exp 1)

theorem one_le_coefficientConstant (G : Type*) [Fintype G] :
    1 ≤ coefficientConstant G := by
  have hexp : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hq : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  unfold coefficientConstant
  nlinarith

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The normalized estimate needed for a cutoff proportional to `n²`. -/
theorem connectedCoefficient_le_normalized (n k : ℕ) (hn : 1 ≤ n) (hk : 28 ≤ k) :
    connectedCoefficient n k G ≤
      (n : ℝ)^2 * (coefficientConstant G)^k *
        (Real.sqrt (k : ℝ) / n)^(k/28) := by
  let b := k/28
  let e := k-b-1
  have hb : b ≤ k := Nat.div_le_self _ _
  have hkb : k ≤ 56*b := by dsimp [b]; omega
  have he : e ≤ k := by dsimp [e]; omega
  have hsum : e+b+1 = k := by dsimp [e,b]; omega
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hfac := factorial_ratio_bound k b hkb
  have hbase := connectedCoefficient_le_core_bound (G := G) n k b (by rfl)
  have hstep : connectedCoefficient n k G ≤
      (n : ℝ)^2 * (36 : ℝ)^e * (3*(Fintype.card G : ℝ))^k *
        (336 * Real.exp 1)^b * (Real.sqrt (k : ℝ)/n)^b := by
    calc
      _ ≤ (n : ℝ)^3 * (36*n : ℝ)^e *
          (((336 * Real.exp 1) * Real.sqrt (k : ℝ))^b) *
            (3*(Fintype.card G : ℝ)/n)^k :=
        hbase.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac (by positivity)) (by positivity))
      _ = _ := by
        rw [← hsum]
        exact core_bound_factorization _ _ _ _ hn0 e b
  have hexp : (1 : ℝ) ≤ 336 * Real.exp 1 := by
    have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hconstant : (36 : ℝ)^e * (3*(Fintype.card G : ℝ))^k *
      (336 * Real.exp 1)^b ≤ (coefficientConstant G)^k := by
    calc
      _ ≤ (36 : ℝ)^k * (3*((Fintype.card G : ℝ)+1))^k *
          (336 * Real.exp 1)^k := by
        apply mul_le_mul
        · apply mul_le_mul
          · exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 36) he
          · apply pow_le_pow_left₀ (by positivity)
            linarith
          · positivity
          · positivity
        · exact pow_le_pow_right₀ hexp hb
        · positivity
        · positivity
      _ = _ := by simp only [← mul_pow,coefficientConstant]; congr 1; ring
  calc
    _ ≤ (n : ℝ)^2 * (36 : ℝ)^e * (3*(Fintype.card G : ℝ))^k *
        (336 * Real.exp 1)^b * (Real.sqrt (k : ℝ)/n)^b := hstep
    _ = (n : ℝ)^2 * ((36 : ℝ)^e * (3*(Fintype.card G : ℝ))^k *
        (336 * Real.exp 1)^b) * (Real.sqrt (k : ℝ)/n)^b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hconstant (by positivity)) (by positivity)

end Hypertrees.CochainCoefficients

#print axioms Hypertrees.CochainCoefficients.connectedCoefficient_le_normalized
