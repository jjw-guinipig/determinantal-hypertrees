import Hypertrees.SparseMomentReduction
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Polynomial tests for the rank of a finite primary group

The number of maps from a finite abelian `p`-group to `ZMod p` is a power
of `p`.  Lagrange interpolation on this discrete grid gives a polynomial
which agrees with a rank indicator through any prescribed cutoff.  The
denominator grows quadratically in the cutoff, so a subgroup-count bound
of order `p^(k^2/4 + O(k))` controls the unbounded tail.

This file proves the interpolation and finite-expectation estimates.  It
does not assume a moment-determinacy theorem.
-/

noncomputable section

open scoped BigOperators
open Finset Polynomial

namespace Hypertrees.PGroupMoment

/-- The rank-`r` Lagrange test through rank `R`. -/
def rankTest (p : ℝ) (R r : ℕ) : ℝ[X] :=
  Lagrange.basis (range (R + 1)) (fun j => p ^ j) r

/-- Sum of the exponents of the other interpolation nodes. -/
def nodeExponent (R r : ℕ) : ℕ :=
  ∑ j ∈ (range (R + 1)).erase r, j

theorem nodeExponent_add (R r : ℕ) (hr : r ≤ R) :
    nodeExponent R r + r = R * (R + 1) / 2 := by
  have h := Finset.sum_erase_add (range (R + 1)) (fun j : ℕ => j)
    (by simpa using hr : r ∈ range (R + 1))
  simpa [nodeExponent, Finset.sum_range_id, Nat.mul_comm] using h

theorem rankTest_eval (p : ℝ) (hp : 1 < p) (R r s : ℕ)
    (hr : r ≤ R) (hs : s ≤ R) :
    (rankTest p R r).eval (p ^ s) = if s = r then 1 else 0 := by
  classical
  by_cases hsr : s = r
  · subst s
    simp only [ite_true]
    exact Lagrange.eval_basis_self (pow_right_strictMono₀ hp).injective.injOn
      (by simpa using hr)
  · rw [ite_eq_right_iff.mpr (fun h => (hsr h).elim)]
    exact Lagrange.eval_basis_of_ne (Ne.symm hsr) (by simpa using hs)

theorem rankTest_natDegree (p : ℝ) (hp : 1 < p) (R r : ℕ) (hr : r ≤ R) :
    (rankTest p R r).natDegree = R := by
  simpa [rankTest] using Lagrange.natDegree_basis
    (pow_right_strictMono₀ hp).injective.injOn
    (by simpa using hr : r ∈ range (R + 1))

/-- Every nonzero difference between grid nodes controls half of the second
node. This deliberately coarse estimate avoids an infinite-product constant. -/
theorem half_pow_le_abs_sub_pow (p : ℝ) (hp : 2 ≤ p) (r j : ℕ) (hjr : j ≠ r) :
    p ^ j / 2 ≤ |p ^ r - p ^ j| := by
  have hp0 : 0 ≤ p := by linarith
  rcases lt_or_gt_of_ne hjr with h | h
  · have hpow : p ^ (j + 1) ≤ p ^ r :=
      pow_le_pow_right₀ (by linarith) (Nat.succ_le_of_lt h)
    rw [pow_succ] at hpow
    have hj0 := pow_nonneg hp0 j
    have hdiff : 0 ≤ p ^ r - p ^ j := by nlinarith
    rw [abs_of_nonneg hdiff]
    nlinarith
  · have hpow : p ^ (r + 1) ≤ p ^ j :=
      pow_le_pow_right₀ (by linarith) (Nat.succ_le_of_lt h)
    rw [pow_succ] at hpow
    have hr0 := pow_nonneg hp0 r
    have hdiff : p ^ r - p ^ j ≤ 0 := by nlinarith
    rw [abs_of_nonpos hdiff]
    nlinarith

theorem rankTest_eval_abs_le (p : ℝ) (hp : 2 ≤ p) (R r s : ℕ)
    (hr : r ≤ R) (hs : R < s) :
    |(rankTest p R r).eval (p ^ s)| ≤
      2 ^ R * (p ^ s) ^ R / p ^ nodeExponent R r := by
  classical
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  let S := (range (R + 1)).erase r
  have hcard : S.card = R := by
    simp [S, card_erase_of_mem (by simpa using hr : r ∈ range (R + 1))]
  have hden : p ^ nodeExponent R r / 2 ^ R ≤
      ∏ j ∈ S, |p ^ r - p ^ j| := by
    calc
      _ = ∏ j ∈ S, (p ^ j / 2) := by
        rw [prod_div_distrib, prod_const, hcard,
          Finset.prod_pow_eq_pow_sum S (fun j => j) p]
        rfl
      _ ≤ _ := prod_le_prod₀ (fun j _ => by positivity)
        (fun j hj => half_pow_le_abs_sub_pow p hp r j (mem_erase.mp hj).1)
  have hden0 : 0 < ∏ j ∈ S, |p ^ r - p ^ j| :=
    lt_of_lt_of_le (by positivity) hden
  have hnum : (∏ j ∈ S, |p ^ s - p ^ j|) ≤ (p ^ s) ^ R := by
    calc
      _ ≤ ∏ j ∈ S, p ^ s := by
        apply prod_le_prod₀ (fun j _ => abs_nonneg _)
        intro j hj
        have hjR : j ≤ R := by simpa using (mem_erase.mp hj).2
        have hjpow : p ^ j ≤ p ^ s := pow_le_pow_right₀ hp1 (by omega)
        rw [abs_of_nonneg (sub_nonneg.mpr hjpow)]
        exact sub_le_self _ (pow_nonneg hp0.le j)
      _ = _ := by simp [hcard]
  have heq : |(rankTest p R r).eval (p ^ s)| =
      (∏ j ∈ S, |p ^ s - p ^ j|) / (∏ j ∈ S, |p ^ r - p ^ j|) := by
    simp only [rankTest, Lagrange.basis, Polynomial.eval_prod,
      Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, abs_prod, abs_mul, abs_inv,
      prod_mul_distrib, prod_inv_distrib, div_eq_mul_inv, S]
    ring
  rw [heq]
  calc
    _ ≤ (p ^ s) ^ R / (p ^ nodeExponent R r / 2 ^ R) :=
      div_le_div₀ (by positivity)
        hnum (by positivity) hden
    _ = _ := by field_simp

/-- A polynomial rank test is exact below the cutoff, and its error above
the cutoff is bounded by a single higher moment. -/
theorem rankTest_weight_error (p : ℝ) (hp : 2 ≤ p) (R r d s : ℕ)
    (hr : r ≤ R) {C y : ℝ} (hC : 0 ≤ C) (hy : |y| ≤ C * (p ^ s) ^ d) :
    |(rankTest p R r).eval (p ^ s) * y - (if s = r then y else 0)| ≤
      (C * 2 ^ R / p ^ nodeExponent R r) * (p ^ s) ^ (R + d) := by
  classical
  have hp0 : 0 < p := by linarith
  by_cases hs : s ≤ R
  · rw [rankTest_eval p (by linarith) R r s hr hs]
    split_ifs <;> simp <;> positivity
  · have hsr : s ≠ r := by omega
    rw [ite_eq_right_iff.mpr (fun h => (hsr h).elim), sub_zero, abs_mul]
    calc
      _ ≤ (2 ^ R * (p ^ s) ^ R / p ^ nodeExponent R r) *
          (C * (p ^ s) ^ d) :=
        mul_le_mul (rankTest_eval_abs_le p hp R r s hr (by omega)) hy
          (abs_nonneg y) (by positivity)
      _ = _ := by rw [pow_add]; ring

theorem expect_rankTest_weight_error {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (rank : Ω → ℕ) (weight : Ω → ℝ)
    (p : ℝ) (hp : 2 ≤ p) (R r d : ℕ) (hr : r ≤ R)
    {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ ω, |weight ω| ≤ C * (p ^ rank ω) ^ d) :
    |μ.expect (fun ω => (rankTest p R r).eval (p ^ rank ω) * weight ω) -
      μ.expect (fun ω => if rank ω = r then weight ω else 0)| ≤
      (C * 2 ^ R / p ^ nodeExponent R r) *
        μ.expect (fun ω => (p ^ rank ω) ^ (R + d)) := by
  exact FiniteLaw.expect_error_le μ _ _ _ _
    (fun ω => rankTest_weight_error p hp R r d (rank ω) hr hC (hw ω))

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.expect_rankTest_weight_error
