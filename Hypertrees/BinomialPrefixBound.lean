import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-!
# Small binomial prefixes cost arbitrarily little quadratic exponential mass

Evaluating the binomial generating function at a small positive parameter
avoids any asymptotic entropy estimate.  This finite inequality is what lets
the actual exponential character-norm tail dominate all low coefficients.
-/

open scoped BigOperators Topology
open Filter

noncomputable section

namespace Hypertrees.BinomialPrefixBound

def binomialPrefix (M K : ℕ) (a : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K+1), (M.choose k : ℝ) * a^k

theorem prefix_nonneg (M K : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ binomialPrefix M K a := by
  apply Finset.sum_nonneg
  intro k _hk
  positivity

theorem prefix_le_full (M K : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    binomialPrefix M K a ≤ (1+a)^M := by
  have hfull : binomialPrefix M M a = (1+a)^M := by
    have h := add_pow a (1 : ℝ) M
    simp only [one_pow,mul_one] at h
    simpa only [binomialPrefix,add_comm a 1,mul_comm] using h.symm
  rw [← hfull]
  by_cases hKM : K ≤ M
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (by omega)
    · intro k _ _
      positivity
  · have hzero : (∑ k ∈ Finset.Ico (M+1) (K+1), (M.choose k : ℝ)*a^k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hMk : M < k := by have := (Finset.mem_Ico.mp hk).1; omega
      simp [Nat.choose_eq_zero_of_lt hMk]
    have hsum := Finset.sum_range_add_sum_Ico
      (fun k => (M.choose k : ℝ)*a^k) (show M+1 ≤ K+1 by omega)
    rw [hzero,add_zero] at hsum
    exact hsum.symm.le

theorem prefix_le_weighted (M K : ℕ) {a t : ℝ}
    (ha : 0 ≤ a) (ht : 0 < t) (ht1 : t ≤ 1) :
    binomialPrefix M K a ≤ (t⁻¹)^K * (1+a*t)^M := by
  have htin : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1
  calc
    _ ≤ ∑ k ∈ Finset.range (K+1), (t⁻¹)^K * ((M.choose k : ℝ)*(a*t)^k) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkK : k ≤ K := by simpa using hk
      calc
        _ = (t⁻¹)^k * ((M.choose k : ℝ)*(a*t)^k) := by
          rw [mul_pow,← mul_assoc,inv_pow]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ htin hkK) (by positivity)
    _ = (t⁻¹)^K * binomialPrefix M K (a*t) := by rw [binomialPrefix,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (prefix_le_full M K (mul_nonneg ha ht.le)) (by positivity)

theorem prefix_le_exp (M K : ℕ) {a t : ℝ}
    (ha : 0 ≤ a) (ht : 0 < t) (ht1 : t ≤ 1) :
    binomialPrefix M K a ≤ Real.exp ((K : ℝ)/t + (M : ℝ)*a*t) := by
  have htin : t⁻¹ ≤ Real.exp (t⁻¹) := by linarith [Real.add_one_le_exp (t⁻¹)]
  have hat : 1+a*t ≤ Real.exp (a*t) := by linarith [Real.add_one_le_exp (a*t)]
  calc
    _ ≤ (t⁻¹)^K * (1+a*t)^M := prefix_le_weighted M K ha ht ht1
    _ ≤ (Real.exp (t⁻¹))^K * (Real.exp (a*t))^M :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) htin K)
        (pow_le_pow_left₀ (by positivity) hat M) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]; congr 1; ring

def parameter (β a : ℝ) : ℝ := min 1 (β/(4*(a+1)))

def cutoff (β a : ℝ) : ℝ := β * parameter β a / 4

theorem parameter_pos {β a : ℝ} (hβ : 0 < β) (ha : 0 ≤ a) :
    0 < parameter β a := by unfold parameter; positivity

theorem parameter_le_one (β a : ℝ) : parameter β a ≤ 1 := min_le_left _ _

theorem cutoff_pos {β a : ℝ} (hβ : 0 < β) (ha : 0 ≤ a) : 0 < cutoff β a := by
  unfold cutoff
  exact div_pos (mul_pos hβ (parameter_pos hβ ha)) (by norm_num)

theorem parameter_cost {β a : ℝ} (hβ : 0 < β) (ha : 0 ≤ a) :
    a * parameter β a ≤ β/4 := by
  have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4*(a+1))).mp
    (show parameter β a ≤ β/(4*(a+1)) from min_le_right _ _)
  have ht := parameter_pos hβ ha
  nlinarith

/-- A small enough binomialPrefix has cost at most half of a prescribed Gaussian rate. -/
theorem prefix_le_quadratic_exp (M K : ℕ) {β a N : ℝ}
    (hβ : 0 < β) (ha : 0 ≤ a) (hM : (M : ℝ) ≤ N^2)
    (hK : (K : ℝ) ≤ cutoff β a * N^2) :
    binomialPrefix M K a ≤ Real.exp ((β/2)*N^2) := by
  let t := parameter β a
  have ht : 0 < t := parameter_pos hβ ha
  have hKdiv : (K : ℝ)/t ≤ (β/4)*N^2 := by
    apply (div_le_iff₀ ht).mpr
    convert hK using 1
    dsimp [cutoff,t]
    ring
  have hMc : (M : ℝ)*a*t ≤ (β/4)*N^2 := by
    calc
      _ = (M : ℝ)*(a*t) := by ring
      _ ≤ N^2*(a*t) := mul_le_mul_of_nonneg_right hM (mul_nonneg ha ht.le)
      _ ≤ N^2*(β/4) := mul_le_mul_of_nonneg_left (parameter_cost hβ ha) (sq_nonneg N)
      _ = _ := by ring
  exact (prefix_le_exp M K ha ht (parameter_le_one β a)).trans
    (Real.exp_le_exp.mpr (by linarith))

end Hypertrees.BinomialPrefixBound

#print axioms Hypertrees.BinomialPrefixBound.prefix_le_quadratic_exp
