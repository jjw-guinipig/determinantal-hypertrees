import Hypertrees.FiniteOperatorNet
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The subquadratic cost of the coordinate grid

The grid cardinality contributes only `O(n log n)` in the exponent.
This module proves the eventual bound used to absorb the finite union
bound into a Gaussian `exp(-beta * n^2)` tail.
-/

open Filter
open scoped Topology

namespace Hypertrees
namespace FiniteOperatorNet

/-- Any positive quadratic exponential eventually dominates the grid factor. -/
theorem eventually_grid_factor_le_exp {C a : ℝ} (hC : 0 < C) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      C * (32 * (n : ℝ) + 1) ^ (2 * n) ≤ Real.exp (a * (n : ℝ)^2) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h32 : Tendsto (fun n : ℕ => 32 * (n : ℝ) + 1) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [hn.eventually (eventually_ge_atTop b)] with n hn
    have hnonneg : (0 : ℝ) ≤ n := by positivity
    linarith
  have hlog : ∀ᶠ x : ℝ in atTop,
      ‖Real.log x‖ ≤ (a / 132) * ‖x‖ :=
    Real.isLittleO_log_id_atTop.bound (by positivity)
  have hlarge := hn.eventually (eventually_ge_atTop (2 * Real.log C / a))
  filter_upwards [h32.eventually hlog, hlarge, eventually_ge_atTop (1 : ℕ)] with n hl hc hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hx : (0 : ℝ) < 32 * (n : ℝ) + 1 := by positivity
  have hlogle : Real.log (32 * (n : ℝ) + 1) ≤ (a / 4) * (n : ℝ) := by
    have hl' : |Real.log (32 * (n : ℝ) + 1)| ≤
        (a / 132) * (32 * (n : ℝ) + 1) := by
      simpa only [Real.norm_eq_abs, abs_of_pos hx] using hl
    have he := le_abs_self (Real.log (32 * (n : ℝ) + 1))
    nlinarith
  have hCbound : Real.log C ≤ (a / 2) * (n : ℝ)^2 := by
    have h := (div_le_iff₀ ha).mp hc
    have hn2 : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith
    nlinarith
  have hexponent : Real.log C + ((2 * n : ℕ) : ℝ) * Real.log (32 * (n : ℝ) + 1) ≤
      a * (n : ℝ)^2 := by
    have hmul := mul_le_mul_of_nonneg_left hlogle (show (0 : ℝ) ≤ 2 * n by positivity)
    push_cast
    nlinarith
  calc
    _ = Real.exp (Real.log C + ((2 * n : ℕ) : ℝ) * Real.log (32 * (n : ℝ) + 1)) := by
      rw [Real.exp_add, Real.exp_log hC, Real.exp_nat_mul, Real.exp_log hx]
    _ ≤ Real.exp (a * (n : ℝ)^2) := Real.exp_le_exp.mpr hexponent

/-- The exact finite grid bound has a quadratic exponential tail. -/
theorem eventually_grid_gaussian_le {C a : ℝ} (hC : 0 < C) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      C * (32 * (n : ℝ) + 1) ^ (2 * n) * Real.exp (-a * (n : ℝ)^2) ≤
        Real.exp (-(a / 2) * (n : ℝ)^2) := by
  filter_upwards [eventually_grid_factor_le_exp hC (show 0 < a / 2 by positivity)] with n hn
  calc
    _ ≤ Real.exp ((a / 2) * (n : ℝ)^2) * Real.exp (-a * (n : ℝ)^2) :=
      mul_le_mul_of_nonneg_right hn (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end FiniteOperatorNet
end Hypertrees
