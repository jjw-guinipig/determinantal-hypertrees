import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic

/-!
# Absorbing the finite partition count

For a fixed number of blocks and labels, the actual partition/type count
is bounded by an exponential linear in the number of vertices. It is
therefore absorbed by any positive quadratic exponential.
-/

open Filter
open scoped Topology

namespace Hypertrees.FiniteTypePrefactor

theorem bound_linear (k L n : ℕ) :
    (k : ℝ)^n * ((n.choose 2 : ℝ)+1)^L ≤
      Real.exp (((k : ℝ)+2*L) * n) := by
  have hk : (k : ℝ) ≤ Real.exp k := by linarith [Real.add_one_le_exp (k : ℝ)]
  have hn : (n : ℝ)+1 ≤ Real.exp n := Real.add_one_le_exp _
  have hc : (n.choose 2 : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast Nat.choose_le_pow n 2
  have hbase : (n.choose 2 : ℝ)+1 ≤ Real.exp (2*(n : ℝ)) := by
    calc
      _ ≤ ((n : ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      _ ≤ (Real.exp n)^2 := pow_le_pow_left₀ (by positivity) hn 2
      _ = _ := by simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul (n : ℝ) 2).symm
  calc
    _ ≤ (Real.exp k)^n * (Real.exp (2*(n : ℝ)))^L :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hk n)
        (pow_le_pow_left₀ (by positivity) hbase L) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

theorem eventually_le_exp (k L : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (k : ℝ)^n * ((n.choose 2 : ℝ)+1)^L ≤ Real.exp (δ*(n : ℝ)^2) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (eventually_ge_atTop (((k : ℝ)+2*L)/δ))] with n hn
  have h := (div_le_iff₀ hδ).mp hn
  have hmul := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)
  exact (bound_linear k L n).trans (Real.exp_le_exp.mpr (by nlinarith))

end Hypertrees.FiniteTypePrefactor
