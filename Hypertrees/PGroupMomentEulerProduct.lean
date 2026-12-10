import Hypertrees.PGroupMomentGeneratingFactor
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Fin.Rev

/-! # The Euler product in the Cohen--Lenstra mass formula -/

noncomputable section
open scoped Classical BigOperators Topology
open Filter
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.PGroupMoment

def clConstant (p : ℝ) (u : ℕ) : ℝ :=
  ∏' j : ℕ, (1 - (p ^ (u + 1 + j))⁻¹)

theorem summable_cl_deficit (p : ℝ) (hp : 1 < p) (u : ℕ) :
    Summable (fun j : ℕ => (p ^ (u + 1 + j))⁻¹) := by
  have h := (summable_geometric_of_lt_one (by positivity : 0 ≤ p⁻¹)
    (inv_lt_one_of_one_lt₀ hp)).mul_left ((p ^ (u + 1))⁻¹)
  simpa only [pow_add, mul_inv, inv_pow] using h

theorem multipliable_cl_factors (p : ℝ) (hp : 1 < p) (u : ℕ) :
    Multipliable (fun j : ℕ => 1 - (p ^ (u + 1 + j))⁻¹) := by
  apply multipliable_one_sub_of_summable
  simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (p ^ (u + 1 + _))⁻¹)]
    using summable_cl_deficit p hp u

theorem clConstant_pos (p : ℝ) (hp : 1 < p) (u : ℕ) : 0 < clConstant p u := by
  have hpos (j : ℕ) : 0 < 1 - (p ^ (u + 1 + j))⁻¹ := by
    apply sub_pos.mpr
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp (by omega))
  have hlog : Summable (fun j : ℕ => Real.log (1 - (p ^ (u + 1 + j))⁻¹)) := by
    simpa only [sub_eq_add_neg] using
      Real.summable_log_one_add_of_summable (summable_cl_deficit p hp u).neg
  rw [clConstant, ← Real.rexp_tsum_eq_tprod hpos hlog]
  exact Real.exp_pos _

theorem generatingFactor_rectangular_eq (p : ℝ) (hp : p ≠ 0) (n u : ℕ) :
    generatingFactor p n (n + u) =
      ∏ j ∈ Finset.range n, (1 - (p ^ (u + 1 + j))⁻¹) := by
  calc
    _ = ∏ j : Fin n, (1 - p ^ j.rev.val / p ^ (n + u)) :=
      (Equiv.prod_comp Fin.revPerm (fun i : Fin n => 1 - p ^ i.val / p ^ (n + u))).symm
    _ = ∏ j : Fin n, (1 - (p ^ (u + 1 + j.val))⁻¹) := by
      apply Finset.prod_congr rfl
      intro j _
      have hj : j.rev.val + (u + 1 + j.val) = n + u := by
        change (n - (j.val + 1)) + (u + 1 + j.val) = n + u
        omega
      have hpow : p ^ (n + u) = p ^ j.rev.val * p ^ (u + 1 + j.val) := by
        rw [← pow_add, hj]
      rw [hpow]
      field_simp
    _ = _ := (Finset.prod_range (fun j => 1 - (p ^ (u + 1 + j))⁻¹)).symm

theorem generatingFactor_rectangular_tendsto (p : ℝ) (hp : 1 < p) (u : ℕ) :
    Tendsto (fun n => generatingFactor p n (n + u)) atTop (𝓝 (clConstant p u)) := by
  have h := (multipliable_cl_factors p hp u).tendsto_prod_tprod_nat
  simpa only [← generatingFactor_rectangular_eq p (by linarith), clConstant] using h

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.clConstant_pos
#print axioms Hypertrees.PGroupMoment.generatingFactor_rectangular_tendsto
