import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

noncomputable section

namespace Hypertrees.SupportPlacement

/-- The loss from sampling vertices without replacement. -/
theorem choose_le_exp_ratio {n b v : ℕ} (hb : 0 < b) (hv : 2*v ≤ b) :
    (n.choose v : ℝ) ≤ ((n : ℝ)/b)^v * Real.exp (2*(v : ℝ)^2/b) * b.choose v := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hvR : 2*(v : ℝ) ≤ b := by exact_mod_cast hv
  have hden : 0 < (b : ℝ)-v := by linarith
  have hlow := Nat.pow_le_choose (α := ℝ) v b
  have hh : v ≤ b+1 := by omega
  rw [Nat.cast_sub hh, Nat.cast_add, Nat.cast_one] at hlow
  have hlow' : ((b : ℝ)-v)^v/(v.factorial : ℝ) ≤ b.choose v :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hden.le (by linarith) _) (by positivity)).trans hlow
  have hratio : (b : ℝ)/((b : ℝ)-v) ≤ 1+2*(v : ℝ)/b := by
    apply (div_le_iff₀ hden).mpr
    field_simp
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ v by positivity) (sub_nonneg.mpr hvR)]
  have hpow := pow_le_pow_left₀ (div_nonneg hbR.le hden.le)
    (hratio.trans (show 1+2*(v : ℝ)/b ≤ Real.exp (2*(v : ℝ)/b) by
      simpa only [add_comm] using Real.add_one_le_exp (2*(v : ℝ)/b))) v
  rw [← Real.exp_nat_mul] at hpow
  have hfac : 0 < (v.factorial : ℝ) := Nat.cast_pos.mpr v.factorial_pos
  calc
    _ ≤ (n : ℝ)^v/(v.factorial : ℝ) := Nat.choose_le_pow_div v n
    _ = ((n : ℝ)/b)^v * ((b : ℝ)/((b : ℝ)-v))^v * (((b : ℝ)-v)^v/(v.factorial : ℝ)) := by
      rw [← mul_pow]
      field_simp
      rw [← mul_pow, div_mul_cancel₀ _ hden.ne']
    _ ≤ _ := by
      have he : (v : ℝ)*(2*(v : ℝ)/b) = 2*(v : ℝ)^2/b := by ring
      rw [he] at hpow
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity))
        hlow' (div_nonneg (pow_nonneg hden.le _) hfac.le) (by positivity)

end Hypertrees.SupportPlacement
