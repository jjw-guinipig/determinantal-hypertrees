import Hypertrees.PGroupMomentInterpolation
import Hypertrees.PGroupMomentRankCount
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The rank-interpolation tail tends to zero -/

noncomputable section
open scoped BigOperators Topology
open Filter

namespace Hypertrees.PGroupMoment

def rankMomentBound (p : ℝ) (k : ℕ) : ℝ :=
  (k + 1 : ℝ) * p ^ ((k + 1) ^ 2 / 4)

def rankError (p : ℝ) (r d R : ℕ) : ℝ :=
  2 ^ R / p ^ nodeExponent R r * rankMomentBound p (R + d)

/-- A deliberately loose cutoff suffices: the interpolation denominator has
quadratic exponent `R^2/2`, while the moment bound has exponent `R^2/4`. -/
theorem rank_exponent_gap (r d R : ℕ) (hR : 32 * (d + r + 1) ≤ R) :
    (R + d + 1) ^ 2 / 4 + 2 * R ≤ nodeExponent R r := by
  have hr : r ≤ R := by omega
  have hE := nodeExponent_add R r hr
  have hfloor := Nat.div_mul_le_self ((R + d + 1) ^ 2) 4
  have hdiv : R * (R + 1) < (R * (R + 1) / 2 + 1) * 2 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 2)).mp (Nat.lt_succ_self _)
  have hR32 : 32 ≤ R := by omega
  have hRa : 4 * (d + 1) ≤ R := by omega
  have h₁ : (R : ℤ) * (R - 4 * (d + 1) : ℤ) ≥ 0 :=
    mul_nonneg (by positivity) (by omega)
  have h₂ : (d + 1 : ℤ) * (R - 4 * (d + 1) : ℤ) ≥ 0 :=
    mul_nonneg (by positivity) (by omega)
  have h₃ : (R : ℤ) * (R - 32 : ℤ) ≥ 0 :=
    mul_nonneg (by positivity) (by omega)
  by_contra h
  have hlt : nodeExponent R r < (R + d + 1) ^ 2 / 4 + 2 * R := by omega
  zify at hE hfloor hdiv hlt hR32 hr
  nlinarith

theorem rankError_nonneg (p : ℝ) (hp : 0 ≤ p) (r d R : ℕ) :
    0 ≤ rankError p r d R := by
  unfold rankError rankMomentBound
  positivity

theorem rankError_le_geometric (p : ℝ) (hp : 2 ≤ p) (r d R : ℕ)
    (hR : 32 * (d + r + 1) ≤ R) :
    rankError p r d R ≤ (R + d + 1 : ℝ) / p ^ R := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hpow := pow_le_pow_right₀ hp1 (rank_exponent_gap r d R hR)
  have htwo : (2 : ℝ) ^ R ≤ p ^ R := pow_le_pow_left₀ (by norm_num) hp _
  unfold rankError rankMomentBound
  have heq : 2 ^ R / p ^ nodeExponent R r *
      ((R + d + 1 : ℝ) * p ^ ((R + d + 1) ^ 2 / 4)) =
      ((R + d + 1 : ℝ) * 2 ^ R * p ^ ((R + d + 1) ^ 2 / 4)) /
        p ^ nodeExponent R r := by ring
  rw [Nat.cast_add, heq]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (R + d + 1 : ℝ) * p ^ R * p ^ ((R + d + 1) ^ 2 / 4) * p ^ R := by
      gcongr
    _ = (R + d + 1 : ℝ) * p ^ (((R + d + 1) ^ 2 / 4) + 2 * R) := by
      rw [pow_add, pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

theorem rankError_tendsto_zero (p : ℝ) (hp : 2 ≤ p) (r d : ℕ) :
    Tendsto (rankError p r d) atTop (𝓝 0) := by
  have hp1 : 1 < p := by linarith
  have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 hp1
  have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 hp1
  simp only [pow_one, pow_zero] at h₁ h₀
  have hlim : Tendsto (fun R : ℕ => (R + d + 1 : ℝ) / p ^ R) atTop (𝓝 0) := by
    convert h₁.add (h₀.const_mul (d + 1 : ℝ)) using 1
    · funext R
      ring
    · ring
  apply squeeze_zero' (Filter.Eventually.of_forall fun R => rankError_nonneg p (by linarith) r d R)
    (Filter.eventually_atTop.mpr ⟨32 * (d + r + 1), fun R hR =>
      rankError_le_geometric p hp r d R hR⟩) hlim

end Hypertrees.PGroupMoment

#print axioms Hypertrees.PGroupMoment.rankError_tendsto_zero
