import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic

/-!
# Summing a uniform connected-coefficient estimate

A fixed-degree limit together with a linear leaf-saving power yields a
vanishing sum up to a positive quadratic cutoff. Integer blocks avoid
rounding ambiguities in the exponent `floor(k/28)`.
-/

open scoped BigOperators Topology
open Filter
noncomputable section
set_option maxRecDepth 2048

namespace Hypertrees.CoefficientCutoffSummation

/-- The scale chosen for the square-root ratio in the connected bound. -/
def scale (C : ℝ) : ℝ := ((2 * C)^56)⁻¹

theorem scale_pos {C : ℝ} (hC : 1 ≤ C) : 0 < scale C := by
  unfold scale
  positivity

theorem scale_le_one {C : ℝ} (hC : 1 ≤ C) : scale C ≤ 1 := by
  unfold scale
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * C))

/-- Each block of 56 powers pays for the coefficient's exponential factor. -/
theorem block_geometric_bound {C : ℝ} (hC : 1 ≤ C) (k : ℕ) :
    C^k * (scale C)^(k/56) ≤ (2*C)^56 * (1/2 : ℝ)^k := by
  have hD : (0 : ℝ) < 2*C := by linarith
  have hk : k = 56 * (k/56) + k%56 := (Nat.div_add_mod k 56).symm
  have heq : (2*C)^k * (scale C)^(k/56) = (2*C)^(k%56) := by
    unfold scale
    conv_lhs => arg 1; rw [hk, pow_add, pow_mul]
    rw [inv_pow]
    field_simp
  have hpower : (2*C)^k * (scale C)^(k/56) ≤ (2*C)^56 := by
    rw [heq]
    exact pow_le_pow_right₀ (by linarith) (Nat.le_of_lt (Nat.mod_lt _ (by norm_num)))
  calc
    _ = ((2*C)^k * (scale C)^(k/56)) / (2:ℝ)^k := by
      rw [mul_pow]
      field_simp
    _ ≤ (2*C)^56 / (2:ℝ)^k := div_le_div_of_nonneg_right hpower (by positivity)
    _ = _ := by rw [one_div_pow]; ring

/-- Four saved powers leave an `n^-2 k^2` prefactor; the others give a
summable geometric tail. -/
theorem high_degree_bound {C : ℝ} (hC : 1 ≤ C) {n k : ℕ} (hn : 1 ≤ n)
    (hk : 224 ≤ k) (hscale : Real.sqrt (k : ℝ) / (n : ℝ) ≤ scale C) :
    (n : ℝ)^2 * C^k * (Real.sqrt (k : ℝ)/(n : ℝ))^(k/28) ≤
      ((2*C)^56 / (n : ℝ)^2) * ((k : ℝ)^2 * (1/2 : ℝ)^k) := by
  let x := Real.sqrt (k : ℝ)/(n : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := hscale.trans (scale_le_one hC)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hj : 4 + k/56 ≤ k/28 := by omega
  have hle : x^(k/28-4) ≤ (scale C)^(k/56) := by
    calc
      _ ≤ x^(k/56) := pow_le_pow_of_le_one hx0 hx1 (by omega)
      _ ≤ _ := pow_le_pow_left₀ hx0 hscale _
  have hx4 : (n : ℝ)^2 * x^4 = (k : ℝ)^2 / (n : ℝ)^2 := by
    dsimp [x]
    rw [div_pow, show (Real.sqrt (k : ℝ))^4 = (k : ℝ)^2 by
      rw [show (4:ℕ)=2*2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]]
    field_simp
  have hdecomp : k/28 = 4 + (k/28-4) := by omega
  have hpow : x^(k/28) = x^4*x^(k/28-4) := by
    calc
      _ = x^(4+(k/28-4)) := congrArg (fun m : ℕ => x^m) hdecomp
      _ = _ := pow_add _ _ _
  calc
    _ = ((n : ℝ)^2 * x^4) * (C^k * x^(k/28-4)) := by
      change (n : ℝ)^2 * C^k * x^(k/28) = _
      rw [hpow]
      ring
    _ ≤ ((n : ℝ)^2 * x^4) * (C^k * (scale C)^(k/56)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)
    _ ≤ ((n : ℝ)^2 * x^4) * ((2*C)^56 * (1/2 : ℝ)^k) :=
      mul_le_mul_of_nonneg_left (block_geometric_bound hC k) (by positivity)
    _ = _ := by rw [hx4]; ring

/-- A summable comparison sequence for the high-degree part. -/
def comparison (k : ℕ) : ℝ := (k : ℝ)^2 * (1/2 : ℝ)^k

theorem comparison_nonneg (k : ℕ) : 0 ≤ comparison k := by unfold comparison; positivity

theorem comparison_summable : Summable comparison := by
  exact summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1/2 : ℝ)‖ < 1)

/-- The cutoff may vary arbitrarily below the chosen quadratic scale. -/
theorem tendsto_sum_cutoff (a : ℕ → ℕ → ℝ) (ha : ∀ n k, 0 ≤ a n k)
    (hfixed : ∀ k, Tendsto (fun n => a n k) atTop (𝓝 0))
    {C : ℝ} (hC : 1 ≤ C)
    (hbound : ∀ n k : ℕ, 1 ≤ n → 224 ≤ k → (k : ℝ) ≤ (n : ℝ)^2 →
      a n k ≤ (n : ℝ)^2 * C^k * (Real.sqrt (k : ℝ)/(n : ℝ))^(k/28))
    (K : ℕ → ℕ)
    (hK : ∀ᶠ n : ℕ in atTop, (K n : ℝ) ≤ (scale C)^2 * (n : ℝ)^2) :
    Tendsto (fun n => ∑ k ∈ Finset.range (K n+1), a n k) atTop (𝓝 0) := by
  let D := (2*C)^56
  let L := ∑' k, comparison k
  have hlow : Tendsto (fun n => ∑ k ∈ Finset.range 224, a n k) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range 224) (fun k _ => hfixed k)
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hhigh : Tendsto (fun n : ℕ => D / (n : ℝ)^2 * L) atTop (𝓝 0) := by
    have h := ((hinv.pow 2).const_mul D).mul_const L
    simpa only [div_eq_mul_inv, inv_pow, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, mul_zero, zero_mul] using h
  have htotal : Tendsto (fun n => (∑ k ∈ Finset.range 224, a n k) + D/(n : ℝ)^2*L)
      atTop (𝓝 0) := by simpa using hlow.add hhigh
  apply squeeze_zero' (Filter.Eventually.of_forall (fun n => Finset.sum_nonneg (fun k _ => ha n k)))
    ?_ htotal
  filter_upwards [hK,eventually_ge_atTop (1 : ℕ)] with n hKn hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hscale0 := scale_pos hC
  have hscale1 := scale_le_one hC
  have hpoint (k : ℕ) (hk : k ∈ Finset.range (K n+1)) :
      a n k ≤ (if k < 224 then a n k else 0) + (D/(n : ℝ)^2) * comparison k := by
    by_cases hk224 : k < 224
    · simp only [hk224,ite_true]
      have hh : 0 ≤ D/(n : ℝ)^2 * comparison k :=
        mul_nonneg (by dsimp [D]; positivity) (comparison_nonneg k)
      linarith
    · have hkn : (k : ℝ) ≤ (scale C)^2 * (n : ℝ)^2 := by
        have hkle : k ≤ K n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        exact (Nat.cast_le.mpr hkle).trans hKn
      have hkmax : (k : ℝ) ≤ (n : ℝ)^2 := by
        have hs := pow_le_pow_left₀ hscale0.le hscale1 2
        exact hkn.trans (by simpa using mul_le_mul_of_nonneg_right hs (sq_nonneg (n : ℝ)))
      have hratio : Real.sqrt (k : ℝ)/(n : ℝ) ≤ scale C := by
        apply (div_le_iff₀ hnR).2
        apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hscale0.le hnR.le)).mp
        rw [Real.sq_sqrt (by positivity), mul_pow]
        exact hkn
      simpa only [hk224,ite_false,zero_add,D,comparison] using
        (hbound n k hn (by omega) hkmax).trans (high_degree_bound hC hn (by omega) hratio)
  calc
    _ ≤ ∑ k ∈ Finset.range (K n+1),
        ((if k < 224 then a n k else 0) + (D/(n : ℝ)^2) * comparison k) :=
      Finset.sum_le_sum hpoint
    _ = (∑ k ∈ (Finset.range (K n+1)).filter (fun k => k < 224), a n k) +
        (D/(n : ℝ)^2) * ∑ k ∈ Finset.range (K n+1), comparison k := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.mul_sum]
    _ ≤ (∑ k ∈ Finset.range 224, a n k) + (D/(n : ℝ)^2)*L := by
      apply add_le_add
      · apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        · intro k _ _
          exact ha n k
      · apply mul_le_mul_of_nonneg_left _ (by dsimp [D]; positivity)
        exact comparison_summable.sum_le_tsum _ (fun k _ => comparison_nonneg k)

/-- In particular, a positive constant cutoff exists. -/
theorem exists_quadratic_cutoff (a : ℕ → ℕ → ℝ) (ha : ∀ n k, 0 ≤ a n k)
    (hfixed : ∀ k, Tendsto (fun n => a n k) atTop (𝓝 0))
    {C : ℝ} (hC : 1 ≤ C)
    (hbound : ∀ n k : ℕ, 1 ≤ n → 224 ≤ k → (k : ℝ) ≤ (n : ℝ)^2 →
      a n k ≤ (n : ℝ)^2 * C^k * (Real.sqrt (k : ℝ)/(n : ℝ))^(k/28)) :
    ∃ α : ℝ, 0 < α ∧ Tendsto
      (fun n : ℕ => ∑ k ∈ Finset.range (⌊α * (n : ℝ)^2⌋₊+1), a n k) atTop (𝓝 0) := by
  refine ⟨(scale C)^2, sq_pos_of_pos (scale_pos hC), ?_⟩
  exact tendsto_sum_cutoff a ha hfixed hC hbound _
    (Filter.Eventually.of_forall (fun n => Nat.floor_le (by positivity)))

end Hypertrees.CoefficientCutoffSummation
