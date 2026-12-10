import Hypertrees.DenseCoarseGap
import Hypertrees.DenseSmoothedEntropy

/-!
# Explicit positive parameters for the finite far-character entropy gap

Smoothing is chosen before the cut approximation. Both choices depend only
on the fixed group and the regularity/norm thresholds, never on the number
of vertices.
-/

open scoped BigOperators Classical

noncomputable section

namespace Hypertrees.FiniteCochainKernel

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Positive smoothing and cut scales preserving the spectral gap while
making both logarithmic approximation errors a fixed fraction of the defect gap. -/
theorem exists_far_scales {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    ∃ a θ : ℝ, 0 < a ∧ 0 < θ ∧
      Real.sqrt (10*(Fintype.card G : ℝ)^4*θ) ≤ η^2/8 ∧
      Real.sqrt (10*(Fintype.card G : ℝ)^4*θ) ≤ RegularTraceGap.characterGap G*ρ ∧
      (Fintype.card G : ℝ)^3*a^2/2 + (Fintype.card G : ℝ)*a ≤ regularDefectGap G η ρ/16 ∧
      a⁻¹*Real.sqrt (10*(Fintype.card G : ℝ)^3*θ) ≤ regularDefectGap G η ρ/16 := by
  let q : ℝ := Fintype.card G
  let d := regularDefectGap G η ρ
  let S := q^3+q
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast Fintype.card_pos
  have hqpos : 0 < q := by linarith
  have hd : 0 < d := regularDefectGap_pos hη hρ
  have hS : 0 < S := by dsimp [S]; positivity
  let a := min 1 (d/(16*S))
  have ha : 0 < a := lt_min (by norm_num) (div_pos hd (by positivity))
  have ha1 : a ≤ 1 := min_le_left _ _
  have haS : a*S ≤ d/16 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 16*S)).mp (min_le_right 1 (d/(16*S)))
    change a*(16*S) ≤ d at hh
    nlinarith
  have hloss : q^3*a^2/2 + q*a ≤ d/16 := by
    have hsq : a^2 ≤ a := by nlinarith
    have hh := mul_le_mul_of_nonneg_left hsq (pow_nonneg hqpos.le 3)
    have hp : 0 ≤ q^3*a^2 := by positivity
    dsimp [S] at haS
    nlinarith
  let u := min (η^2/8) (min (RegularTraceGap.characterGap G*ρ) (a*d/16))
  have hu : 0 < u := lt_min (by positivity)
    (lt_min (mul_pos RegularTraceGap.characterGap_pos hρ) (by positivity))
  let θ := u^2/(10*q^4)
  have hθ : 0 < θ := div_pos (sq_pos_of_pos hu) (by positivity)
  have he : 10*q^4*θ = u^2 := by dsimp [θ]; field_simp
  have hroot : Real.sqrt (10*q^4*θ) = u := by rw [he, Real.sqrt_sq hu.le]
  have huη : u ≤ η^2/8 := min_le_left _ _
  have huρ : u ≤ RegularTraceGap.characterGap G*ρ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hua : u ≤ a*d/16 := (min_le_right _ _).trans (min_le_right _ _)
  have hqpow : q^3 ≤ q^4 := pow_le_pow_right₀ hq (by norm_num)
  have hsqrt : Real.sqrt (10*q^3*θ) ≤ u := by
    rw [← hroot]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqpow (by norm_num)) hθ.le
  have hlog : a⁻¹*Real.sqrt (10*q^3*θ) ≤ d/16 := by
    calc
      _ ≤ a⁻¹*u := mul_le_mul_of_nonneg_left hsqrt (inv_nonneg.mpr ha.le)
      _ ≤ a⁻¹*(a*d/16) := mul_le_mul_of_nonneg_left hua (inv_nonneg.mpr ha.le)
      _ = _ := by field_simp
  exact ⟨a, θ, ha, hθ, hroot.le.trans huη, hroot.le.trans huρ, hloss, hlog⟩

end Hypertrees.FiniteCochainKernel
