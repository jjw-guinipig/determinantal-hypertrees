import Hypertrees.Manuscript.GraphonTrace
import Hypertrees.Manuscript.GraphonSmoothedEntropy

/-!
# A quantitative convolution gap for measurable cochain kernels

All estimates are integrals on an arbitrary probability space. A nonzero
character mode with cubic trace bounded away from one has a quantitatively
positive convolution residual. This replaces the qualitative projection
obstruction by a direct bound; no compactness or cut topology is assumed.
-/

open MeasureTheory
open scoped Classical ENNReal ComplexConjugate BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Hypertrees.Manuscript.Graphon

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Kernel Ω G)

theorem character_measurable (χ : AddChar G ℂ) : Measurable (character W χ) := by
  unfold character FiniteLaw.fourierCoeff
  apply Finset.measurable_fun_sum
  intro g _
  exact (Complex.continuous_ofReal.measurable.comp (W.measurable_mass g)).mul
    measurable_const

theorem character_square_integrable (χ : AddChar G ℂ) :
    Integrable (fun xy => ‖character W χ xy‖^2) (μ.prod μ) := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    (((character_measurable W χ).norm.pow_const 2).aestronglyMeasurable)
  exact ae_of_all _ fun xy => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (FiniteLaw.norm_fourierCoeff_le_one (W.law xy) χ) 2).trans_eq (one_pow 2)

omit [IsProbabilityMeasure μ] in
theorem energy_nonneg (χ : AddChar G ℂ) : 0 ≤ energy μ W χ :=
  integral_nonneg fun _ => sq_nonneg _

theorem energy_le_one (χ : AddChar G ℂ) : energy μ W χ ≤ 1 := by
  have h := integral_mono (character_square_integrable μ W χ)
    (integrable_const (1 : ℝ)) (fun xy =>
      (pow_le_pow_left₀ (norm_nonneg _)
        (FiniteLaw.norm_fourierCoeff_le_one (W.law xy) χ) 2).trans_eq (one_pow 2))
  simpa only [energy, integral_const, probReal_univ, one_smul] using h

/-- The Hilbert--Schmidt squared residual of one character kernel. -/
def characterResidual (χ : AddChar G ℂ) : ℝ :=
  ∫ xy, ‖character W χ xy - character (square μ W) χ xy‖^2 ∂μ.prod μ

theorem characterResidual_nonneg (χ : AddChar G ℂ) :
    0 ≤ characterResidual μ W χ := integral_nonneg fun _ => sq_nonneg _

private theorem character_residual_norm_le_two (χ : AddChar G ℂ) (xy : Ω × Ω) :
    ‖character W χ xy - character (square μ W) χ xy‖ ≤ 2 := by
  have h := norm_sub_le (character W χ xy) (character (square μ W) χ xy)
  have hA : ‖character W χ xy‖ ≤ 1 :=
    FiniteLaw.norm_fourierCoeff_le_one (W.law xy) χ
  have hB : ‖character (square μ W) χ xy‖ ≤ 1 :=
    FiniteLaw.norm_fourierCoeff_le_one ((square μ W).law xy) χ
  linarith

theorem characterResidual_integrable (χ : AddChar G ℂ) :
    Integrable (fun xy =>
      ‖character W χ xy - character (square μ W) χ xy‖^2) (μ.prod μ) := by
  apply Integrable.mono' (integrable_const (4 : ℝ))
    (((((character_measurable W χ).sub
      (character_measurable (square μ W) χ)).norm).pow_const 2).aestronglyMeasurable)
  exact ae_of_all _ fun xy => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (character_residual_norm_le_two μ W χ xy) 2
    norm_num at h ⊢
    exact h

private theorem character_residual_norm_integrable (χ : AddChar G ℂ) :
    Integrable (fun xy =>
      ‖character W χ xy - character (square μ W) χ xy‖) (μ.prod μ) := by
  apply Integrable.mono' (integrable_const (2 : ℝ))
    ((((character_measurable W χ).sub
      (character_measurable (square μ W) χ)).norm).aestronglyMeasurable)
  exact ae_of_all _ fun xy => by
    simpa only [Pi.sub_apply, norm_norm] using character_residual_norm_le_two μ W χ xy

private theorem mean_residual_le_sqrt (χ : AddChar G ℂ) :
    (∫ xy, ‖character W χ xy - character (square μ W) χ xy‖ ∂μ.prod μ) ≤
      Real.sqrt (characterResidual μ W χ) := by
  let f := fun xy => ‖character W χ xy - character (square μ W) χ xy‖
  have hf : MemLp f (ENNReal.ofReal 2) (μ.prod μ) := by
    apply MemLp.of_bound
      ((((character_measurable W χ).sub
        (character_measurable (square μ W) χ)).norm).aestronglyMeasurable) 2
    exact ae_of_all _ fun xy => by
      simpa only [f, Pi.sub_apply, norm_norm] using character_residual_norm_le_two μ W χ xy
  have h1 : MemLp (fun _ : Ω × Ω => (1 : ℝ)) (ENNReal.ofReal 2) (μ.prod μ) := by
    apply MemLp.of_bound measurable_const.aestronglyMeasurable 1
    exact ae_of_all _ fun _ => by norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all (μ.prod μ) fun xy => norm_nonneg
      (character W χ xy - character (square μ W) χ xy))
    (ae_of_all (μ.prod μ) fun _ => (zero_le_one : (0 : ℝ) ≤ 1)) hf h1
  simpa only [f, mul_one, Real.rpow_two, ← Real.sqrt_eq_rpow,
    one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one,
    characterResidual] using h

private theorem cubic_pairing_integrable (χ : AddChar G ℂ) :
    Integrable (fun xy =>
      (character (square μ W) χ xy * conj (character W χ xy)).re) (μ.prod μ) := by
  have hm := Complex.continuous_re.measurable.comp
    ((character_measurable (square μ W) χ).mul
      (Complex.continuous_conj.measurable.comp (character_measurable W χ)))
  apply Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
  exact ae_of_all _ fun xy => by
    rw [Real.norm_eq_abs]
    calc
      _ ≤ ‖character (square μ W) χ xy * conj (character W χ xy)‖ :=
        Complex.abs_re_le_norm _
      _ = ‖character (square μ W) χ xy‖ * ‖character W χ xy‖ := by
        rw [norm_mul, Complex.norm_conj]
      _ ≤ ‖character W χ xy‖ := mul_le_of_le_one_left (norm_nonneg _)
        (FiniteLaw.norm_fourierCoeff_le_one ((square μ W).law xy) χ)
      _ ≤ 1 := FiniteLaw.norm_fourierCoeff_le_one (W.law xy) χ

/-- Approximate idempotence controls the loss from energy to cubic pairing. -/
theorem energy_sub_cubicPairing_le (χ : AddChar G ℂ) :
    energy μ W χ - cubicPairing μ W χ ≤ Real.sqrt (characterResidual μ W χ) := by
  have hp (xy : Ω × Ω) :
      ‖character W χ xy‖^2 -
          (character (square μ W) χ xy * conj (character W χ xy)).re ≤
        ‖character W χ xy - character (square μ W) χ xy‖ := by
    let A := character W χ xy
    let B := character (square μ W) χ xy
    change ‖A‖^2 - (B * conj A).re ≤ ‖A-B‖
    calc
      _ = ((A-B) * conj A).re := by
        rw [sub_mul, Complex.sub_re]
        simp only [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      _ ≤ ‖(A-B) * conj A‖ := Complex.re_le_norm _
      _ = ‖A-B‖ * ‖A‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ ‖A-B‖ := mul_le_of_le_one_right (norm_nonneg _)
        (FiniteLaw.norm_fourierCoeff_le_one (W.law xy) χ)
  calc
    _ = ∫ xy, ‖character W χ xy‖^2 -
        (character (square μ W) χ xy * conj (character W χ xy)).re ∂μ.prod μ :=
      (integral_sub (character_square_integrable μ W χ)
        (cubic_pairing_integrable μ W χ)).symm
    _ ≤ ∫ xy, ‖character W χ xy - character (square μ W) χ xy‖ ∂μ.prod μ :=
      integral_mono ((character_square_integrable μ W χ).sub
        (cubic_pairing_integrable μ W χ))
        (character_residual_norm_integrable μ W χ) hp
    _ ≤ _ := mean_residual_le_sqrt μ W χ

/-- The energy of the square is within twice the residual norm of the
original energy. Both character kernels are bounded by one. -/
theorem energy_sub_square_energy_le (χ : AddChar G ℂ) :
    energy μ W χ - energy μ (square μ W) χ ≤
      2 * Real.sqrt (characterResidual μ W χ) := by
  have hp (xy : Ω × Ω) :
      ‖character W χ xy‖^2 - ‖character (square μ W) χ xy‖^2 ≤
        2 * ‖character W χ xy - character (square μ W) χ xy‖ := by
    let A := character W χ xy
    let B := character (square μ W) χ xy
    have h1 := mul_le_mul_of_nonneg_right (norm_sub_norm_le A B)
      (add_nonneg (norm_nonneg A) (norm_nonneg B))
    have hsum : ‖A‖ + ‖B‖ ≤ 2 := by
      have hA : ‖A‖ ≤ 1 := FiniteLaw.norm_fourierCoeff_le_one (W.law xy) χ
      have hB : ‖B‖ ≤ 1 := FiniteLaw.norm_fourierCoeff_le_one ((square μ W).law xy) χ
      linarith
    have h2 := mul_le_mul_of_nonneg_left hsum (norm_nonneg (A-B))
    change ‖A‖^2 - ‖B‖^2 ≤ 2 * ‖A-B‖
    nlinarith
  calc
    _ = ∫ xy, ‖character W χ xy‖^2 -
        ‖character (square μ W) χ xy‖^2 ∂μ.prod μ :=
      (integral_sub (character_square_integrable μ W χ)
        (character_square_integrable μ (square μ W) χ)).symm
    _ ≤ ∫ xy, 2 * ‖character W χ xy - character (square μ W) χ xy‖ ∂μ.prod μ :=
      integral_mono ((character_square_integrable μ W χ).sub
        (character_square_integrable μ (square μ W) χ))
        ((character_residual_norm_integrable μ W χ).const_mul 2) hp
    _ = 2 * ∫ xy, ‖character W χ xy - character (square μ W) χ xy‖ ∂μ.prod μ :=
      integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (mean_residual_le_sqrt μ W χ) (by norm_num)

private theorem scalar_residual_gap {E E₂ T R η τ : ℝ}
    (hE : E ≤ 1) (hnorm : η^2 ≤ E) (hτ : 0 < τ)
    (hR : 0 ≤ R) (hEsq : E₂ ≤ E^2) (htrace : T ≤ 1-τ)
    (hET : E-T ≤ Real.sqrt R) (hEE : E-E₂ ≤ 2*Real.sqrt R) :
    (η^2 * τ / 3)^2 ≤ R := by
  have hE0 : 0 ≤ E := (sq_nonneg η).trans hnorm
  have hs : 0 ≤ Real.sqrt R := Real.sqrt_nonneg R
  have hdef : E*(1-E) ≤ 2*Real.sqrt R := by nlinarith
  have hτ' : τ ≤ 1-E+Real.sqrt R := by linarith
  have hprod := mul_le_mul_of_nonneg_left hτ' hE0
  have hEs := mul_le_mul_of_nonneg_right hE hs
  have hmode := mul_le_mul_of_nonneg_right hnorm hτ.le
  have hlower : η^2*τ/3 ≤ Real.sqrt R := by nlinarith
  have hsq := pow_le_pow_left₀
    (by positivity : 0 ≤ η^2*τ/3) hlower 2
  simpa only [Real.sq_sqrt hR] using hsq

/-- A quantitative continuum version of the projection obstruction. -/
theorem characterResidual_ge_of_energy_trace (χ : AddChar G ℂ) {η τ : ℝ}
    (hτ : 0 < τ) (hnorm : η^2 ≤ energy μ W χ)
    (htrace : cubicPairing μ W χ ≤ 1-τ) :
    (η^2 * τ / 3)^2 ≤ characterResidual μ W χ := by
  exact scalar_residual_gap (energy_le_one μ W χ) hnorm hτ
    (characterResidual_nonneg μ W χ) (energy_square_le μ W χ) htrace
    (energy_sub_cubicPairing_le μ W χ) (energy_sub_square_energy_le μ W χ)

/-- Fourier Cauchy--Schwarz compares one character residual with the full
group-valued convolution residual. -/
theorem characterResidual_le_card_mul (χ : AddChar G ℂ) :
    characterResidual μ W χ ≤ (Fintype.card G : ℝ) * residualEnergy μ W := by
  have h := integral_mono (characterResidual_integrable μ W χ)
    ((squaredDistance_integrable μ W (square μ W)).const_mul (Fintype.card G : ℝ))
    (fun xy => FiniteLaw.norm_fourierCoeff_sub_sq_le
      (W.law xy) ((square μ W).law xy) χ)
  simpa only [characterResidual, character, residualEnergy, integral_const_mul] using h

/-- The explicit entropy-relevant residual gap for a character mode whose
cubic trace stays below one. -/
theorem residualEnergy_ge_of_energy_trace (χ : AddChar G ℂ) {η τ : ℝ}
    (hτ : 0 < τ) (hnorm : η^2 ≤ energy μ W χ)
    (htrace : cubicPairing μ W χ ≤ 1-τ) :
    (η^2 * τ / 3)^2 / (Fintype.card G : ℝ) ≤ residualEnergy μ W := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card G)).2
  simpa only [mul_comm] using
    (characterResidual_ge_of_energy_trace μ W χ hτ hnorm htrace).trans
      (characterResidual_le_card_mul μ W χ)

theorem residualEnergy_ge_of_cubicTrace (hW : Symmetric μ W)
    (χ : AddChar G ℂ) {η τ : ℝ} (hτ : 0 < τ)
    (hnorm : η^2 ≤ energy μ W χ)
    (htrace : cubicTrace μ W χ ≤ 1-τ) :
    (η^2 * τ / 3)^2 / (Fintype.card G : ℝ) ≤ residualEnergy μ W := by
  apply residualEnergy_ge_of_energy_trace μ W χ hτ hnorm
  rwa [cubicPairing_eq_trace μ W hW χ]

/-- Combining the continuum gap with positive smoothing gives the exact
quantity used by the finite determinant/type-count bridge. -/
theorem smoothedEntropy_ge_of_energy_trace (χ : AddChar G ℂ) {η τ a : ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (hnorm : η^2 ≤ energy μ W χ)
    (htrace : cubicPairing μ W χ ≤ 1-τ) :
    (η^2 * τ / 3)^2 / (4 * (Fintype.card G : ℝ)) -
      (Fintype.card G : ℝ)^3 * a^2 / 2 - (Fintype.card G : ℝ)*a ≤
        smoothedEntropy μ W a := by
  have hg := residualEnergy_ge_of_energy_trace μ W χ hτ hnorm htrace
  have hs := smoothedEntropy_ge_residual μ W ha
  have hq : (Fintype.card G : ℝ) ≠ 0 := by positivity
  have hid : (η^2 * τ / 3)^2 / (4 * (Fintype.card G : ℝ)) =
      ((η^2 * τ / 3)^2 / (Fintype.card G : ℝ)) / 4 := by field_simp <;> ring
  rw [hid]
  linarith

end Hypertrees.Manuscript.Graphon

#print axioms Hypertrees.Manuscript.Graphon.characterResidual_ge_of_energy_trace
#print axioms Hypertrees.Manuscript.Graphon.residualEnergy_ge_of_cubicTrace
