import Hypertrees.Manuscript.GraphonConvolution
import Hypertrees.DenseSmoothedEntropy

/-!
# Positive smoothing for measurable cochain kernels

All quantities in this file are actual integrals on the given probability
space. Scalar integrability follows from coordinate measurability and uniform
bounds, rather than being supplied as a hypothesis. The finite probability-law
identities are integrated to obtain the continuum logarithmic identity and its
dimension-independent quadratic error bound.

This file does not install a cut topology or assume a large-deviation result.
-/

open MeasureTheory
open scoped Classical ENNReal BigOperators

noncomputable section

namespace Hypertrees.Manuscript.Graphon

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Kernel Ω G)

/-- Half the mean entropy relative to the uniform label law. -/
def rate : ℝ :=
  (∫ xy, FiniteLaw.uniformEntropy (W.law xy) ∂μ.prod μ) / 2

/-- The squared error in convolution idempotence, integrated over pairs. -/
def residualEnergy : ℝ :=
  ∫ xy, ∑ g, (W.law xy g - (square μ W).law xy g)^2 ∂μ.prod μ

/-- Relative entropy against the unnormalized positively smoothed square. -/
def smoothedEntropy (a : ℝ) : ℝ :=
  ∫ xy, FiniteLaw.smoothedRelativeEntropy
    (W.law xy) ((square μ W).law xy) a ∂μ.prod μ

/-- The positive-smoothed logarithmic determinant functional. -/
def smoothedLogFunctional (a : ℝ) : ℝ :=
  ∫ xy, FiniteLaw.smoothedCrossEntropy
    (W.law xy) ((square μ W).law xy) a ∂μ.prod μ

omit [AddCommGroup G] in
theorem measurable_uniformEntropy :
    Measurable (fun xy => FiniteLaw.uniformEntropy (W.law xy)) := by
  unfold FiniteLaw.uniformEntropy
  apply Finset.measurable_fun_sum
  intro g _
  exact (W.measurable_mass g).mul
    (Real.measurable_log.comp (measurable_const.mul (W.measurable_mass g)))

theorem uniformEntropy_integrable :
    Integrable (fun xy => FiniteLaw.uniformEntropy (W.law xy)) (μ.prod μ) := by
  apply Integrable.mono' (integrable_const (Real.log (Fintype.card G)))
    (measurable_uniformEntropy W).aestronglyMeasurable
  exact ae_of_all _ fun xy => by
    rw [Real.norm_eq_abs,
      abs_of_nonneg (FiniteLaw.uniformEntropy_nonneg (W.law xy))]
    exact FiniteLaw.uniformEntropy_le_log_card (W.law xy)

omit [IsProbabilityMeasure μ] in
theorem rate_nonneg : 0 ≤ rate μ W := by
  apply div_nonneg _ (by norm_num)
  exact integral_nonneg fun xy => FiniteLaw.uniformEntropy_nonneg (W.law xy)

theorem rate_eq_zero_iff :
    rate μ W = 0 ↔ ∀ᵐ xy ∂μ.prod μ, W.law xy = FiniteLaw.uniform := by
  rw [rate, div_eq_zero_iff]
  simp only [OfNat.ofNat_ne_zero, or_false]
  rw [integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun xy => FiniteLaw.uniformEntropy_nonneg (W.law xy))
    (uniformEntropy_integrable μ W)]
  apply Filter.eventually_congr
  exact ae_of_all _ fun xy => FiniteLaw.uniformEntropy_eq_zero_iff (W.law xy)

private theorem abs_log_smoothed_le (ν : FiniteLaw G) {a : ℝ}
    (ha : 0 < a) (g : G) :
    |Real.log ((Fintype.card G : ℝ) * (ν g + a))| ≤
      |Real.log ((Fintype.card G : ℝ) * a)| +
        |Real.log ((Fintype.card G : ℝ) * (1 + a))| := by
  have hq : (0 : ℝ) < Fintype.card G := by positivity
  have hlo : Real.log ((Fintype.card G : ℝ) * a) ≤
      Real.log ((Fintype.card G : ℝ) * (ν g + a)) := by
    apply Real.log_le_log (mul_pos hq ha)
    exact mul_le_mul_of_nonneg_left (by linarith [ν.nonneg g]) hq.le
  have hhi : Real.log ((Fintype.card G : ℝ) * (ν g + a)) ≤
      Real.log ((Fintype.card G : ℝ) * (1 + a)) := by
    apply Real.log_le_log (mul_pos hq (by linarith [ν.nonneg g]))
    exact mul_le_mul_of_nonneg_left (by linarith [ν.mass_le_one g]) hq.le
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (Real.log ((Fintype.card G : ℝ) * a)),
      abs_nonneg (Real.log ((Fintype.card G : ℝ) * (1 + a)))]
  · linarith [le_abs_self (Real.log ((Fintype.card G : ℝ) * (1 + a))),
      abs_nonneg (Real.log ((Fintype.card G : ℝ) * a))]

theorem smoothedCrossEntropy_integrable (V : Kernel Ω G) {a : ℝ}
    (ha : 0 < a) :
    Integrable (fun xy => FiniteLaw.smoothedCrossEntropy
      (W.law xy) (V.law xy) a) (μ.prod μ) := by
  let B := |Real.log ((Fintype.card G : ℝ) * a)| +
    |Real.log ((Fintype.card G : ℝ) * (1 + a))|
  have hB : 0 ≤ B := add_nonneg (abs_nonneg _) (abs_nonneg _)
  unfold FiniteLaw.smoothedCrossEntropy
  apply integrable_finsetSum Finset.univ
  intro g _
  have hm : Measurable (fun xy : Ω × Ω => W.law xy g *
      Real.log ((Fintype.card G : ℝ) * (V.law xy g + a))) :=
    (W.measurable_mass g).mul (Real.measurable_log.comp
      (measurable_const.mul ((V.measurable_mass g).add measurable_const)))
  apply Integrable.mono' (integrable_const B) hm.aestronglyMeasurable
  exact ae_of_all _ fun xy => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((W.law xy).nonneg g)]
    calc
      _ ≤ W.law xy g * B := mul_le_mul_of_nonneg_left
        (abs_log_smoothed_le (V.law xy) ha g) ((W.law xy).nonneg g)
      _ ≤ B := by nlinarith [(W.law xy).mass_le_one g]

theorem smoothedEntropy_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun xy => FiniteLaw.smoothedRelativeEntropy
      (W.law xy) ((square μ W).law xy) a) (μ.prod μ) := by
  have h := (uniformEntropy_integrable μ W).sub
    (smoothedCrossEntropy_integrable μ W (square μ W) ha)
  exact h.congr (ae_of_all _ fun xy =>
    FiniteLaw.uniformEntropy_sub_smoothedCrossEntropy
      (W.law xy) ((square μ W).law xy) ha)

/-- The continuum normalization identity, including its factor two. -/
theorem smoothedLogFunctional_eq {a : ℝ} (ha : 0 < a) :
    smoothedLogFunctional μ W a = 2 * rate μ W - smoothedEntropy μ W a := by
  have hp (xy : Ω × Ω) := FiniteLaw.uniformEntropy_sub_smoothedCrossEntropy
    (W.law xy) ((square μ W).law xy) ha
  unfold smoothedEntropy
  simp_rw [← hp]
  rw [integral_sub (uniformEntropy_integrable μ W)
    (smoothedCrossEntropy_integrable μ W (square μ W) ha)]
  unfold rate smoothedLogFunctional
  ring

omit [AddCommGroup G] in
theorem squaredDistance_integrable (V : Kernel Ω G) :
    Integrable (fun xy => ∑ g, (W.law xy g - V.law xy g)^2) (μ.prod μ) := by
  apply integrable_finsetSum Finset.univ
  intro g _
  have hm : Measurable (fun xy : Ω × Ω => (W.law xy g - V.law xy g)^2) :=
    ((W.measurable_mass g).sub (V.measurable_mass g)).pow_const 2
  apply Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
  exact ae_of_all _ fun xy => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hd : |W.law xy g - V.law xy g| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith [(W.law xy).nonneg g, (W.law xy).mass_le_one g,
        (V.law xy).nonneg g, (V.law xy).mass_le_one g]
    calc
      _ = |W.law xy g - V.law xy g|^2 := (sq_abs _).symm
      _ ≤ (1 : ℝ)^2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
      _ = 1 := one_pow 2

theorem residualEnergy_nonneg : 0 ≤ residualEnergy μ W := by
  apply integral_nonneg
  intro xy
  exact Finset.sum_nonneg fun g _ => sq_nonneg _

theorem residualEnergy_eq_zero_iff :
    residualEnergy μ W = 0 ↔
      ∀ᵐ xy ∂μ.prod μ, W.law xy = (square μ W).law xy := by
  rw [residualEnergy, integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun xy => Finset.sum_nonneg fun g _ => sq_nonneg _)
    (squaredDistance_integrable μ W (square μ W))]
  apply Filter.eventually_congr
  apply ae_of_all
  intro xy
  constructor
  · intro h
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun g (_ : g ∈ (Finset.univ : Finset G)) =>
        sq_nonneg (W.law xy g - (square μ W).law xy g))).mp h
    apply FiniteLaw.ext
    intro g
    have hg := hzero g (Finset.mem_univ g)
    nlinarith
  · intro h
    simp only [h, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero, Pi.zero_apply]

/-- A finite quadratic residual has exactly the zero set of the extended defect. -/
theorem residualEnergy_eq_zero_iff_defect_eq_zero :
    residualEnergy μ W = 0 ↔ defect μ W = 0 := by
  rw [residualEnergy_eq_zero_iff, defect_eq_zero_iff]

/-- The integrated smoothing loss has no dependence on the probability space. -/
theorem smoothedEntropy_ge_residual {a : ℝ} (ha : 0 < a) :
    residualEnergy μ W / 4 - (Fintype.card G : ℝ)^3 * a^2 / 2 -
      (Fintype.card G : ℝ) * a ≤ smoothedEntropy μ W a := by
  have hD := squaredDistance_integrable μ W (square μ W)
  have hD4 := hD.div_const 4
  have hC : Integrable (fun _ : Ω × Ω => (Fintype.card G : ℝ)^3 * a^2 / 2)
      (μ.prod μ) := integrable_const _
  have hQ : Integrable (fun _ : Ω × Ω => (Fintype.card G : ℝ) * a)
      (μ.prod μ) := integrable_const _
  have h := integral_mono ((hD4.sub hC).sub hQ)
    (smoothedEntropy_integrable μ W ha)
    (fun xy => FiniteLaw.smoothedRelativeEntropy_ge
      (W.law xy) ((square μ W).law xy) ha)
  rw [integral_sub' (hD4.sub hC) hQ, integral_sub' hD4 hC, integral_div] at h
  simpa only [integral_const, probReal_univ, one_smul, residualEnergy,
    smoothedEntropy] using h

/-- The actual logarithmic functional is below twice the rate by a residual gap,
up to an explicit positive-smoothing error. -/
theorem smoothedLogFunctional_le_rate_sub_residual {a : ℝ} (ha : 0 < a) :
    smoothedLogFunctional μ W a ≤
      2 * rate μ W - residualEnergy μ W / 4 +
        (Fintype.card G : ℝ)^3 * a^2 / 2 + (Fintype.card G : ℝ) * a := by
  rw [smoothedLogFunctional_eq μ W ha]
  linarith [smoothedEntropy_ge_residual μ W ha]

theorem smoothedLogFunctional_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    smoothedLogFunctional μ W a ≤ smoothedLogFunctional μ W b := by
  have hb : 0 < b := ha.trans_le hab
  apply integral_mono (smoothedCrossEntropy_integrable μ W (square μ W) ha)
    (smoothedCrossEntropy_integrable μ W (square μ W) hb)
  intro xy
  unfold FiniteLaw.smoothedCrossEntropy
  apply Finset.sum_le_sum
  intro g _
  apply mul_le_mul_of_nonneg_left _ ((W.law xy).nonneg g)
  apply Real.log_le_log (by
    have hp := ((square μ W).law xy).nonneg g
    positivity)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem smoothedEntropy_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    smoothedEntropy μ W b ≤ smoothedEntropy μ W a := by
  have h := smoothedLogFunctional_mono μ W ha hab
  rw [smoothedLogFunctional_eq μ W ha,
    smoothedLogFunctional_eq μ W (ha.trans_le hab)] at h
  linarith

/-- A positive residual threshold admits one smoothing parameter for every
kernel above that threshold. No compactness or choice of a parameter depending
on the kernel is needed. -/
theorem exists_uniform_smoothing_of_residual_gap {d : ℝ} (hd : 0 < d) :
    ∃ a : ℝ, 0 < a ∧ ∀ V : Kernel Ω G,
      d ≤ residualEnergy μ V →
        smoothedLogFunctional μ V a / 2 ≤ rate μ V - d / 16 := by
  let q : ℝ := Fintype.card G
  let S := q^3 + q
  have hq : 0 < q := by dsimp [q]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  let a := min 1 (d / (8 * S))
  have ha : 0 < a := lt_min (by norm_num) (div_pos hd (by positivity))
  have ha1 : a ≤ 1 := min_le_left _ _
  have haS : a * S ≤ d / 8 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * S)).mp
      (min_le_right 1 (d / (8 * S)))
    change a * (8 * S) ≤ d at h
    nlinarith
  have hloss : q^3 * a^2 / 2 + q * a ≤ d / 8 := by
    have hsq : a^2 ≤ a := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq (pow_nonneg hq.le 3)
    have hpos : 0 ≤ q^3 * a^2 := by positivity
    dsimp [S] at haS
    nlinarith
  refine ⟨a, ha, ?_⟩
  intro V hV
  have h := smoothedLogFunctional_le_rate_sub_residual μ V ha
  change smoothedLogFunctional μ V a ≤
    2 * rate μ V - residualEnergy μ V / 4 + q^3 * a^2 / 2 + q * a at h
  linarith

end Hypertrees.Manuscript.Graphon
