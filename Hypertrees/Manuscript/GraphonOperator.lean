import Hypertrees.Manuscript.GraphonQuantitativeGap
import Hypertrees.DenseConvolution
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Actual character integral operators

The character operator is a continuous linear map on the actual complex
`L²` space. Its action is integration against the Fourier transform of
the measurable finite-law kernel. No abstract operator or norm bound is
included in the input data.
-/

open MeasureTheory
open scoped Classical ENNReal NNReal BigOperators ComplexConjugate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Hypertrees.Manuscript.Graphon

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem integral_norm_sq_L2 (f : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖^2 ∂μ) = ‖f‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) f, L2.inner_def,
    ← integral_re (L2.integrable_inner f f)]
  apply integral_congr_ae
  exact ae_of_all μ fun x => (inner_self_eq_norm_sq (𝕜 := ℂ) (f x)).symm

omit [IsProbabilityMeasure μ] in
theorem integral_norm_sq_toLp (f : Ω → ℂ) (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖^2 ∂μ) = ‖hf.toLp f‖^2 := by
  rw [← integral_norm_sq_L2 μ]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by dsimp; rw [hx])

theorem integral_norm_le_L2_norm (f : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤ ‖f‖ := by
  have hf : MemLp (fun x => ‖f x‖) (ENNReal.ofReal 2) μ := by
    simpa using (Lp.memLp f).norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ fun x => norm_nonneg (f x)) (ae_of_all μ fun _ => (by norm_num : (0:ℝ) ≤ 1))
    hf (memLp_const (1:ℝ))
  simpa only [mul_one, Real.rpow_two, integral_norm_sq_L2 μ,
    integral_const, probReal_univ, one_smul, one_pow, Real.one_rpow, Real.sqrt_one,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg f)] using h

/-- The integral formula, before passage to almost-everywhere classes. -/
def operatorAction (W : Kernel Ω G) (χ : AddChar G ℂ) (f : Ω → ℂ) (x : Ω) : ℂ :=
  ∫ y, character W χ (x,y) * f y ∂μ

omit [IsProbabilityMeasure μ] in
theorem operatorAction_integrable_integrand (W : Kernel Ω G) (χ : AddChar G ℂ)
    {f : Ω → ℂ} (hf : Integrable f μ) (x : Ω) :
    Integrable (fun y => character W χ (x,y) * f y) μ :=
  hf.bdd_mul (((character_measurable W χ).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (ae_of_all μ fun y => FiniteLaw.norm_fourierCoeff_le_one (W.law (x,y)) χ)

theorem operatorAction_measurable (W : Kernel Ω G) (χ : AddChar G ℂ)
    {f : Ω → ℂ} (hf : Measurable f) : Measurable (operatorAction μ W χ f) := by
  exact (((character_measurable W χ).mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

omit [IsProbabilityMeasure μ] in
theorem operatorAction_norm_le_integral (W : Kernel Ω G) (χ : AddChar G ℂ)
    {f : Ω → ℂ} (hf : Integrable f μ) (x : Ω) :
    ‖operatorAction μ W χ f x‖ ≤ ∫ y, ‖f y‖ ∂μ := by
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (operatorAction_integrable_integrand μ W χ hf x).norm hf.norm
  intro y
  dsimp
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right
    (FiniteLaw.norm_fourierCoeff_le_one (W.law (x,y)) χ) (norm_nonneg _)).trans_eq (one_mul _)

theorem operatorAction_memLp (W : Kernel Ω G) (χ : AddChar G ℂ) (f : Lp ℂ 2 μ) :
    MemLp (operatorAction μ W χ f) 2 μ := by
  apply MemLp.of_bound
    (operatorAction_measurable μ W χ (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable ‖f‖
  exact ae_of_all μ fun x =>
    (operatorAction_norm_le_integral μ W χ (MemLp.integrable (by norm_num) (Lp.memLp f)) x).trans
      (integral_norm_le_L2_norm μ f)

private def operatorLp (W : Kernel Ω G) (χ : AddChar G ℂ) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (operatorAction_memLp μ W χ f).toLp (operatorAction μ W χ f)

private theorem operatorLp_coeFn (W : Kernel Ω G) (χ : AddChar G ℂ) (f : Lp ℂ 2 μ) :
    operatorLp μ W χ f =ᵐ[μ] operatorAction μ W χ f :=
  (operatorAction_memLp μ W χ f).coeFn_toLp

private theorem operatorLp_norm_le (W : Kernel Ω G) (χ : AddChar G ℂ) (f : Lp ℂ 2 μ) :
    ‖operatorLp μ W χ f‖ ≤ ‖f‖ := by
  have h := Lp.norm_le_of_ae_bound (norm_nonneg f) (show
      ∀ᵐ x ∂μ, ‖operatorLp μ W χ f x‖ ≤ ‖f‖ from by
    filter_upwards [operatorLp_coeFn μ W χ f] with x hx
    rw [hx]
    exact (operatorAction_norm_le_integral μ W χ (MemLp.integrable (by norm_num) (Lp.memLp f)) x).trans
      (integral_norm_le_L2_norm μ f))
  simpa [measureUnivNNReal] using h

private def operatorLinearMap (W : Kernel Ω G) (χ : AddChar G ℂ) :
    Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := operatorLp μ W χ
  map_add' f g := by
    apply Lp.ext
    filter_upwards [operatorLp_coeFn μ W χ (f+g),
      Lp.coeFn_add (operatorLp μ W χ f) (operatorLp μ W χ g),
      operatorLp_coeFn μ W χ f, operatorLp_coeFn μ W χ g] with x hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg]
    unfold operatorAction
    calc
      _ = ∫ y, character W χ (x,y) * (f y + g y) ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy, Pi.add_apply]
      _ = _ := by
        simp only [mul_add]
        rw [integral_add
          (operatorAction_integrable_integrand μ W χ (MemLp.integrable (by norm_num) (Lp.memLp f)) x)
          (operatorAction_integrable_integrand μ W χ (MemLp.integrable (by norm_num) (Lp.memLp g)) x)]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [operatorLp_coeFn μ W χ (c • f),
      Lp.coeFn_smul c (operatorLp μ W χ f), operatorLp_coeFn μ W χ f] with x hcf hc hf
    change operatorLp μ W χ (c • f) x = (c • operatorLp μ W χ f) x
    rw [hcf, hc, Pi.smul_apply, hf]
    unfold operatorAction
    calc
      _ = ∫ y, c * (character W χ (x,y) * f y) ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]
        ring
      _ = _ := by rw [integral_const_mul, smul_eq_mul]

/-- The actual bounded integral operator on complex `L²(μ)`. -/
def characterOperator (W : Kernel Ω G) (χ : AddChar G ℂ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (operatorLinearMap μ W χ).mkContinuous 1 (by
    intro f
    simpa only [operatorLinearMap, LinearMap.coe_mk, AddHom.coe_mk, one_mul] using operatorLp_norm_le μ W χ f)

theorem characterOperator_apply_ae (W : Kernel Ω G) (χ : AddChar G ℂ) (f : Lp ℂ 2 μ) :
    characterOperator μ W χ f =ᵐ[μ] fun x =>
      ∫ y, character W χ (x,y) * f y ∂μ := operatorLp_coeFn μ W χ f

theorem characterOperator_norm_le_one (W : Kernel Ω G) (χ : AddChar G ℂ) :
    ‖characterOperator μ W χ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  change ‖operatorLp μ W χ f‖ ≤ 1 * ‖f‖
  simpa using operatorLp_norm_le μ W χ f

theorem characterOperator_toLp_ae (W : Kernel Ω G) (χ : AddChar G ℂ)
    {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    characterOperator μ W χ (hf.toLp f) =ᵐ[μ] operatorAction μ W χ f := by
  filter_upwards [characterOperator_apply_ae μ W χ (hf.toLp f)] with x hx
  rw [hx]
  apply integral_congr_ae
  exact hf.coeFn_toLp.mono fun y hy => by dsimp; rw [hy]

/-- The operator norm controls the actual integral formula on every `L²` input. -/
theorem integral_action_norm_sq_le (W : Kernel Ω G) (χ : AddChar G ℂ)
    {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    (∫ x, ‖operatorAction μ W χ f x‖^2 ∂μ) ≤
      ‖characterOperator μ W χ‖^2 * ∫ x, ‖f x‖^2 ∂μ := by
  have heq : (∫ x, ‖operatorAction μ W χ f x‖^2 ∂μ) =
      ‖characterOperator μ W χ (hf.toLp f)‖^2 := by
    rw [← integral_norm_sq_L2 μ]
    apply integral_congr_ae
    exact (characterOperator_toLp_ae μ W χ hf).mono fun x hx => by dsimp; rw [hx]
  rw [heq, integral_norm_sq_toLp μ f hf]
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
    ((characterOperator μ W χ).le_opNorm (hf.toLp f)) 2

/-- The continuum Hilbert--Schmidt composition estimate, proved columnwise. -/
theorem energy_square_le_opNorm (W : Kernel Ω G) (χ : AddChar G ℂ) :
    energy μ (square μ W) χ ≤ ‖characterOperator μ W χ‖^2 * energy μ W χ := by
  have hcol (y : Ω) : MemLp (fun z => character W χ (z,y)) 2 μ :=
    MemLp.of_bound (((character_measurable W χ).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable) 1
      (ae_of_all μ fun z => FiniteLaw.norm_fourierCoeff_le_one (W.law (z,y)) χ)
  have hpoint (y : Ω) :
      (∫ x, ‖character (square μ W) χ (x,y)‖^2 ∂μ) ≤
        ‖characterOperator μ W χ‖^2 * ∫ x, ‖character W χ (x,y)‖^2 ∂μ := by
    simpa only [character_square, operatorAction] using
      integral_action_norm_sq_le μ W χ (hcol y)
  have h := integral_mono (character_square_integrable μ (square μ W) χ).integral_prod_right
    ((character_square_integrable μ W χ).integral_prod_right.const_mul
      (‖characterOperator μ W χ‖^2)) hpoint
  rw [integral_const_mul,
    ← integral_prod_symm _ (character_square_integrable μ (square μ W) χ),
    ← integral_prod_symm _ (character_square_integrable μ W χ)] at h
  exact h

omit [IsProbabilityMeasure μ] in
theorem integral_mul_norm_sq_le {f g : Ω → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, f x * g x ∂μ‖^2 ≤
      (∫ x, ‖f x‖^2 ∂μ) * ∫ x, ‖g x‖^2 ∂μ := by
  have hf' : MemLp (fun x => ‖f x‖) (ENNReal.ofReal 2) μ := by simpa using hf.norm
  have hg' : MemLp (fun x => ‖g x‖) (ENNReal.ofReal 2) μ := by simpa using hg.norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ fun x => norm_nonneg (f x)) (ae_of_all μ fun x => norm_nonneg (g x)) hf' hg'
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  have hn := norm_integral_le_integral_norm (μ := μ) (fun x => f x * g x)
  simp only [norm_mul] at hn
  have hs := pow_le_pow_left₀ (norm_nonneg _) (hn.trans h) 2
  simpa only [mul_pow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg ‖f x‖),
    Real.sq_sqrt (integral_nonneg fun x => sq_nonneg ‖g x‖)] using hs

/-- The operator norm is at most the Hilbert--Schmidt norm of its kernel. -/
theorem characterOperator_norm_sq_le_energy (W : Kernel Ω G) (χ : AddChar G ℂ) :
    ‖characterOperator μ W χ‖^2 ≤ energy μ W χ := by
  have hE := energy_nonneg μ W χ
  have hb : ‖characterOperator μ W χ‖ ≤ Real.sqrt (energy μ W χ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro f
    have hrow (x : Ω) : MemLp (fun y => character W χ (x,y)) 2 μ :=
      MemLp.of_bound (((character_measurable W χ).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable) 1
        (ae_of_all μ fun y => FiniteLaw.norm_fourierCoeff_le_one (W.law (x,y)) χ)
    have hpoint (x : Ω) : ‖operatorAction μ W χ f x‖^2 ≤
        (∫ y, ‖character W χ (x,y)‖^2 ∂μ) * ‖f‖^2 := by
      simpa only [operatorAction, integral_norm_sq_L2 μ] using
        integral_mul_norm_sq_le μ (hrow x) (Lp.memLp f)
    have hi : Integrable (fun x => ‖operatorAction μ W χ f x‖^2) μ :=
      (operatorAction_memLp μ W χ f).norm.integrable_sq
    have h := integral_mono hi
      ((character_square_integrable μ W χ).integral_prod_left.mul_const (‖f‖^2)) hpoint
    rw [integral_mul_const,
      ← integral_prod _ (character_square_integrable μ W χ)] at h
    have heq : (∫ x, ‖operatorAction μ W χ f x‖^2 ∂μ) =
        ‖characterOperator μ W χ f‖^2 := by
      rw [← integral_norm_sq_L2 μ]
      exact integral_congr_ae ((characterOperator_apply_ae μ W χ f).mono
        fun x hx => by dsimp [operatorAction]; rw [hx])
    rw [heq] at h
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hE]
    exact h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
  simpa only [Real.sq_sqrt hE] using hsq

/-- The largest nontrivial character operator norm, with value zero for the
trivial group. -/
def omega (W : Kernel Ω G) : ℝ :=
  (Finset.univ.sup fun χ : AddChar G ℂ =>
    if χ = 0 then (0 : ℝ≥0) else ‖characterOperator μ W χ‖₊ : ℝ≥0)

theorem omega_nonneg (W : Kernel Ω G) : 0 ≤ omega μ W := NNReal.coe_nonneg _

theorem characterOperator_norm_le_omega (W : Kernel Ω G) (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
    ‖characterOperator μ W χ‖ ≤ omega μ W := by
  change (‖characterOperator μ W χ‖₊ : ℝ) ≤ _
  exact_mod_cast (show ‖characterOperator μ W χ‖₊ ≤
      Finset.univ.sup (fun ψ : AddChar G ℂ => if ψ = 0 then 0 else ‖characterOperator μ W ψ‖₊) by
    simpa only [ite_eq_right hχ] using Finset.le_sup
      (f := fun ψ : AddChar G ℂ => if ψ = 0 then 0 else ‖characterOperator μ W ψ‖₊)
      (Finset.mem_univ χ))

theorem omega_le (W : Kernel Ω G) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖characterOperator μ W χ‖ ≤ r) : omega μ W ≤ r := by
  lift r to ℝ≥0 using hr
  have hh : (Finset.univ.sup fun χ : AddChar G ℂ =>
      if χ = 0 then (0 : ℝ≥0) else ‖characterOperator μ W χ‖₊) ≤ r := by
    apply Finset.sup_le
    intro χ _
    by_cases hχ : χ = 0
    · simp only [ite_eq_left hχ]
      exact bot_le
    · simp only [ite_eq_right hχ]
      exact_mod_cast h χ hχ
  exact_mod_cast hh

theorem omega_le_one (W : Kernel Ω G) : omega μ W ≤ 1 :=
  omega_le μ W zero_le_one fun χ _ => characterOperator_norm_le_one μ W χ

end Hypertrees.Manuscript.Graphon
