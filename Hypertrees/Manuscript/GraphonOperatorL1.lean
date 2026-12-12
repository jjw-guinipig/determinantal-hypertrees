import Hypertrees.Manuscript.GraphonL1

/-! Hilbert--Schmidt and `L¹` continuity of the actual integral operators. -/

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal BigOperators unitInterval Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Hypertrees.Manuscript.Graphon

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

def characterDifferenceEnergy (U V : Kernel Ω G) (χ : AddChar G ℂ) : ℝ :=
  ∫ xy, ‖character U χ xy-character V χ xy‖^2 ∂μ.prod μ

omit [IsProbabilityMeasure μ] in
theorem characterDifferenceEnergy_nonneg (U V : Kernel Ω G) (χ : AddChar G ℂ) :
    0 ≤ characterDifferenceEnergy μ U V χ := integral_nonneg fun _ => sq_nonneg _

theorem characterDifference_integrable (U V : Kernel Ω G) (χ : AddChar G ℂ) :
    Integrable (fun xy => ‖character U χ xy-character V χ xy‖^2) (μ.prod μ) := by
  apply Integrable.mono' (integrable_const (4:ℝ))
    (((character_measurable U χ).sub (character_measurable V χ)).norm.pow_const 2).aestronglyMeasurable
  exact ae_of_all _ fun xy => by
    change ‖‖character U χ xy-character V χ xy‖^2‖ ≤ 4
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h : ‖character U χ xy-character V χ xy‖ ≤ 2 :=
      (norm_sub_le _ _).trans ((add_le_add
        (FiniteLaw.norm_fourierCoeff_le_one (U.law xy) χ)
        (FiniteLaw.norm_fourierCoeff_le_one (V.law xy) χ)).trans_eq (by norm_num))
    nlinarith [norm_nonneg (character U χ xy-character V χ xy)]

theorem characterDifferenceEnergy_le_l1 (U V : Kernel Ω G) (χ : AddChar G ℂ) :
    characterDifferenceEnergy μ U V χ ≤ (Fintype.card G : ℝ) * l1Distance μ U V := by
  have hp (xy : Ω×Ω) : ‖character U χ xy-character V χ xy‖^2 ≤
      (Fintype.card G : ℝ) * l1Density (U.law xy) (V.law xy) := by
    apply (FiniteLaw.norm_fourierCoeff_sub_sq_le (U.law xy) (V.law xy) χ).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro g _
    have ha : |U.law xy g-V.law xy g| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith [(U.law xy).nonneg g, (U.law xy).mass_le_one g,
        (V.law xy).nonneg g, (V.law xy).mass_le_one g]
    have hs := mul_le_mul_of_nonneg_left ha (abs_nonneg (U.law xy g-V.law xy g))
    simpa only [mul_one, ← pow_two, sq_abs] using hs
  have h := integral_mono (characterDifference_integrable μ U V χ)
    ((l1Density_integrable _ _ _ U.measurable_mass V.measurable_mass).const_mul
      (Fintype.card G : ℝ)) hp
  rw [integral_const_mul] at h
  exact h

theorem characterOperator_sub_apply_ae (U V : Kernel Ω G) (χ : AddChar G ℂ) (f : Lp ℂ 2 μ) :
    (characterOperator μ U χ-characterOperator μ V χ) f =ᵐ[μ] fun x =>
      ∫ y, (character U χ (x,y)-character V χ (x,y))*f y ∂μ := by
  filter_upwards [Lp.coeFn_sub (characterOperator μ U χ f) (characterOperator μ V χ f),
    characterOperator_apply_ae μ U χ f, characterOperator_apply_ae μ V χ f] with x hs hU hV
  change (characterOperator μ U χ f-characterOperator μ V χ f) x = _
  rw [hs, Pi.sub_apply, hU, hV, ← integral_sub
    (operatorAction_integrable_integrand μ U χ (MemLp.integrable (by norm_num) (Lp.memLp f)) x)
    (operatorAction_integrable_integrand μ V χ (MemLp.integrable (by norm_num) (Lp.memLp f)) x)]
  simp only [sub_mul]

theorem characterOperator_sub_norm_sq_le (U V : Kernel Ω G) (χ : AddChar G ℂ) :
    ‖characterOperator μ U χ-characterOperator μ V χ‖^2 ≤ characterDifferenceEnergy μ U V χ := by
  have hE := characterDifferenceEnergy_nonneg μ U V χ
  have hb : ‖characterOperator μ U χ-characterOperator μ V χ‖ ≤
      Real.sqrt (characterDifferenceEnergy μ U V χ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro f
    have hrow (x : Ω) : MemLp (fun y => character U χ (x,y)-character V χ (x,y)) 2 μ := by
      apply MemLp.of_bound
        ((((character_measurable U χ).sub (character_measurable V χ)).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable) 2
      exact ae_of_all _ fun y => by
        change ‖character U χ (x,y)-character V χ (x,y)‖ ≤ 2
        exact (norm_sub_le _ _).trans ((add_le_add
          (FiniteLaw.norm_fourierCoeff_le_one (U.law (x,y)) χ)
          (FiniteLaw.norm_fourierCoeff_le_one (V.law (x,y)) χ)).trans_eq (by norm_num))
    have hpoint (x : Ω) :
        ‖∫ y, (character U χ (x,y)-character V χ (x,y))*f y ∂μ‖^2 ≤
          (∫ y, ‖character U χ (x,y)-character V χ (x,y)‖^2 ∂μ)*‖f‖^2 := by
      simpa only [integral_norm_sq_L2 μ] using integral_mul_norm_sq_le μ (hrow x) (Lp.memLp f)
    have heq := characterOperator_sub_apply_ae μ U V χ f
    have hi : Integrable (fun x =>
        ‖∫ y, (character U χ (x,y)-character V χ (x,y))*f y ∂μ‖^2) μ := by
      exact ((Lp.memLp ((characterOperator μ U χ-characterOperator μ V χ) f)).norm.integrable_sq).congr
        (heq.mono fun x hx => by dsimp; rw [hx])
    have h := integral_mono hi
      ((characterDifference_integrable μ U V χ).integral_prod_left.mul_const (‖f‖^2)) hpoint
    rw [integral_mul_const, ← integral_prod _ (characterDifference_integrable μ U V χ)] at h
    have hiq : (∫ x, ‖∫ y, (character U χ (x,y)-character V χ (x,y))*f y ∂μ‖^2 ∂μ) =
        ‖(characterOperator μ U χ-characterOperator μ V χ) f‖^2 := by
      rw [← integral_norm_sq_L2 μ]
      exact integral_congr_ae (heq.mono fun x hx => by dsimp; rw [hx])
    rw [hiq] at h
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hE]
    exact h
  simpa only [Real.sq_sqrt hE] using pow_le_pow_left₀ (norm_nonneg _) hb 2

theorem characterOperator_sub_norm_le_l1 (U V : Kernel Ω G) (χ : AddChar G ℂ) :
    ‖characterOperator μ U χ-characterOperator μ V χ‖ ≤
      Real.sqrt ((Fintype.card G : ℝ) * l1Distance μ U V) := by
  apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (l1Distance_nonneg μ U V))).mpr
  exact (characterOperator_sub_norm_sq_le μ U V χ).trans (characterDifferenceEnergy_le_l1 μ U V χ)

theorem characterOperator_grid_tendsto (W : Kernel I G) (χ : AddChar G ℂ) :
    Tendsto (fun k => characterOperator volume (Step.ofFinite (Step.gridKernel (k+1) W)) χ)
      atTop (𝓝 (characterOperator volume W χ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun k => Real.sqrt ((Fintype.card G : ℝ)*
      l1Distance volume W (Step.ofFinite (Step.gridKernel (k+1) W)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto ((Fintype.card G : ℝ)*0)).comp
      ((tendsto_const_nhds (x := (Fintype.card G : ℝ))).mul (grid_l1Distance_tendsto W))
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk
  rw [dist_eq_norm, norm_sub_rev]
  exact (characterOperator_sub_norm_le_l1 volume W _ χ).trans_lt hk

end Hypertrees.Manuscript.Graphon
