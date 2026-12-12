import Hypertrees.Manuscript.GraphonEntropyAverage
import Hypertrees.Manuscript.GraphonStepDensity

/-!
# Entropy rate in the actual cut metric

Equal-grid conditional averages give continuous finite-dimensional lower
bounds for the integral entropy rate. Their genuine L1 density recovers the
rate; relabeling invariance then descends lower semicontinuity to the cut
metric quotient.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal BigOperators unitInterval Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Hypertrees.Manuscript.Graphon

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The actual integral rate is invariant under measure-preserving relabeling. -/
theorem rate_pullback {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Cut.Relabel μ) (W : Kernel Ω G) :
    rate μ (Cut.pullback μ e W) = rate μ W := by
  unfold rate
  congr 1
  exact (e.preserving.prod e.preserving).integral_comp
    (e.equiv.prodCongr e.equiv).measurableEmbedding (fun xy => (W.law xy).uniformEntropy)

/-- Jensen's inequality for the actual equal-grid conditional averages. -/
theorem rate_gridKernel_le (n : ℕ) [NeZero n] (W : Kernel I G) :
    FiniteCochainKernel.rate (Step.gridKernel n W) ≤ rate volume W := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hcell (i j : Fin n) :
      (n : ℝ)⁻¹^2 * (Step.gridKernel n W i j).uniformEntropy ≤
        ∫ xy in Step.cellSet n i ×ˢ Step.cellSet n j,
          (W.law xy).uniformEntropy ∂volume.prod volume := by
    have hmeasure : (volume.prod volume) (Step.cellSet n i ×ˢ Step.cellSet n j) ≠ 0 := by
      rw [Step.cell_pair_measure]
      simp
    have hmean (g : G) : Step.gridKernel n W i j g =
        ⨍ xy in Step.cellSet n i ×ˢ Step.cellSet n j, W.law xy g ∂volume.prod volume := by
      rw [Step.gridKernel_apply, setAverage_eq, Step.cell_pair_measureReal, smul_eq_mul]
      field_simp
    have h := FiniteLaw.uniformEntropy_average_le (volume.prod volume) W.law
      W.measurable_mass hmeasure (Step.gridKernel n W i j) hmean
    rw [setAverage_eq, Step.cell_pair_measureReal, smul_eq_mul] at h
    have hh := mul_le_mul_of_nonneg_left h (sq_nonneg (n : ℝ)⁻¹)
    simpa only [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (inv_ne_zero hn)), one_mul] using hh
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hcell i j))
  simp only [← Finset.mul_sum] at hsum
  let b : I × I → Fin n × Fin n := fun xy => (Step.cell n xy.1, Step.cell n xy.2)
  have hfiber (ij : Fin n × Fin n) : {xy | b xy = ij} =
      Step.cellSet n ij.1 ×ˢ Step.cellSet n ij.2 := by
    ext xy
    simp [b, Step.cellSet, Prod.ext_iff]
  have hb (ij : Fin n × Fin n) : MeasurableSet {xy | b xy = ij} := by
    rw [hfiber]
    exact (Step.measurable_cellSet n ij.1).prod (Step.measurable_cellSet n ij.2)
  have htotal := sum_integral_fibers (volume.prod volume) b hb
    (fun xy => (W.law xy).uniformEntropy) (uniformEntropy_integrable volume W)
  simp_rw [hfiber, Fintype.sum_prod_type] at htotal
  rw [htotal] at hsum
  unfold FiniteCochainKernel.rate rate
  linarith

/-- Each finite conditional grid depends continuously on the labeled cut
metric, with its explicit finite-dimensional Lipschitz constant. -/
theorem gridKernel_dist_le (n : ℕ) [NeZero n] (U V : Kernel I G) :
    dist (Step.gridKernel n U) (Step.gridKernel n V) ≤
      (n : ℝ)^2 * Cut.distance volume U V := by
  have hc : 0 ≤ (n : ℝ)^2 * Cut.distance volume U V :=
    mul_nonneg (sq_nonneg _) (Cut.distance_nonneg volume U V)
  apply (dist_pi_le_iff hc).mpr
  intro i
  apply (dist_pi_le_iff hc).mpr
  intro j
  rw [FiniteLaw.dist_eq_mass_dist]
  apply (dist_pi_le_iff hc).mpr
  intro g
  rw [Real.dist_eq]
  change |Step.gridKernel n U i j g - Step.gridKernel n V i j g| ≤ _
  rw [Step.gridKernel_apply, Step.gridKernel_apply, ← mul_sub, abs_mul,
    abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (Cut.rectangleMass_sub_le_distance volume U V g
      (Step.measurable_cellSet n i) (Step.measurable_cellSet n j)) (sq_nonneg _)

theorem continuous_finite_rate (n : ℕ) :
    Continuous (FiniteCochainKernel.rate : FiniteCochainKernel n G → ℝ) := by
  have hs : Continuous (fun W : FiniteCochainKernel n G =>
      ∑ i : Fin n, ∑ j : Fin n, (W i j).uniformEntropy) :=
    continuous_finsetSum Finset.univ (fun i _ =>
      continuous_finsetSum Finset.univ (fun j _ =>
        FiniteLaw.continuous_uniformEntropy.comp
          ((continuous_apply j).comp (continuous_apply i))))
  exact continuous_const.mul hs

/-- The rate of a fixed equal-grid average is continuous in labeled cut
distance. This statement supplies the exact local modulus without choosing
a topology on all measurable representatives. -/
theorem gridRate_cut_modulus (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U V : Kernel I G,
      Cut.distance volume U V < δ →
        |FiniteCochainKernel.rate (Step.gridKernel n U) -
          FiniteCochainKernel.rate (Step.gridKernel n V)| < ε := by
  have hu := CompactSpace.uniformContinuous_of_continuous (continuous_finite_rate (G := G) n)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨δ / (n : ℝ)^2, by positivity, ?_⟩
  intro U V hclose
  have hdist : dist (Step.gridKernel n U) (Step.gridKernel n V) < δ := by
    apply (gridKernel_dist_le n U V).trans_lt
    have h := (lt_div_iff₀ (sq_pos_of_pos hn)).mp hclose
    nlinarith
  simpa only [Real.dist_eq] using hmod hdist

/-- Actual equal-grid entropy rates recover the integral rate. -/
theorem rate_gridKernel_tendsto (W : Kernel I G) :
    Tendsto (fun k : ℕ => FiniteCochainKernel.rate (Step.gridKernel (k+1) W))
      atTop (𝓝 (rate volume W)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := FiniteLaw.uniformEntropy_integral_l1_modulus
    (G := G) (volume.prod volume : Measure (I × I)) (show 0 < 2*ε by positivity)
  filter_upwards [Step.gridKernel_l1_eventually W (half_pos hδ)] with k hk
  simp only [Real.norm_eq_abs] at hk
  have hsmall : (∫ xy, ∑ g,
      |W.law xy g - (Step.ofFinite (Step.gridKernel (k+1) W)).law xy g|
        ∂volume.prod volume) < δ := hk.trans_lt (half_lt_self hδ)
  have h := hmod W.law (Step.ofFinite (Step.gridKernel (k+1) W)).law
    W.measurable_mass (Step.ofFinite (Step.gridKernel (k+1) W)).measurable_mass hsmall
  rw [Real.dist_eq, ← Step.rate_ofFinite (Step.gridKernel (k+1) W)]
  unfold rate
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  have hh := h
  rw [abs_sub_comm] at hh
  linarith

/-- Every strict lower bound on the integral rate is already detected by
one finite equal-grid conditional average. -/
theorem exists_grid_rate_gt (W : Kernel I G) {r : ℝ} (hr : r < rate volume W) :
    ∃ k : ℕ, r < FiniteCochainKernel.rate (Step.gridKernel (k+1) W) :=
  ((rate_gridKernel_tendsto W).eventually (eventually_gt_nhds hr)).exists

/-- Lower semicontinuity of the actual integral entropy for labeled cut
distance, proved from the finite-grid lower bounds and their density. -/
theorem exists_rate_cut_radius (W : Kernel I G) {r : ℝ} (hr : r < rate volume W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V : Kernel I G,
      Cut.distance volume W V < δ → r < rate volume V := by
  obtain ⟨k, hk⟩ := exists_grid_rate_gt W hr
  obtain ⟨δ, hδ, hmod⟩ := gridRate_cut_modulus (G := G) (k+1)
    (show 0 < (FiniteCochainKernel.rate (Step.gridKernel (k+1) W)-r)/2 by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro V hclose
  have h := hmod W V hclose
  have hdiff := (le_abs_self
    (FiniteCochainKernel.rate (Step.gridKernel (k+1) W) -
      FiniteCochainKernel.rate (Step.gridKernel (k+1) V))).trans_lt h
  linarith [rate_gridKernel_le (k+1) V]

/-- Relabeling invariance transfers lower semicontinuity to the actual
unlabeled cut pseudometric. -/
theorem exists_rate_delta_radius (W : Kernel I G) {r : ℝ} (hr : r < rate volume W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V : Kernel I G,
      Cut.delta volume W V < δ → r < rate volume V := by
  obtain ⟨δ, hδ, hnear⟩ := exists_rate_cut_radius W hr
  refine ⟨δ, hδ, ?_⟩
  intro V hclose
  have hex : ∃ e : Cut.Relabel (volume : Measure I),
      Cut.distance volume W (Cut.pullback volume e V) < δ := by
    by_contra! h
    exact (not_le_of_gt hclose) ((Cut.le_delta_iff volume W V δ).mpr h)
  obtain ⟨e, he⟩ := hex
  simpa only [rate_pullback] using hnear (Cut.pullback volume e V) he

/-- Zero cut distance preserves the actual entropy integral. -/
theorem rate_eq_of_delta_eq_zero (U V : Kernel I G)
    (hUV : Cut.delta volume U V = 0) : rate volume U = rate volume V := by
  have hle (W Z : Kernel I G) (hWZ : Cut.delta volume W Z = 0) :
      rate volume W ≤ rate volume Z := by
    by_contra h
    obtain ⟨δ, hδ, hnear⟩ := exists_rate_delta_radius W (lt_of_not_ge h)
    have hdist : Cut.delta volume W Z < δ := by rw [hWZ]; exact hδ
    exact (lt_irrefl (rate volume Z)) (hnear Z hdist)
  exact le_antisymm (hle U V hUV) (hle V U (by rwa [Cut.delta_comm]))

theorem lowerSemicontinuous_rate_representative :
    LowerSemicontinuous
      (fun W : Cut.Representative (G := G) (volume : Measure I) => rate volume W.val) := by
  intro W r hr
  obtain ⟨δ, hδ, hnear⟩ := exists_rate_delta_radius W.val hr
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ, hδ, ?_⟩
  intro V hV
  apply hnear V.val
  change Cut.delta volume V.val W.val < δ at hV
  rwa [Cut.delta_comm]

/-- The rate on the genuine cut metric quotient, descended from the
actual continuum integral. -/
def rateQ : Cut.Space (G := G) (volume : Measure I) → ℝ :=
  SeparationQuotient.lift
    (fun W : Cut.Representative (G := G) (volume : Measure I) => rate volume W.val)
    (fun U V h => rate_eq_of_delta_eq_zero U.val V.val h.dist_eq_zero)

@[simp] theorem rateQ_mk (W : Kernel I G) (hW : Symmetric volume W) :
    rateQ (Cut.mk volume W hW) = rate volume W := rfl

theorem lowerSemicontinuous_rateQ : LowerSemicontinuous (rateQ (G := G)) := by
  apply lowerSemicontinuous_iff_isOpen_preimage.mpr
  intro r
  apply SeparationQuotient.isQuotientMap_mk.isOpen_preimage.mp
  change IsOpen {W : Cut.Representative (G := G) (volume : Measure I) |
    r < rate volume W.val}
  exact lowerSemicontinuous_rate_representative.isOpen_preimage r

@[simp] theorem rateQ_ofFinite {n : ℕ} [NeZero n]
    (W : FiniteCochainKernel n G) (hW : W.Symmetric) :
    rateQ (Cut.mk volume (Step.ofFinite W) (Step.symmetric_ofFinite W hW)) =
      FiniteCochainKernel.rate W := by
  rw [rateQ_mk, Step.rate_ofFinite]

end Hypertrees.Manuscript.Graphon
