import Hypertrees.Manuscript.GraphonStepCut
import Hypertrees.Manuscript.GraphonMeasureTools
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Equal-grid conditional averages and their density

The approximating kernels are the actual averages over the equal interval
cells. In particular, positivity, total mass one, and orientation symmetry
are retained by the approximation.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal BigOperators unitInterval Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript.Graphon.Step

variable {n : ℕ} [NeZero n]

def cellSet (n : ℕ) [NeZero n] (i : Fin n) : Set I := {x | cell n x = i}

theorem measurable_cellSet (n : ℕ) [NeZero n] (i : Fin n) :
    MeasurableSet (cellSet n i) := (cell_measurable n) (measurableSet_singleton i)

theorem cell_pair_measure (i j : Fin n) :
    (volume.prod volume) (cellSet n i ×ˢ cellSet n j) = (n : ℝ≥0∞)⁻¹ ^ 2 := by
  rw [Measure.prod_prod]
  simp only [cellSet, volume_cell, pow_two]

theorem cell_pair_measureReal (i j : Fin n) :
    (volume.prod volume).real (cellSet n i ×ˢ cellSet n j) = (n : ℝ)⁻¹ ^ 2 := by
  rw [measureReal_def, cell_pair_measure]
  simp

/-- The conditional average on one equal grid square. -/
def gridAverage (n : ℕ) [NeZero n] (f : I × I → ℝ) (ij : Fin n × Fin n) : ℝ :=
  (n : ℝ)^2 * ∫ xy in cellSet n ij.1 ×ˢ cellSet n ij.2, f xy ∂volume.prod volume

/-- The piecewise constant representative of the grid conditional average. -/
def gridFunction (n : ℕ) [NeZero n] (f : I × I → ℝ) (xy : I × I) : ℝ :=
  gridAverage n f (cell n xy.1, cell n xy.2)

theorem gridFunction_integrable (f : I × I → ℝ) :
    Integrable (gridFunction n f) (volume.prod volume) := by
  exact ((cell_measurePreserving n).prod (cell_measurePreserving n)).integrable_comp_of_integrable
    (g := gridAverage n f) Integrable.of_finite

theorem gridAverage_sub {f h : I × I → ℝ}
    (hf : Integrable f (volume.prod volume)) (hh : Integrable h (volume.prod volume))
    (ij : Fin n × Fin n) : gridAverage n (fun xy => f xy - h xy) ij =
      gridAverage n f ij - gridAverage n h ij := by
  simp only [gridAverage, integral_sub hf.integrableOn hh.integrableOn, mul_sub]

theorem gridFunction_sub {f h : I × I → ℝ}
    (hf : Integrable f (volume.prod volume)) (hh : Integrable h (volume.prod volume)) :
    gridFunction n (fun xy => f xy - h xy) =
      fun xy => gridFunction n f xy - gridFunction n h xy := by
  funext xy
  exact gridAverage_sub hf hh _

theorem sum_integral_cells (f : I × I → ℝ)
    (hf : Integrable f (volume.prod volume)) :
    (∑ i : Fin n, ∑ j : Fin n,
      ∫ xy in cellSet n i ×ˢ cellSet n j, f xy ∂volume.prod volume) =
        ∫ xy, f xy ∂volume.prod volume := by
  have hm : Measurable (fun xy : I × I => (cell n xy.1, cell n xy.2)) :=
    ((cell_measurable n).comp measurable_fst).prodMk ((cell_measurable n).comp measurable_snd)
  have h := sum_integral_fibers (volume.prod volume)
    (fun xy : I × I => (cell n xy.1, cell n xy.2))
    (fun ij => hm (measurableSet_singleton ij)) f hf
  rw [Fintype.sum_prod_type] at h
  have heq (i j : Fin n) : {xy : I × I | (cell n xy.1, cell n xy.2) = (i,j)} =
      cellSet n i ×ˢ cellSet n j := by
    ext xy
    simp [cellSet, Prod.ext_iff]
  simpa only [heq] using h

/-- Equal-grid conditional expectation is a contraction in the actual `L¹` integral. -/
theorem gridFunction_integral_norm_le (f : I × I → ℝ)
    (hf : Integrable f (volume.prod volume)) :
    (∫ xy, ‖gridFunction n f xy‖ ∂volume.prod volume) ≤
      ∫ xy, ‖f xy‖ ∂volume.prod volume := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  change (∫ xy : I × I, ‖gridAverage n f (cell n xy.1, cell n xy.2)‖
    ∂volume.prod volume) ≤ _
  rw [integral_cell_prod (n := n) (fun ij => ‖gridAverage n f ij‖)]
  simp only [gridAverage, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ)),
    ← Finset.mul_sum]
  have hcancel : (n : ℝ)⁻¹^2 * (n : ℝ)^2 = 1 := by field_simp
  rw [← mul_assoc, hcancel, one_mul]
  calc
    _ ≤ ∑ i : Fin n, ∑ j : Fin n,
        ∫ xy in cellSet n i ×ˢ cellSet n j, ‖f xy‖ ∂volume.prod volume := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact norm_integral_le_integral_norm _
    _ = _ := sum_integral_cells _ hf.norm

theorem lt_one_ae : ∀ᵐ x : I ∂volume, (x : ℝ) < 1 := by
  have he : ∀ᵐ x : I ∂volume, x ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [he] with x hx
  exact lt_of_le_of_ne x.property.2 (fun h => hx (Subtype.ext h))

theorem lt_one_prod_ae : ∀ᵐ xy : I × I ∂volume.prod volume,
    (xy.1 : ℝ) < 1 ∧ (xy.2 : ℝ) < 1 := by
  filter_upwards
    [(measurePreserving_fst (μ := (volume : Measure I)) (ν := volume)).quasiMeasurePreserving.ae lt_one_ae,
     (measurePreserving_snd (μ := (volume : Measure I)) (ν := volume)).quasiMeasurePreserving.ae lt_one_ae]
    with xy hx hy
  exact ⟨hx, hy⟩

theorem dist_le_inv_of_same_cell {x y : I} (hx : (x : ℝ) < 1) (hy : (y : ℝ) < 1)
    (h : cell n x = cell n y) : dist x y ≤ (n : ℝ)⁻¹ := by
  let i := cell n x
  have hx' := (cell_eq_iff_of_lt_one x hx i).mp rfl
  have hy' := (cell_eq_iff_of_lt_one y hy i).mp h.symm
  change (i : ℝ)/(n : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < ((i : ℝ)+1)/(n : ℝ) at hx'
  change (i : ℝ)/(n : ℝ) ≤ (y : ℝ) ∧ (y : ℝ) < ((i : ℝ)+1)/(n : ℝ) at hy'
  change |(x : ℝ) - (y : ℝ)| ≤ (n : ℝ)⁻¹
  have hi : ((i : ℝ)+1)/(n : ℝ) - (i : ℝ)/(n : ℝ) = (n : ℝ)⁻¹ := by ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem gridAverage_const (c : ℝ) (ij : Fin n × Fin n) :
    gridAverage n (fun _ => c) ij = c := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [gridAverage, integral_const, smul_eq_mul,
    measureReal_restrict_apply_univ, cell_pair_measureReal]
  field_simp

theorem gridFunction_error_ae {f : I × I → ℝ}
    (hf : Integrable f (volume.prod volume)) {ε : ℝ}
    (hosc : ∀ x y : I × I, dist x y ≤ (n : ℝ)⁻¹ → ‖f x - f y‖ ≤ ε) :
    ∀ᵐ xy : I × I ∂volume.prod volume, ‖f xy - gridFunction n f xy‖ ≤ ε := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  filter_upwards [lt_one_prod_ae] with xy hxy
  let i := cell n xy.1
  let j := cell n xy.2
  have hid : f xy - gridFunction n f xy =
      (n : ℝ)^2 * ∫ zw in cellSet n i ×ˢ cellSet n j,
        (f xy - f zw) ∂volume.prod volume := by
    have hh := gridAverage_sub (n := n) (integrable_const (f xy)) hf (i,j)
    rw [gridAverage_const] at hh
    exact hh.symm
  have hb : ∀ᵐ zw : I × I ∂(volume.prod volume).restrict (cellSet n i ×ˢ cellSet n j),
      ‖f xy - f zw‖ ≤ ε := by
    filter_upwards [ae_restrict_of_ae lt_one_prod_ae,
      self_mem_ae_restrict ((measurable_cellSet n i).prod (measurable_cellSet n j))]
      with zw hzw hmem
    apply hosc
    rw [Prod.dist_eq]
    apply max_le
    · exact dist_le_inv_of_same_cell hxy.1 hzw.1 hmem.1.symm
    · exact dist_le_inv_of_same_cell hxy.2 hzw.2 hmem.2.symm
  have hb' := norm_setIntegral_le_of_norm_le_const_ae
    (measure_lt_top (volume.prod volume) (cellSet n i ×ˢ cellSet n j)) hb
  rw [cell_pair_measureReal] at hb'
  rw [hid, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ))]
  calc
    _ ≤ (n : ℝ)^2 * (ε * (n : ℝ)⁻¹^2) :=
      mul_le_mul_of_nonneg_left hb' (sq_nonneg _)
    _ = ε := by field_simp

/-- Continuous functions are uniformly approximated, outside the endpoint null sets. -/
theorem gridFunction_continuous_error_eventually (f : I × I → ℝ)
    (hcont : Continuous f) (hf : Integrable f (volume.prod volume))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      (∫ xy, ‖f xy - gridFunction (k+1) f xy‖ ∂volume.prod volume) ≤ ε := by
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hcont) ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  filter_upwards [eventually_ge_atTop M] with k hk
  have hkpos : (0 : ℝ) < (k+1 : ℕ) := by positivity
  have hkbig : 1/δ < (k+1 : ℕ) := hM.trans_le (by exact_mod_cast Nat.le_succ_of_le hk)
  have hsmall : ((k+1 : ℕ) : ℝ)⁻¹ < δ := by
    rw [← one_div]
    apply (div_lt_iff₀ hkpos).mpr
    have hh := (div_lt_iff₀ hδ).mp hkbig
    nlinarith
  have hb := gridFunction_error_ae (n := k+1) hf (ε := ε) (fun x y hxy => by
    simpa only [Real.dist_eq, Real.norm_eq_abs] using
      (hosc (hxy.trans_lt hsmall)).le)
  calc
    _ ≤ ∫ _ : I × I, ε ∂volume.prod volume :=
      integral_mono_ae (hf.sub (gridFunction_integrable f)).norm (integrable_const _) hb
    _ = ε := by simp

/-- Equal-grid conditional averages approximate every actual integrable scalar function in `L¹`. -/
theorem gridFunction_l1_eventually (f : I × I → ℝ)
    (hf : Integrable f (volume.prod volume)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      (∫ xy, ‖f xy - gridFunction (k+1) f xy‖ ∂volume.prod volume) ≤ ε := by
  obtain ⟨u, _, hu, huc, hui⟩ := hf.exists_hasCompactSupport_integral_sub_le
    (show 0 < ε/4 by positivity)
  filter_upwards [gridFunction_continuous_error_eventually u huc hui
    (show 0 < ε/4 by positivity)] with k hk
  have hfg := gridFunction_integrable (n := k+1) f
  have hug := gridFunction_integrable (n := k+1) u
  have hcontract := gridFunction_integral_norm_le (n := k+1)
    (fun xy => f xy-u xy) (hf.sub hui)
  rw [gridFunction_sub hf hui] at hcontract
  change (∫ xy, ‖gridFunction (k+1) f xy-gridFunction (k+1) u xy‖ ∂volume.prod volume) ≤
    ∫ xy, ‖f xy-u xy‖ ∂volume.prod volume at hcontract
  have heq : (∫ xy, ‖gridFunction (k+1) u xy - gridFunction (k+1) f xy‖
      ∂volume.prod volume) =
      ∫ xy, ‖gridFunction (k+1) f xy - gridFunction (k+1) u xy‖ ∂volume.prod volume := by
    simp only [norm_sub_rev]
  calc
    _ ≤ ∫ xy, ‖f xy-u xy‖ + ‖u xy-gridFunction (k+1) u xy‖ +
        ‖gridFunction (k+1) u xy-gridFunction (k+1) f xy‖ ∂volume.prod volume := by
      apply integral_mono (hf.sub hfg).norm
        (((hf.sub hui).norm.add (hui.sub hug).norm).add (hug.sub hfg).norm)
      intro xy
      change ‖f xy-gridFunction (k+1) f xy‖ ≤
        ‖f xy-u xy‖ + ‖u xy-gridFunction (k+1) u xy‖ +
          ‖gridFunction (k+1) u xy-gridFunction (k+1) f xy‖
      have h₁ := norm_sub_le_norm_sub_add_norm_sub (f xy) (u xy) (gridFunction (k+1) f xy)
      have h₂ := norm_sub_le_norm_sub_add_norm_sub (u xy) (gridFunction (k+1) u xy)
        (gridFunction (k+1) f xy)
      linarith
    _ = (∫ xy, ‖f xy-u xy‖ ∂volume.prod volume) +
        (∫ xy, ‖u xy-gridFunction (k+1) u xy‖ ∂volume.prod volume) +
        (∫ xy, ‖gridFunction (k+1) f xy-gridFunction (k+1) u xy‖ ∂volume.prod volume) := by
      have hadd := integral_add ((hf.sub hui).norm.add (hui.sub hug).norm) (hug.sub hfg).norm
      have hadd' := integral_add (hf.sub hui).norm (hui.sub hug).norm
      simp only [Pi.add_apply, Pi.sub_apply] at hadd hadd'
      rw [hadd, hadd', heq]
    _ ≤ ε := by linarith

theorem gridFunction_l1_tendsto (f : I × I → ℝ)
    (hf : Integrable f (volume.prod volume)) :
    Tendsto (fun k : ℕ => ∫ xy, ‖f xy - gridFunction (k+1) f xy‖ ∂volume.prod volume)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [gridFunction_l1_eventually f hf (half_pos hε)] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hk.trans_lt (half_lt_self hε)

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The actual coordinatewise conditional average over equal interval cells. -/
def gridKernel (n : ℕ) [NeZero n] (W : Kernel I G) : FiniteCochainKernel n G := fun i j => {
  mass := fun g => gridAverage n (fun xy => W.law xy g) (i,j)
  nonneg := fun g => mul_nonneg (sq_nonneg _) (integral_nonneg fun xy => (W.law xy).nonneg g)
  total := by
    unfold gridAverage
    rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ
      (fun g _ => (Cut.mass_integrable volume W g).integrableOn)]
    simp only [FiniteLaw.total, integral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply_univ, cell_pair_measureReal]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    field_simp }

omit [AddCommGroup G] in
@[simp] theorem gridKernel_apply (W : Kernel I G) (i j : Fin n) (g : G) :
    gridKernel n W i j g = (n : ℝ)^2 *
      ∫ xy in cellSet n i ×ˢ cellSet n j, W.law xy g ∂volume.prod volume := rfl

theorem gridKernel_symmetric (W : Kernel I G) (hW : Symmetric volume W) :
    (gridKernel n W).Symmetric := by
  intro i j g
  simp only [gridKernel_apply]
  congr 1
  calc
    _ = ∫ xy in cellSet n i ×ˢ cellSet n j, W.law (xy.2,xy.1) (-g) ∂volume.prod volume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hW] with xy hxy
      exact hxy g
    _ = ∫ xy in cellSet n j ×ˢ cellSet n i, W.law xy (-g) ∂volume.prod volume :=
      setIntegral_prod_swap (cellSet n j) (cellSet n i) (fun xy => W.law xy (-g))

/-- Coordinate `L¹` density of the actual probability-valued equal-grid averages. -/
theorem gridKernel_l1_eventually (W : Kernel I G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      (∫ xy, ∑ g, ‖W.law xy g - (ofFinite (gridKernel (k+1) W)).law xy g‖
        ∂volume.prod volume) ≤ ε := by
  have hq : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hall : ∀ᶠ k : ℕ in atTop, ∀ g : G,
      (∫ xy, ‖W.law xy g-gridFunction (k+1) (fun zw => W.law zw g) xy‖
        ∂volume.prod volume) ≤ ε / Fintype.card G := by
    apply Filter.eventually_all.mpr
    intro g
    exact gridFunction_l1_eventually _ (Cut.mass_integrable volume W g) (div_pos hε hq)
  filter_upwards [hall] with k hk
  change (∫ xy, ∑ g, ‖W.law xy g-gridFunction (k+1) (fun zw => W.law zw g) xy‖
    ∂volume.prod volume) ≤ ε
  have hi (g : G) : Integrable
      (fun xy => ‖W.law xy g-gridFunction (k+1) (fun zw => W.law zw g) xy‖)
      (volume.prod volume) :=
    ((Cut.mass_integrable volume W g).sub
      (gridFunction_integrable (n := k+1) (fun zw => W.law zw g))).norm
  rw [integral_finsetSum Finset.univ (fun g _ => hi g)]
  calc
    _ ≤ ∑ _g : G, ε / Fintype.card G := Finset.sum_le_sum fun g _ => hk g
    _ = ε := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp

theorem gridKernel_l1_tendsto (W : Kernel I G) :
    Tendsto (fun k : ℕ => ∫ xy, ∑ g,
      ‖W.law xy g - (ofFinite (gridKernel (k+1) W)).law xy g‖ ∂volume.prod volume)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [gridKernel_l1_eventually W (half_pos hε)] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  exact hk.trans_lt (half_lt_self hε)

/-- The actual coordinate cut distance is bounded by the coordinate `L¹` distance. -/
theorem cutDistance_le_l1 (W V : Kernel I G) :
    Cut.distance volume W V ≤
      ∫ xy, ∑ g, ‖W.law xy g-V.law xy g‖ ∂volume.prod volume := by
  apply (Cut.distance_le_iff volume W V _).mpr
  intro g S T _ _
  have hi g := ((Cut.mass_integrable volume W g).sub (Cut.mass_integrable volume V g)).norm
  unfold Cut.rectangleMass
  rw [← integral_sub (Cut.mass_integrable volume W g).integrableOn
    (Cut.mass_integrable volume V g).integrableOn]
  change ‖∫ xy in S ×ˢ T, (W.law xy g-V.law xy g) ∂volume.prod volume‖ ≤ _
  calc
    _ ≤ ∫ xy in S ×ˢ T, ‖W.law xy g-V.law xy g‖ ∂volume.prod volume :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ xy, ‖W.law xy g-V.law xy g‖ ∂volume.prod volume :=
      setIntegral_le_integral (hi g) (ae_of_all _ fun _ => norm_nonneg _)
    _ ≤ _ := by
      apply integral_mono (hi g) (integrable_finsetSum Finset.univ (fun g _ => hi g))
      intro xy
      exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ g)

theorem gridKernel_cut_eventually (W : Kernel I G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      Cut.distance volume W (ofFinite (gridKernel (k+1) W)) ≤ ε := by
  filter_upwards [gridKernel_l1_eventually W hε] with k hk
  exact (cutDistance_le_l1 W _).trans hk

theorem exists_grid_cut_le (W : Kernel I G) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, Cut.distance volume W (ofFinite (gridKernel (k+1) W)) ≤ ε :=
  (gridKernel_cut_eventually W hε).exists

end Hypertrees.Manuscript.Graphon.Step
