import Hypertrees.Manuscript.GraphonCutComplete
import Hypertrees.FiniteLawTopology
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Compact families of interval step kernels

A bounded number of interval thresholds and a finite table of probability
laws parameterize a compact family in the actual cut quotient. Threshold
collisions and empty cells are allowed. Continuity follows from dominated
convergence: a cell label is locally constant away from the finitely many
threshold points.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal BigOperators unitInterval Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript.Graphon.StepCompact

variable {G : Type*} [AddCommGroup G] [Fintype G]

abbrev Pattern (k : ℕ) := Fin k → Bool
abbrev Parameters (k : ℕ) (G : Type*) [Fintype G] :=
  (Fin k → I) × (Pattern k → Pattern k → FiniteLaw G)

/-- The vector of threshold comparisons is a finite measurable cell label. -/
def part {k : ℕ} (t : Fin k → I) (x : I) : Pattern k :=
  fun i => decide (t i ≤ x)

theorem part_measurable {k : ℕ} (t : Fin k → I) : Measurable (part t) := by
  apply Measurable.of_eval
  intro i
  change Measurable (fun x : I => decide (t i ≤ x))
  have he : (fun x : I => decide (t i ≤ x)) =
      {x : I | t i ≤ x}.piecewise (fun _ => true) (fun _ => false) := by
    funext x
    by_cases hx : t i ≤ x <;> simp [hx, Set.piecewise]
  rw [he]
  exact Measurable.piecewise measurableSet_Ici measurable_const measurable_const

/-- Symmetrizing a finite law table imposes the orientation involution. -/
def symLaw {B : Type*} (P : B → B → FiniteLaw G) (i j : B) : FiniteLaw G where
  mass g := (P i j g + P j i (-g)) / 2
  nonneg g := div_nonneg (add_nonneg ((P i j).nonneg g) ((P j i).nonneg (-g))) (by norm_num)
  total := by
    have hneg : ∑ g : G, P j i (-g) = 1 := by
      exact (Equiv.sum_comp (Equiv.neg G) (fun g => P j i g)).trans (P j i).total
    rw [← Finset.sum_div, Finset.sum_add_distrib, (P i j).total, hneg]
    norm_num

@[simp] theorem symLaw_symmetric {B : Type*} (P : B → B → FiniteLaw G)
    (i j : B) (g : G) : symLaw P i j g = symLaw P j i (-g) := by
  change (P i j g + P j i (-g))/2 = (P j i (-g) + P i j (-(-g)))/2
  rw [neg_neg, add_comm]

/-- The actual normalized step kernel associated to a threshold parameter. -/
def kernel {k : ℕ} (p : Parameters k G) : Kernel I G where
  law xy := symLaw p.2 (part p.1 xy.1) (part p.1 xy.2)
  measurable_mass g := by
    let F : Pattern k × Pattern k → ℝ := fun ij => symLaw p.2 ij.1 ij.2 g
    exact (measurable_of_countable F).comp
      (((part_measurable p.1).comp measurable_fst).prodMk
        ((part_measurable p.1).comp measurable_snd))

theorem kernel_symmetric {k : ℕ} (p : Parameters k G) : Symmetric volume (kernel p) :=
  ae_of_all _ fun _xy g => symLaw_symmetric p.2 _ _ g

def toSpace {k : ℕ} (p : Parameters k G) : Cut.Space (G := G) (volume : Measure I) :=
  Cut.mk volume (kernel p) (kernel_symmetric p)

theorem part_eventually_eq {k : ℕ} (t : Fin k → I) (x : I)
    (hx : ∀ i, t i ≠ x) : ∀ᶠ s : Fin k → I in 𝓝 t, part s x = part t x := by
  have hi : ∀ i : Fin k, ∀ᶠ s : Fin k → I in 𝓝 t,
      decide (s i ≤ x) = decide (t i ≤ x) := by
    intro i
    rcases lt_or_gt_of_ne (hx i) with h | h
    · filter_upwards [(continuous_apply i).continuousAt.eventually (eventually_lt_nhds h)] with s hs
      simp [hs.le, h.le]
    · filter_upwards [(continuous_apply i).continuousAt.eventually (eventually_gt_nhds h)] with s hs
      simp [not_le_of_gt hs, not_le_of_gt h]
  filter_upwards [Filter.eventually_all.mpr hi] with s hs
  exact funext hs

theorem threshold_avoid_ae {k : ℕ} (t : Fin k → I) :
    ∀ᵐ x : I ∂volume, ∀ i, t i ≠ x := by
  apply ae_all_iff.mpr
  intro i
  rw [ae_iff]
  simp

theorem kernel_mass_continuousAt_ae {k : ℕ} (p : Parameters k G) (g : G) :
    ∀ᵐ xy : I × I ∂volume.prod volume,
      ContinuousAt (fun q : Parameters k G => (kernel q).law xy g) p := by
  have hx := (measurePreserving_fst (μ := (volume : Measure I)) (ν := (volume : Measure I))).quasiMeasurePreserving.ae
    (threshold_avoid_ae p.1)
  have hy := (measurePreserving_snd (μ := (volume : Measure I)) (ν := (volume : Measure I))).quasiMeasurePreserving.ae
    (threshold_avoid_ae p.1)
  filter_upwards [hx,hy] with xy hx hy
  have hcellx : ∀ᶠ q : Parameters k G in 𝓝 p, part q.1 xy.1 = part p.1 xy.1 :=
    continuous_fst.continuousAt.eventually (part_eventually_eq p.1 xy.1 hx)
  have hcelly : ∀ᶠ q : Parameters k G in 𝓝 p, part q.1 xy.2 = part p.1 xy.2 :=
    continuous_fst.continuousAt.eventually (part_eventually_eq p.1 xy.2 hy)
  have hcont : ContinuousAt (fun q : Parameters k G =>
      (q.2 (part p.1 xy.1) (part p.1 xy.2) g +
        q.2 (part p.1 xy.2) (part p.1 xy.1) (-g))/2) p := by fun_prop
  apply hcont.congr_of_eventuallyEq
  filter_upwards [hcellx,hcelly] with q hqx hqy
  change (q.2 (part q.1 xy.1) (part q.1 xy.2) g +
    q.2 (part q.1 xy.2) (part q.1 xy.1) (-g))/2 =
    (q.2 (part p.1 xy.1) (part p.1 xy.2) g +
    q.2 (part p.1 xy.2) (part p.1 xy.1) (-g))/2
  rw [hqx,hqy]

theorem coordinate_integral_tendsto {k : ℕ} (p : Parameters k G) (g : G) :
    Tendsto (fun q : Parameters k G =>
      ∫ xy, |(kernel q).law xy g - (kernel p).law xy g| ∂volume.prod volume)
      (𝓝 p) (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝 p)
    (μ := (volume : Measure I).prod volume)
    (F := fun q : Parameters k G => fun xy =>
      |(kernel q).law xy g - (kernel p).law xy g|)
    (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
    (Filter.Eventually.of_forall fun q => by
      have hm : Measurable (fun xy => |(kernel q).law xy g - (kernel p).law xy g|) := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using
          (((kernel q).measurable_mass g).sub ((kernel p).measurable_mass g)).norm
      exact hm.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q => ae_of_all _ fun xy => by
      rw [Real.norm_eq_abs, abs_abs]
      apply abs_le.mpr
      constructor
      · linarith [(kernel q).law xy |>.nonneg g, (kernel p).law xy |>.mass_le_one g]
      · linarith [(kernel p).law xy |>.nonneg g, (kernel q).law xy |>.mass_le_one g])
    (integrable_const 1) ?_
  · simpa using h
  · filter_upwards [kernel_mass_continuousAt_ae p g] with xy hxy
    simpa using (hxy.tendsto.sub_const ((kernel p).law xy g)).abs

theorem continuous_toSpace {k : ℕ} : Continuous (@toSpace G _ _ k) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim : Tendsto (fun q : Parameters k G =>
      ∑ g, ∫ xy, |(kernel q).law xy g - (kernel p).law xy g| ∂volume.prod volume)
      (𝓝 p) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun g _ => coordinate_integral_tendsto p g)
  apply squeeze_zero (fun _ => dist_nonneg) _ hlim
  intro q
  exact (Cut.delta_le_distance volume (kernel q) (kernel p)).trans
    (Cut.distance_le_sum_integral volume (kernel q) (kernel p))

/-- All step kernels with at most `k` interval thresholds form a compact
parameterized subset of the actual cut quotient. -/
theorem isCompact_range (k : ℕ) :
    IsCompact (Set.range (@toSpace G _ _ k)) :=
  _root_.isCompact_range continuous_toSpace

end Hypertrees.Manuscript.Graphon.StepCompact
