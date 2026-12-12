import Hypertrees.Manuscript.GraphonLocalFunctional
import Hypertrees.Manuscript.GraphonGridCut
import Hypertrees.Manuscript.GraphonRelabel
import Hypertrees.Manuscript.GraphonCutFunction
import Hypertrees.DensePhiCounting

/-!
# The actual analytic functional on cut graphon space

Actual L1 approximation transfers the dimension-independent finite labelled
triangle/diamond estimate to measurable kernels. The resulting functional
descends continuously through the genuine cut-distance quotient.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal BigOperators unitInterval Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Hypertrees.Manuscript.Graphon

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]

private def localAnalyticMoment (k : ℕ) (z : FiniteLaw G × FiniteLaw G) : ℝ :=
  ∑ g, z.1 g * ((Fintype.card G : ℝ) * z.2 g - 1)^k

private theorem continuous_localAnalyticMoment (k : ℕ) :
    Continuous (localAnalyticMoment (G := G) k) := by
  unfold localAnalyticMoment
  fun_prop

private theorem measurable_localAnalyticMoment (k : ℕ) (U V : Kernel Ω G) :
    Measurable (fun xy => localAnalyticMoment k (U.law xy,V.law xy)) := by
  apply Finset.measurable_fun_sum
  intro g _
  exact (U.measurable_mass g).mul (((V.measurable_mass g).const_mul _).sub measurable_const |>.pow_const k)

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

def analyticMoment (k : ℕ) (W : Kernel Ω G) : ℝ :=
  ∫ xy, localAnalyticMoment k (W.law xy,(square μ W).law xy) ∂μ.prod μ

private theorem moment_coordinate_integrable (k : ℕ) (U V : Kernel Ω G) (g : G) :
    Integrable (fun xy => U.law xy g * ((Fintype.card G : ℝ) * V.law xy g - 1)^k) (μ.prod μ) := by
  apply continuous_pair_integrable (μ.prod μ)
    (P := U.law) (Q := V.law) (F := fun z : FiniteLaw G × FiniteLaw G =>
      z.1 g * ((Fintype.card G : ℝ) * z.2 g - 1)^k)
  · fun_prop
  · exact (U.measurable_mass g).mul (((V.measurable_mass g).const_mul _).sub measurable_const |>.pow_const k)

theorem convolutionFluctuation_eq (W : Kernel Ω G) (xy : Ω × Ω) (g : G) :
    convolutionFluctuation μ W xy g = (Fintype.card G : ℝ) * (square μ W).law xy g - 1 := by
  have hq : (Fintype.card G : ℝ) ≠ 0 := by positivity
  simp only [convolutionFluctuation, centeredFunction, mul_sub, mul_inv_cancel₀ hq]

theorem analyticMoment_eq_pairing (k : ℕ) (W : Kernel Ω G) :
    analyticMoment μ k W = CoordinateEnergy.pairing (μ.prod μ)
      (fun xy g => W.law xy g) (fun xy g => (convolutionFluctuation μ W xy g)^k) := by
  unfold analyticMoment localAnalyticMoment CoordinateEnergy.pairing
  simp_rw [convolutionFluctuation_eq]
  exact integral_finsetSum Finset.univ (fun g _ => moment_coordinate_integrable μ k W (square μ W) g)

theorem analyticFunctional_eq_moments (W : Kernel Ω G) :
    analyticFunctional μ W = |analyticMoment μ 1 W| + analyticMoment μ 2 W := by
  rw [analyticMoment_eq_pairing, analyticMoment_eq_pairing]
  simp only [analyticFunctional, pow_one]

theorem analyticMoment_pullback (e : Cut.Relabel μ) (k : ℕ) (W : Kernel Ω G) :
    analyticMoment μ k (Cut.pullback μ e W) = analyticMoment μ k W := by
  unfold analyticMoment
  rw [square_pullback]
  exact (e.preserving.prod e.preserving).integral_comp
    (e.equiv.prodCongr e.equiv).measurableEmbedding
    (fun xy => localAnalyticMoment k (W.law xy,(square μ W).law xy))

theorem analyticFunctional_pullback (e : Cut.Relabel μ) (W : Kernel Ω G) :
    analyticFunctional μ (Cut.pullback μ e W) = analyticFunctional μ W := by
  simp only [analyticFunctional_eq_moments, analyticMoment_pullback]

variable {μ}

theorem analyticMoment_ofFinite {n : ℕ} [NeZero n] (k : ℕ) (W : FiniteCochainKernel n G) :
    analyticMoment volume k (Step.ofFinite W) = FiniteKernelEnergy.pairing
      (fun i j g => W i j g) (fun i j g => (FiniteCochainKernel.convolutionFluctuation W i j g)^k) := by
  unfold analyticMoment
  rw [Step.square_ofFinite]
  change (∫ xy : I × I, ∑ g, W (Step.cell n xy.1) (Step.cell n xy.2) g *
    ((Fintype.card G : ℝ) * FiniteCochainKernel.square W (Step.cell n xy.1) (Step.cell n xy.2) g-1)^k
      ∂volume.prod volume) = _
  rw [Step.integral_cell_prod (fun ij => ∑ g, W ij.1 ij.2 g *
    ((Fintype.card G : ℝ) * FiniteCochainKernel.square W ij.1 ij.2 g-1)^k)]
  simp only [FiniteKernelEnergy.pairing, FiniteCochainKernel.convolutionFluctuation_eq]

theorem analyticFunctional_ofFinite {n : ℕ} [NeZero n] (W : FiniteCochainKernel n G) :
    analyticFunctional volume (Step.ofFinite W) = FiniteCochainKernel.analyticFunctional W := by
  rw [analyticFunctional_eq_moments, analyticMoment_ofFinite, analyticMoment_ofFinite]
  simp only [FiniteCochainKernel.analyticFunctional, pow_one]

theorem analyticMoment_grid_tendsto (k : ℕ) (W : Kernel I G) :
    Tendsto (fun m : ℕ => analyticMoment volume k (Step.ofFinite (Step.gridKernel (m+1) W)))
      atTop (𝓝 (analyticMoment volume k W)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := continuous_pair_integral_l1_modulus
    (volume.prod volume : Measure (I × I)) (continuous_localAnalyticMoment (G := G) k) hε
  filter_upwards [(grid_l1Distance_tendsto W).eventually
    (eventually_lt_nhds (show 0 < δ/3 by positivity))] with m hm
  let V := Step.ofFinite (Step.gridKernel (m+1) W)
  have hsmall : l1Distance volume W V + l1Distance volume (square volume W) (square volume V) < δ := by
    have hs := l1Distance_square_le volume W V
    change l1Distance volume W V < δ/3 at hm
    linarith
  have h := hmod W.law (square volume W).law V.law (square volume V).law
    W.measurable_mass (square volume W).measurable_mass V.measurable_mass (square volume V).measurable_mass
    (measurable_localAnalyticMoment k W (square volume W))
    (measurable_localAnalyticMoment k V (square volume V)) hsmall
  simpa only [Real.dist_eq, analyticMoment, abs_sub_comm] using h

theorem analyticFunctional_grid_tendsto (W : Kernel I G) :
    Tendsto (fun m : ℕ => FiniteCochainKernel.analyticFunctional (Step.gridKernel (m+1) W))
      atTop (𝓝 (analyticFunctional volume W)) := by
  have h := (analyticMoment_grid_tendsto 1 W).abs.add (analyticMoment_grid_tendsto 2 W)
  simpa only [← analyticFunctional_eq_moments, analyticFunctional_ofFinite] using h

/-- The original dimension-independent finite counting constant also controls
actual measurable kernels in labeled cut distance. -/
theorem abs_analyticFunctional_sub_le_cut (U V : Kernel I G) :
    |analyticFunctional volume U - analyticFunctional volume V| ≤
      FiniteCochainKernel.countingConstant G * Cut.distance volume U V := by
  have hlim := ((analyticFunctional_grid_tendsto U).sub (analyticFunctional_grid_tendsto V)).abs
  exact le_of_tendsto hlim (Filter.Eventually.of_forall fun m =>
    FiniteCochainKernel.abs_analyticFunctional_sub_le _ _
      (Step.gridKernel_coordinateCutClose (n := m+1) U V))

theorem continuous_analyticFunctional_representative :
    Continuous (fun W : Cut.Representative (G := G) (volume : Measure I) => analyticFunctional volume W.val) := by
  apply Cut.continuous_of_labeled_modulus volume (analyticFunctional volume)
    (analyticFunctional_pullback volume)
  intro U _ ε hε
  have hC : 0 < FiniteCochainKernel.countingConstant G := by
    unfold FiniteCochainKernel.countingConstant
    positivity
  refine ⟨ε / FiniteCochainKernel.countingConstant G, div_pos hε hC, ?_⟩
  intro V _ hdist
  exact (abs_analyticFunctional_sub_le_cut U V).trans_lt (by
    simpa only [mul_comm] using (lt_div_iff₀ hC).mp hdist)

/-- The manuscript's actual analytic functional on the cut quotient. -/
def phiQ : Cut.Space (G := G) (volume : Measure I) → ℝ :=
  Cut.descend volume (analyticFunctional volume) continuous_analyticFunctional_representative

@[simp] theorem phiQ_mk (W : Kernel I G) (hW : Symmetric volume W) :
    phiQ (Cut.mk volume W hW) = analyticFunctional volume W := rfl

theorem continuous_phiQ : Continuous (phiQ (G := G)) :=
  Cut.continuous_descend volume (analyticFunctional volume) continuous_analyticFunctional_representative

@[simp] theorem phiQ_ofFinite {n : ℕ} [NeZero n] (W : FiniteCochainKernel n G) (hW : W.Symmetric) :
    phiQ (Cut.mk volume (Step.ofFinite W) (Step.symmetric_ofFinite W hW)) =
      FiniteCochainKernel.analyticFunctional W := analyticFunctional_ofFinite W

end Hypertrees.Manuscript.Graphon
