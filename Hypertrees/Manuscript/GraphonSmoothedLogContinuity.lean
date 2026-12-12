import Hypertrees.Manuscript.GraphonLocalFunctional
import Hypertrees.Manuscript.GraphonCutTest
import Hypertrees.Manuscript.GraphonSquareCut
import Hypertrees.Manuscript.GraphonRelabel
import Hypertrees.Manuscript.GraphonCutFunction

/-!
# Positive-smoothed logarithms are continuous in cut distance

The square varies strongly in L1 under cut convergence. Its positively
smoothed logarithm is a continuous local function on a compact probability
simplex. The remaining first-coordinate variation is tested against a fixed
integrable logarithm using actual rectangle approximation.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal BigOperators unitInterval Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Hypertrees.Manuscript.Graphon

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]

private theorem continuous_smoothedLogCoordinate {a : ℝ} (ha : 0 < a) (g : G) :
    Continuous (fun z : FiniteLaw G × FiniteLaw G => Real.log
      ((Fintype.card G : ℝ) * (z.2 g+a))) := by
  apply Continuous.log
  · fun_prop
  · intro z
    exact ne_of_gt (mul_pos (by positivity) (add_pos_of_nonneg_of_pos (z.2.nonneg g) ha))

private theorem continuous_smoothedCrossEntropy {a : ℝ} (ha : 0 < a) :
    Continuous (fun z : FiniteLaw G × FiniteLaw G => FiniteLaw.smoothedCrossEntropy z.1 z.2 a) := by
  unfold FiniteLaw.smoothedCrossEntropy
  apply continuous_finsetSum
  intro g _
  exact ((FiniteLaw.continuous_apply g).comp continuous_fst).mul (continuous_smoothedLogCoordinate ha g)

private theorem measurable_smoothedCrossEntropy (U V : Kernel Ω G) (a : ℝ) :
    Measurable (fun xy => FiniteLaw.smoothedCrossEntropy (U.law xy) (V.law xy) a) := by
  apply Finset.measurable_fun_sum
  intro g _
  exact (U.measurable_mass g).mul (Real.measurable_log.comp
    (measurable_const.mul ((V.measurable_mass g).add measurable_const)))

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

def crossEntropyIntegral (U V : Kernel Ω G) (a : ℝ) : ℝ :=
  ∫ xy, FiniteLaw.smoothedCrossEntropy (U.law xy) (V.law xy) a ∂μ.prod μ

theorem smoothedLogCoordinate_integrable (V : Kernel Ω G) {a : ℝ} (ha : 0 < a) (g : G) :
    Integrable (fun xy => Real.log ((Fintype.card G : ℝ) * (V.law xy g+a))) (μ.prod μ) := by
  apply continuous_pair_integrable (μ.prod μ) (continuous_smoothedLogCoordinate ha g) V.law V.law
  exact Real.measurable_log.comp (measurable_const.mul ((V.measurable_mass g).add measurable_const))

theorem smoothedLogFunctional_pullback (e : Cut.Relabel μ) (W : Kernel Ω G) (a : ℝ) :
    smoothedLogFunctional μ (Cut.pullback μ e W) a = smoothedLogFunctional μ W a := by
  unfold smoothedLogFunctional
  rw [square_pullback]
  exact (e.preserving.prod e.preserving).integral_comp
    (e.equiv.prodCongr e.equiv).measurableEmbedding
    (fun xy => FiniteLaw.smoothedCrossEntropy (W.law xy) ((square μ W).law xy) a)

variable {μ}

theorem crossEntropyIntegral_sub_eq (U U' V : Kernel I G) {a : ℝ} (ha : 0 < a) :
    crossEntropyIntegral volume U V a - crossEntropyIntegral volume U' V a =
      ∑ g, ∫ xy, (U.law xy g-U'.law xy g) *
        Real.log ((Fintype.card G : ℝ) * (V.law xy g+a)) ∂volume.prod volume := by
  unfold crossEntropyIntegral
  rw [← integral_sub (smoothedCrossEntropy_integrable volume U V ha)
    (smoothedCrossEntropy_integrable volume U' V ha),
    ← integral_finsetSum Finset.univ (fun g _ => coordinate_test_integrable U U' g _
      (smoothedLogCoordinate_integrable volume V ha g))]
  apply integral_congr_ae
  exact ae_of_all _ fun xy => by
    simp only [FiniteLaw.smoothedCrossEntropy, ← Finset.sum_sub_distrib, sub_mul]

/-- Variation of the first coordinate is controlled in cut distance against
one fixed positively smoothed logarithm. -/
theorem crossEntropy_left_cut_modulus (V : Kernel I G) {a : ℝ} (ha : 0 < a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U U' : Kernel I G,
      Cut.distance volume U U' < δ →
        |crossEntropyIntegral volume U V a-crossEntropyIntegral volume U' V a| < ε := by
  have hq : (0 : ℝ) < Fintype.card G := by positivity
  have hmods : ∀ g : G, ∃ δ : ℝ, 0 < δ ∧ ∀ U U' : Kernel I G,
      Cut.distance volume U U' < δ →
        |∫ xy, (U.law xy g-U'.law xy g) *
          Real.log ((Fintype.card G : ℝ) * (V.law xy g+a)) ∂volume.prod volume| <
            ε / Fintype.card G := by
    intro g
    exact coordinate_test_cut_modulus g _ (smoothedLogCoordinate_integrable volume V ha g)
      (div_pos hε hq)
  choose δ hδ hmod using hmods
  let d := Finset.univ.inf' Finset.univ_nonempty δ
  have hd : 0 < d := (Finset.lt_inf'_iff _).mpr (fun g _ => hδ g)
  refine ⟨d, hd, ?_⟩
  intro U U' hclose
  rw [crossEntropyIntegral_sub_eq U U' V ha]
  calc
    _ ≤ ∑ g, |∫ xy, (U.law xy g-U'.law xy g) *
        Real.log ((Fintype.card G : ℝ) * (V.law xy g+a)) ∂volume.prod volume| :=
      Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _g : G, ε / Fintype.card G := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro g _
      exact hmod g U U' (hclose.trans_le (Finset.inf'_le δ (Finset.mem_univ g)))
    _ = ε := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

/-- Actual labeled cut continuity of the positive-smoothed log functional. -/
theorem smoothedLogFunctional_cut_modulus (U : Kernel I G) {a : ℝ} (ha : 0 < a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V : Kernel I G,
      Cut.distance volume U V < δ →
        |smoothedLogFunctional volume U a-smoothedLogFunctional volume V a| < ε := by
  obtain ⟨δ₁, hδ₁, hweak⟩ := crossEntropy_left_cut_modulus (square volume U) ha (half_pos hε)
  obtain ⟨r, hr, hlocal⟩ := continuous_pair_integral_l1_modulus
    (volume.prod volume : Measure (I × I)) (continuous_smoothedCrossEntropy (G := G) ha) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hstrong⟩ := square_l1_cut_modulus (G := G) hr
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro V hclose
  have hw := hweak U V (hclose.trans_le (min_le_left _ _))
  have hs := hstrong U V (hclose.trans_le (min_le_right _ _))
  have hsmall : (∫ xy, l1Density (V.law xy) (V.law xy) ∂volume.prod volume) +
      (∫ xy, l1Density ((square volume U).law xy) ((square volume V).law xy) ∂volume.prod volume) < r := by
    simpa only [l1Distance, l1Density, sub_self, abs_zero, Finset.sum_const_zero, integral_zero, zero_add] using hs
  have hh := hlocal V.law (square volume U).law V.law (square volume V).law
    V.measurable_mass (square volume U).measurable_mass V.measurable_mass (square volume V).measurable_mass
    (measurable_smoothedCrossEntropy V (square volume U) a)
    (measurable_smoothedCrossEntropy V (square volume V) a) hsmall
  have htri := abs_sub_le (smoothedLogFunctional volume U a)
    (crossEntropyIntegral volume V (square volume U) a) (smoothedLogFunctional volume V a)
  change |smoothedLogFunctional volume U a-crossEntropyIntegral volume V (square volume U) a| < ε/2 at hw
  change |crossEntropyIntegral volume V (square volume U) a-smoothedLogFunctional volume V a| < ε/2 at hh
  linarith

theorem continuous_smoothedLogFunctional_representative {a : ℝ} (ha : 0 < a) :
    Continuous (fun W : Cut.Representative (G := G) (volume : Measure I) => smoothedLogFunctional volume W.val a) := by
  apply Cut.continuous_of_labeled_modulus volume (fun W => smoothedLogFunctional volume W a)
    (fun e W => smoothedLogFunctional_pullback volume e W a)
  intro U _ ε hε
  obtain ⟨δ, hδ, h⟩ := smoothedLogFunctional_cut_modulus U ha hε
  exact ⟨δ, hδ, fun V _ hc => h V hc⟩

/-- The actual positive-smoothed logarithmic functional on cut graphon space. -/
def smoothedLogQ (a : ℝ) (ha : 0 < a) : Cut.Space (G := G) (volume : Measure I) → ℝ :=
  Cut.descend volume (fun W => smoothedLogFunctional volume W a)
    (continuous_smoothedLogFunctional_representative ha)

@[simp] theorem smoothedLogQ_mk (a : ℝ) (ha : 0 < a) (W : Kernel I G) (hW : Symmetric volume W) :
    smoothedLogQ a ha (Cut.mk volume W hW) = smoothedLogFunctional volume W a := rfl

theorem continuous_smoothedLogQ (a : ℝ) (ha : 0 < a) : Continuous (smoothedLogQ (G := G) a ha) :=
  Cut.continuous_descend volume (fun W => smoothedLogFunctional volume W a)
    (continuous_smoothedLogFunctional_representative ha)

@[simp] theorem smoothedLogQ_ofFinite (a : ℝ) (ha : 0 < a) {n : ℕ} [NeZero n]
    (W : FiniteCochainKernel n G) (hW : W.Symmetric) :
    smoothedLogQ a ha (Cut.mk volume (Step.ofFinite W) (Step.symmetric_ofFinite W hW)) =
      FiniteCochainKernel.smoothedLogFunctional W a := Step.smoothedLogFunctional_ofFinite W ha

end Hypertrees.Manuscript.Graphon
