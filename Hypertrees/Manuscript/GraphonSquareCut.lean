import Hypertrees.Manuscript.GraphonL1
import Hypertrees.Manuscript.GraphonGridCut
import Hypertrees.DenseConvolutionCounting

/-!
# Convolution is continuous from cut distance to `L²`

Actual equal-grid averages transfer the dimension-independent finite
four-cycle estimate to measurable kernels. The approximation errors are
controlled by the genuine `L¹` contraction of convolution.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal BigOperators unitInterval Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript.Graphon

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype G]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

def l2DistanceSq (U V : Kernel Ω G) : ℝ :=
  ∫ xy, ∑ g, (U.law xy g-V.law xy g)^2 ∂μ.prod μ

omit [AddCommGroup G] [IsProbabilityMeasure μ] in
theorem l2DistanceSq_nonneg (U V : Kernel Ω G) : 0 ≤ l2DistanceSq μ U V :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [AddCommGroup G] in
theorem l2DistanceSq_le_l1Distance (U V : Kernel Ω G) :
    l2DistanceSq μ U V ≤ l1Distance μ U V := by
  apply integral_mono (squaredDistance_integrable μ U V)
    (l1Density_integrable _ _ _ U.measurable_mass V.measurable_mass)
  intro xy
  apply Finset.sum_le_sum
  intro g _
  have ha : |U.law xy g-V.law xy g| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [(U.law xy).nonneg g, (U.law xy).mass_le_one g,
      (V.law xy).nonneg g, (V.law xy).mass_le_one g]
  simpa only [← pow_two, sq_abs, mul_one] using
    mul_le_mul_of_nonneg_left ha (abs_nonneg (U.law xy g-V.law xy g))

omit [AddCommGroup G] in
theorem l2DistanceSq_three_le (U A B V : Kernel Ω G) :
    l2DistanceSq μ U V ≤
      3 * (l2DistanceSq μ U A+l2DistanceSq μ A B+l2DistanceSq μ B V) := by
  have hpoint (xy : Ω×Ω) : (∑ g, (U.law xy g-V.law xy g)^2) ≤
      3 * ((∑ g, (U.law xy g-A.law xy g)^2) +
        (∑ g, (A.law xy g-B.law xy g)^2) + ∑ g, (B.law xy g-V.law xy g)^2) := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro g _
    nlinarith [sq_nonneg ((U.law xy g-A.law xy g)-(A.law xy g-B.law xy g)),
      sq_nonneg ((U.law xy g-A.law xy g)-(B.law xy g-V.law xy g)),
      sq_nonneg ((A.law xy g-B.law xy g)-(B.law xy g-V.law xy g))]
  have h := integral_mono (squaredDistance_integrable μ U V)
    ((((squaredDistance_integrable μ U A).add (squaredDistance_integrable μ A B)).add
      (squaredDistance_integrable μ B V)).const_mul 3) hpoint
  simp only [Pi.add_apply] at h
  have hadd := integral_add
    ((squaredDistance_integrable μ U A).add (squaredDistance_integrable μ A B))
    (squaredDistance_integrable μ B V)
  have hadd' := integral_add (squaredDistance_integrable μ U A) (squaredDistance_integrable μ A B)
  simp only [Pi.add_apply] at hadd hadd'
  rw [integral_const_mul, hadd, hadd'] at h
  exact h

omit [AddCommGroup G] in
theorem l2DistanceSq_ofFinite {n : ℕ} [NeZero n] (U V : FiniteCochainKernel n G) :
    l2DistanceSq volume (Step.ofFinite U) (Step.ofFinite V) =
      FiniteKernelEnergy.energy (fun i j g => U i j g-V i j g) :=
  Step.integral_cell_prod (fun ij => ∑ g, (U ij.1 ij.2 g-V ij.1 ij.2 g)^2)

/-- The actual measurable-kernel cut-to-`L²` convolution estimate. -/
theorem l2DistanceSq_square_le_cut (U V : Kernel I G) :
    l2DistanceSq volume (square volume U) (square volume V) ≤
      30 * (Fintype.card G : ℝ)^3 * Cut.distance volume U V := by
  have hp (k : ℕ) : l2DistanceSq volume (square volume U) (square volume V) ≤
      6*l1Distance volume U (Step.ofFinite (Step.gridKernel (k+1) U)) +
        30*(Fintype.card G : ℝ)^3*Cut.distance volume U V +
          6*l1Distance volume V (Step.ofFinite (Step.gridKernel (k+1) V)) := by
    let A := Step.ofFinite (Step.gridKernel (k+1) U)
    let B := Step.ofFinite (Step.gridKernel (k+1) V)
    have h := l2DistanceSq_three_le volume (square volume U) (square volume A)
      (square volume B) (square volume V)
    have hA := (l2DistanceSq_le_l1Distance volume (square volume U) (square volume A)).trans
      (l1Distance_square_le volume U A)
    have hB := (l2DistanceSq_le_l1Distance volume (square volume B) (square volume V)).trans
      (l1Distance_square_le volume B V)
    rw [l1Distance_comm volume B V] at hB
    have hmid : l2DistanceSq volume (square volume A) (square volume B) ≤
        10*(Fintype.card G : ℝ)^3*Cut.distance volume U V := by
      dsimp [A,B]
      rw [Step.square_ofFinite, Step.square_ofFinite, l2DistanceSq_ofFinite]
      exact FiniteCochainKernel.energy_square_sub_le _ _ (Cut.distance_nonneg volume U V)
        (Step.gridKernel_coordinateCutClose U V)
    dsimp [A,B] at h hA hB hmid
    nlinarith
  have ht : Tendsto (fun k =>
      6*l1Distance volume U (Step.ofFinite (Step.gridKernel (k+1) U)) +
        30*(Fintype.card G : ℝ)^3*Cut.distance volume U V +
          6*l1Distance volume V (Step.ofFinite (Step.gridKernel (k+1) V)))
      atTop (𝓝 (30*(Fintype.card G : ℝ)^3*Cut.distance volume U V)) := by
    simpa only [mul_zero, zero_add, add_zero] using
      (((grid_l1Distance_tendsto U).const_mul 6).add tendsto_const_nhds).add
        ((grid_l1Distance_tendsto V).const_mul 6)
  exact ge_of_tendsto ht (Eventually.of_forall hp)

theorem l1Distance_le_t_add_l2DistanceSq (U V : Kernel Ω G) {t : ℝ} (ht : 0 < t) :
    l1Distance μ U V ≤ (Fintype.card G : ℝ)*t + l2DistanceSq μ U V/t := by
  have hp (xy : Ω×Ω) : l1Density (U.law xy) (V.law xy) ≤
      (Fintype.card G : ℝ)*t + (∑ g, (U.law xy g-V.law xy g)^2)/t := by
    have hterm (g : G) : |U.law xy g-V.law xy g| ≤ t+(U.law xy g-V.law xy g)^2/t := by
      have hnonneg := mul_nonneg ht.le (abs_nonneg (U.law xy g-V.law xy g))
      have hs := sq_nonneg (|U.law xy g-V.law xy g|-t)
      rw [sub_sq, sq_abs] at hs
      have hdiv : (U.law xy g-V.law xy g)^2/t*t = (U.law xy g-V.law xy g)^2 :=
        div_mul_cancel₀ _ ht.ne'
      nlinarith
    have hsum := Finset.sum_le_sum fun g (_ : g ∈ (Finset.univ : Finset G)) => hterm g
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.sum_div, l1Density] using hsum
  have h := integral_mono (l1Density_integrable _ _ _ U.measurable_mass V.measurable_mass)
    ((integrable_const ((Fintype.card G : ℝ)*t)).add
      ((squaredDistance_integrable μ U V).div_const t)) hp
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) ((squaredDistance_integrable μ U V).div_const t),
    integral_div] at h
  simpa only [integral_const, probReal_univ, one_smul, l1Distance, l2DistanceSq] using h

/-- Cut closeness gives strong `L¹` closeness of the actual convolution squares. -/
theorem square_l1_cut_modulus {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U V : Kernel I G,
      Cut.distance volume U V < δ →
        l1Distance volume (square volume U) (square volume V) < ε := by
  let t : ℝ := ε/(2*(Fintype.card G : ℝ))
  have ht : 0 < t := by dsimp [t]; positivity
  have hc : 0 < 30*(Fintype.card G : ℝ)^3 := by positivity
  refine ⟨(ε/2*t)/(30*(Fintype.card G : ℝ)^3), by positivity, ?_⟩
  intro U V hUV
  have hl2 : l2DistanceSq volume (square volume U) (square volume V) < ε/2*t := by
    apply (l2DistanceSq_square_le_cut U V).trans_lt
    have hh := (lt_div_iff₀ hc).mp hUV
    nlinarith
  have hdiv : l2DistanceSq volume (square volume U) (square volume V)/t < ε/2 :=
    (div_lt_iff₀ ht).mpr hl2
  have h := l1Distance_le_t_add_l2DistanceSq volume (square volume U) (square volume V) ht
  have heq : (Fintype.card G : ℝ)*t = ε/2 := by
    dsimp [t]
    have hq : (Fintype.card G : ℝ) ≠ 0 := by positivity
    field_simp
  rw [heq] at h
  linarith

end Hypertrees.Manuscript.Graphon
