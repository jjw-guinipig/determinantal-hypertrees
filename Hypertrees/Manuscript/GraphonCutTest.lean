import Hypertrees.Manuscript.GraphonGridCut
import Hypertrees.Manuscript.GraphonL1

/-!
# Cut convergence tested against fixed integrable scalar functions

Actual equal-grid L1 density reduces an integrable test to a finite linear
combination of measurable rectangles. Kernel coordinates are bounded by one,
so the approximation error is uniform in both kernels.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal BigOperators unitInterval Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Hypertrees.Manuscript.Graphon

variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem mass_sub_abs_le_one (U V : Kernel I G) (g : G) (xy : I × I) :
    |U.law xy g-V.law xy g| ≤ 1 := by
  apply abs_le.mpr
  constructor <;> linarith [(U.law xy).nonneg g, (V.law xy).nonneg g,
    (U.law xy).mass_le_one g, (V.law xy).mass_le_one g]

theorem coordinate_test_integrable (U V : Kernel I G) (g : G)
    (H : I × I → ℝ) (hH : Integrable H (volume.prod volume)) :
    Integrable (fun xy => (U.law xy g-V.law xy g)*H xy) (volume.prod volume) := by
  exact hH.bdd_mul ((U.measurable_mass g).sub (V.measurable_mass g)).aestronglyMeasurable
    (ae_of_all _ fun xy => by simpa only [Real.norm_eq_abs] using mass_sub_abs_le_one U V g xy)

theorem coordinate_test_approximation_le (U V : Kernel I G) (g : G)
    (H J : I × I → ℝ) (hH : Integrable H (volume.prod volume))
    (hJ : Integrable J (volume.prod volume)) :
    |(∫ xy, (U.law xy g-V.law xy g)*H xy ∂volume.prod volume) -
      (∫ xy, (U.law xy g-V.law xy g)*J xy ∂volume.prod volume)| ≤
        ∫ xy, |H xy-J xy| ∂volume.prod volume := by
  have hiH := coordinate_test_integrable U V g H hH
  have hiJ := coordinate_test_integrable U V g J hJ
  rw [← integral_sub hiH hiJ]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono ((hiH.sub hiJ).abs) ((hH.sub hJ).abs)
  intro xy
  simp only [Pi.sub_apply]
  rw [← mul_sub, abs_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (mass_sub_abs_le_one U V g xy) (abs_nonneg (H xy-J xy))

private theorem integral_coordinate_grid_eq {n : ℕ} [NeZero n]
    (U V : Kernel I G) (g : G) (H : I × I → ℝ) :
    (∫ xy, (U.law xy g-V.law xy g)*Step.gridFunction n H xy ∂volume.prod volume) =
      ∑ i, ∑ j, Step.gridAverage n H (i,j) *
        (Cut.rectangleMass volume U g (Step.cellSet n i) (Step.cellSet n j) -
         Cut.rectangleMass volume V g (Step.cellSet n i) (Step.cellSet n j)) := by
  have hi := coordinate_test_integrable U V g (Step.gridFunction n H) (Step.gridFunction_integrable (n := n) H)
  have hsum := Step.sum_cell_integrals_eq (Finset.univ : Finset (Fin n)) Finset.univ
    (fun xy => (U.law xy g-V.law xy g)*Step.gridFunction n H xy) hi
  simp only [Finset.mem_univ, Set.ofPred_true, Set.univ_prod_univ, Measure.restrict_univ] at hsum
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hcell : (∫ xy in Step.cellSet n i ×ˢ Step.cellSet n j,
      (U.law xy g-V.law xy g)*Step.gridFunction n H xy ∂volume.prod volume) =
      ∫ xy in Step.cellSet n i ×ˢ Step.cellSet n j,
        Step.gridAverage n H (i,j)*(U.law xy g-V.law xy g) ∂volume.prod volume := by
    apply setIntegral_congr_fun ((Step.measurable_cellSet n i).prod (Step.measurable_cellSet n j))
    intro xy hxy
    change Step.cell n xy.1 = i ∧ Step.cell n xy.2 = j at hxy
    simp only [Step.gridFunction, hxy.1, hxy.2, mul_comm]
  rw [hcell, integral_const_mul, integral_sub
    (Cut.mass_integrable volume U g).integrableOn (Cut.mass_integrable volume V g).integrableOn]
  rfl

theorem coordinate_grid_test_le {n : ℕ} [NeZero n]
    (U V : Kernel I G) (g : G) (H : I × I → ℝ) :
    |∫ xy, (U.law xy g-V.law xy g)*Step.gridFunction n H xy ∂volume.prod volume| ≤
      (∑ i, ∑ j, |Step.gridAverage n H (i,j)|) * Cut.distance volume U V := by
  rw [integral_coordinate_grid_eq]
  calc
    _ ≤ ∑ i, ∑ j, |Step.gridAverage n H (i,j)| *
        |Cut.rectangleMass volume U g (Step.cellSet n i) (Step.cellSet n j) -
         Cut.rectangleMass volume V g (Step.cellSet n i) (Step.cellSet n j)| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul]))
    _ ≤ ∑ i, ∑ j, |Step.gridAverage n H (i,j)| * Cut.distance volume U V := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left
        (Cut.rectangleMass_sub_le_distance volume U V g
          (Step.measurable_cellSet n i) (Step.measurable_cellSet n j)) (abs_nonneg _)
    _ = _ := by simp only [Finset.sum_mul]

/-- Coordinate differences converge weakly against every fixed integrable test. -/
theorem coordinate_test_cut_modulus (g : G) (H : I × I → ℝ)
    (hH : Integrable H (volume.prod volume)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U V : Kernel I G,
      Cut.distance volume U V < δ →
        |∫ xy, (U.law xy g-V.law xy g)*H xy ∂volume.prod volume| < ε := by
  obtain ⟨m, hm⟩ := ((Step.gridFunction_l1_tendsto H hH).eventually
    (eventually_lt_nhds (show 0 < ε/2 by positivity))).exists
  simp only [Real.norm_eq_abs] at hm
  let C : ℝ := ∑ i : Fin (m+1), ∑ j : Fin (m+1), |Step.gridAverage (m+1) H (i,j)|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨ε/(2*(C+1)), by positivity, ?_⟩
  intro U V hdist
  have ha := coordinate_test_approximation_le U V g H (Step.gridFunction (m+1) H)
    hH (Step.gridFunction_integrable (n := m+1) H)
  have hb := coordinate_grid_test_le (n := m+1) U V g H
  change _ ≤ C * Cut.distance volume U V at hb
  have hc := (lt_div_iff₀ (show 0 < 2*(C+1) by positivity)).mp hdist
  have hdn := Cut.distance_nonneg volume U V
  have htri := abs_sub_le
    (∫ xy, (U.law xy g-V.law xy g)*H xy ∂volume.prod volume)
    (∫ xy, (U.law xy g-V.law xy g)*Step.gridFunction (m+1) H xy ∂volume.prod volume) 0
  simp only [sub_zero] at htri
  linarith

end Hypertrees.Manuscript.Graphon
