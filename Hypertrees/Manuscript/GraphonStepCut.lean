import Hypertrees.Manuscript.GraphonStep
import Hypertrees.Manuscript.GraphonCutMetric
import Hypertrees.DensePhiCounting

/-!
# The finite cut bound controls all interval rectangles

An arbitrary measurable rectangle intersects each equal cell in a proportion
between zero and one. The finite bounded-weight cut lemma therefore gives
the same normalized cut bound for the actual interval step kernels.
-/

open MeasureTheory Set
open scoped Classical ENNReal BigOperators unitInterval

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript.Graphon.Step

variable {n : ℕ} [NeZero n]

def cellMass (S : Set I) (i : Fin n) : ℝ :=
  volume.real ({x : I | cell n x = i} ∩ S)

theorem cellMass_nonneg (S : Set I) (i : Fin n) : 0 ≤ cellMass S i :=
  ENNReal.toReal_nonneg

theorem cellMass_le_inv (S : Set I) (i : Fin n) : cellMass S i ≤ (n : ℝ)⁻¹ := by
  have h := measureReal_mono (μ := (volume : Measure I))
    (s₁ := {x | cell n x = i} ∩ S) (s₂ := {x | cell n x = i}) inter_subset_left
  simp only [measureReal_def] at h
  rw [volume_cell] at h
  simpa only [cellMass, measureReal_def, ENNReal.toReal_inv, ENNReal.toReal_natCast] using h

def cellWeight (S : Set I) (i : Fin n) : ℝ := (n : ℝ) * cellMass S i

theorem cellWeight_mem (S : Set I) (i : Fin n) :
    0 ≤ cellWeight S i ∧ cellWeight S i ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  constructor
  · exact mul_nonneg hn.le (cellMass_nonneg S i)
  · have h := mul_le_mul_of_nonneg_left (cellMass_le_inv S i) hn.le
    simpa [cellWeight, hn.ne'] using h

theorem setIntegral_cell_prod (S T : Set I) (f : Fin n × Fin n → ℝ) :
    (∫ xy in S ×ˢ T, f (cell n xy.1, cell n xy.2) ∂volume.prod volume) =
      ∑ i, ∑ j, cellMass S i * cellMass T j * f (i,j) := by
  let μS : Measure I := volume.restrict S
  let μT : Measure I := volume.restrict T
  have hm := ((cell_measurable n).comp measurable_fst).prodMk
    ((cell_measurable n).comp measurable_snd)
  have hi := integral_map (μ := μS.prod μT) hm.aemeasurable
    (measurable_of_countable f).aestronglyMeasurable
  change (∫ ij, f ij ∂Measure.map (Prod.map (cell n) (cell n)) (μS.prod μT)) = _ at hi
  rw [← Measure.map_prod_map μS μT (cell_measurable n) (cell_measurable n)] at hi
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type] at hi
  rw [← Measure.prod_restrict]
  change (∫ xy : I × I, f (cell n xy.1, cell n xy.2) ∂μS.prod μT) = _
  refine hi.symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← singleton_prod_singleton, measureReal_prod_prod]
  rw [map_measureReal_apply (cell_measurable n) (measurableSet_singleton i),
    map_measureReal_apply (cell_measurable n) (measurableSet_singleton j)]
  simp only [μS, μT,
    measureReal_restrict_apply ((cell_measurable n) (measurableSet_singleton i)),
    measureReal_restrict_apply ((cell_measurable n) (measurableSet_singleton j)),
    smul_eq_mul, cellMass]
  rfl

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
/-- Every interval rectangle obeys the original normalized finite cut bound. -/
theorem rectangle_sub_le (W V : FiniteCochainKernel n G) {θ : ℝ}
    (h : FiniteCochainKernel.CoordinateCutClose W V θ) (g : G) (S T : Set I) :
    |∫ xy in S ×ˢ T, ((ofFinite W).law xy g - (ofFinite V).law xy g)
      ∂volume.prod volume| ≤ θ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  change |∫ xy in S ×ˢ T,
    (W (cell n xy.1) (cell n xy.2) g - V (cell n xy.1) (cell n xy.2) g)
      ∂volume.prod volume| ≤ θ
  rw [setIntegral_cell_prod S T (fun ij => W ij.1 ij.2 g - V ij.1 ij.2 g)]
  have hb := FiniteCutCounting.abs_weighted_sum_le
    (fun i j => W i j g - V i j g) (h g) (cellWeight S) (cellWeight T)
    (cellWeight_mem S) (cellWeight_mem T)
  have heq : (∑ i, ∑ j, cellWeight S i * (W i j g - V i j g) * cellWeight T j) =
      (n : ℝ)^2 * (∑ i, ∑ j, cellMass S i * cellMass T j * (W i j g - V i j g)) := by
    simp only [cellWeight, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heq, abs_mul, abs_of_nonneg (sq_nonneg _)] at hb
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hn)).mp (by
    simpa only [mul_comm ((n : ℝ)^2)] using hb)

/-- Finite coordinate cut closeness gives the same actual labeled cut bound. -/
theorem cutDistance_ofFinite_le (W V : FiniteCochainKernel n G) {θ : ℝ}
    (h : FiniteCochainKernel.CoordinateCutClose W V θ) :
    Cut.distance volume (ofFinite W) (ofFinite V) ≤ θ := by
  apply (Cut.distance_le_iff volume (ofFinite W) (ofFinite V) θ).mpr
  intro g S T _ _
  unfold Cut.rectangleMass
  rw [← integral_sub (Cut.mass_integrable volume (ofFinite W) g).integrableOn
    (Cut.mass_integrable volume (ofFinite V) g).integrableOn]
  exact rectangle_sub_le W V h g S T

/-- The quotient cut distance between the two actual symmetric step kernels. -/
theorem cutSpace_dist_ofFinite_le (W V : FiniteCochainKernel n G)
    (hW : W.Symmetric) (hV : V.Symmetric) {θ : ℝ}
    (h : FiniteCochainKernel.CoordinateCutClose W V θ) :
    dist (Cut.mk volume (ofFinite W) (symmetric_ofFinite W hW))
      (Cut.mk volume (ofFinite V) (symmetric_ofFinite V hV)) ≤ θ := by
  rw [Cut.dist_mk]
  exact (Cut.delta_le_distance volume (ofFinite W) (ofFinite V)).trans
    (cutDistance_ofFinite_le W V h)

end Hypertrees.Manuscript.Graphon.Step
