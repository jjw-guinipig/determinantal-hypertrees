import Hypertrees.Manuscript.GraphonStepDensity
import Hypertrees.Manuscript.GraphonMeasureTools

/-!
# Equal-grid averaging contracts the coordinate cut distance

Finite rectangle sums of conditional grid averages are exactly the original
kernel integrals over unions of grid cells. This identifies the normalization
and gives cut contraction with constant one.
-/

open MeasureTheory Set
open scoped Classical ENNReal BigOperators unitInterval

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript.Graphon.Step

variable {n : ℕ} [NeZero n]

theorem sum_cell_integrals_eq (S T : Finset (Fin n))
    (f : I × I → ℝ) (hf : Integrable f (volume.prod volume)) :
    (∑ i ∈ S, ∑ j ∈ T, ∫ xy in cellSet n i ×ˢ cellSet n j, f xy ∂volume.prod volume) =
      ∫ xy in {x | cell n x ∈ S} ×ˢ {y | cell n y ∈ T}, f xy ∂volume.prod volume := by
  let b : I × I → Fin n × Fin n := fun xy => (cell n xy.1, cell n xy.2)
  have hb : Measurable b := ((cell_measurable n).comp measurable_fst).prodMk
    ((cell_measurable n).comp measurable_snd)
  have h := sum_integral_fibers_finset (volume.prod volume) b hb (S.product T) f hf
  have hfiber (ij : Fin n × Fin n) : {xy | b xy = ij} = cellSet n ij.1 ×ˢ cellSet n ij.2 := by
    ext xy
    simp [b, cellSet, Prod.ext_iff]
  have hsel : {xy | b xy ∈ S.product T} =
      {x | cell n x ∈ S} ×ˢ {y | cell n y ∈ T} := by
    ext xy
    simp [b]
  simp only [hfiber, hsel] at h
  calc
    _ = ∑ ij ∈ S.product T, ∫ xy in cellSet n ij.1 ×ˢ cellSet n ij.2, f xy ∂volume.prod volume :=
      (Finset.sum_product S T (fun ij => ∫ xy in cellSet n ij.1 ×ˢ cellSet n ij.2, f xy ∂volume.prod volume)).symm
    _ = _ := h

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Conditional grid averaging preserves every coordinate rectangle bound. -/
theorem gridKernel_coordinateCutClose (U V : Kernel I G) :
    FiniteCochainKernel.CoordinateCutClose (gridKernel n U) (gridKernel n V)
      (Cut.distance volume U V) := by
  intro g S T
  have hU (s : Set (I × I)) : IntegrableOn (fun xy => U.law xy g) s (volume.prod volume) :=
    (Cut.mass_integrable volume U g).integrableOn
  have hV (s : Set (I × I)) : IntegrableOn (fun xy => V.law xy g) s (volume.prod volume) :=
    (Cut.mass_integrable volume V g).integrableOn
  have heq : (∑ i ∈ S, ∑ j ∈ T, (gridKernel n U i j g - gridKernel n V i j g)) =
      (n : ℝ)^2 *
        (Cut.rectangleMass volume U g {x | cell n x ∈ S} {y | cell n y ∈ T} -
          Cut.rectangleMass volume V g {x | cell n x ∈ S} {y | cell n y ∈ T}) := by
    simp_rw [gridKernel_apply, ← mul_sub, ← integral_sub (hU _) (hV _)]
    simp only [← Finset.mul_sum]
    have hsum := sum_cell_integrals_eq S T (fun xy => U.law xy g - V.law xy g)
      ((Cut.mass_integrable volume U g).sub (Cut.mass_integrable volume V g))
    rw [hsum]
    unfold Cut.rectangleMass
    rw [integral_sub (hU _) (hV _)]
  rw [heq, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hS : MeasurableSet {x | cell n x ∈ S} := (cell_measurable n) S.measurableSet
  have hT : MeasurableSet {y | cell n y ∈ T} := (cell_measurable n) T.measurableSet
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left
    (Cut.rectangleMass_sub_le_distance volume U V g hS hT) (sq_nonneg (n : ℝ))

end Hypertrees.Manuscript.Graphon.Step
