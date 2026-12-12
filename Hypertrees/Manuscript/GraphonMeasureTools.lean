import Hypertrees.Manuscript.GraphonConvolution
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory
open scoped Classical ENNReal BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript.Graphon

/-- Integrating over the fibers of a finite measurable partition recovers
the original integral. -/
theorem sum_integral_fibers {A B : Type*} [MeasurableSpace A] [Fintype B]
    (μ : Measure A) (b : A → B) (hb : ∀ i, MeasurableSet {x | b x = i})
    (f : A → ℝ) (hf : Integrable f μ) :
    (∑ i : B, ∫ x in {x | b x = i}, f x ∂μ) = ∫ x, f x ∂μ := by
  let F : B → A → ℝ := fun i => Set.indicator {x | b x = i} f
  have hF (i : B) : Integrable (F i) μ := hf.indicator (hb i)
  calc
    _ = ∑ i : B, ∫ x, F i x ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      exact (integral_indicator (hb i)).symm
    _ = ∫ x, ∑ i : B, F i x ∂μ :=
      (integral_finsetSum Finset.univ (fun i _ => hF i)).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by simp [F, Set.indicator_apply]

/-- The same exact partition identity restricted to a finite set of fibers. -/
theorem sum_integral_fibers_finset {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure A) (b : A → B) (hb : Measurable b) (s : Finset B)
    (f : A → ℝ) (hf : Integrable f μ) :
    (∑ i ∈ s, ∫ x in {x | b x = i}, f x ∂μ) =
      ∫ x in {x | b x ∈ s}, f x ∂μ := by
  let F : B → A → ℝ := fun i => Set.indicator {x | b x = i} f
  have hcell (i : B) : MeasurableSet {x | b x = i} := hb (measurableSet_singleton i)
  have hF (i : B) : Integrable (F i) μ := hf.indicator (hcell i)
  have hS : MeasurableSet {x | b x ∈ s} := hb s.measurableSet
  calc
    _ = ∑ i ∈ s, ∫ x, F i x ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      exact (integral_indicator (hcell i)).symm
    _ = ∫ x, ∑ i ∈ s, F i x ∂μ :=
      (integral_finsetSum s (fun i _ => hF i)).symm
    _ = ∫ x, Set.indicator {x | b x ∈ s} f x ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by simp [F, Set.indicator_apply]
    _ = _ := integral_indicator hS

end Hypertrees.Manuscript.Graphon
