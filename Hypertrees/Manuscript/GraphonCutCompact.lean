import Hypertrees.Manuscript.GraphonStepCanonical
import Hypertrees.Manuscript.GraphonStepDensity
import Hypertrees.DensePhiLaplace
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Compactness of the actual graphon cut quotient

Equal-grid conditional averages are dense in labeled cut distance. Finite
weak regularity then approximates them by a uniformly bounded block family,
which is contained, after an actual interval relabeling, in a compact family
of threshold-step kernels. This proves total boundedness. The separately
proved realization/completeness theorem supplies compactness of the actual
quotient, rather than of an adjoined completion.
-/

open MeasureTheory Set Filter
open scoped Classical ENNReal BigOperators unitInterval Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Hypertrees.Manuscript.Graphon.Cut

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem exists_compact_approximation {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (Space (G := G) (volume : Measure I)), IsCompact K ∧
      ∀ x : Space (G := G) (volume : Measure I), ∃ y ∈ K, dist x y < ε := by
  let θ := ε/3
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨m,hm'⟩ := exists_nat_gt (1/θ^2)
  have hm : 1 < (m : ℝ)*θ^2 := (div_lt_iff₀ (sq_pos_of_pos hθ)).mp hm'
  let : NeZero (4^m) := ⟨pow_ne_zero _ (by norm_num)⟩
  refine ⟨Set.range (@StepCompact.toSpace G _ _ (4^m)),
    StepCompact.isCompact_range (4^m), ?_⟩
  intro x
  obtain ⟨U,rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨k,hgrid⟩ := Step.exists_grid_cut_le U.val hθ
  let W := Step.gridKernel (k+1) U.val
  have hW : W.Symmetric := Step.gridKernel_symmetric U.val U.property
  obtain ⟨b,hb⟩ := FiniteCochainKernel.exists_cut_close_fixed_partition W hθ hm
  let V : FiniteCochainKernel (k+1) G := FiniteWeakRegularity.averagedKernel b W
  have hV : FiniteCochainKernel.Symmetric V := FiniteWeakRegularity.averagedKernel_symmetric b W hW
  let y := mk volume (Step.ofFinite V) (Step.symmetric_ofFinite V hV)
  refine ⟨y, StepCompact.averaged_mem_range b W hW, ?_⟩
  have h₁ : dist (SeparationQuotient.mk U)
      (mk volume (Step.ofFinite W) (Step.symmetric_ofFinite W hW)) ≤ θ :=
    (delta_le_distance volume U.val (Step.ofFinite W)).trans hgrid
  have h₂ : dist (mk volume (Step.ofFinite W) (Step.symmetric_ofFinite W hW)) y ≤ θ :=
    Step.cutSpace_dist_ofFinite_le W V hW hV hb
  have htriangle := dist_triangle (SeparationQuotient.mk U)
    (mk volume (Step.ofFinite W) (Step.symmetric_ofFinite W hW)) y
  dsimp [θ] at h₁ h₂
  linarith

theorem space_totallyBounded :
    TotallyBounded (Set.univ : Set (Space (G := G) (volume : Measure I))) := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨K,hK,happrox⟩ := exists_compact_approximation (G := G) (half_pos hε)
  obtain ⟨t,ht,hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε/2) (half_pos hε)
  refine ⟨t,ht,?_⟩
  intro x _
  obtain ⟨y,hy,hxy⟩ := happrox x
  obtain ⟨z,hz,hyz⟩ := Set.mem_iUnion₂.mp (hcover hy)
  apply Set.mem_iUnion₂.mpr
  refine ⟨z,hz,?_⟩
  have hdist : dist y z < ε/2 := hyz
  exact (dist_triangle x y z).trans_lt (by linarith)

/-- The finite-color, normalized, orientation-symmetric graphon cut quotient
on the unit interval is compact. -/
instance spaceCompact : CompactSpace (Space (G := G) (volume : Measure I)) where
  isCompact_univ := space_totallyBounded.isCompact_of_isClosed isClosed_univ

end Hypertrees.Manuscript.Graphon.Cut
