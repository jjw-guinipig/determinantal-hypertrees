import Hypertrees.Manuscript.GraphonCutAnalyticEnvelope
import Hypertrees.Manuscript.GraphonCutFarMass
import Hypertrees.Manuscript.GraphonRegularityBridge

/-!
# The regular-mass conclusion through the compact cut graphon route

Both analytic inputs are obtained from the upper Laplace theorem on the
actual compact quotient of measurable symmetric probability kernels.
The small-character input uses the continuous integral functional `phiQ`;
the far-character input uses a continuous smoothing of the logarithmic
weight and the continuum residual gap. The final coefficient estimate is
the route-independent quantitative assembly.
-/

open Filter
open scoped Classical Topology

noncomputable section

namespace Hypertrees.Manuscript.Graphon

open CochainWeightPolynomial

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The quantitative regular-mass estimate through the original
compact-cut/upper-Laplace graphon route. The constant is uniform in `ρ`. -/
theorem regular_mass_fourth_via_cut_laplace {p : ℕ} [Fact p.Prime] [DecidableEq G]
    (hG : IsAddPGroup p G) (hq : 2 ≤ Fintype.card G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/8 → ∀ᶠ n : ℕ in atTop,
      |regularMass p ρ n G - 1| ≤ C / ((n : ℝ)+1)^4 := by
  apply QuantitativeEstimates.regular_mass_fourth_of_envelope_and_far hq
  · intro δ hδ
    exact GraphonCutAnalyticEnvelope.analyticEnvelope_at_radius_eventually_le hδ
  · intro ρ hρ _
    refine ⟨GraphonCutFarMass.gap G (analyticRadius G) ρ / 64,
      div_pos (GraphonCutFarMass.gap_pos analyticRadius_pos hρ) (by norm_num), ?_⟩
    simpa only [neg_div] using
      GraphonCutFarMass.farRegularMass_eventually_le hG hρ analyticRadius_pos

/-- The same unconditional conclusion for the manuscript's literal
triangle-distribution regularity, using the proved regularity sandwich. -/
theorem triangle_regular_mass_fourth_via_cut_laplace
    {p : ℕ} [Fact p.Prime] [DecidableEq G]
    (hG : IsAddPGroup p G) (hq : 2 ≤ Fintype.card G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/4 → ∀ᶠ n : ℕ in atTop,
      |triangleRegularMass p ρ n G - 1| ≤ C / ((n : ℝ)+1)^4 :=
  triangle_regular_mass_fourth_of_regular_mass p
    (regular_mass_fourth_via_cut_laplace hG hq)

end Hypertrees.Manuscript.Graphon
