import Hypertrees.Manuscript.GraphonFarMass
import Hypertrees.Manuscript.GraphonRegularityBridge

/-!
# Regular mass through the quantitative measurable-kernel gap

The far-character input is obtained from actual continuum kernel integrals
and finite profile counting. The small-character envelope is the existing
finite estimate. This is an unconditional alternative proof of the regular
mass estimate; it does not assert a compact cut quotient or an upper LDP.
-/

open Filter
open scoped Classical Topology

noncomputable section

namespace Hypertrees.Manuscript.Graphon

open CochainWeightPolynomial

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The regular-mass estimate using the new measurable-kernel far bound and
the proved finite small-character envelope. The constant is uniform in `ρ`. -/
theorem regular_mass_fourth_via_kernel_gap {p : ℕ} [Fact p.Prime] [DecidableEq G]
    (hG : IsAddPGroup p G) (hq : 2 ≤ Fintype.card G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/8 → ∀ᶠ n : ℕ in atTop,
      |regularMass p ρ n G - 1| ≤ C / ((n : ℝ)+1)^4 := by
  apply QuantitativeEstimates.regular_mass_fourth_of_envelope_and_far hq
  · intro δ hδ
    exact analyticEnvelope_eventually_le analyticRadius_pos.le analyticRadius_small hδ
  · intro ρ hρ _
    refine ⟨GraphonFarMass.gap G (analyticRadius G) ρ / 32,
      div_pos (GraphonFarMass.gap_pos analyticRadius_pos hρ) (by norm_num), ?_⟩
    simpa only [neg_div] using
      GraphonFarMass.farRegularMass_eventually_le hG hρ analyticRadius_pos

/-- The same proof for the manuscript's triangle-distribution regularity,
using the proved support/triangle regularity sandwich. -/
theorem triangle_regular_mass_fourth_via_kernel_gap
    {p : ℕ} [Fact p.Prime] [DecidableEq G]
    (hG : IsAddPGroup p G) (hq : 2 ≤ Fintype.card G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/4 → ∀ᶠ n : ℕ in atTop,
      |triangleRegularMass p ρ n G - 1| ≤ C / ((n : ℝ)+1)^4 :=
  triangle_regular_mass_fourth_of_regular_mass p
    (regular_mass_fourth_via_kernel_gap hG hq)

end Hypertrees.Manuscript.Graphon
