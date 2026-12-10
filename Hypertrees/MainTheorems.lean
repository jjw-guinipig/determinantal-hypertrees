import Hypertrees.PositiveSmallSupport
import Hypertrees.MarkedLimitFromSparse
import Hypertrees.MainLawArbitraryTarget
import Hypertrees.MomentTightness

open scoped BigOperators Classical Topology
open Filter
noncomputable section

namespace Hypertrees.Hypertree

open PGroupMoment
variable {p : ℕ} [Fact p.Prime]

/-- Earlier manuscript, Proposition C. Continuous tests of the empirical marked law converge for every finite
abelian p-group at an odd prime. -/
theorem propositionC (hp : Odd p) {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : IsAddPGroup p G) : MarkedLimit hG := by
  apply markedLimit_of_smallSupport hG
  intro k _
  apply SupportPlacement.positiveSmallMass_tendsto
  simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using hp.pow (n := k)

/-- Earlier manuscript, Theorem A (uniform missing faces, fair orientations). The u-filled primary homology has the Cohen–Lenstra u-law. -/
theorem theoremA (hp : Odd p) (u : ℕ) (H : Type*) [AddCommGroup H] [Fintype H]
    (hH : IsAddPGroup p H) :
    Tendsto (fun k => (tailProcessLaw u k).prob
      (fun s => Nonempty (FilledPrimary s p ≃+ H))) atTop
        (𝓝 (clConstant (p : ℝ) u / ((Nat.card H : ℝ)^u * Nat.card (H ≃+ H)))) :=
  filled_clLaw_arbitrary_of_marked (fun C => propositionC hp C.isAddPGroup) u H hH

/-- Earlier manuscript, Theorem B (uniform missing faces, fair orientations). The expected conditional joint total-variation distance tends to zero. -/
theorem theoremB (hp : Odd p) (u : ℕ) :
    Tendsto (tailJointPrimaryTV p u) atTop (𝓝 0) :=
  joint_primary_tv_limit_of_marked (fun C => propositionC hp C.isAddPGroup) u

end Hypertrees.Hypertree
