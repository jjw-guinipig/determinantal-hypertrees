import Hypertrees.HypertreeMomentModel
import Hypertrees.PGroupMomentReferenceModel

/-! # The actual Cohen--Lenstra limit from the marked cochain theorem

The reference law, its moments, and its fixed-group mass are all proved in
the imported modules. The only random-hypertree input is Proposition C.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Filter

namespace Hypertrees.Hypertree

open PGroupMoment
variable {p : ℕ} [Fact p.Prime]

theorem filled_clLaw_of_marked
    (hmarked : ∀ C : FinitePGroupCode p, MarkedLimit C.isAddPGroup)
    (u : ℕ) (H : FinitePGroupCode p) :
    Tendsto (fun k => (tailProcessLaw u k).prob
      (fun s => Nonempty (FilledPrimary s p ≃+ H.Carrier))) atTop
        (𝓝 (clConstant (p : ℝ) u /
          ((Nat.card H.Carrier : ℝ) ^ u * Nat.card (H.Carrier ≃+ H.Carrier)))) := by
  apply filled_isoProb_limit_of_reference hmarked u (referenceModel p u) ?_ H _
    (referenceModel_isoProb_limit u H)
  intro C
  simpa only [Nat.card_eq_fintype_card] using
    referenceModel_surMoment_limit u C.Carrier C.isAddPGroup

end Hypertrees.Hypertree

#print axioms Hypertrees.Hypertree.filled_clLaw_of_marked
