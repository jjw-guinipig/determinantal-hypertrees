import Hypertrees.Manuscript.GraphonRegularMass
import Lean.Util.FoldConsts

/-!
# Verification of the quantitative measurable-kernel route

The examples check the explicit Gaussian far-character estimate. The command
below inspects the actual transitive declaration dependencies, including
proof terms: the new far and regular mass estimates use the continuum
residual and smoothed-entropy inequalities and do not reuse the old finite
far-mass or defect-gap endpoints. The regular-mass route explicitly retains
the existing finite small-character analytic envelope.

This audit does not claim a formal compact cut quotient or an empirical LDP.
-/

open Filter
open scoped Classical Topology

namespace Hypertrees.Manuscript.GraphonRouteVerification

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {p : ℕ} [Fact p.Prime]

example {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    0 < GraphonFarMass.gap G η ρ / 32 :=
  div_pos (GraphonFarMass.gap_pos hη hρ) (by norm_num)

example (hG : IsAddPGroup p G) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop,
      CochainWeightPolynomial.farRegularMass p ρ η n G ≤
        Real.exp (-(η^4 * (RegularTraceGap.characterGap G)^2 * ρ^2 /
          (73728 * (Fintype.card G : ℝ))) * ((n : ℝ) + 1)^2) := by
  have hid : GraphonFarMass.gap G η ρ / 32 =
      η^4 * (RegularTraceGap.characterGap G)^2 * ρ^2 /
        (73728 * (Fintype.card G : ℝ)) := by
    unfold GraphonFarMass.gap
    field_simp
    ring
  simpa only [neg_div, hid] using
    GraphonFarMass.farRegularMass_eventually_le hG hρ hη

open Lean Elab Command

private partial def declarationClosure (env : Environment) (todo : List Name)
    (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then declarationClosure env rest seen else
      let seen := seen.insert n
      match env.find? n with
      | none => declarationClosure env rest seen
      | some ci =>
        let deps := ci.type.getUsedConstants
        let deps := match ci.value? (allowOpaque := true) with
          | some e => deps ++ e.getUsedConstants
          | none => deps
        declarationClosure env (deps.toList ++ rest) seen

run_cmd do
  let env ← getEnv
  let far := ``Hypertrees.Manuscript.GraphonFarMass.farRegularMass_eventually_le
  let regular := ``Hypertrees.Manuscript.Graphon.regular_mass_fourth_via_kernel_gap
  let triangle := ``Hypertrees.Manuscript.Graphon.triangle_regular_mass_fourth_via_kernel_gap
  let forbidden := [
    ``Hypertrees.CochainWeightPolynomial.farRegularMass_eventually_le,
    ``Hypertrees.CochainWeightPolynomial.farRegularMass_le_finite_types,
    ``Hypertrees.FiniteCochainKernel.regular_averagedKernel_defect_gap,
    ``Hypertrees.FiniteCochainKernel.averagedKernel_defect_gap,
    ``Hypertrees.FiniteCochainKernel.regularDefectGap,
    ``Hypertrees.QuantitativeEstimates.regular_mass_fourth,
    ``sorryAx]
  let required := [
    ``Hypertrees.Manuscript.Graphon.residualEnergy_ge_of_cubicTrace,
    ``Hypertrees.Manuscript.Graphon.smoothedEntropy_ge_residual,
    far]
  for root in [far, regular, triangle] do
    let seen := declarationClosure env [root]
    for n in forbidden do
      if seen.contains n then throwError m!"{root}: forbidden dependency {n}"
    for n in required do
      unless seen.contains n do throwError m!"{root}: missing continuum dependency {n}"
    if root != far then
      unless seen.contains
          ``Hypertrees.CochainWeightPolynomial.analyticEnvelope_eventually_le do
        throwError m!"{root}: expected existing finite small-character envelope is absent"
    logInfo m!"{root}: continuum residual and smoothing dependencies verified; old finite defect/far/regular endpoints and sorryAx absent."
  logInfo "Both regular-mass estimates explicitly reuse the existing finite small-character analytic envelope."

end Hypertrees.Manuscript.GraphonRouteVerification

#print axioms Hypertrees.Manuscript.GraphonFarMass.farRegularMass_eventually_le
#print axioms Hypertrees.Manuscript.GraphonFarMass.farRegularMass_tendsto_zero
#print axioms Hypertrees.Manuscript.Graphon.regular_mass_fourth_via_kernel_gap
#print axioms Hypertrees.Manuscript.Graphon.triangle_regular_mass_fourth_via_kernel_gap
#print axioms Hypertrees.QuantitativeEstimates.regular_mass_fourth_of_envelope_and_far
#print axioms Hypertrees.Manuscript.triangleRegular_iff_maximal_subgroups
#print axioms Hypertrees.Manuscript.triangleRegularMass_sandwich
#print axioms Hypertrees.Manuscript.triangle_regular_mass_fourth_of_regular_mass
