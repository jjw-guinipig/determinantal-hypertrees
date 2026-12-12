import Hypertrees.Manuscript.GraphonCutRegularMass
import Hypertrees.Manuscript.GraphonRegularMass
import Lean.Util.FoldConsts

/-!
# Verification of the compact-cut/upper-Laplace graphon route

This audit follows both declaration types and proof bodies. The small-character
and far-character estimates must use the actual compact cut quotient, its
lower-semicontinuous entropy rate, and the upper Laplace theorem for the actual
empirical cochain law. The final regular-mass estimates must use both of these
new analytic estimates. Older finite asymptotic endpoints and the earlier
quantitative-kernel alternative are forbidden in this dependency closure.

Finite combinatorial counting, weak regularity, exact step-kernel identities,
and the route-independent coefficient assembly remain legitimate inputs.
-/

namespace Hypertrees.Manuscript.GraphonCutRouteVerification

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
  let envelope := ``Hypertrees.Manuscript.GraphonCutAnalyticEnvelope.analyticEnvelope_eventually_le
  let far := ``Hypertrees.Manuscript.GraphonCutFarMass.farRegularMass_eventually_le
  let regular := ``Hypertrees.Manuscript.Graphon.regular_mass_fourth_via_cut_laplace
  let triangle := ``Hypertrees.Manuscript.Graphon.triangle_regular_mass_fourth_via_cut_laplace
  let forbidden := [
    ``Hypertrees.CochainWeightPolynomial.analyticEnvelope_eventually_le,
    ``Hypertrees.CochainTypes.restrictedPhiExpectation_le,
    ``Hypertrees.CochainWeightPolynomial.farRegularMass_eventually_le,
    ``Hypertrees.CochainWeightPolynomial.farRegularMass_le_finite_types,
    ``Hypertrees.FiniteCochainKernel.regular_averagedKernel_defect_gap,
    ``Hypertrees.FiniteCochainKernel.averagedKernel_defect_gap,
    ``Hypertrees.FiniteCochainKernel.regularDefectGap,
    ``Hypertrees.QuantitativeEstimates.regular_mass_fourth,
    ``Hypertrees.Manuscript.GraphonFarMass.farRegularMass_eventually_le,
    ``Hypertrees.Manuscript.Graphon.regular_mass_fourth_via_kernel_gap,
    ``Hypertrees.Manuscript.Graphon.triangle_regular_mass_fourth_via_kernel_gap,
    ``sorryAx]
  let topology := [
    ``Hypertrees.Manuscript.Graphon.Cut.spaceCompact,
    ``Hypertrees.Manuscript.Graphon.lowerSemicontinuous_rateQ,
    ``Hypertrees.Manuscript.Graphon.empirical_laplace_upper]
  let near := [
    ``Hypertrees.Manuscript.Graphon.analyticFunctional_le_rate_of_small_norm,
    ``Hypertrees.Manuscript.Graphon.continuous_phiQ,
    envelope]
  let distant := [
    ``Hypertrees.Manuscript.Graphon.residualEnergy_ge_of_cubicTrace,
    ``Hypertrees.Manuscript.Graphon.smoothedEntropy_ge_residual,
    ``Hypertrees.Manuscript.Graphon.continuous_smoothedLogQ,
    far]
  for root in [envelope, far, regular, triangle] do
    let seen := declarationClosure env [root]
    for n in forbidden do
      if seen.contains n then throwError m!"{root}: forbidden dependency {n}"
    let required := topology ++
      (if root == far then [] else near) ++
      (if root == envelope then [] else distant)
    for n in required do
      unless seen.contains n do throwError m!"{root}: missing graphon dependency {n}"
    logInfo m!"{root}: actual compact-cut/Laplace dependencies verified; legacy analytic endpoints and sorryAx absent."
  logInfo "Both regular-mass endpoints use the new continuum small-character and far-character estimates."

end Hypertrees.Manuscript.GraphonCutRouteVerification

#print axioms Hypertrees.Manuscript.Graphon.Cut.spaceCompact
#print axioms Hypertrees.Manuscript.Graphon.lowerSemicontinuous_rateQ
#print axioms Hypertrees.Manuscript.Graphon.empirical_laplace_upper
#print axioms Hypertrees.Manuscript.Graphon.empirical_closed_upper
#print axioms Hypertrees.Manuscript.Graphon.continuous_omegaQ
#print axioms Hypertrees.Manuscript.Graphon.continuous_phiQ
#print axioms Hypertrees.Manuscript.Graphon.continuous_cubicTraceQ
#print axioms Hypertrees.Manuscript.Graphon.continuous_smoothedLogQ
#print axioms Hypertrees.Manuscript.GraphonCutAnalyticEnvelope.analyticEnvelope_eventually_le
#print axioms Hypertrees.Manuscript.GraphonCutFarMass.farRegularMass_eventually_le
#print axioms Hypertrees.Manuscript.Graphon.regular_mass_fourth_via_cut_laplace
#print axioms Hypertrees.Manuscript.Graphon.triangle_regular_mass_fourth_via_cut_laplace
