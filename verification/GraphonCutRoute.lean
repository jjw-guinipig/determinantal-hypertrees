import Hypertrees
import Lean.Util.FoldConsts

/-!
# Verification of the compact-cut/upper-Laplace graphon route

This audit follows both declaration types and proof bodies. The small-character
and far-character estimates must use the actual compact cut quotient, its
lower-semicontinuous entropy rate, and the upper Laplace theorem for the actual
empirical cochain law. The regular-mass limits, exceptional bootstrap,
Proposition C, fixed-cycle moments and both parts of Theorem A must retain
these dependencies. Older finite asymptotic endpoints and the earlier
quantitative-kernel alternative are forbidden in this dependency closure.

Finite combinatorial counting, weak regularity, exact step-kernel identities,
and the route-independent coefficient assembly remain legitimate inputs.
-/

namespace Hypertrees.Manuscript.GraphonCutRouteVerification

open Lean Elab Command

private partial def declarationClosure (env : Environment) (todo : List Name)
    (seen : NameSet := {}) : CommandElabM NameSet := do
  match todo with
  | [] => return seen
  | n :: rest =>
    if seen.contains n then declarationClosure env rest seen else
      let seen := seen.insert n
      match env.find? n with
      | none => throwError m!"Dependency audit cannot resolve declaration {n}"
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
  let massLimit := ``Hypertrees.Manuscript.Graphon.regularMass_tendsto_one_via_cut_laplace
  let weightLimit := ``Hypertrees.Manuscript.Graphon.regularWeight_mass_tendsto_one_via_cut_laplace
  let farWeightLimit := ``Hypertrees.Manuscript.Graphon.regularWeight_far_tendsto_zero_via_cut_laplace
  let finalRoots := [
    ``Hypertrees.Hypertree.propositionC,
    ``Hypertrees.Hypertree.theoremA,
    ``Hypertrees.Hypertree.theoremB,
    ``Hypertrees.Manuscript.fixedCycleMoments,
    ``Hypertrees.Manuscript.theoremAQuotient,
    ``Hypertrees.Manuscript.theoremABoundary,
    ``Hypertrees.Manuscript.corollaryB]
  let forbidden := [
    ``Hypertrees.CochainWeightPolynomial.analyticEnvelope_eventually_le,
    ``Hypertrees.CochainTypes.restrictedPhiExpectation_le,
    ``Hypertrees.CochainWeightPolynomial.farRegularMass_eventually_le,
    ``Hypertrees.CochainWeightPolynomial.farRegularMass_le_finite_types,
    ``Hypertrees.CochainWeightPolynomial.farRegularMass_tendsto_zero,
    ``Hypertrees.CochainWeightPolynomial.smallCharacter_mass_at_radius,
    ``Hypertrees.CochainWeightPolynomial.regularMass_tendsto_one,
    ``Hypertrees.CochainConcentration.regularWeight_mass_tendsto_one,
    ``Hypertrees.CochainConcentration.regularWeight_far_tendsto_zero,
    ``Hypertrees.CochainConcentration.regular_test_limit,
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
  for root in [envelope, far, regular, triangle, massLimit, weightLimit, farWeightLimit] ++ finalRoots do
    let seen ← declarationClosure env [root]
    for n in forbidden do
      if seen.contains n then throwError m!"{root}: forbidden dependency {n}"
    let required := topology ++
      (if root == far || root == farWeightLimit then [] else near) ++
      (if root == envelope then [] else distant) ++
      (if root == massLimit || root == weightLimit || finalRoots.contains root then [regular] else []) ++
      (if root == weightLimit then [massLimit] else []) ++
      (if finalRoots.contains root then [massLimit, weightLimit, farWeightLimit] else [])
    for n in required do
      unless seen.contains n do throwError m!"{root}: missing graphon dependency {n}"
    logInfo m!"{root}: actual compact-cut/Laplace dependencies verified; legacy analytic endpoints and sorryAx absent."
  logInfo "The regular-mass bridges, Proposition C, fixed-cycle moments and Theorem A use the compact-cut/Laplace route."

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
#print axioms Hypertrees.Manuscript.Graphon.regularMass_tendsto_one_via_cut_laplace
#print axioms Hypertrees.Manuscript.Graphon.regularWeight_mass_tendsto_one_via_cut_laplace
#print axioms Hypertrees.Manuscript.Graphon.regularWeight_far_tendsto_zero_via_cut_laplace
#print axioms Hypertrees.Hypertree.propositionC
#print axioms Hypertrees.Hypertree.theoremA
#print axioms Hypertrees.Hypertree.theoremB
#print axioms Hypertrees.Manuscript.fixedCycleMoments
#print axioms Hypertrees.Manuscript.theoremAQuotient
#print axioms Hypertrees.Manuscript.theoremABoundary
#print axioms Hypertrees.Manuscript.corollaryB
