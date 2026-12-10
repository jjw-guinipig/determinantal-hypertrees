import Hypertrees
import Lean.Util.CollectAxioms

/-!
This command audits every declaration in this project's namespace, including
generated and private declarations. It fails on any axiom other than the
three standard Lean foundations listed below. In particular, `sorryAx`,
custom mathematical axioms and unchecked native evaluation are rejected.
-/

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for (name, info) in (← getEnv).constants.toList do
    if name.toString.splitOn "." |>.contains "Hypertrees" then
      declarations := declarations + 1
      match info with
      | .axiomInfo _ => throwError "Project axiom is not allowed: {name}"
      | .thmInfo _ => theorems := theorems + 1
      | _ => pure ()
      let deps ← Lean.collectAxioms name
      for dep in deps do
        unless allowed.contains dep do
          throwError "Unapproved axiom {dep} in the dependency closure of {name}"
  logInfo m!"AUDIT PASS: {declarations} project declarations, including {theorems} theorem declarations."
  logInfo "All axiom dependencies are contained in {propext, Classical.choice, Quot.sound}."
  logInfo "No sorryAx, new project axiom, or native-decision trust axiom."

#print axioms Hypertrees.SupportPlacement.positiveSmallMass_tendsto
#print axioms Hypertrees.Hypertree.propositionC
#print axioms Hypertrees.Hypertree.theoremA
#print axioms Hypertrees.Hypertree.theoremB

#print axioms Hypertrees.Manuscript.theoremA_zero
#print axioms Hypertrees.Manuscript.killingMoment_empty
#print axioms Hypertrees.Manuscript.classMass_decoupling
#print axioms Hypertrees.Manuscript.boundaryTV_decoupling
#print axioms Hypertrees.Manuscript.quotientMoment_eq_killing
#print axioms Hypertrees.Manuscript.quotientLaw_of_moments
#print axioms Hypertrees.Manuscript.collision_probability
#print axioms Hypertrees.Manuscript.collision_excess
#print axioms Hypertrees.Manuscript.private_vertex_failure_le
#print axioms Hypertrees.Manuscript.ranks_of_private_vertices
#print axioms Hypertrees.Manuscript.diffuse_of_difference_rank
#print axioms Hypertrees.Manuscript.hermitian_projection_of_fixed_point
#print axioms Hypertrees.Manuscript.unordered_forest_charge
#print axioms Hypertrees.Manuscript.scalar_rank_gap
#print axioms Hypertrees.Manuscript.independent_reduction
#print axioms Hypertrees.Manuscript.smallSupportEstimate
#print axioms Hypertrees.Manuscript.frozen_pattern_bound
#print axioms Hypertrees.Manuscript.injection_mean_error
#print axioms Hypertrees.Manuscript.injective_pattern_bound
#print axioms Hypertrees.Manuscript.integerEvaluation_surjective
#print axioms Hypertrees.Manuscript.nontrivial_evaluation_character
#print axioms Hypertrees.Manuscript.killingMoment_eq_descent_sum
#print axioms Hypertrees.Manuscript.killingMoment_fourier
#print axioms Hypertrees.Manuscript.cycle_character_product
#print axioms Hypertrees.Manuscript.killingMoment_limit_of_cancellation
#print axioms Hypertrees.Manuscript.injective_character_product_bound
#print axioms Hypertrees.Manuscript.tree_face_probability
#print axioms Hypertrees.Manuscript.weightedDraw_restriction
#print axioms Hypertrees.Manuscript.weighted_asymptotically_independent
#print axioms Hypertrees.Manuscript.proposal_le_inclusion
#print axioms Hypertrees.Manuscript.weighted_rank_limits
#print axioms Hypertrees.Manuscript.corollaryB_of_theoremA
#print axioms Hypertrees.Manuscript.corollaryB_zero
#print axioms Hypertrees.Manuscript.quotient_rank_of_difference_rank
#print axioms Hypertrees.Manuscript.collisionAtTree_eq_killed
#print axioms Hypertrees.Manuscript.independent_quotientMoment
#print axioms Hypertrees.Manuscript.quotientLaw_of_full_rank_pattern_estimate
#print axioms Hypertrees.Manuscript.boundaryLaw_of_collision_limits

#print axioms Hypertrees.Manuscript.ordered_weight_relabel
#print axioms Hypertrees.Manuscript.fourierMass_eq_placementAverage
#print axioms Hypertrees.Manuscript.fixedCycleMoments
#print axioms Hypertrees.Manuscript.uniform_face_limit
#print axioms Hypertrees.Manuscript.uniform_difference_limit
#print axioms Hypertrees.Manuscript.scalar_pattern_limit
#print axioms Hypertrees.Manuscript.scalar_moment_of_quotientLaw
#print axioms Hypertrees.Manuscript.collision_limit_of_uniformity
#print axioms Hypertrees.Manuscript.theoremAQuotient
#print axioms Hypertrees.Manuscript.theoremABoundary
#print axioms Hypertrees.Manuscript.corollaryB
#print axioms Hypertrees.Manuscript.uniformMissing_statistics
