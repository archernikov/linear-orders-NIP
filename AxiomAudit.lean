module

import NIPOrders
import Solution
import Lean.Util.CollectAxioms

/-! # Dependencies of the seven compared results and the main proof steps -/

#print axioms NIPOrders.unstable_nip_interprets_order
#print axioms NIPOrders.unstable_definable_set_has_order
#print axioms NIPOrders.unstable_quotient_has_order
#print axioms NIPOrders.unstable_quotient_over_imaginaries
#print axioms NIPOrders.unstable_nip_ordered_quotient
#print axioms NIPOrders.unstable_nip_parameter_free_order
#print axioms NIPOrders.unstable_trace_inclusion

#print axioms NIPOrders.interpretation_of_instability
#print axioms NIPOrders.Local.order_on_quotient_over
#print axioms NIPOrders.Local.order_on_quotient
#print axioms NIPOrders.Local.ParamFormula.exists_tuple
#print axioms NIPOrders.Local.order_on_definable_set
#print axioms NIPOrders.DefinableFamily.specialize
#print axioms NIPOrders.Local.Induced.family
#print axioms NIPOrders.Local.Induced.tame
#print axioms NIPOrders.Local.Induced.saturated
#print axioms NIPOrders.Local.translate_family
#print axioms NIPOrders.Local.binary
#print axioms NIPOrders.countablySaturated_omegaPower
#print axioms NIPOrders.Cuts.home_order
#print axioms NIPOrders.Cuts.reduct_theorem
#print axioms NIPOrders.Cuts.Stage.exists_reflecting
#print axioms NIPOrders.Cuts.Stage.Reflecting.large_iff
#print axioms NIPOrders.Cuts.Stage.Reflecting.incomparable
#print axioms NIPOrders.Cuts.Stage.Reflecting.pair
#print axioms NIPOrders.Cuts.unbounded_matching
#print axioms NIPOrders.Cuts.threshold_exists
#print axioms NIPOrders.Cuts.Threshold.strong
#print axioms NIPOrders.Cuts.FreeSigns.extract_tables
#print axioms NIPOrders.Cuts.AllTables.replace
#print axioms NIPOrders.Cuts.Joint.exchange
#print axioms NIPOrders.Cuts.Mutual.rectangle
#print axioms NIPOrders.Cuts.Stage.Reflecting.product_complete
#print axioms NIPOrders.Cuts.Threshold.tight
#print axioms NIPOrders.Cuts.Tight.control
#print axioms NIPOrders.Cuts.Control.upper
#print axioms NIPOrders.Cuts.Frame.edge_order
#print axioms NIPOrders.Cuts.Frame.small_matching
#print axioms NIPOrders.Cuts.Frame.impossible
#print axioms NIPOrders.InterpretsInfiniteLinearOrder.orderedQuotient
#print axioms NIPOrders.unstable_nip_parameterFree

/-! ## The direction theorem and inclusion on a definable rectangle -/

#print axioms NIPOrders.Cuts.Threshold.lower_bound
#print axioms NIPOrders.Cuts.Threshold.first_failure
#print axioms NIPOrders.Cuts.Threshold.independent
#print axioms NIPOrders.Cuts.Stage.Reflecting.orthogonal
#print axioms NIPOrders.Cuts.direction_theorem
#print axioms NIPOrders.Cuts.Frame.neighbourhood
#print axioms NIPOrders.Cuts.Threshold.inclusion
#print axioms NIPOrders.BinaryDirections.positive_iff
#print axioms NIPOrders.directions_on_quotient
#print axioms NIPOrders.directions_on_definable_set
#print axioms NIPOrders.Cuts.Sys.joint_iff
#print axioms NIPOrders.AllPairsFull.to_reduct
#print axioms NIPOrders.BinaryDirections.cuts
#print axioms NIPOrders.trace_inclusion_of_full_pairs
#print axioms NIPOrders.breadth_of_nested_factors

/-! ## Other supporting results -/


#print axioms NIPOrders.LinearQuasiOrderOn.infinite_quotient_of_chain
#print axioms NIPOrders.inc_union_covered_by_five
#print axioms NIPOrders.LocalTypes.positiveAnswers_ncard_le_of_cover
#print axioms NIPOrders.ArrayRequest.exists_elementary_reflecting_array
#print axioms NIPOrders.compatible_iff_heirCondition
#print axioms NIPOrders.combine_heir_requirements
#print axioms NIPOrders.finite_local_count_neighborhood
#print axioms NIPOrders.infinite_count_of_maximal_indDefinable
#print axioms NIPOrders.exists_coheir_agreeing_over_base
#print axioms NIPOrders.coheir_same_answer_on_base_equivalent_instances
#print axioms NIPOrders.exists_type_in_both_closures_of_no_separator
#print axioms NIPOrders.opposite_coheirs_of_nondefinable_trace
#print axioms NIPOrders.productImplication_of_reflection
#print axioms NIPOrders.interleave_rows_columns
#print axioms NIPOrders.conclusion_of_two_directions
#print axioms NIPOrders.exists_rectangle_without_opposite_orientations
#print axioms NIPOrders.omega_infinite_simultaneous_halfGraphs
#print axioms NIPOrders.shatters_of_changes_on_pairs
#print axioms NIPOrders.NIP.not_shatters_definable
#print axioms NIPOrders.finiteProductRamsey_increasing
#print axioms NIPOrders.exists_indiscernible_halfGraph
#print axioms NIPOrders.SuffixSections.exists_section_iff_changes_lt
#print axioms NIPOrders.RunProfiles.Family.raiseMany
#print axioms NIPOrders.StrongShattering.words_eq_of_strongShattering
#print axioms NIPOrders.BinaryWord.mem_of_changes_gt
#print axioms NIPOrders.ProjectionLimits.snapshot_image_colorings
#print axioms NIPOrders.ProjectionLimits.homogeneous_limit
#print axioms NIPOrders.contradiction_of_common_columns
#print axioms NIPOrders.TraceComparison.separation_of_colored_witnesses
#print axioms NIPOrders.TraceComparison.traceInclusion_not_inducedMatching
#print axioms NIPOrders.interpretsInfiniteLinearOrder_of_no_matching_two
#print axioms NIPOrders.parameterFreeOrder_of_interpretsInfiniteLinearOrder

/-! ## All exported declarations of the proof modules

Use Lean's dependency collector for every declaration exported by the
local modules, including results outside the seven theorem proofs. -/

open Lean in
run_cmd do
  let env ← getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut constants : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if m == `Challenge then
      throwError "Challenge must be checked separately"
    if m == `Solution || Name.isPrefixOf `NIPOrders m then
      modules := modules + 1
      for decl in data.constants do
        constants := constants + 1
        for dep in ← collectAxioms decl.name do
          unless permitted.contains dep do
            throwError "unexpected dependency {dep} in {decl.name}"
  logInfo m!"Library audit passed for {modules} modules and {constants} exported declarations."
