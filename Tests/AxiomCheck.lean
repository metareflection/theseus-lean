import Lean
import Theseus

open Lean Elab Command

/-- Allowed standard Lean foundational axioms only (zero `sorryAx`, zero custom axioms). -/
private def allowedFoundationalAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

private def theoremsToAudit : List Name := [
  -- Core microkernel
  ``Theseus.Vessel.active_satisfies_root,
  ``Theseus.Vessel.evolve_monotone,
  ``Theseus.Vessel.installChecked_preserves_session,
  ``Theseus.Vessel.evolve_preserves_session,
  ``Theseus.Vessel.rollback_preserves_root_and_session,
  ``Theseus.Vessel.rollback_after_commit,

  -- Step 1: Resource Allocator
  ``Theseus.Examples.Allocator.greedy_satisfies_p1,
  ``Theseus.Examples.Allocator.greedy_fails_p2,
  ``Theseus.Examples.Allocator.zeros_satisfies_p0,
  ``Theseus.Examples.Allocator.zeros_fails_p1,
  ``Theseus.Examples.Allocator.hybrid_passes_shadow,
  ``Theseus.Examples.Allocator.hybrid_violates_p0,
  ``Theseus.Examples.Allocator.equalShare_satisfies_p0,
  ``Theseus.Examples.Allocator.equalShare_fails_p1,
  ``Theseus.Examples.Allocator.waterFill_satisfies_p2,
  ``Theseus.Examples.Allocator.waterFill_satisfies_p1,
  ``Theseus.Examples.Allocator.no_p1_strengthens_p2,

  -- Step 2: Non-Interference & Reflective Non-Interference
  ``Theseus.Examples.NonInterference.completeRec_satisfies_p2,
  ``Theseus.Examples.NonInterference.completeAccum_satisfies_p2,
  ``Theseus.Examples.NonInterference.denyAll_satisfies_p0,
  ``Theseus.Examples.NonInterference.secretLockdown_violates_p0,
  ``Theseus.Examples.NonInterference.boundedScan_violates_p0,
  ``Theseus.Examples.NonInterference.firstMatch_satisfies_p1,
  ``Theseus.Examples.NonInterference.firstMatch_fails_p2,
  ``Theseus.Examples.NonInterference.reflective_trace_ni,
  ``Theseus.Examples.NonInterference.per_gen_ni_insufficient,
  ``Theseus.Examples.NonInterference.secret_gate_insufficient,
  ``Theseus.Examples.NonInterference.open_reflective_trace_ni,
  ``Theseus.Examples.NonInterference.spec_implies_ni_deterministic,
  ``Theseus.Examples.NonInterference.realizable_tight_spec_is_maximal,
  ``Theseus.Examples.NonInterference.ratchet_closes_evolution_channel,
  ``Theseus.Examples.NonInterference.p2_ratchet_immune,
  ``Theseus.Examples.NonInterference.p1_has_latitude,
  ``Theseus.Examples.NonInterference.meta_trigger_leak,

  -- Step 3: Observational Maximality & Cost-Aware Ratcheting
  ``Theseus.Examples.Observational.coarsening_preserves_trace_ni,
  ``Theseus.Examples.Observational.obs_ratchet_immunity,
  ``Theseus.Examples.Observational.obs_maximality,
  ``Theseus.Examples.Observational.value_p2_fails_cost_ni,
  ``Theseus.Examples.Observational.pad8Rec_satisfies_p2_cost_ni,
  ``Theseus.Examples.Observational.pad12Rec_satisfies_p2_cost_ni,
  ``Theseus.Examples.Observational.pad8Rec_satisfies_p3,
  ``Theseus.Examples.Observational.pad8Accum_satisfies_p3,
  ``Theseus.Examples.Observational.pad12Rec_fails_p3,
  ``Theseus.Examples.Observational.unpaddedCost_fails_p2_cost_ni,
  ``Theseus.Examples.Observational.no_p2_cost_strengthens_p3,
  ``Theseus.Examples.Observational.enrichment_reopens_evolution_channel,
  ``Theseus.Examples.Observational.enrichment_breaks_maximality_and_p3_restores_it,
  ``Theseus.Examples.Observational.runBoundedCostQuery_rejects_nine,

  -- Direct Vessel immunity & Reflective Contextual Equivalence
  ``Theseus.Examples.ReflectiveContext.tryEvolve_monotone,
  ``Theseus.Examples.ReflectiveContext.tryEvolve_preserves_anchor,
  ``Theseus.Examples.ReflectiveContext.tryEvolve_preserves_session,
  ``Theseus.Examples.ReflectiveContext.vessel_obs_ratchet_immunity,
  ``Theseus.Examples.ReflectiveContext.vessel_p2_value_immune,
  ``Theseus.Examples.ReflectiveContext.vessel_p3_cost_immune,
  ``Theseus.Examples.ReflectiveContext.query_only_cannot_distinguish_spec,
  ``Theseus.Examples.ReflectiveContext.value_observer_with_proposals_cannot_distinguish_spec,
  ``Theseus.Examples.ReflectiveContext.proposal_context_distinguishes_spec_even_hidden,
  ``Theseus.Examples.ReflectiveContext.p3_impl_refactor_fully_contextually_equiv,
  ``Theseus.Examples.ReflectiveContext.rollback_restores_p2_contextual_class,
  ``Theseus.Examples.ReflectiveContext.visible_admission_separates_specs_preserves_impl_refactor,
  ``Theseus.Examples.ReflectiveContext.len_le_one_cannot_distinguish_spec,
  ``Theseus.Examples.ReflectiveContext.contextual_equiv_characterization,
  ``Theseus.Examples.ReflectiveContext.contextual_equiv_iff_short_context,
  ``Theseus.Examples.ReflectiveContext.short_context_bound_is_tight
]

run_cmd do
  let env ← getEnv
  for decl in theoremsToAudit do
    if !env.contains decl then
      throwError "Axiom audit failed: missing required theorem `{decl}`"
  let allTheorems : Array Name := env.constants.fold (fun (acc : Array Name) name cinfo =>
    if (`Theseus).isPrefixOf name then
      match cinfo with
      | ConstantInfo.thmInfo _ => acc.push name
      | _ => acc
    else acc) #[]
  for name in allTheorems do
    let axs ← liftCoreM (Lean.collectAxioms name)
    for ax in axs do
      if !allowedFoundationalAxioms.contains ax then
        throwError "Axiom audit failed: `{name}` depends on forbidden axiom `{ax}`"
  for decl in theoremsToAudit do
    let axs ← liftCoreM (Lean.collectAxioms decl)
    for ax in axs do
      if !allowedFoundationalAxioms.contains ax then
        throwError "Axiom audit failed: `{decl}` depends on forbidden axiom `{ax}`"
  logInfo m!"Axiom audit passed: {theoremsToAudit.length} named theorems + all {allTheorems.size} static Theseus.* theorems checked, zero sorryAx, zero custom axioms."
