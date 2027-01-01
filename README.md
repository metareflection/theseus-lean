# theseus-lean

A verified microkernel for reasonable reflection in Lean 4 — live self-modification with monotonically strengthening, kernel-checked specifications.

For the conceptual core behind the development, see [ESSENCE.md](ESSENCE.md); for the step-by-step walkthrough of the three case studies, see [STORY.md](STORY.md).

## Provenance

This repository is a pure Lean 4 realization of the microkernel, specification ratchet, and reflective non-interference / observational maximality case studies originally developed in TypeScript, LemmaScript, and Dafny in [`midspiral/theseus-lemmascript`](https://github.com/midspiral/theseus-lemmascript).

Compared to `theseus-lemmascript`, this version:
- Uses Lean 4 (zero Mathlib, zero external provers) as both implementation language and proof kernel.
- Unifies the verified `Vessel` (`Theseus/Core.lean`) with an in-process Lean-kernel dynamic admission gate (`Theseus/LiveGate.lean`): every `evolveLive` step checks raw candidate Lean source against the active vessel's current contract and installs the kernel-checked closure onto the vessel for subsequent queries.
- Reaches full theorem and scenario parity across all three deterministic case studies (Allocator, Non-Interference & Reflective Non-Interference, and Observational Maximality).
- Intentionally omits the LLM-driven specification discovery experiments from `theseus-lemmascript`.

## How the live vessel connects to the kernel

A running `Vessel α RootSpec S` holds its active `VerifiedGen α RootSpec` (carrying both the live executable closure `impl : α` and its contract expression `specExpr : String`), a rollback stack `history`, and durable `sessionState`.

1. **Active vessel determines `PrevSpec`:** `evolveLive` reads `prevSpecExpr := v.active.specExpr` directly from `v` (never from the proposal) and synthesizes an immutable `HostHarness` checking `RatchetProposal α PrevSpec`.
2. **Kernel verification before execution (`preBootGate`):** Candidate source is elaborated in isolation inside `namespace Candidate` on a cached base environment, audited for forbidden constructs (`unsafe`, `axiom`, `opaque`/`partial`, `@[implemented_by]`, `@[extern]`, `native_decide`, namespace escape, `HostHarness` forgery), verified against `HostHarness` in Lean's kernel, and audited via `Lean.collectAxioms`.
3. **Shadow gate & install:** Only after kernel verification passes is the verified proposal extracted via `evalConstCheck` and passed directly to `Core.Vessel.evolve` (which derives `nextSpec → RootSpec` by transitivity, tests `shadowGate prop.impl` without touching `v.sessionState`, and installs the new generation as `v.active`).
4. **Subsequent queries & rollback:** Subsequent queries execute `v.active.impl` directly. Host `v.rollback` pops `v.history`, restoring both the previous closure and the previous `specExpr` contract — which immediately changes what future proposals Lean's kernel will admit.

In the observational example ([`Theseus/Examples/ObservationalLive.lean`](Theseus/Examples/ObservationalLive.lean)), this directly exhibits both halves of specification vs. implementation independence:
- **Changing the specification without changing the implementation (`P2_CostNI → P3_FixedCost8` with byte-identical `pad8RecImplSrc`):** observable behavior stays identical, yet `pad12` flips from admitted to rejected.
- **Changing the implementation without changing observable behavior (`pad8RecImplSrc → pad8AccumImplSrc` under `P3_FixedCost8`):** the installed closure changes, yet `(out, cost)` stays identical across both traces.
- **Rolling back (`P3_FixedCost8 → P2_CostNI`):** restores `SpecP2CostNIFn` on the active vessel so the exact same `pad12` proposal is admitted again; removing rollback causes the post-rollback experiment to fail at `harness_verify`.

## Quickstart

Requires `elan` (which automatically selects the pinned toolchain in [`lean-toolchain`](lean-toolchain), `leanprover/lean4:v4.37.1`).

```sh
lake build                            # Build library + executable (0 errors, 0 warnings)
lake test                             # Run SQLite snapshot integration tests
lake exe theseus                      # Run live Lean-kernel gate audit + all 3 end-to-end vessels
lake env lean Tests/AxiomCheck.lean   # Audit all static Theseus.* theorems for zero sorryAx / custom axioms
```

## Module Map

| File | Role |
|---|---|
| [`Theseus/Core.lean`](Theseus/Core.lean) | Pure functional reflective microkernel (`VerifiedGen`, `RatchetProposal`, `Vessel`, `boot`, `evolve`, `rollback`) deriving root anchoring by transitivity inside `evolve`, with proofs of root preservation, monotone spec ratcheting, shadow isolation, and unbrickable rollback. |
| [`Theseus/LiveGate.lean`](Theseus/LiveGate.lean) | Two-phase live Lean-kernel `preBootGate` (`initLiveEnv`, `verifyBootGen`, `verifyProposalFor`, `bootLive`, `evolveLive`): reads `v.active.specExpr`, enforces `Candidate.*` namespace confinement, checks `HostHarness.proposal : RatchetProposal α PrevSpec` in Lean's kernel, audits transitive axioms via `Lean.collectAxioms`, extracts via `evalConstCheck`, and delegates directly to `Core.Vessel.evolve`. |
| [`Theseus/Examples/Allocator.lean`](Theseus/Examples/Allocator.lean) | **Step 1:** Bounded monotonic resource allocator (`P0 → P1 work-conserving → P2 max-min EF1`), 2×2 gate matrix (`greedy`, `zeros`, `hybrid` passing all 3 empirical probes yet violating `P0`, `equalShare`, `waterFill`), byte-identical `P1 → P2` tightening, anti-downgrade, and rollback. |
| [`Theseus/Examples/NonInterference.lean`](Theseus/Examples/NonInterference.lean) | **Step 2:** Single-observer binary public/secret non-interference (`P0 → P1 → P2`), subtle 2-safety leaks (`secretLockdown`, `boundedScan`), fixed-catalog composition (`reflective_trace_ni`), trigger leak (`per_gen_ni_insufficient`), veto-gate paradox (`secret_gate_insufficient`), open-ended `(policy, spec, strategy)` composition (`open_reflective_trace_ni`), second-order meta-trigger leak (`meta_trigger_leak`), `P2` ratchet immunity (`ratchet_closes_evolution_channel`), and maximality (`realizable_tight_spec_is_maximal`). |
| [`Theseus/Examples/Observational.lean`](Theseus/Examples/Observational.lean) | **Step 3 (theory):** Bounded-capacity (`≤ 8`) logical cost observation (`ObsValueEq` vs. `ObsCostEq`), coarsening (`coarsening_preserves_trace_ni`), observational ratchet immunity (`obs_ratchet_immunity`), unified maximality for arbitrary transitive `ObsEq` (`obs_maximality`), unpadded cost leak (`value_p2_fails_cost_ni`), cost-axis evolution leak (`enrichment_reopens_evolution_channel`), `P3_FixedCost8` restoration (`enrichment_breaks_maximality_and_p3_restores_it`), and runtime domain guard (`runBoundedCostQuery`). |
| [`Theseus/Examples/ObservationalLive.lean`](Theseus/Examples/ObservationalLive.lean) | **Step 3 (end-to-end live vessel):** Self-contained raw Lean candidate implementations (`unpadded`, `pad8Rec`, `pad12Rec`, `pad8Accum`) verified, installed, queried, tightened, swapped, probed with hidden admission, and rolled back on real `CostVessel` instances through `bootLive`, `evolveLive`, `queryVessel`, `runLiveCostTrace`, and `Vessel.rollback`. |
| [`Theseus/Examples/ReflectiveContext.lean`](Theseus/Examples/ReflectiveContext.lean) | **Direct `Vessel` immunity, reflective contextual equivalence & short-context completeness:** Bridges `Core.Vessel` directly to dynamic trace execution (`tryEvolve`, `runVesselTrace`, `vessel_obs_ratchet_immunity`), proves the 2×2 contextual-equivalence matrix separating `P2_CostNI` from `P3_FixedCost8` with hidden admission, and proves the semantic exact characterization (`contextual_equiv_characterization`) and tight length-≤-2 completeness theorem with at-most-2-implementation specs (`contextual_equiv_iff_short_context`, `len_le_one_cannot_distinguish_spec`, `short_context_bound_is_tight`). |
| [`Main.lean`](Main.lean) | End-to-end executable driver exercising `LiveGate` security rejections (8 adversarial/persistence checks on a live vessel) and running all three case studies end-to-end through `bootLive` / `evolveLive` / `rollback`. |
| [`Tests/AxiomCheck.lean`](Tests/AxiomCheck.lean) | Automated audit verifying that all 63 named theorems and every static theorem under `Theseus.*` depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`, zero custom axioms. |

## Trust Boundary

The verified guarantees rest on the following explicit assumptions and boundaries:

1. **Lean kernel and compiler:** All static proofs and live `LiveGate` obligations are checked by Lean 4.37.1's kernel and audited via `Lean.collectAxioms` to allow only `propext`, `Classical.choice`, and `Quot.sound`.
2. **Dynamic closure bridge (`evalConstCheck`) and `specExpr` persistence:** `Theseus/LiveGate.lean` uses a localized `unsafe` bridge (`verifyBootGenUnsafe` / `verifyProposalForUnsafe`) to invoke `Environment.evalConstCheck` on zero-parameter nominal wrappers (`*VerifiedGen` at boot, `*CheckedProposal` on evolution) after elaboration, constant auditing, harness verification, and axiom auditing all succeed. Because Lean erases `Prop` terms at runtime, each `VerifiedGen` also carries `specExpr : String`; before admission, `verifySpecClosedInBaseEnv` checks that `specExpr` elaborates independently in `live.baseEnv` (rejecting candidate-local abbreviations that would not resolve on subsequent evolutions). At evolution time, `verifyProposalForUnsafe` casts the erased `PrevSpec` index from the checked `specExpr` to `v.active.spec` so `Core.Vessel.evolve` can run directly. Correspondence between `spec` and `specExpr` is maintained by construction in the host (`bootLive` pins `rootSpecExpr`, `mkRatchetHarness` sets `nextSpec := NextSpec` and `specExpr := repr prop.specExpr`, and `Vessel.rollback` restores the prior `VerifiedGen` verbatim), rather than proved inside the logic.
3. **Elaboration-time metaprogramming:** `LiveGate` enforces strict `Candidate.*` namespace confinement, validates single-line comment-free `specExpr`s, disallows `import` headers in candidate source, and rejects `sorry`, custom `axiom`, `unsafe`, `opaque`/`partial`, `@[implemented_by]`, `@[extern]`, `native_decide`, root shadowing, and `HostHarness` forgery. However, `Lean.Elab.process` runs in-process rather than inside an OS sandbox; defending against malicious elaboration-time macros or `run_cmd` hooks in untrusted third-party input would additionally require OS process isolation around elaboration or disabling metaprogramming commands.
4. **Logical cost counter:** In Step 3 (`Observational.lean` / `ObservationalLive.lean`), `cost` is a self-instrumented logical step count returned alongside `out`, not wall-clock hardware timing. Correspondence between the logical counter and actual CPU/cache execution time remains outside the formal model.
5. **Fixed vs. dynamic observer:** `Observational.lean` compares executions under two fixed observation relations (`ObsValueEq` and `ObsCostEq`) while the system strengthens its relational obligations. The observer itself does not dynamically change mid-execution.
