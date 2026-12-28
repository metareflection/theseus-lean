# theseus-lean

A verified microkernel for reasonable reflection in Lean 4 — live self-modification with monotonically strengthening, kernel-checked specifications.

For the conceptual progression behind the three case studies, start with [STORY.md](STORY.md).

## Provenance

This repository is a pure Lean 4 realization of the microkernel, specification ratchet, and reflective non-interference / observational maximality case studies originally developed in TypeScript, LemmaScript, and Dafny in [`midspiral/theseus-lemmascript`](https://github.com/midspiral/theseus-lemmascript).

Compared to `theseus-lemmascript`, this version:
- Uses Lean 4 (zero Mathlib, zero external provers) as both implementation language and proof kernel.
- Replaces Worker-process loading + Dafny verification with a verified pure functional `Vessel` (`Theseus/Core.lean`) and an in-process Lean-kernel dynamic admission gate (`Theseus/LiveGate.lean`).
- Reaches full theorem and scenario parity across all three deterministic case studies (Allocator, Non-Interference & Reflective Non-Interference, and Observational Maximality).
- Intentionally omits the LLM-driven specification discovery experiments from `theseus-lemmascript`.

## Quickstart

Requires `elan` (which automatically selects the pinned toolchain in [`lean-toolchain`](lean-toolchain), `leanprover/lean4:v4.37.1`).

```sh
lake build                            # Build library + executable (0 errors, 0 warnings)
lake exe theseus                      # Run live Lean-kernel gate audit + all 3 case studies
lake env lean Tests/AxiomCheck.lean   # Audit all 47 theorems for zero sorryAx / custom axioms
```

## Module Map

| File | Role |
|---|---|
| [`Theseus/Core.lean`](Theseus/Core.lean) | Pure functional reflective microkernel (`VerifiedGen`, `RatchetProposal`, `Vessel`, `boot`, `evolve`, `rollback`) and proofs of root preservation, monotone spec ratcheting, shadow isolation, and unbrickable rollback. |
| [`Theseus/LiveGate.lean`](Theseus/LiveGate.lean) | Two-phase live Lean-kernel `preBootGate` (`initLiveEnv`, `verifyAndLoad`): elaborates raw candidate Lean source on a cached base environment, audits candidate constants, elaborates an immutable `HostHarness`, checks transitive axioms via `Lean.collectAxioms`, and loads executable closures via `evalConstCheck`. |
| [`Theseus/Examples/Allocator.lean`](Theseus/Examples/Allocator.lean) | **Step 1:** Bounded monotonic resource allocator (`P0 → P1 work-conserving → P2 max-min EF1`), 2×2 gate matrix (`greedy`, `zeros`, `hybrid` passing all 3 empirical probes yet violating `P0`, `equalShare`, `waterFill`), byte-identical `P1 → P2` spec tightening, anti-downgrade, and rollback. |
| [`Theseus/Examples/NonInterference.lean`](Theseus/Examples/NonInterference.lean) | **Step 2:** Single-observer binary public/secret non-interference (`P0 → P1 → P2`), subtle 2-safety leaks (`secretLockdown`, `boundedScan`), fixed-catalog composition (`reflective_trace_ni`), trigger leak (`per_gen_ni_insufficient`), veto-gate paradox (`secret_gate_insufficient`), open-ended `(policy, spec, strategy)` composition (`open_reflective_trace_ni`), second-order meta-trigger leak (`meta_trigger_leak`), `P2` ratchet immunity (`ratchet_closes_evolution_channel`), and maximality (`realizable_tight_spec_is_maximal`). |
| [`Theseus/Examples/Observational.lean`](Theseus/Examples/Observational.lean) | **Step 3:** Bounded-capacity (`≤ 8`) logical cost observation (`ObsValueEq` vs. `ObsCostEq`), coarsening (`coarsening_preserves_trace_ni`), observational ratchet immunity (`obs_ratchet_immunity`), unified maximality for arbitrary transitive `ObsEq` (`obs_maximality`), unpadded cost leak (`value_p2_fails_cost_ni`), cost-axis evolution leak between individually cost-NI `pad8RecFn` and `pad12RecFn` (`enrichment_reopens_evolution_channel`), `P3_FixedCost8` restoration (`enrichment_breaks_maximality_and_p3_restores_it`), and runtime domain guard (`runBoundedCostQuery`). |
| [`Main.lean`](Main.lean) | End-to-end executable driver exercising `LiveGate` security rejections (`sorry`, custom `axiom`, `partial`, `@[implemented_by]`, `HostHarness` forgery, `native_decide`), runtime admission of fresh inline Lean code, all three case-study ratchets, and host rollbacks. |
| [`Tests/AxiomCheck.lean`](Tests/AxiomCheck.lean) | Automated audit verifying that all 47 core and case-study theorems depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`, zero custom axioms. |

## Trust Boundary

The verified guarantees rest on the following explicit assumptions and boundaries:

1. **Lean kernel and compiler:** All static proofs and live `LiveGate` obligations are checked by Lean 4.37.1's kernel and audited via `Lean.collectAxioms` to allow only `propext`, `Classical.choice`, and `Quot.sound`.
2. **Dynamic closure loading (`evalConstCheck`):** `Theseus/LiveGate.lean` uses one localized `unsafe` bridge (`verifyAndLoadUnsafe`) to invoke `Environment.evalConstCheck` after elaboration, constant auditing, harness verification, and axiom auditing all succeed. Domain implementations are wrapped in zero-parameter nominal structures (`AllocatorFn`, `QueryFn`, `CostQueryFn`) so `evalConstCheck` checks the exact nominal type name before casting.
3. **Elaboration-time metaprogramming:** `LiveGate` blocks `sorry`, custom `axiom`, `unsafe`, `opaque`/`partial`, `@[implemented_by]`, `@[extern]`, `native_decide`, and `HostHarness` shadowing, and disallows `import` headers in candidate source. However, it runs `Lean.Elab.process` inside the host process rather than an OS sandbox; defending against malicious elaboration-time Lean macros or `run_cmd` hooks in untrusted third-party input would additionally require running elaboration in an isolated OS process or disabling metaprogramming commands.
4. **Logical cost counter:** In Step 3 (`Observational.lean`), `cost` is a self-instrumented logical step count returned alongside `out`, not wall-clock hardware timing. The correspondence between the logical counter and actual CPU/cache execution time remains outside the formal model.
5. **Fixed vs. dynamic observer:** `Observational.lean` compares executions under two fixed observation relations (`ObsValueEq` and `ObsCostEq`) while the system strengthens its relational obligations. The observer itself does not dynamically change mid-execution.
