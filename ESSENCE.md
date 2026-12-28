# The Essence of Theseus

## Present behavior vs. possible futures

Conventional verification checks a program against a fixed contract: *does this implementation behave properly now?*

A reflective system carries two distinct pieces of state:

1. **Its active implementation**, which determines **present behavior**.
2. **Its active specification**, which determines **possible futures** — more precisely, the *admissible* futures the proof gate will allow (while evolution strategies and empirical shadow gates further narrow which of those are *reachable*).

When a running system can evolve both, two changes decouple that are usually conflated:

- **Changing the future without changing the present:** tightening the specification while keeping the implementation byte-identical leaves every present query unchanged, yet narrows which future implementations can ever be installed.
- **Changing the implementation without changing observable behavior:** once the specification is tight with respect to what an observer can see, the system can still swap in a structurally different implementation, yet an observer limited to those observations cannot distinguish the new execution from the old one — or even detect that a swap occurred.

One asymmetry keeps self-modification governable: the running system may only **narrow** its own future (a monotone specification ratchet). Only the host operator calling **rollback** may widen it again, restoring an earlier contract without violating the immutable root guarantee.

---

## The minimal kernel

Strip away the examples and the core is three structures and two transitions (`Theseus/Core.lean`):

- `VerifiedGen α RootSpec`: an executable implementation `impl : α`, its active specification `spec : α → Prop`, a proof that `spec` implies the immutable `RootSpec`, and a proof that `impl` satisfies `spec`.
- `RatchetProposal α PrevSpec`: a candidate `(impl, nextSpec)` carrying proofs that `nextSpec` implies `PrevSpec` (monotone strengthening) and `impl` satisfies `nextSpec`. Root anchoring (`nextSpec → RootSpec`) is not supplied separately — `Vessel.evolve` derives it by transitivity from `v.active.strengthensRoot` and `prop.strengthensPrev`.
- `Vessel α RootSpec S`: the permanent Generation 0 keel `gen0`, the currently serving generation `active`, a rollback stack `history`, and durable session state `S`.

The two transitions enforce four laws:

1. **Root preservation:** `v.active.impl` always satisfies `RootSpec`.
2. **Monotone ratcheting:** every committed `evolve` strengthens `v.active.spec`.
3. **Shadow isolation:** empirical probes (`shadowGate`) test candidates without mutating `v.sessionState`.
4. **Unbrickable rollback:** `v.rollback` restores the previous verified generation — both its code and its specification contract — preserving `RootSpec` and `v.sessionState`.

At runtime (`Theseus/LiveGate.lean`), the active `Vessel` supplies its current contract expression to Lean's kernel as `PrevSpec`. Lean checks the candidate and `RatchetProposal` before the candidate implementation is invoked (noting, as in `README.md`, that elaboration itself executes in-process); only a kernel-verified, axiom-audited, shadow-tested generation is installed as `v.active` to serve subsequent queries and constrain future swaps.

---

## Why verifying every version is not enough

Take non-interference over a store of public and secret records: changing secret records must never change what a public observer sees.

Suppose version A (`denyAll`, returning `[]`) is proved non-interfering, and version B (`complete`, returning all matching public records) is proved non-interfering. **Switching from A to B can still leak a secret:**

- **Trigger leak (`per_gen_ni_insufficient`):** if the system upgrades from A to B when total record count exceeds 3, the next query returns `[]` vs. `[10]`, revealing hidden secret records.
- **Veto-gate paradox (`secret_gate_insufficient`):** even if every policy *and* the reflection trigger are proved non-interfering, an admission gate that merely defers upgrades while a secret is present still leaks. Two executions start on A, end on B, and receive identical public input on step 2 after the secret has vanished — yet return `[10]` vs. `[]` because one upgraded earlier than the other. The system remembered the secret in the timing of its own evolution.
- **Meta-trigger leak (`meta_trigger_leak`):** even when every first-order evolution strategy is proved non-interfering, a second-order strategy that chooses *which* verified strategy to install based on a secret leaks on step 3.

Verifying every program a system may become does not suffice to verify the process of becoming, because the active program is itself state. Here are two ways to close the evolution channel:

1. **Verify the machinery of change (`reflective_trace_ni`, `open_reflective_trace_ni`):** one sufficient discipline is to prove non-interference at every reflective level — computation, evolution strategy, meta-strategy, and admission gate (plus extensionality for open-ended proposals).
2. **Eliminate the latitude that makes switching observable (next section):** instead of policing every trigger and gate up the reflective tower, ratchet the specification until all legal replacements agree observationally.

---

## Ratchet immunity and observational maximality

Switching from one legal version to another can only leak if the active specification permits **multiple observationally distinguishable behaviors** on the same public view (latitude). Parameterize observation by any relation `ObsEq` on outcomes (`Theseus/Examples/Observational.lean`), and call a specification *observationally tight* (`SpecImpliesObsNI`) when any two legal outcomes on low-equivalent inputs are `ObsEq`-equivalent. Once the monotone ratchet reaches such an anchor:

1. **Ratchet immunity (`obs_ratchet_immunity`, and directly on `Core.Vessel` via `vessel_obs_ratchet_immunity`):** trace non-interference under `ObsEq` holds across arbitrary finite traces — with **zero** non-interference assumptions on triggers, meta-strategies, synthesizers, or veto gates.
2. **Observational maximality (`obs_maximality`):** for any transitive `ObsEq`, every subsequent realizable strengthening preserves the exact set of observable outcomes modulo `ObsEq`. Specification evolution has reached its observable limit, while implementation malleability remains open.

---

## Maximality is relative to the observer

Tightness is never absolute. It depends on what the observer can distinguish.

Under pure output observation (`ObsValueEq`), `P2` (*return all matching public records*) is tight, maximal, and immune to evolution-channel leaks. Enrich the observer to also see logical step count (`ObsCostEq`), and two things break at once:

1. An unpadded `P2` scan leaks secret count directly through `cost` (`1` vs. `4`; `value_p2_fails_cost_ni`).
2. Requiring every policy to be individually cost-non-interfering (`P2_CostNI`) is still not enough: `pad8` and `pad12` are each cost-non-interfering, yet `P2_CostNI` leaves fresh latitude along the cost axis. Switching from `pad8` to `pad12` on a secret-bearing step keeps return values identical (`[[10, 25], [10, 25]]`) while costs diverge (`[8, 8]` vs. `[8, 12]`; `enrichment_reopens_evolution_channel`).

Climbing one more rung to `P3_FixedCost8` (*return all matching public records in exactly 8 steps*) closes the cost channel and restores exact maximality under `ObsCostEq` (`enrichment_breaks_maximality_and_p3_restores_it`).

On the live vessel (`Theseus/Examples/ObservationalLive.lean`), this yields a concrete three-part symmetry:

| Live vessel operation | What stays the same | What changes |
|---|---|---|
| Ratchet `P2_CostNI → P3_FixedCost8` (byte-identical `pad8Rec`) | Implementation & present `(out, cost)` | Future admissibility (`pad12` rejected by Lean's kernel) |
| Refactor `pad8Rec → pad8Accum` under `P3_FixedCost8` | Observable `(out, cost)` | Installed implementation |
| Host `rollback` (`P3_FixedCost8 → P2_CostNI`) | Root safety & durable session state | Future admissibility (`pad12` re-admitted; cost leak re-opens) |

---

## Full circle: when the specification itself becomes observable

Observational maximality asks what happens when an observer can *see more*. There is a dual question: what happens when an observer can *do more*?

Consider two `Vessel`s running byte-identical `pad8Rec`, one under `P2_CostNI` and the other under `P3_FixedCost8`, tested by finite contexts with hidden admission decisions (`Theseus/Examples/ReflectiveContext.lean`):

| What the observer can **see** \ **do** | Query-only (`QueryOnlyContext`) | Query + Propose (`AllContexts`, hidden admission) |
|---|---|---|
| Return values only (`ObsValueEq`) | Indistinguishable (`query_only_cannot_distinguish_spec`) | Still indistinguishable (`value_observer_with_proposals_cannot_distinguish_spec`) |
| Values + logical cost (`ObsCostEq`) | Indistinguishable (`query_only_cannot_distinguish_spec`) | **Distinguishable** (`proposal_context_distinguishes_spec_even_hidden`: propose `pad12`, then query → `cost 12` vs. `8`) |

By contrast, refactoring `pad8Rec → pad8Accum` under maximal `P3_FixedCost8` remains indistinguishable even to proposal-capable `ObsCostEq` contexts (`p3_impl_refactor_fully_contextually_equiv`), and calling `Vessel.rollback` returns the vessel to the `P2_CostNI` contextual class (`rollback_restores_p2_contextual_class`).

In the semantic admission model (`tryEvolve` with unrestricted `DynamicProposal`s, a fixed `shadowGate`, and rollback-free contexts), this generalizes to a tight completeness theorem:

- **Exact characterization (`contextual_equiv_characterization`):** two vessels are contextually equivalent across all finite contexts if and only if their current implementations agree observationally and either their active specifications are extensionally equal or neither vessel can install an observably different implementation.
- **Bound of 2 (`contextual_equiv_iff_short_context`, `short_context_bound_is_tight`):** no context of length ≤ 1 suffices (`len_le_one_cannot_distinguish_spec`), yet whenever any finite reflective context distinguishes two vessels, a single query — optionally preceded by a single proposal whose specification permits at most two implementations `{h, g}` (`h` to change observable behavior, `g` to test admissibility) — suffices. An implementation that never runs (`g`) can determine the observable behavior of a running system.

**The specification itself becomes observable through reflection.** Even the boundary between present behavior and possible futures is relative to what interactions an observer is allowed to perform.
