# The Story of Theseus

## What Theseus actually is

Theseus is a tiny reflective microkernel (`Theseus/Core.lean`) paired with a live Lean-kernel gate (`Theseus/LiveGate.lean`). A running `Vessel` holds its currently installed implementation and its currently active specification contract, and lets candidate replacements update either or both. Before a replacement can go live, it has to pass **two host gates**:

1. **Before booting (`preBootGate`):** Lean's actual kernel checks the raw candidate source against the active vessel's current contract — verifying the immutable root contract, the proposed next contract, monotone strengthening over the active contract, namespace confinement, and zero `sorry`, custom `axiom`, `partial`, `unsafe`, `@[extern]`, `@[implemented_by]`, or `native_decide`.
2. **In an isolated shadow check (`shadowGate`):** concrete empirical probes run on the kernel-extracted closure without touching live session state.

Once admitted, the verified closure is installed onto the vessel and executes all subsequent queries. And the host always keeps an unbrickable **rollback** back to earlier generations — restoring both the previous code and the previous specification contract.

Everything else in the repo is **three steps up one single question**: *how do you let a running system change itself safely?*

---

## Step 1 (`Theseus/Examples/Allocator.lean`) — Changing code, then changing the rules

- **Changing code:** Start with a greedy allocator that obeys basic safety (`P0`: never exceed budget, never over-allocate, more budget never hurts anyone), notice it starves a requester (`[10, 2, 0]`), and swap in a fairer one (`[4, 4, 4]`). Lean rejects sneaky replacements (like `hybrid`) that pass every concrete probe yet violate `P0` monotonicity.
- **Changing the rules (the "ratchet"):** Next, the running system can **tighten its own specification** for all future replacements (`P0 → P1 → P2`: adding work-conservation, then max-min EF1 fairness). Even the byte-identical implementation (`waterFillFn`) can tighten the future contract from `P1` to `P2`. Once tightened, the system cannot weaken its own rules back down — only the host operator calling `rollback` can restore `P1`.

---

## Step 2 (`Theseus/Examples/NonInterference.lean`) — Wait: does verifying every version verify *switching* between versions?

Switch to a confidentiality rule: a store mixes **public** and **secret** records. Changing secret records must never change what a public observer sees (**non-interference**).

Here is the surprise:

- Suppose version A (`denyAllFn`, returns `[]`) is 100% proved secret-free.
- Suppose version B (`completeRecFn`, returns all matching public records) is 100% proved secret-free.
- **Switching from A to B can still leak a secret.**
  - If the **trigger** says *"upgrade once the store has more than 3 records"*, an attacker sees `[]` vs. `[10]` on the next query and learns there were hidden secret records (`per_gen_ni_insufficient`).
  - Even if the trigger is *also* proved secret-free, a **veto-only gate** (*"defer upgrades while a secret is present"*) still leaks (`secret_gate_insufficient`): two runs start on A, end on B, get the exact same input on step 2 after the secret is gone, and return `[10]` vs. `[]` because one upgraded earlier than the other.

So **verifying every version is not enough**: the *code*, the *trigger*, and the *admission gate* all have to ignore secrets (`reflective_trace_ni`, and its open-ended multi-level generalization `open_reflective_trace_ni`). Even when every first-order strategy is proved secret-free, a second-order **meta-trigger** choosing which verified strategy to install leaks on step 3 (`meta_trigger_leak`).

**Then comes a twist:** What happens if you ratchet the spec all the way up to `P2` (*"must return every matching public record"*)?

- Under `P0` or `P1`, there is **wiggle room** — multiple different answers are legal (`[]` vs. `[10]` vs. `[10, 25]`; `p1_has_latitude`). That wiggle room is what lets switching versions smuggle a secret.
- Under `P2`, there is **zero wiggle room** — only one answer is legal for any input (`p2_ratchet_immune`). Even if the trigger, meta-strategy, or gate cheats and peeks at secrets, every version allowed past Lean gives the exact same answer, so the evolution channel closes (`ratchet_closes_evolution_channel`). You can still refactor the code underneath (e.g. direct recursion to a tail-recursive accumulator or a fresh runtime-submitted `freshFilter`), and no strictly stronger realizable spec is even possible (`realizable_tight_spec_is_maximal`).
- Roll back from `P2` to `P1`, wiggle room comes back, and `firstMatchFn` becomes admissible again.

---

## Step 3 (`Theseus/Examples/Observational.lean`, `ObservationalLive.lean`) — Wait: is `P2` really the end of the road?

**Only if the observer can only see the return value.**

What if the observer can also see **how many logical steps the query took (`cost`)**?

Immediately, two things break even though `P2` was "maximal" and "leak-proof" in Step 2:

1. **A normal linear scan leaks through `cost` (`value_p2_fails_cost_ni`):** It returns the exact right public answer (`P2`), yet takes 1 step on 1 public record and 4 steps when 3 hidden secrets are present.
2. **Even individually cost-safe versions leak when you switch between them (`enrichment_reopens_evolution_channel`):** Fix #1 by requiring `cost` not to depend on secrets (`P2_CostNI`), achieved by padding every query up to a fixed step budget (for stores up to 8 records). Now suppose you have two individually cost-safe versions — one padded to **8 steps**, one padded to **12 steps**. Neither leaks secrets on its own. Yet switching from 8-step to 12-step when a secret is present leaks again: the returned lists are identical (`[[10, 25], [10, 25]]`), while the observed costs diverge (`[8, 8]` vs. `[8, 12]`).

**Why?** Because once `cost` becomes observable, `P2` is no longer maximal (`enrichment_breaks_maximality_and_p3_restores_it`) — there is fresh wiggle room along the `cost` axis. Both pure-value maximality and exact-cost maximality are instances of one general theorem (`obs_maximality`), parameterized by an arbitrary transitive observation relation `ObsEq`.

**And how does the ratchet respond?** It climbs one more rung to **`P3_FixedCost8`** (*"return every matching public record AND take exactly 8 steps"*), showing two clean symmetries directly on the live vessel:

- **Change the spec, leave the implementation unchanged (`P2_CostNI → P3_FixedCost8` with byte-identical `pad8Rec`):** running behavior does not change, yet the exact same `pad12` proposal that was admitted a moment ago is now rejected by Lean's kernel before booting.
- **Change the implementation, leave observable behavior unchanged (`pad8Rec → pad8Accum` under `P3_FixedCost8`):** swapping from direct recursion to a tail-recursive accumulator changes which compiled closure runs on the vessel, while observed `(out, cost)` stays identical (`obs_ratchet_immunity`).
- **Actual host `rollback` (`P3_FixedCost8 → P2_CostNI`):** restores the prior contract on the vessel so the exact same `pad12` proposal is admissible again and re-opens the 8-vs-12 cost leak; without rollback, that swap fails at the Lean kernel gate.

---

## The whole story in three lines

1. **Step 1:** A live system can safely change its code *and* ratchet its own rules upward.
2. **Step 2:** Under reflection, wiggle room in the rules lets *which version runs* (or *when* it upgrades) leak secrets; ratcheting to a tight spec (`P2`) removes wiggle room and closes that channel.
3. **Step 3:** "Tight / maximal" is always **relative to what the observer can see** — adding a new observation (step count) creates fresh wiggle room, re-opens the evolution leak, and requires ratcheting along the new axis (`P3`).
