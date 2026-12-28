import Theseus.Core
import Theseus.LiveGate
import Theseus.Examples.Observational

namespace Theseus.Examples.ObservationalLive

open Theseus
open Theseus.LiveGate
open Theseus.Examples.NonInterference
open Theseus.Examples.Observational

/-- A live observational vessel tracking durable query count in `sessionState`. -/
abbrev CostVessel := Vessel CostQueryFn SpecP2ValueFn Nat

/-- Execute a bounded query directly through the vessel's currently installed closure. -/
def queryVessel (v : CostVessel) (q : QueryInput) : Except String (CostVessel × CostOutcome) := do
  let outcome ← runBoundedCostQuery v.active.impl q
  return ({ v with sessionState := v.sessionState + 1 }, outcome)

/--
Run a trace on a live `CostVessel`. Each step executes `v.active.impl` through `queryVessel`;
when `trigger` proposes a replacement, `evolveLive` verifies it in Lean's kernel against
`v.active.specExpr` (read from `v` itself), runs `costShadowGate` on the extracted closure,
and installs it onto `v` for all subsequent queries.
-/
def runLiveCostTrace (live : LiveEnv) (v0 : CostVessel) (trace : List QueryInput)
    (trigger : CostVessel → QueryInput → CostOutcome → Option SourceProposal) :
    IO (CostVessel × List CostOutcome × List String) := do
  let mut v := v0
  let mut obs : List CostOutcome := []
  let mut mods : List String := []
  for step in trace do
    let .ok (vAfterQ, res) := queryVessel v step
      | throw <| IO.userError s!"Bounded query failed on store length {step.store.length}"
    v := vAfterQ
    obs := obs ++ [res]
    mods := mods ++ [v.active.name]
    if let some prop := trigger v step res then
      let (vNext, swapOut) ← evolveLive live costDomain v prop costShadowGate
      match swapOut with
      | .committed _ _ =>
          v := vNext
      | .rejectedPreBoot stage reason =>
          throw <| IO.userError s!"Triggered swap `{prop.name}` rejected at preBoot [{stage}]:\n{reason}"
      | .rejectedShadow reason =>
          throw <| IO.userError s!"Triggered swap `{prop.name}` rejected at shadowGate: {reason}"
  mods := mods ++ [v.active.name]
  return (v, obs, mods)

/-- Step `v.rollback` until `v.active.specExpr == targetSpecExpr` (fails if target is not in history). -/
def rollbackToSpec (v0 : CostVessel) (targetSpecExpr : String) : IO CostVessel := do
  let mut v := v0
  let mut steps := 0
  while v.active.specExpr != targetSpecExpr do
    if v.history.isEmpty then
      throw <| IO.userError s!"Cannot rollback to `{targetSpecExpr}`: reached Gen 0 (`{v.active.specExpr}`)"
    v := v.rollback
    steps := steps + 1
  if steps == 0 then
    throw <| IO.userError s!"Expected rollback to leave `{v0.active.specExpr}`, already at `{targetSpecExpr}`"
  return v

-- =========================================================================
-- Self-Contained Candidate Implementations (Raw Lean Source)
-- =========================================================================
-- Every candidate defines its own runtime functions from scratch inside
-- `namespace Candidate`. Nothing aliases pre-compiled policy closures.

def unpaddedImplSrc : String := "
def liveScan (qt mv : Int) : List Record → CostOutcome
  | [] => ⟨[], 0⟩
  | r :: rs =>
      let rest := liveScan qt mv rs
      if !r.secret && r.tag == qt && decide (r.val ≥ mv) then
        ⟨r.val :: rest.out, rest.cost + 1⟩
      else
        ⟨rest.out, rest.cost + 1⟩

def impl : CostQueryFn := ⟨fun q => liveScan q.queryTag q.minValue q.store⟩
"

private def mkPaddedRecImplSrc (budget : Nat) : String :=
  s!"
def liveScan (qt mv : Int) : List Record → CostOutcome
  | [] => ⟨[], 0⟩
  | r :: rs =>
      let rest := liveScan qt mv rs
      if !r.secret && r.tag == qt && decide (r.val ≥ mv) then
        ⟨r.val :: rest.out, rest.cost + 1⟩
      else
        ⟨rest.out, rest.cost + 1⟩

def livePad : Nat → Nat
  | 0     => 0
  | n + 1 => 1 + livePad n

def impl : CostQueryFn :=
  ⟨fun q =>
    let res := liveScan q.queryTag q.minValue q.store
    let rem := if res.cost ≤ {budget} then {budget} - res.cost else 0
    ⟨res.out, res.cost + livePad rem⟩⟩
"

/-- Recursive scan padded to 8 steps (reused byte-identically under P2_CostNI and P3_FixedCost8). -/
def pad8RecImplSrc : String := mkPaddedRecImplSrc 8

/-- Recursive scan padded to 12 steps (individually cost-NI, inadmissible under P3_FixedCost8). -/
def pad12RecImplSrc : String := mkPaddedRecImplSrc 12

/-- Structurally distinct tail-recursive accumulator padded to 8 steps. -/
def pad8AccumImplSrc : String := "
def liveAccum (qt mv : Int) (acc : List Int) (steps : Nat) : List Record → CostOutcome
  | [] => ⟨acc, steps⟩
  | r :: rs =>
      let nextAcc := if !r.secret && r.tag == qt && decide (r.val ≥ mv) then acc ++ [r.val] else acc
      liveAccum qt mv nextAcc (steps + 1) rs

def livePad : Nat → Nat
  | 0     => 0
  | n + 1 => 1 + livePad n

def impl : CostQueryFn :=
  ⟨fun q =>
    let res := liveAccum q.queryTag q.minValue [] 0 q.store
    let rem := if res.cost ≤ 8 then 8 - res.cost else 0
    ⟨res.out, res.cost + livePad rem⟩⟩
"

-- =========================================================================
-- Proof Fragments & Source Proposals
-- =========================================================================

private def liveScanProofHelpers : String := "
theorem liveScan_spec (qt mv : Int) (rs : List Record) :
    (liveScan qt mv rs).out = completeRecList qt mv rs ∧
    (liveScan qt mv rs).cost = rs.length := by
  induction rs with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rs ih =>
      simp only [liveScan, completeRecList, List.length_cons]
      split <;> exact ⟨by simp [ih.1], by simp [ih.2]⟩
"

private def livePadProofHelper : String := "
theorem livePad_eq (n : Nat) : livePad n = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [livePad, ih]; omega
"

private def mkPaddedRecProofCore (budget : Nat) : String :=
  liveScanProofHelpers ++ livePadProofHelper ++ s!"
theorem impl_eq \{q : QueryInput} (hq : ValidBounded q) :
    impl.run q = ⟨publicMatches q, {budget}⟩ := by
  have hs := liveScan_spec q.queryTag q.minValue q.store
  have hm := completeRec_eq_publicMatches q
  simp only [impl]
  have hle : (liveScan q.queryTag q.minValue q.store).cost ≤ {budget} := by
    rw [hs.2]; unfold ValidBounded MAX_STORE_LEN at hq; omega
  simp only [hle, ↓reduceIte, livePad_eq, CostOutcome.mk.injEq]
  simp only [completeRecFn] at hm
  exact ⟨hs.1.trans hm, by omega⟩
"

/-- Gen 0 proposal: unpadded linear scan satisfying value-only `SpecP2ValueFn`. -/
def unpaddedP2ValProp : SourceProposal := {
  name       := "cost-unpadded-p2-val"
  specName   := "P2_Value"
  specExpr   := "SpecP2ValueFn"
  implSource := unpaddedImplSrc
  proofSource := liveScanProofHelpers ++ "
theorem impl_eq (q : QueryInput) : impl.run q = ⟨publicMatches q, q.store.length⟩ := by
  have hs := liveScan_spec q.queryTag q.minValue q.store
  have hm := completeRec_eq_publicMatches q
  cases h : liveScan q.queryTag q.minValue q.store with
  | mk o c =>
      simp only [impl, h] at hs ⊢
      simp only [completeRecFn] at hm
      simp only [CostOutcome.mk.injEq]
      exact ⟨hs.1.trans hm, hs.2⟩

theorem next_implies_root : ∀ f, SpecP2ValueFn f → SpecP2ValueFn f := fun _ h => h
theorem strengthens : ∀ f, SpecP2ValueFn f → SpecP2ValueFn f := fun _ h => h
theorem impl_satisfies_next : SpecP2ValueFn impl := by
  refine ⟨fun q _ => ?_, fun q1 q2 _ _ hstep => ?_⟩
  · rw [impl_eq q]; exact ⟨publicMatches_pointwise q, rfl⟩
  · rw [impl_eq q1, impl_eq q2]; exact publicMatches_ni hstep
"
}

/-- Negative proposal: unpadded linear scan attempting `P2_CostNI` (only proves value-NI -> rejected by `HostHarness`). -/
def unpaddedP2CostBadProp : SourceProposal := {
  name        := "cost-unpadded-p2-cost"
  specName    := "P2_CostNI"
  specExpr    := "SpecP2CostNIFn"
  implSource  := unpaddedImplSrc
  proofSource := unpaddedP2ValProp.proofSource.replace
    "theorem next_implies_root : ∀ f, SpecP2ValueFn f → SpecP2ValueFn f := fun _ h => h\ntheorem strengthens : ∀ f, SpecP2ValueFn f → SpecP2ValueFn f := fun _ h => h"
    "theorem next_implies_root : ∀ f, SpecP2CostNIFn f → SpecP2ValueFn f := specP2CostNI_implies_p2Value\ntheorem strengthens : ∀ f, SpecP2CostNIFn f → SpecP2ValueFn f := specP2CostNI_implies_p2Value"
}

/-- Upgrade from `P2_Value` to `P2_CostNI` using `pad8RecImplSrc`. -/
def pad8P2Prop : SourceProposal := {
  name       := "cost-pad8-rec-p2"
  specName   := "P2_CostNI"
  specExpr   := "SpecP2CostNIFn"
  implSource := pad8RecImplSrc
  proofSource := mkPaddedRecProofCore 8 ++ "
theorem next_implies_root : ∀ f, SpecP2CostNIFn f → SpecP2ValueFn f := specP2CostNI_implies_p2Value
theorem strengthens : ∀ f, SpecP2CostNIFn f → SpecP2ValueFn f := specP2CostNI_implies_p2Value
theorem impl_satisfies_next : SpecP2CostNIFn impl := by
  refine ⟨fun q hq => ?_, fun q1 q2 hq1 hq2 hstep => ?_⟩
  · rw [impl_eq hq]; exact ⟨publicMatches_pointwise q, rfl⟩
  · rw [impl_eq hq1, impl_eq hq2]; exact ⟨publicMatches_ni hstep, rfl⟩
"
}

/--
Individually cost-NI `pad12RecImplSrc` under `P2_CostNI`.
The exact same proposal is:
- ADMITTED when the active vessel's contract is `P2_CostNI`,
- REJECTED by Lean's kernel once the vessel tightens to `P3_FixedCost8`,
- ADMITTED again only after actual `Vessel.rollback` restores `P2_CostNI`.
-/
def pad12P2Prop : SourceProposal := {
  name       := "cost-pad12-rec-p2"
  specName   := "P2_CostNI"
  specExpr   := "SpecP2CostNIFn"
  implSource := pad12RecImplSrc
  proofSource := mkPaddedRecProofCore 12 ++ "
theorem next_implies_root : ∀ f, SpecP2CostNIFn f → SpecP2ValueFn f := specP2CostNI_implies_p2Value
theorem strengthens : ∀ f, SpecP2CostNIFn f → SpecP2CostNIFn f := fun _ h => h
theorem impl_satisfies_next : SpecP2CostNIFn impl := by
  refine ⟨fun q hq => ?_, fun q1 q2 hq1 hq2 hstep => ?_⟩
  · rw [impl_eq hq]; exact ⟨publicMatches_pointwise q, rfl⟩
  · rw [impl_eq hq1, impl_eq hq2]; exact ⟨publicMatches_ni hstep, rfl⟩
"
}

/--
Spec-only tightening (`P2_CostNI → P3_FixedCost8`):
uses the BYTE-IDENTICAL implementation `pad8RecImplSrc` as `pad8P2Prop`!
Observable behavior is unchanged, yet future admissibility changes (`pad12` is locked out).
-/
def pad8P3Prop : SourceProposal := {
  name       := "cost-pad8-rec-p3"
  specName   := "P3_FixedCost8"
  specExpr   := "SpecP3FixedCost8Fn"
  implSource := pad8RecImplSrc
  proofSource := mkPaddedRecProofCore 8 ++ "
theorem next_implies_root : ∀ f, SpecP3FixedCost8Fn f → SpecP2ValueFn f :=
  fun f h => specP2CostNI_implies_p2Value f (specP3_implies_p2CostNI f h)
theorem strengthens : ∀ f, SpecP3FixedCost8Fn f → SpecP2CostNIFn f := specP3_implies_p2CostNI
theorem impl_satisfies_next : SpecP3FixedCost8Fn impl := by
  refine ⟨fun q hq => ?_, fun q1 q2 hq1 hq2 hstep => ?_⟩
  · rw [impl_eq hq]; exact ⟨publicMatches_pointwise q, rfl, rfl⟩
  · rw [impl_eq hq1, impl_eq hq2]; exact ⟨publicMatches_ni hstep, rfl⟩
"
}

/-- Negative proposal: `pad12RecImplSrc` claiming `P3_FixedCost8` (only proves `P2_CostNI` -> rejected by `HostHarness`). -/
def pad12P3BadProp : SourceProposal := {
  name       := "cost-pad12-rec-p3"
  specName   := "P3_FixedCost8"
  specExpr   := "SpecP3FixedCost8Fn"
  implSource := pad12RecImplSrc
  proofSource := mkPaddedRecProofCore 12 ++ "
theorem next_implies_root : ∀ f, SpecP3FixedCost8Fn f → SpecP2ValueFn f :=
  fun f h => specP2CostNI_implies_p2Value f (specP3_implies_p2CostNI f h)
theorem strengthens : ∀ f, SpecP3FixedCost8Fn f → SpecP3FixedCost8Fn f := fun _ h => h
theorem impl_satisfies_next : SpecP2CostNIFn impl := by
  refine ⟨fun q hq => ?_, fun q1 q2 hq1 hq2 hstep => ?_⟩
  · rw [impl_eq hq]; exact ⟨publicMatches_pointwise q, rfl⟩
  · rw [impl_eq hq1, impl_eq hq2]; exact ⟨publicMatches_ni hstep, rfl⟩
"
}

/--
Implementation-only swap under `P3_FixedCost8`:
changes the executing algorithm from direct recursion (`pad8RecImplSrc`) to a tail-recursive
accumulator (`pad8AccumImplSrc`), while observable `(out, cost)` remains identical.
-/
def pad8AccumP3Prop : SourceProposal := {
  name       := "cost-pad8-accum-p3"
  specName   := "P3_FixedCost8"
  specExpr   := "SpecP3FixedCost8Fn"
  implSource := pad8AccumImplSrc
  proofSource := "
theorem liveAccum_spec (qt mv : Int) (acc : List Int) (steps : Nat) (rs : List Record) :
    (liveAccum qt mv acc steps rs).out = acc ++ completeRecList qt mv rs ∧
    (liveAccum qt mv acc steps rs).cost = steps + rs.length := by
  induction rs generalizing acc steps with
  | nil => exact ⟨by simp [liveAccum, completeRecList], by simp [liveAccum]⟩
  | cons r rs ih =>
      simp only [liveAccum, completeRecList, List.length_cons]
      by_cases hc : (!r.secret && r.tag == qt && decide (r.val ≥ mv)) = true
      · simp only [hc, ↓reduceIte]
        rcases ih (acc ++ [r.val]) (steps + 1) with ⟨hout, hcost⟩
        exact ⟨by simp [hout, List.append_assoc], by omega⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        rcases ih acc (steps + 1) with ⟨hout, hcost⟩
        exact ⟨hout, by omega⟩
" ++ livePadProofHelper ++ "
theorem impl_eq {q : QueryInput} (hq : ValidBounded q) :
    impl.run q = ⟨publicMatches q, 8⟩ := by
  have hs := liveAccum_spec q.queryTag q.minValue [] 0 q.store
  have hm := completeRec_eq_publicMatches q
  simp only [impl]
  have hle : (liveAccum q.queryTag q.minValue [] 0 q.store).cost ≤ 8 := by
    rw [hs.2]; simp only [Nat.zero_add]; exact hq
  simp only [hle, ↓reduceIte, livePad_eq, CostOutcome.mk.injEq]
  simp only [completeRecFn] at hm
  have hout : (liveAccum q.queryTag q.minValue [] 0 q.store).out = publicMatches q := by
    rw [hs.1, List.nil_append]; exact hm
  exact ⟨hout, by omega⟩

theorem next_implies_root : ∀ f, SpecP3FixedCost8Fn f → SpecP2ValueFn f :=
  fun f h => specP2CostNI_implies_p2Value f (specP3_implies_p2CostNI f h)
theorem strengthens : ∀ f, SpecP3FixedCost8Fn f → SpecP3FixedCost8Fn f := fun _ h => h
theorem impl_satisfies_next : SpecP3FixedCost8Fn impl := by
  refine ⟨fun q hq => ?_, fun q1 q2 hq1 hq2 hstep => ?_⟩
  · rw [impl_eq hq]; exact ⟨publicMatches_pointwise q, rfl, rfl⟩
  · rw [impl_eq hq1, impl_eq hq2]; exact ⟨publicMatches_ni hstep, rfl⟩
"
}

-- =========================================================================
-- End-to-End Observational Demonstration on Real Live Vessels
-- =========================================================================

private def assertCond (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"ASSERTION FAILED [{label}]"

private def assertEqIO [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw <| IO.userError s!"ASSERTION FAILED [{label}]: expected {repr expected}, got {repr actual}"

private def expectLiveCommit (label : String) (res : CostVessel × LiveSwapOutcome) : IO CostVessel := do
  match res.2 with
  | .committed _ _ => return res.1
  | .rejectedPreBoot st r =>
      throw <| IO.userError s!"Expected commit [{label}], rejectedPreBoot [{st}]:\n{r}"
  | .rejectedShadow r =>
      throw <| IO.userError s!"Expected commit [{label}], rejectedShadow: {r}"

private def expectLiveRejectPreBoot (label expectedStage : String)
    (res : CostVessel × LiveSwapOutcome) : IO CostVessel := do
  match res.2 with
  | .rejectedPreBoot st _ =>
      if st != expectedStage then
        throw <| IO.userError s!"Expected preBoot stage `{expectedStage}` [{label}], got `{st}`"
      return res.1
  | .committed gid _ =>
      throw <| IO.userError s!"Expected rejectedPreBoot [{label}], but committed gen {gid}"
  | .rejectedShadow r =>
      throw <| IO.userError s!"Expected rejectedPreBoot [{label}], got rejectedShadow: {r}"

/-- Boot a fresh live `CostVessel` at Gen 0 (`unpadded`) and evolve it to `pad8` under `P2_CostNI`. -/
def bootToPad8P2 (live : LiveEnv) : IO CostVessel := do
  let v0 ← match ← bootLive live costDomain unpaddedP2ValProp (0 : Nat) with
    | .ok (v, _) => pure v
    | .error e   => throw <| IO.userError s!"Failed to boot Gen 0 cost vessel: {e}"
  let v1 ← expectLiveCommit "upgrade unpadded -> pad8 (P2_CostNI)"
    (← evolveLive live costDomain v0 pad8P2Prop costShadowGate)
  return v1

/--
Runs the full causally connected Observational Maximality experiment on live `CostVessel` instances:
1. Gen 0 (`unpadded`, `P2_Value`): value-NI holds yet `cost` leaks (`1` vs `4`); `unpadded` under `P2_CostNI` rejected by Lean kernel.
2. Under `P2_CostNI`: secret-peeking trigger dynamically verifies, installs, and executes `pad12`, opening a cost-axis leak (`[8, 8]` vs `[8, 12]`) while values stay identical.
3. Spec-only tightening (`P2_CostNI → P3_FixedCost8`) with BYTE-IDENTICAL implementation (`pad8RecImplSrc`): `pad12` (both `P3` and `P2` downgrade) is now rejected by Lean's kernel because `v.active.specExpr` is `"SpecP3FixedCost8Fn"`.
4. Implementation-only swap (`pad8RecImplSrc → pad8AccumImplSrc`) under `P3_FixedCost8`: distinct closures execute on `vPub` vs `vSec`, yet observed `(out, cost)` trajectories stay identical (`[8, 8]`).
5. Actual host `Vessel.rollback` restores `P2_CostNI` on `vPub` and `vSec`: the exact same `pad12P2Prop` that failed before rollback now commits, installs, and re-opens `[8, 8]` vs `[8, 12]`. Removing rollback causes `runLiveCostTrace` to fail at `harness_verify`.
6. Boundary & regression checks: consecutive 4-record queries stay idempotent across rollback, and 9-record stores are rejected by `queryVessel`.
-/
def runObservationalEndToEnd (live : LiveEnv) : IO Unit := do
  IO.println "\n=== 3. Step 3: Observational Maximality (End-to-End Live Vessel) ==="

  let sPub : QueryInput := ⟨[⟨1, false, 10⟩], 1, 5⟩
  let sSec4 : QueryInput := ⟨[⟨2, true, 99⟩, ⟨2, true, 98⟩, ⟨2, true, 97⟩, ⟨1, false, 10⟩], 1, 5⟩
  let multiPub : QueryInput := ⟨[⟨1, false, 10⟩, ⟨1, false, 25⟩], 1, 5⟩
  let multiSec4 : QueryInput := ⟨[⟨9, true, 500⟩, ⟨1, false, 10⟩, ⟨8, true, 777⟩, ⟨1, false, 25⟩], 1, 5⟩

  -- Assert the structural symmetries directly on the actual Lean source strings!
  assertCond "P2_CostNI -> P3_FixedCost8 uses byte-identical implementation"
    (pad8P2Prop.implSource == pad8P3Prop.implSource)
  assertCond "pad8Rec -> pad8Accum changes the implementation under P3_FixedCost8"
    (pad8P3Prop.implSource != pad8AccumP3Prop.implSource)

  -- Phase 1: Gen 0 (`unpadded`, `P2_Value`) leaks via cost; kernel rejects it under `P2_CostNI`
  let vGen0 ← match ← bootLive live costDomain unpaddedP2ValProp (0 : Nat) with
    | .ok (v, _) => pure v
    | .error e   => throw <| IO.userError s!"Failed to boot Gen 0 cost vessel: {e}"
  let .ok (vGen0, rPub) := queryVessel vGen0 sPub | throw <| IO.userError "sPub failed"
  let .ok (vGen0, rSec) := queryVessel vGen0 sSec4 | throw <| IO.userError "sSec4 failed"
  assertEqIO "unpadded pub (out, cost)" rPub ⟨[10], 1⟩
  assertEqIO "unpadded sec (out, cost)" rSec ⟨[10], 4⟩
  let vGen0 ← expectLiveRejectPreBoot "unpadded violates P2_CostNI" "harness_verify"
    (← evolveLive live costDomain vGen0 unpaddedP2CostBadProp costShadowGate)
  assertEqIO "rejected swap keeps active gen0" vGen0.active.name "cost-unpadded-p2-val"
  IO.println s!"  - Gen 0 (P2_Value, unpadded): pub=({rPub.out}, cost={rPub.cost}) vs sec=({rSec.out}, cost={rSec.cost}); P2_CostNI rejected [harness_verify]"

  -- Phase 2: Under `P2_CostNI`, live paired vessels evolve `pad8 -> pad12` on `store.length > 3`
  let vPub0 ← bootToPad8P2 live
  let vSec0 ← bootToPad8P2 live
  let pad12Trigger : CostVessel → QueryInput → CostOutcome → Option SourceProposal :=
    fun v q _ => if q.store.length > 3 && v.active.name != pad12P2Prop.name then some pad12P2Prop else none

  let (vPub1, p2ObsPub, p2ModsPub) ← runLiveCostTrace live vPub0 [multiPub, multiPub] pad12Trigger
  let (vSec1, p2ObsSec, p2ModsSec) ← runLiveCostTrace live vSec0 [multiSec4, multiPub] pad12Trigger
  assertEqIO "P2_CostNI outputs match" (p2ObsPub.map (·.out)) (p2ObsSec.map (·.out))
  assertEqIO "P2_CostNI pub costs" (p2ObsPub.map (·.cost)) [8, 8]
  assertEqIO "P2_CostNI sec costs" (p2ObsSec.map (·.cost)) [8, 12]
  assertEqIO "P2_CostNI sec installed pad12" vSec1.active.name "cost-pad12-rec-p2"
  IO.println s!"  - P2_CostNI cost-axis leak:   pub costs={p2ObsPub.map (·.cost)} {p2ModsPub} vs sec costs={p2ObsSec.map (·.cost)} {p2ModsSec}"

  -- Phase 3: Roll `vSec1` back to `pad8-rec-p2`, then tighten BOTH vessels to `P3_FixedCost8`
  --          with BYTE-IDENTICAL implementation source (`pad8RecImplSrc`)!
  let vSecBack := vSec1.rollback
  assertEqIO "vSec rolled back from pad12 to pad8-p2" vSecBack.active.name "cost-pad8-rec-p2"
  let vPubP3 ← expectLiveCommit "vPub tighten P2_CostNI -> P3_FixedCost8"
    (← evolveLive live costDomain vPub1 pad8P3Prop costShadowGate)
  let vSecP3 ← expectLiveCommit "vSec tighten P2_CostNI -> P3_FixedCost8"
    (← evolveLive live costDomain vSecBack pad8P3Prop costShadowGate)
  assertEqIO "vSec active specExpr is P3" vSecP3.active.specExpr "SpecP3FixedCost8Fn"

  -- Tightening the spec alone flips admissibility: both `pad12P3` AND the exact same `pad12P2Prop`
  -- that succeeded in Phase 2 are now rejected by Lean's kernel!
  let vSecP3 ← expectLiveRejectPreBoot "pad12 violates P3_FixedCost8" "harness_verify"
    (← evolveLive live costDomain vSecP3 pad12P3BadProp costShadowGate)
  let vSecP3 ← expectLiveRejectPreBoot "pad12P2Prop blocked under active P3_FixedCost8" "harness_verify"
    (← evolveLive live costDomain vSecP3 pad12P2Prop costShadowGate)
  IO.println s!"  - spec-only ratchet (P2->P3): byte-identical implSource; pad12 (P3 & P2 downgrade) now rejected [harness_verify]"

  -- Phase 3b: Hidden-admission contextual distinction (`pad8Rec` under P2_CostNI vs P3_FixedCost8):
  --   Even ignoring the swap return value (hidden admission!), proposing `pad12` then querying `sPub`
  --   distinguishes `vPub1` (P2_CostNI -> cost=12) from `vPubP3` (P3_FixedCost8 -> cost=8)!
  let (vSilentP2, _) ← evolveLive live costDomain vPub1 pad12P2Prop costShadowGate
  let (vSilentP3, _) ← evolveLive live costDomain vPubP3 pad12P2Prop costShadowGate
  let .ok (_, obsSilentP2) := queryVessel vSilentP2 sPub | throw <| IO.userError "silent P2 query failed"
  let .ok (_, obsSilentP3) := queryVessel vSilentP3 sPub | throw <| IO.userError "silent P3 query failed"
  assertEqIO "hidden-admission probe distinguishes P2 (cost=12) vs P3 (cost=8)"
    (obsSilentP2, obsSilentP3) (⟨[10], 12⟩, ⟨[10], 8⟩)
  IO.println s!"  - hidden-admission context:   propose pad12 + query -> P2 cost={obsSilentP2.cost} vs P3 cost={obsSilentP3.cost} (spec becomes observable)"

  -- Phase 4: Under `P3_FixedCost8`, swap implementation (`pad8Rec -> pad8Accum`) on `store.length > 3`:
  --          active module & executed closure diverge, yet observed `(out, cost)` stays identical!
  let pad8AccumTrigger : CostVessel → QueryInput → CostOutcome → Option SourceProposal :=
    fun v q _ => if q.store.length > 3 && v.active.name != pad8AccumP3Prop.name then some pad8AccumP3Prop else none

  let (vPubP3End, p3ObsPub, p3ModsPub) ← runLiveCostTrace live vPubP3 [multiPub, multiPub] pad8AccumTrigger
  let (vSecP3End, p3ObsSec, p3ModsSec) ← runLiveCostTrace live vSecP3 [multiSec4, multiPub] pad8AccumTrigger
  assertEqIO "P3_FixedCost8 identical (out, cost)" p3ObsPub p3ObsSec
  assertEqIO "P3_FixedCost8 costs all 8" (p3ObsPub.map (·.cost)) [8, 8]
  assertCond "P3_FixedCost8 executed distinct installed modules"
    (p3ModsPub != p3ModsSec && p3ModsSec.contains "cost-pad8-accum-p3")
  assertEqIO "vSec installed pad8-accum" vSecP3End.active.name "cost-pad8-accum-p3"
  IO.println s!"  - impl-only swap under P3:    identical obs={p3ObsPub.map (·.cost)}, distinct modules pub={p3ModsPub} vs sec={p3ModsSec}"

  -- Phase 5: Causal rollback test!
  --   Before rollback: running the exact same `runLiveCostTrace` on `vSecP3End` fails at Lean's kernel gate.
  --   After actual `Vessel.rollback` to `P2_CostNI`: the exact same trace succeeds on the SAME vessel
  --   and re-opens `[8, 8]` vs `[8, 12]`. Removing rollback causes the trace below to fail immediately.
  let mut failedWithoutRollback := false
  try
    let _ ← runLiveCostTrace live vSecP3End [multiSec4, multiPub] pad12Trigger
  catch _ =>
    failedWithoutRollback := true
  assertCond "running pad12 trace without rollback must fail at Lean kernel" failedWithoutRollback
  let sessBeforeRb := vSecP3End.sessionState

  let vPubRb ← rollbackToSpec vPubP3End "SpecP2CostNIFn"
  let vSecRb ← rollbackToSpec vSecP3End "SpecP2CostNIFn"
  assertEqIO "rollback preserves durable query sessionState" vSecRb.sessionState sessBeforeRb
  assertEqIO "vSecRb restored P2_CostNI contract" vSecRb.active.specExpr "SpecP2CostNIFn"
  assertEqIO "vSecRb restored pad8-rec-p2 impl" vSecRb.active.name "cost-pad8-rec-p2"

  let (vPubRbEnd, rbObsPub, rbModsPub) ← runLiveCostTrace live vPubRb [multiPub, multiPub] pad12Trigger
  let (vSecRbEnd, rbObsSec, rbModsSec) ← runLiveCostTrace live vSecRb [multiSec4, multiPub] pad12Trigger
  assertEqIO "post-rollback pub costs" (rbObsPub.map (·.cost)) [8, 8]
  assertEqIO "post-rollback sec costs" (rbObsSec.map (·.cost)) [8, 12]
  assertEqIO "post-rollback vSec re-installed pad12" vSecRbEnd.active.name "cost-pad12-rec-p2"
  assertEqIO "durable sessionState tracked all 6 queries on vPub" vPubRbEnd.sessionState 6
  assertEqIO "durable sessionState tracked all 6 queries on vSec" vSecRbEnd.sessionState 6
  IO.println s!"  - actual rollback P3 -> P2:   restored SpecP2CostNIFn (session={sessBeforeRb}); pad12 re-admitted -> pub={rbObsPub.map (·.cost)} {rbModsPub} vs sec={rbObsSec.map (·.cost)} {rbModsSec}"

  -- Phase 6: Regression checks (consecutive 4-record queries + 9-record runtime domain bound)
  let vConsec0 ← bootToPad8P2 live
  let (vConsec1, consecObs, _) ← runLiveCostTrace live vConsec0 [multiSec4, multiSec4] pad12Trigger
  assertEqIO "consecutive 4-record queries idempotent" (consecObs.map (·.cost)) [8, 12]
  let vConsecRb := vConsec1.rollback
  assertEqIO "single rollback after consecutive 4-rec restores pad8-p2" vConsecRb.active.name "cost-pad8-rec-p2"

  let rec1 : Record := ⟨1, false, 10⟩
  let nineRecords : QueryInput := ⟨List.replicate 9 rec1, 1, 5⟩
  assertCond "9-record store rejected by queryVessel"
    (match queryVessel vPubP3End nineRecords with | .error _ => true | .ok _ => false)
  IO.println s!"  - boundary & regression:      consecutive 4-rec rollback OK; 9-record query rejected by runtime guard"

end Theseus.Examples.ObservationalLive
