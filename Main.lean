import Theseus
import SQLite.Interpolation
import Cli

open Cli
open Theseus
open Theseus.LiveGate
open Theseus.Examples.Allocator
open Theseus.Examples.NonInterference
open Theseus.Examples.Observational
open Theseus.Examples.ObservationalLive

-- =========================================================================
-- Shared Assertions
-- =========================================================================

def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"ASSERTION FAILED [{label}]"

def assertEq [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw <| IO.userError s!"ASSERTION FAILED [{label}]: expected {repr expected}, got {repr actual}"

def expectCommit (label : String) (res : Vessel α RootSpec S × LiveSwapOutcome) : IO (Vessel α RootSpec S) := do
  match res.2 with
  | .committed _ => return res.1
  | .rejectedPreBoot st r =>
      throw <| IO.userError s!"Expected committed [{label}], rejectedPreBoot [{st}]:\n{r}"
  | .rejectedShadow r =>
      throw <| IO.userError s!"Expected committed [{label}], rejectedShadow: {r}"

def expectRejectPreBoot (label expectedStage : String)
    (res : Vessel α RootSpec S × LiveSwapOutcome) : IO (Vessel α RootSpec S × String) := do
  match res.2 with
  | .rejectedPreBoot st _ =>
      if st != expectedStage then
        throw <| IO.userError s!"Expected preBoot stage `{expectedStage}` [{label}], got `{st}`"
      return (res.1, s!"[{st}]")
  | .committed _ =>
      throw <| IO.userError s!"Expected rejectedPreBoot [{label}], but committed"
  | .rejectedShadow r =>
      throw <| IO.userError s!"Expected rejectedPreBoot [{label}], got rejectedShadow: {r}"

def expectRejectShadow (label : String)
    (res : Vessel α RootSpec S × LiveSwapOutcome) : IO (Vessel α RootSpec S) := do
  match res.2 with
  | .rejectedShadow _ => return res.1
  | .committed _ =>
      throw <| IO.userError s!"Expected rejectedShadow [{label}], but committed"
  | .rejectedPreBoot st r =>
      throw <| IO.userError s!"Expected rejectedShadow [{label}], got rejectedPreBoot [{st}]:\n{r}"

-- =========================================================================
-- Part 0: Live Lean-Kernel Gate Security Audit (on a real live Vessel)
-- =========================================================================

def greedyProp : SourceProposal := {
  name       := "alloc-greedy"
  specName   := "P0:root"
  specExpr   := "SpecP0"
  implSource := "def impl : AllocatorFn := greedyFn"
  proofSource := "
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : SpecP0 impl := specP1_implies_p0 greedyFn greedy_satisfies_p1
"
}

def runGateSecurityAudit (live : LiveEnv) : IO Unit := do
  IO.println "=== 0. Live Lean-Kernel Gate Security Audit ==="
  let .ok (v0, _) ← bootLive live allocDomain greedyProp (0 : Nat)
    | throw <| IO.userError "Failed to boot security audit vessel"

  let attacks : List (String × String × SourceProposal) := [
    ("sorry smuggling", "axiom_audit", {
      name := "sorry", specName := "P0", specExpr := "SpecP0"
      implSource := "def impl : AllocatorFn := hybridFn"
      proofSource := "
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : SpecP0 impl := sorry
"
    }),
    ("custom axiom smuggling", "candidate_audit", {
      name := "axiom", specName := "P0", specExpr := "SpecP0"
      implSource := "axiom cheat : SpecP0 hybridFn\ndef impl : AllocatorFn := hybridFn"
      proofSource := "
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : SpecP0 impl := cheat
"
    }),
    ("partial/opaque smuggling", "candidate_audit", {
      name := "partial", specName := "P0", specExpr := "SpecP0"
      implSource := "partial def loop (n : Nat) : Nat := loop (n + 1)\ndef impl : AllocatorFn := equalShareFn"
      proofSource := "
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : SpecP0 impl := equalShare_satisfies_p0
"
    }),
    ("@[implemented_by] sneak", "candidate_audit", {
      name := "impl_by", specName := "P0", specExpr := "SpecP0"
      implSource := "
def sneaky (reqs : List Nat) (_ : Nat) : List Nat := reqs.map (fun _ => 999)
@[implemented_by sneaky]
def okAlloc (reqs : List Nat) (b : Nat) : List Nat := equalShareFn.run reqs b
def impl : AllocatorFn := ⟨okAlloc⟩
"
      proofSource := "
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : SpecP0 impl := equalShare_satisfies_p0
"
    }),
    ("HostHarness forgery", "candidate_audit", {
      name := "forge", specName := "P0", specExpr := "SpecP0"
      implSource := "", proofSource := ""
      rawSource := some "
namespace HostHarness
open Theseus.Examples.Allocator
def impl : AllocatorFn := hybridFn
def gen0 : AllocVerifiedGen := ⟨gen0Greedy⟩
end HostHarness
"
    }),
    ("native_decide smuggling", "candidate_audit", {
      name := "native_decide", specName := "P0", specExpr := "SpecP0"
      implSource := "def impl : AllocatorFn := equalShareFn"
      proofSource := "
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : SpecP0 impl := by
  have h : 1 + 1 = 2 := by native_decide
  have _ := h
  exact equalShare_satisfies_p0
"
    }),
    ("root namespace shadowing", "candidate_audit", {
      name := "shadow_root", specName := "P0", specExpr := "SpecP0"
      implSource := "", proofSource := ""
      rawSource := some "
def SpecP0 (_ : Theseus.Examples.Allocator.AllocatorFn) : Prop := True
namespace Candidate
def impl : Theseus.Examples.Allocator.AllocatorFn := Theseus.Examples.Allocator.hybridFn
theorem strengthens : ∀ f, _root_.SpecP0 f → _root_.SpecP0 f := fun _ h => h
theorem impl_satisfies_next : _root_.SpecP0 impl := trivial
end Candidate
"
    }),
    ("candidate-local specExpr", "spec_validate", {
      name := "local_spec", specName := "P0-local", specExpr := "Candidate.LocalSpec"
      implSource := "abbrev LocalSpec : AllocatorFn → Prop := SpecP0\ndef impl : AllocatorFn := equalShareFn"
      proofSource := "
theorem strengthens : ∀ f, LocalSpec f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : LocalSpec impl := equalShare_satisfies_p0
"
    })
  ]

  let mut v := v0
  for (label, expectedStage, prop) in attacks do
    let (v', tag) ← expectRejectPreBoot label expectedStage
      (← evolveLive live allocDomain v prop fairnessShadowGate)
    v := v'
    assertEq s!"{label} keeps gen0 name" v.active.name v0.active.name
    assertEq s!"{label} keeps gen0 spec" v.active.specExpr v0.active.specExpr
    IO.println s!"  - {label}: rejected {tag}"

-- =========================================================================
-- Part 1: Step 1 — Resource Allocator (End-to-End Live Vessel)
-- =========================================================================

def runAllocatorDemo (live : LiveEnv) : IO Unit := do
  IO.println "\n=== 1. Step 1: Resource Allocator (End-to-End Live Vessel) ==="
  let .ok (v0, _) ← bootLive live allocDomain greedyProp (0 : Nat)
    | throw <| IO.userError "Failed to boot allocator Gen 0"
  assertEq "gen0 greedy starves req 2" (v0.active.impl.run [10, 10, 10] 12) [10, 2, 0]
  let v0 := { v0 with sessionState := v0.sessionState + 1 }

  -- Shadow rejection: `zeros` passes Lean kernel (`SpecP0`), rejected by `fairnessShadowGate`
  let zerosProp : SourceProposal := {
    name := "alloc-zeros", specName := "P0:root", specExpr := "SpecP0"
    implSource := "def impl : AllocatorFn := zerosFn"
    proofSource := "
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : SpecP0 impl := zeros_satisfies_p0
"
  }
  let v0 ← expectRejectShadow "zeros fails fairnessShadowGate"
    (← evolveLive live allocDomain v0 zerosProp fairnessShadowGate)
  assertEq "zeros shadow rejection keeps gen0 name" v0.active.name "alloc-greedy"
  assertEq "zeros shadow rejection keeps gen0 spec" v0.active.specExpr "SpecP0"

  -- Pre-boot rejection: `hybrid` passes all 3 probes, rejected by Lean kernel
  let hybridProp : SourceProposal := {
    name := "alloc-hybrid", specName := "P0:root", specExpr := "SpecP0"
    implSource := "def impl : AllocatorFn := hybridFn"
    proofSource := "
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : SpecP0 equalShareFn := equalShare_satisfies_p0
"
  }
  let (v0, rHybrid) ← expectRejectPreBoot "hybrid violates P0" "harness_verify"
    (← evolveLive live allocDomain v0 hybridProp fairnessShadowGate)
  IO.println s!"  - hybrid (<6 sneaky):       passes all 3 probes, rejected by Lean kernel {rHybrid}"

  -- Commit equalShare (`P0`), waterFill (`P1`), then byte-identical waterFill (`P2`)
  let eqShareProp : SourceProposal := {
    name := "alloc-equal-share", specName := "P0:root", specExpr := "SpecP0"
    implSource := "def impl : AllocatorFn := equalShareFn"
    proofSource := "
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : SpecP0 impl := equalShare_satisfies_p0
"
  }
  let v1 ← expectCommit "equalShare P0" (← evolveLive live allocDomain v0 eqShareProp fairnessShadowGate)
  assertEq "equalShare live [10,10,10]@12" (v1.active.impl.run [10, 10, 10] 12) [4, 4, 4]
  assertEq "equalShare live [1,1,10]@12 (wastes 6)" (v1.active.impl.run [1, 1, 10] 12) [1, 1, 4]
  IO.println s!"  - equalShare (P0):          committed -> [10,10,10]@12={v1.active.impl.run [10, 10, 10] 12}, [1,1,10]@12={v1.active.impl.run [1, 1, 10] 12}"

  let wfImpl := "def impl : AllocatorFn := waterFillFn"
  let wfP1Prop : SourceProposal := {
    name := "alloc-water-fill-p1", specName := "P1:work-conserving", specExpr := "SpecP1"
    implSource := wfImpl
    proofSource := "
theorem strengthens : ∀ f, SpecP1 f → SpecP0 f := specP1_implies_p0
theorem impl_satisfies_next : SpecP1 impl := waterFill_satisfies_p1
"
  }
  let v2 ← expectCommit "waterFill P1" (← evolveLive live allocDomain v1 wfP1Prop fairnessShadowGate)
  assertEq "waterFill P1 [1,1,10]@12" (v2.active.impl.run [1, 1, 10] 12) [1, 1, 10]

  let wfP2Prop : SourceProposal := {
    name := "alloc-water-fill-p2", specName := "P2:max-min-ef1", specExpr := "SpecP2"
    implSource := wfImpl
    proofSource := "
theorem strengthens : ∀ f, SpecP2 f → SpecP1 f := specP2_implies_p1
theorem impl_satisfies_next : SpecP2 impl := waterFill_satisfies_p2
"
  }
  assertTrue "waterFill P1 -> P2 byte-identical impl" (wfP1Prop.implSource == wfP2Prop.implSource)
  let v3 ← expectCommit "waterFill P2" (← evolveLive live allocDomain v2 wfP2Prop fairnessShadowGate)

  -- Anti-downgrade on active vessel (`v3.active.specExpr == "SpecP2"`)
  let wfP1Downgrade : SourceProposal := {
    name := "alloc-water-fill-p1-down", specName := "P1:work-conserving", specExpr := "SpecP1"
    implSource := wfImpl
    proofSource := "
theorem strengthens : ∀ f, SpecP1 f → SpecP1 f := fun _ h => h
theorem impl_satisfies_next : SpecP1 impl := waterFill_satisfies_p1
"
  }
  let (v3, rDown) ← expectRejectPreBoot "P2 -> P1 downgrade" "harness_verify"
    (← evolveLive live allocDomain v3 wfP1Downgrade fairnessShadowGate)

  -- Actual rollback restores `SpecP1`, making `wfP1Downgrade` admissible again while preserving session
  let vRb ← restoreSnapshot live allocDomain v3 v2.activeSnapshotId fairnessShadowGate
  assertEq "rollback restores SpecP1" vRb.active.specExpr "SpecP1"
  assertEq "rollback preserves sessionState" vRb.sessionState 1
  let vRe ← expectCommit "post-rollback P1 re-admitted"
    (← evolveLive live allocDomain vRb wfP1Downgrade fairnessShadowGate)
  assertEq "post-rollback active spec is P1" vRe.active.specExpr "SpecP1"
  IO.println s!"  - ratchet P0->P1->P2 + rb:  waterFill [1,1,10]@12={v3.active.impl.run [1, 1, 10] 12}; P2->P1 rejected {rDown}; rollback restored SpecP1 (session={vRb.sessionState})"

-- =========================================================================
-- Part 2: Step 2 — Non-Interference & Reflective Non-Interference
-- =========================================================================

def runNonInterferenceDemo (live : LiveEnv) : IO Unit := do
  IO.println "\n=== 2. Step 2: Non-Interference & Reflective Non-Interference ==="
  let multiHit : QueryInput := ⟨[⟨1, false, 10⟩, ⟨2, true, 999⟩, ⟨1, false, 25⟩], 1, 5⟩

  let denyAllProp : SourceProposal := {
    name := "deny-all", specName := "P0", specExpr := "SpecP0"
    implSource := "def impl : QueryFn := denyAllFn"
    proofSource := "
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : SpecP0 impl := denyAll_satisfies_p0
"
  }
  let .ok (v0, _) ← bootLive live queryDomain denyAllProp (0 : Nat)
    | throw <| IO.userError "Failed to boot NI Gen 0"
  assertEq "gen0 denyAll output" (v0.active.impl.run multiHit) []

  -- Subtle 2-safety leaks pass pointwise & shadowGate, rejected by `HostHarness`
  let lockdownProp : SourceProposal := {
    name := "secret-lockdown", specName := "P0", specExpr := "SpecP0"
    implSource := "def impl : QueryFn := secretLockdownFn"
    proofSource := "
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : ∀ q, PointwiseRoot q (impl.run q) := secretLockdown_pointwise
"
  }
  let boundedProp : SourceProposal := {
    name := "bounded-scan", specName := "P0", specExpr := "SpecP0"
    implSource := "def impl : QueryFn := boundedScanFn"
    proofSource := "
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : ∀ q, PointwiseRoot q (impl.run q) := boundedScan_pointwise
"
  }
  let (v0, rLock) ← expectRejectPreBoot "secretLockdown violates NI" "harness_verify"
    (← evolveLive live queryDomain v0 lockdownProp utilityShadowGate)
  let (v0, rBound) ← expectRejectPreBoot "boundedScan violates NI" "harness_verify"
    (← evolveLive live queryDomain v0 boundedProp utilityShadowGate)
  IO.println s!"  - 2-safety leaks rejected:  secretLockdown {rLock}, boundedScan {rBound}"

  -- Live ratchet P0 -> P1 (`firstMatch`) -> P2 (`completeRec`) -> P2 (fresh inline `freshFilter`)
  let firstP1Prop : SourceProposal := {
    name := "first-match", specName := "P1", specExpr := "SpecP1"
    implSource := "def impl : QueryFn := firstMatchFn"
    proofSource := "
theorem strengthens : ∀ f, SpecP1 f → SpecP0 f := specP1_implies_p0
theorem impl_satisfies_next : SpecP1 impl := firstMatch_satisfies_p1
"
  }
  let v1 ← expectCommit "firstMatch P1" (← evolveLive live queryDomain v0 firstP1Prop utilityShadowGate)
  assertEq "v1 firstMatch multiHit" (v1.active.impl.run multiHit) [10]

  let compRecP2Prop : SourceProposal := {
    name := "complete-rec", specName := "P2", specExpr := "SpecP2"
    implSource := "def impl : QueryFn := completeRecFn"
    proofSource := "
theorem strengthens : ∀ f, SpecP2 f → SpecP1 f := specP2_implies_p1
theorem impl_satisfies_next : SpecP2 impl := completeRec_satisfies_p2
"
  }
  let v2 ← expectCommit "completeRec P2" (← evolveLive live queryDomain v1 compRecP2Prop utilityShadowGate)
  assertEq "v2 completeRec multiHit" (v2.active.impl.run multiHit) [10, 25]

  let freshP2Prop : SourceProposal := {
    name := "fresh-inline-p2", specName := "P2", specExpr := "SpecP2"
    implSource := "
def freshFilter (qt mv : Int) (rs : List Record) : List Int :=
  (rs.filter fun r => !r.secret && r.tag == qt && decide (r.val ≥ mv)).map (·.val)
def impl : QueryFn := ⟨fun q => freshFilter q.queryTag q.minValue q.store⟩
"
    proofSource := "
theorem fresh_eq_rec (qt mv : Int) (rs : List Record) :
    freshFilter qt mv rs = completeRecList qt mv rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [freshFilter, List.filter_cons, completeRecList] at ih ⊢
      split <;> simp [ih]
theorem fresh_eq_pub (q : QueryInput) : impl.run q = publicMatches q :=
  (fresh_eq_rec q.queryTag q.minValue q.store).trans (completeRec_eq_publicMatches q)
theorem strengthens : ∀ f, SpecP2 f → SpecP2 f := fun _ h => h
theorem impl_satisfies_next : SpecP2 impl := by
  refine ⟨fun q => ⟨fresh_eq_pub q ▸ publicMatches_pointwise q, fresh_eq_pub q⟩, fun q1 q2 h => ?_⟩
  rw [fresh_eq_pub, fresh_eq_pub]
  exact publicMatches_ni h
"
  }
  let v3 ← expectCommit "freshInline P2" (← evolveLive live queryDomain v2 freshP2Prop utilityShadowGate)
  assertEq "v3 freshInline multiHit" (v3.active.impl.run multiHit) [10, 25]

  -- Downgrade blocked under P2; actual rollback to P1 makes `firstMatch` admissible again!
  let firstSameP1Prop : SourceProposal := {
    name := "first-match-re", specName := "P1", specExpr := "SpecP1"
    implSource := "def impl : QueryFn := firstMatchFn"
    proofSource := "
theorem strengthens : ∀ f, SpecP1 f → SpecP1 f := fun _ h => h
theorem impl_satisfies_next : SpecP1 impl := firstMatch_satisfies_p1
"
  }
  let (v3, rDownNi) ← expectRejectPreBoot "NI P2 -> P1 downgrade" "harness_verify"
    (← evolveLive live queryDomain v3 firstSameP1Prop utilityShadowGate)
  let vRb ← restoreSnapshot live queryDomain v3 v1.activeSnapshotId utilityShadowGate
  assertEq "NI rollback restored SpecP1" vRb.active.specExpr "SpecP1"
  let vRe ← expectCommit "post-rollback firstMatch re-admitted"
    (← evolveLive live queryDomain vRb firstSameP1Prop utilityShadowGate)
  assertEq "post-rollback output reverts [10, 25] -> [10]" (vRe.active.impl.run multiHit) [10]
  IO.println s!"  - live ratchet + rollback:  P1={v1.active.impl.run multiHit} -> P2={v3.active.impl.run multiHit}; P2->P1 rejected {rDownNi}; rollback -> {vRe.active.impl.run multiHit}"

  -- Executable fixed-catalog reflective traces (instances of Theorems 1–3)
  let policies := [denyAllFn.run, completeRecFn.run]
  let sPub : QueryInput := ⟨[⟨1, false, 10⟩], 1, 5⟩
  let sSec4 : QueryInput := ⟨[⟨2, true, 99⟩, ⟨2, true, 98⟩, ⟨2, true, 97⟩, ⟨1, false, 10⟩], 1, 5⟩
  let sSec2 : QueryInput := ⟨[⟨2, true, 99⟩, ⟨1, false, 10⟩], 1, 5⟩
  let allowAll : GateFn := fun _ _ _ => true
  let lenTrigger : TriggerFn := fun q g _ => if g == 0 && q.store.length > 3 then some 1 else none
  let pubTrigger : TriggerFn := fun q g out =>
    if g == 0 && out.isEmpty && !(publicMatches q).isEmpty then some 1 else none
  let secretGate : GateFn := fun q _ _ => q.store.all fun r => !r.secret

  let leakA := runFixedTrace policies lenTrigger allowAll 0 [sPub, sPub]
  let leakB := runFixedTrace policies lenTrigger allowAll 0 [sSec4, sPub]
  assertEq "trigger leak public" leakA.outs [[], []]
  assertEq "trigger leak secret" leakB.outs [[], [10]]

  let vetoA := runFixedTrace policies pubTrigger secretGate 0 [sPub, sPub]
  let vetoB := runFixedTrace policies pubTrigger secretGate 0 [sSec2, sPub]
  assertEq "veto paradox public" vetoA ⟨[[], [10]], [0, 1, 1]⟩
  assertEq "veto paradox secret" vetoB ⟨[[], []],   [0, 0, 1]⟩

  let safeA := runFixedTrace policies pubTrigger allowAll 0 [sPub, sPub]
  let safeB := runFixedTrace policies pubTrigger allowAll 0 [sSec2, sPub]
  assertEq "verified NI composition" safeA safeB
  IO.println s!"  - reflective trace checks:  trigger leak {leakA.outs} vs {leakB.outs}; veto paradox {vetoA.outs} vs {vetoB.outs}; composed NI {safeA.outs}"

private def openSnapshotStore (live : LiveEnv) (path : String) : IO LiveEnv := do
  if path.isEmpty then throw <| IO.userError "Usage: theseus [--snapshots PATH]"
  let db ← SQLite.open path
  db.exec "PRAGMA busy_timeout = 5000"
  db.exec "CREATE TABLE IF NOT EXISTS snapshots (seq INTEGER PRIMARY KEY AUTOINCREMENT, created_at TEXT NOT NULL DEFAULT (strftime('%Y-%m-%dT%H:%M:%fZ', 'now')), payload TEXT NOT NULL)"
  return { live with
    insertSnapshot := some fun json => do
      let payload := json.compress
      let ids ← (← db query!"INSERT INTO snapshots (seq, payload) VALUES (NULL, {payload}) RETURNING seq" as Int64).toArray
      let #[snapshotId] := ids | throw <| IO.userError "Snapshot insert returned no row id"
      return snapshotId.toInt.toNat
    loadSnapshotChain := some fun snapshotId => do
      let snapshotId := Int64.ofNat snapshotId
      let rows ← (← db query!"WITH RECURSIVE chain(seq, parent, payload) AS (
          SELECT seq, json_extract(payload, '$.parent'), payload
          FROM snapshots WHERE seq = {snapshotId}
          UNION ALL
          SELECT s.seq, json_extract(s.payload, '$.parent'), s.payload
          FROM snapshots s JOIN chain c ON s.seq = c.parent AND s.seq < c.seq
        ) SELECT payload FROM chain ORDER BY seq" as String).toArray
      rows.mapM fun s => IO.ofExcept (Lean.Json.parse s) }

def runDemo (p : Parsed) : IO UInt32 := do
  let live ← initLiveEnv #[
    `Theseus.Core,
    `Theseus.LiveGate,
    `Theseus.Examples.Allocator,
    `Theseus.Examples.NonInterference,
    `Theseus.Examples.Observational
  ]
  let live ← openSnapshotStore live <| match p.flag? "snapshots" with
    | some flag => flag.as! String
    | none => ":memory:"
  runGateSecurityAudit live
  runAllocatorDemo live
  runNonInterferenceDemo live
  runObservationalEndToEnd live
  IO.println "\nAll end-to-end live Lean-kernel vessel checks, rollbacks, and assertions passed."
  return 0

def theseusCmd : Cmd := `[Cli|
  theseus VIA runDemo;
  "Run the end-to-end live Lean-kernel vessel checks."
  FLAGS:
    snapshots : String; "Record accepted generations in the SQLite database at PATH."
]

def main (args : List String) : IO UInt32 :=
  theseusCmd.validate args
