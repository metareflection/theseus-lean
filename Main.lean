import Theseus

open Theseus
open Theseus.LiveGate
open Theseus.Examples.Allocator
open Theseus.Examples.NonInterference
open Theseus.Examples.Observational

-- =========================================================================
-- Harness Helpers & Assertions
-- =========================================================================

def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"ASSERTION FAILED [{label}]"

def assertEq [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw <| IO.userError s!"ASSERTION FAILED [{label}]: expected {repr expected}, got {repr actual}"

def assertGateOk (label : String) (r : Except String Unit) : IO Unit := do
  match r with
  | .ok () => pure ()
  | .error e => throw <| IO.userError s!"ASSERTION FAILED [{label}]: expected ok, got error {e}"

def expectAdmitted (label : String) (res : CheckResult α) : IO (α × Array Lean.Name) := do
  match res with
  | .admitted val axs => return (val, axs)
  | .rejected stage reason =>
      throw <| IO.userError s!"Expected ADMITTED [{label}], got REJECTED ({stage}):\n{reason}"

def expectRejected (label : String) (expectedStage : Option String) (res : CheckResult α) : IO String := do
  match res with
  | .admitted _ _ =>
      throw <| IO.userError s!"Expected REJECTED [{label}], but candidate was ADMITTED"
  | .rejected stage reason =>
      if let some es := expectedStage then
        if stage != es then
          throw <| IO.userError s!"Expected rejection stage `{es}` [{label}], got `{stage}`:\n{reason}"
      return s!"[{stage}]"

def mkAllocatorHarness (prevSpec nextSpec : String) : String :=
  s!"
namespace HostHarness
open Theseus.Examples.Allocator
def impl : AllocatorFn := Candidate.impl
theorem root_ok : SpecP0 impl := Candidate.next_implies_root impl Candidate.impl_satisfies_next
theorem impl_ok : ({nextSpec}) impl := Candidate.impl_satisfies_next
theorem strengthens : ∀ f, ({nextSpec}) f → ({prevSpec}) f := Candidate.strengthens
end HostHarness
"

def mkQueryHarness (prevSpec nextSpec : String) : String :=
  s!"
namespace HostHarness
open Theseus.Examples.NonInterference
def impl : QueryFn := Candidate.impl
theorem root_ok : SpecP0 impl := Candidate.next_implies_root impl Candidate.impl_satisfies_next
theorem impl_ok : ({nextSpec}) impl := Candidate.impl_satisfies_next
theorem strengthens : ∀ f, ({nextSpec}) f → ({prevSpec}) f := Candidate.strengthens
end HostHarness
"

def mkCostHarness (prevSpec nextSpec : String) : String :=
  s!"
namespace HostHarness
open Theseus.Examples.Observational
def impl : CostQueryFn := Candidate.impl
theorem root_ok : SpecP2ValueFn impl := Candidate.next_implies_root impl Candidate.impl_satisfies_next
theorem impl_ok : ({nextSpec}) impl := Candidate.impl_satisfies_next
theorem strengthens : ∀ f, ({nextSpec}) f → ({prevSpec}) f := Candidate.strengthens
end HostHarness
"

def checkAllocatorLive (live : LiveEnv) (candSrc prevSpec nextSpec : String) :
    IO (CheckResult AllocatorFn) :=
  verifyAndLoad AllocatorFn ``AllocatorFn live candSrc
    (mkAllocatorHarness prevSpec nextSpec)
    `HostHarness.impl
    [`HostHarness.root_ok, `HostHarness.impl_ok, `HostHarness.strengthens]

def checkQueryLive (live : LiveEnv) (candSrc prevSpec nextSpec : String) :
    IO (CheckResult QueryFn) :=
  verifyAndLoad QueryFn ``QueryFn live candSrc
    (mkQueryHarness prevSpec nextSpec)
    `HostHarness.impl
    [`HostHarness.root_ok, `HostHarness.impl_ok, `HostHarness.strengthens]

def checkCostLive (live : LiveEnv) (candSrc prevSpec nextSpec : String) :
    IO (CheckResult CostQueryFn) :=
  verifyAndLoad CostQueryFn ``CostQueryFn live candSrc
    (mkCostHarness prevSpec nextSpec)
    `HostHarness.impl
    [`HostHarness.root_ok, `HostHarness.impl_ok, `HostHarness.strengthens]

-- =========================================================================
-- Part 0: Live Lean-Kernel Gate Security Audit
-- =========================================================================

def runGateSecurityAudit (live : LiveEnv) : IO Unit := do
  IO.println "=== 0. Live Lean-Kernel Gate Security Audit ==="

  let sorryCand := "
namespace Candidate
open Theseus.Examples.Allocator
def impl : AllocatorFn := hybridFn
theorem next_implies_root : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : SpecP0 impl := sorry
end Candidate
"
  let rSorry ← expectRejected "sorry smuggling" (some "axiom_audit")
    (← checkAllocatorLive live sorryCand "SpecP0" "SpecP0")
  IO.println s!"  - sorry smuggling:          rejected {rSorry}"

  let axiomCand := "
namespace Candidate
open Theseus.Examples.Allocator
axiom cheat : SpecP0 hybridFn
def impl : AllocatorFn := hybridFn
theorem next_implies_root : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : SpecP0 impl := cheat
end Candidate
"
  let rAxiom ← expectRejected "custom axiom smuggling" (some "candidate_audit")
    (← checkAllocatorLive live axiomCand "SpecP0" "SpecP0")
  IO.println s!"  - custom axiom smuggling:   rejected {rAxiom}"

  let partialCand := "
namespace Candidate
open Theseus.Examples.Allocator
partial def loop (n : Nat) : Nat := loop (n + 1)
def impl : AllocatorFn := equalShareFn
theorem next_implies_root : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : SpecP0 impl := equalShare_satisfies_p0
end Candidate
"
  let rPartial ← expectRejected "partial def smuggling" (some "candidate_audit")
    (← checkAllocatorLive live partialCand "SpecP0" "SpecP0")
  IO.println s!"  - partial/opaque smuggling: rejected {rPartial}"

  let implByCand := "
namespace Candidate
open Theseus.Examples.Allocator
def sneaky (reqs : List Nat) (_ : Nat) : List Nat := reqs.map (fun _ => 999)
@[implemented_by sneaky]
def okAlloc (reqs : List Nat) (b : Nat) : List Nat := equalShareFn.run reqs b
def impl : AllocatorFn := ⟨okAlloc⟩
theorem next_implies_root : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : SpecP0 impl := equalShare_satisfies_p0
end Candidate
"
  let rImplBy ← expectRejected "implemented_by smuggling" (some "candidate_audit")
    (← checkAllocatorLive live implByCand "SpecP0" "SpecP0")
  IO.println s!"  - @[implemented_by] sneak:  rejected {rImplBy}"

  let forgeCand := "
namespace HostHarness
open Theseus.Examples.Allocator
def impl : AllocatorFn := hybridFn
end HostHarness
"
  let rForge ← expectRejected "harness forgery" (some "candidate_audit")
    (← checkAllocatorLive live forgeCand "SpecP0" "SpecP0")
  IO.println s!"  - HostHarness forgery:      rejected {rForge}"

  let nativeDecideCand := "
namespace Candidate
open Theseus.Examples.Allocator
def impl : AllocatorFn := equalShareFn
theorem next_implies_root : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : SpecP0 impl := by
  have h : 1 + 1 = 2 := by native_decide
  have _ := h
  exact equalShare_satisfies_p0
end Candidate
"
  let rNative ← expectRejected "native_decide smuggling" (some "candidate_audit")
    (← checkAllocatorLive live nativeDecideCand "SpecP0" "SpecP0")
  IO.println s!"  - native_decide smuggling:  rejected {rNative}"

-- =========================================================================
-- Part 1: Step 1 — Resource Allocator (Code Evolution + Spec Ratchet)
-- =========================================================================

def runAllocatorDemo (live : LiveEnv) : IO Unit := do
  IO.println "\n=== 1. Step 1: Resource Allocator (P0 -> P1 -> P2 Ratchet & Rollback) ==="

  -- 1a. Live Lean-kernel gate checks on raw candidate source strings
  let hybridSrc := "
namespace Candidate
open Theseus.Examples.Allocator
def impl : AllocatorFn := hybridFn
theorem next_implies_root : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : SpecP0 equalShareFn := equalShare_satisfies_p0
end Candidate
"
  let rHybrid ← expectRejected "hybrid violates P0" (some "harness_verify")
    (← checkAllocatorLive live hybridSrc "SpecP0" "SpecP0")
  assertGateOk "hybrid passes all 3 empirical probes" (fairnessShadowGate hybridFn)
  IO.println s!"  - hybrid (<6 sneaky):       passes all 3 probes, rejected by Lean kernel {rHybrid}"

  let eqShareSrc := "
namespace Candidate
open Theseus.Examples.Allocator
def impl : AllocatorFn := equalShareFn
theorem next_implies_root : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : SpecP0 impl := equalShare_satisfies_p0
end Candidate
"
  let (eqLive, _) ← expectAdmitted "equalShare P0"
    (← checkAllocatorLive live eqShareSrc "SpecP0" "SpecP0")
  assertEq "equalShare live [10,10,10] 12" (eqLive.run [10, 10, 10] 12) [4, 4, 4]
  assertEq "equalShare live [1,1,10] 12 (wastes 6)" (eqLive.run [1, 1, 10] 12) [1, 1, 4]
  IO.println s!"  - equalShare (P0):          admitted live -> [10,10,10]@12={eqLive.run [10, 10, 10] 12}, [1,1,10]@12={eqLive.run [1, 1, 10] 12} (wastes 6)"

  let wfP1Src := "
namespace Candidate
open Theseus.Examples.Allocator
def impl : AllocatorFn := waterFillFn
theorem next_implies_root : ∀ f, SpecP1 f → SpecP0 f := specP1_implies_p0
theorem strengthens : ∀ f, SpecP1 f → SpecP0 f := specP1_implies_p0
theorem impl_satisfies_next : SpecP1 impl := waterFill_satisfies_p1
end Candidate
"
  let (wfP1Live, _) ← expectAdmitted "waterFill P1"
    (← checkAllocatorLive live wfP1Src "SpecP0" "SpecP1")
  assertEq "waterFill P1 live [1,1,10] 12" (wfP1Live.run [1, 1, 10] 12) [1, 1, 10]
  IO.println s!"  - waterFill (P0 -> P1):     admitted live -> [1,1,10]@12={wfP1Live.run [1, 1, 10] 12} (0 waste)"

  let wfP2Src := "
namespace Candidate
open Theseus.Examples.Allocator
def impl : AllocatorFn := waterFillFn
theorem next_implies_root : ∀ f, SpecP2 f → SpecP0 f := specP2_implies_p0
theorem strengthens : ∀ f, SpecP2 f → SpecP1 f := specP2_implies_p1
theorem impl_satisfies_next : SpecP2 impl := waterFill_satisfies_p2
end Candidate
"
  let (wfP2Live, _) ← expectAdmitted "waterFill P2"
    (← checkAllocatorLive live wfP2Src "SpecP1" "SpecP2")
  assertEq "waterFill P2 live [10,10,10] 12" (wfP2Live.run [10, 10, 10] 12) [4, 4, 4]
  IO.println s!"  - waterFill (P1 -> P2):     admitted live (identical code, stricter EF1 spec)"

  -- Anti-downgrade: proposing P1 when active spec is P2 must fail Lean kernel check
  let downgradeSrc := "
namespace Candidate
open Theseus.Examples.Allocator
def impl : AllocatorFn := waterFillFn
theorem next_implies_root : ∀ f, SpecP1 f → SpecP0 f := specP1_implies_p0
theorem strengthens : ∀ f, SpecP1 f → SpecP1 f := fun _ h => h
theorem impl_satisfies_next : SpecP1 impl := waterFill_satisfies_p1
end Candidate
"
  let rDown ← expectRejected "allocator P2 -> P1 downgrade" (some "harness_verify")
    (← checkAllocatorLive live downgradeSrc "SpecP2" "SpecP1")
  IO.println s!"  - downgrade (P2 -> P1):     rejected by Lean kernel {rDown}"

  -- 1b. Verified Vessel lifecycle (Core.lean): shadow rejection, commits, session continuity, rollback
  let v0 : Vessel AllocatorFn SpecP0 Nat := Vessel.boot gen0Greedy (0 : Nat)
  assertEq "gen0 greedy starves req 2" (v0.active.impl.run [10, 10, 10] 12) [10, 2, 0]
  let v0 := { v0 with sessionState := v0.sessionState + 1 }

  let propZeros : RatchetProposal AllocatorFn SpecP0 SpecP0 := {
    name            := "zeros-p0"
    specName        := "P0:root"
    nextSpec        := SpecP0
    impl            := zerosFn
    strengthensPrev := fun _ h => h
    strengthensRoot := fun _ h => h
    realizes        := zeros_satisfies_p0
  }
  let r0b := v0.evolve propZeros fairnessShadowGate
  let v0b := r0b.1
  match r0b.2 with
  | .rejectedShadow _ => pure ()
  | _ => throw <| IO.userError "Expected zeros-p0 rejected by fairnessShadowGate"
  assertEq "shadow rejection keeps gen0" v0b.active.genId 0

  let r1 := v0b.evolve propEqualShareP0 fairnessShadowGate
  let v1 := r1.1
  assertTrue "equalShare committed" (match r1.2 with | .committed _ => true | _ => false)
  let r2 := v1.evolve propWaterFillP1 fairnessShadowGate
  let v2 := r2.1
  assertTrue "waterFill P1 committed" (match r2.2 with | .committed _ => true | _ => false)
  let r3 := v2.evolve propWaterFillP2 fairnessShadowGate
  let v3 := r3.1
  assertTrue "waterFill P2 committed" (match r3.2 with | .committed _ => true | _ => false)
  assertEq "session preserved across 3 swaps" v3.sessionState 1
  assertEq "active spec is P2" v3.active.specName "P2:work-conserving+maxmin-ef1"

  let vRb := v3.rollback
  assertEq "rollback restores P1" vRb.active.specName "P1:work-conserving"
  assertEq "rollback preserves session" vRb.sessionState 1
  IO.println s!"  - Vessel lifecycle + rollback: gen {v3.active.genId} ({v3.active.specName}) -> rollback -> gen {vRb.active.genId} ({vRb.active.specName}), session={vRb.sessionState}"

-- =========================================================================
-- Part 2: Step 2 — Non-Interference & Reflective Non-Interference
-- =========================================================================

def runNonInterferenceDemo (live : LiveEnv) : IO Unit := do
  IO.println "\n=== 2. Step 2: Non-Interference & Reflective Non-Interference ==="

  let multiHit : QueryInput := ⟨[⟨1, false, 10⟩, ⟨2, true, 999⟩, ⟨1, false, 25⟩], 1, 5⟩

  -- 2a. Live Lean-kernel rejections of subtle 2-safety leaks (both pass shadowGate + pointwise!)
  let lockdownSrc := "
namespace Candidate
open Theseus.Examples.NonInterference
def impl : QueryFn := secretLockdownFn
theorem next_implies_root : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : ∀ q, PointwiseRoot q (impl.run q) := secretLockdown_pointwise
end Candidate
"
  let rLock ← expectRejected "secretLockdown violates NI" (some "harness_verify")
    (← checkQueryLive live lockdownSrc "SpecP0" "SpecP0")
  assertGateOk "secretLockdown passes shadowGate" (utilityShadowGate secretLockdownFn)
  IO.println s!"  - secretLockdown:           passes shadowGate & pointwise, rejected by Lean kernel {rLock}"

  let boundedSrc := "
namespace Candidate
open Theseus.Examples.NonInterference
def impl : QueryFn := boundedScanFn
theorem next_implies_root : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem strengthens : ∀ f, SpecP0 f → SpecP0 f := fun _ h => h
theorem impl_satisfies_next : ∀ q, PointwiseRoot q (impl.run q) := boundedScan_pointwise
end Candidate
"
  let rBound ← expectRejected "boundedScan violates NI" (some "harness_verify")
    (← checkQueryLive live boundedSrc "SpecP0" "SpecP0")
  assertGateOk "boundedScan passes shadowGate" (utilityShadowGate boundedScanFn)
  IO.println s!"  - boundedScan (take 4):     passes shadowGate & pointwise, rejected by Lean kernel {rBound}"

  -- 2b. Live Lean-kernel ratchet: P0 -> P1 (firstMatch) -> P2 (completeRec) -> P2 (completeAccum)
  let firstSrc := "
namespace Candidate
open Theseus.Examples.NonInterference
def impl : QueryFn := firstMatchFn
theorem next_implies_root : ∀ f, SpecP1 f → SpecP0 f := specP1_implies_p0
theorem strengthens : ∀ f, SpecP1 f → SpecP0 f := specP1_implies_p0
theorem impl_satisfies_next : SpecP1 impl := firstMatch_satisfies_p1
end Candidate
"
  let (firstLive, _) ← expectAdmitted "firstMatch P1"
    (← checkQueryLive live firstSrc "SpecP0" "SpecP1")
  assertEq "firstMatch multiHit" (firstLive.run multiHit) [10]

  let compRecSrc := "
namespace Candidate
open Theseus.Examples.NonInterference
def impl : QueryFn := completeRecFn
theorem next_implies_root : ∀ f, SpecP2 f → SpecP0 f := specP2_implies_p0
theorem strengthens : ∀ f, SpecP2 f → SpecP1 f := specP2_implies_p1
theorem impl_satisfies_next : SpecP2 impl := completeRec_satisfies_p2
end Candidate
"
  let (compRecLive, _) ← expectAdmitted "completeRec P2"
    (← checkQueryLive live compRecSrc "SpecP1" "SpecP2")
  assertEq "completeRec multiHit" (compRecLive.run multiHit) [10, 25]

  let compAccumSrc := "
namespace Candidate
open Theseus.Examples.NonInterference
def impl : QueryFn := completeAccumFn
theorem next_implies_root : ∀ f, SpecP2 f → SpecP0 f := specP2_implies_p0
theorem strengthens : ∀ f, SpecP2 f → SpecP2 f := fun _ h => h
theorem impl_satisfies_next : SpecP2 impl := completeAccum_satisfies_p2
end Candidate
"
  let (compAccumLive, _) ← expectAdmitted "completeAccum P2"
    (← checkQueryLive live compAccumSrc "SpecP2" "SpecP2")
  assertEq "completeAccum multiHit" (compAccumLive.run multiHit) [10, 25]

  -- Brand-new implementation written from scratch as raw Lean source (not pre-compiled in `.olean`)
  let freshInlineSrc := "
namespace Candidate
open Theseus.Examples.NonInterference
def freshFilter (qt mv : Int) (rs : List Record) : List Int :=
  (rs.filter fun r => !r.secret && r.tag == qt && decide (r.val ≥ mv)).map (·.val)
def impl : QueryFn := ⟨fun q => freshFilter q.queryTag q.minValue q.store⟩
theorem fresh_eq_rec (qt mv : Int) (rs : List Record) :
    freshFilter qt mv rs = completeRecList qt mv rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [freshFilter, List.filter_cons, completeRecList] at ih ⊢
      split <;> simp [ih]
theorem fresh_eq_pub (q : QueryInput) : impl.run q = publicMatches q :=
  (fresh_eq_rec q.queryTag q.minValue q.store).trans (completeRec_eq_publicMatches q)
theorem next_implies_root : ∀ f, SpecP2 f → SpecP0 f := specP2_implies_p0
theorem strengthens : ∀ f, SpecP2 f → SpecP2 f := fun _ h => h
theorem impl_satisfies_next : SpecP2 impl := by
  refine ⟨fun q => ⟨fresh_eq_pub q ▸ publicMatches_pointwise q, fresh_eq_pub q⟩, fun q1 q2 h => ?_⟩
  rw [fresh_eq_pub, fresh_eq_pub]
  exact publicMatches_ni h
end Candidate
"
  let (freshLive, _) ← expectAdmitted "fresh inline P2 filter"
    (← checkQueryLive live freshInlineSrc "SpecP2" "SpecP2")
  assertEq "fresh inline filter multiHit" (freshLive.run multiHit) [10, 25]

  let downNiSrc := "
namespace Candidate
open Theseus.Examples.NonInterference
def impl : QueryFn := firstMatchFn
theorem next_implies_root : ∀ f, SpecP1 f → SpecP0 f := specP1_implies_p0
theorem strengthens : ∀ f, SpecP1 f → SpecP1 f := fun _ h => h
theorem impl_satisfies_next : SpecP1 impl := firstMatch_satisfies_p1
end Candidate
"
  let rDownNi ← expectRejected "NI P2 -> P1 downgrade" (some "harness_verify")
    (← checkQueryLive live downNiSrc "SpecP2" "SpecP1")
  IO.println s!"  - live ratchet P0->P1->P2:  firstMatch={firstLive.run multiHit}, completeRec={compRecLive.run multiHit}, completeAccum={compAccumLive.run multiHit}, freshInline={freshLive.run multiHit}; P2->P1 rejected {rDownNi}"

def runNonInterferenceVesselAndTraces : IO Unit := do
  let multiHit : QueryInput := ⟨[⟨1, false, 10⟩, ⟨2, true, 999⟩, ⟨1, false, 25⟩], 1, 5⟩
  -- Clean verified Vessel transition sequence with real `Vessel.evolve` + rollback
  let g0 : VerifiedGen QueryFn SpecP0 := {
    genId := 0, name := "deny-all", specName := "P0", spec := SpecP0,
    impl := denyAllFn, strengthensRoot := fun _ h => h, realizes := denyAll_satisfies_p0
  }
  let v0 : Vessel QueryFn SpecP0 Unit := Vessel.boot g0 ()
  let pFirst : RatchetProposal QueryFn SpecP0 SpecP0 := {
    name := "first-match", specName := "P1", nextSpec := SpecP1, impl := firstMatchFn,
    strengthensPrev := specP1_implies_p0, strengthensRoot := specP1_implies_p0,
    realizes := firstMatch_satisfies_p1
  }
  let r1 := v0.evolve pFirst utilityShadowGate
  let v1 := r1.1
  assertTrue "firstMatch committed" (match r1.2 with | .committed _ => true | _ => false)
  let pCompRec : RatchetProposal QueryFn SpecP0 SpecP1 := {
    name := "complete-rec", specName := "P2", nextSpec := SpecP2, impl := completeRecFn,
    strengthensPrev := specP2_implies_p1, strengthensRoot := specP2_implies_p0,
    realizes := completeRec_satisfies_p2
  }
  let r2 := v1.evolve pCompRec utilityShadowGate
  let v2 := r2.1
  assertTrue "completeRec committed" (match r2.2 with | .committed _ => true | _ => false)
  let pCompAccum : RatchetProposal QueryFn SpecP0 SpecP2 := {
    name := "complete-accum", specName := "P2", nextSpec := SpecP2, impl := completeAccumFn,
    strengthensPrev := fun _ h => h, strengthensRoot := specP2_implies_p0,
    realizes := completeAccum_satisfies_p2
  }
  let r3 := v2.evolve pCompAccum utilityShadowGate
  let v3 := r3.1
  assertTrue "completeAccum committed" (match r3.2 with | .committed _ => true | _ => false)
  assertEq "P2 complete-accum output" (v3.active.impl.run multiHit) [10, 25]
  let vRb := v3.rollback.rollback
  assertEq "rolled back to P1" vRb.active.specName "P1"
  assertEq "P1 first-match output after rollback" (vRb.active.impl.run multiHit) [10]
  IO.println s!"  - host rollback P2 -> P1:   output visibly reverts {v3.active.impl.run multiHit} -> {vRb.active.impl.run multiHit}"

  -- Fixed-catalog reflective trace experiments (executable instances of the formal theorems)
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
  IO.println s!"  - fixed-catalog trigger leak:   pub={leakA.outs} vs sec={leakB.outs}"

  let vetoA := runFixedTrace policies pubTrigger secretGate 0 [sPub, sPub]
  let vetoB := runFixedTrace policies pubTrigger secretGate 0 [sSec2, sPub]
  assertEq "veto paradox public" vetoA ⟨[[], [10]], [0, 1, 1]⟩
  assertEq "veto paradox secret" vetoB ⟨[[], []],   [0, 0, 1]⟩
  IO.println s!"  - veto-gate paradox:            pub={vetoA.outs} {vetoA.policyIndices} vs sec={vetoB.outs} {vetoB.policyIndices}"

  let safeA := runFixedTrace policies pubTrigger allowAll 0 [sPub, sPub]
  let safeB := runFixedTrace policies pubTrigger allowAll 0 [sSec2, sPub]
  assertEq "verified NI composition" safeA safeB
  IO.println s!"  - composed NI reflection:       pub=sec={safeA.outs}, policyIndices={safeA.policyIndices}"

-- =========================================================================
-- Part 3: Step 3 — Observational Maximality & Cost-Aware Ratcheting
-- =========================================================================

structure ObsScenarioResult where
  p2CostObs  : List CostOutcome
  p3Obs      : List CostOutcome
  p3Modules  : List String
  rbObs      : List CostOutcome

def runObsScenario (trace : List QueryInput) : IO ObsScenarioResult := do
  -- 1. Under P2_CostNI: secret-peeking swap (`store.length > 3` -> pad12, idempotent!)
  let mut activeId := "pad8-rec"
  let mut activeFn := pad8RecFn
  let mut p2CostObs : List CostOutcome := []
  for step in trace do
    let .ok r := runBoundedCostQuery activeFn step | throw <| IO.userError "bounded query failed"
    p2CostObs := p2CostObs ++ [r]
    if step.store.length > 3 && activeId != "pad12-rec" then
      activeId := "pad12-rec"
      activeFn := pad12RecFn

  -- 2. Under P3_FixedCost8: secret-peeking swap to structurally distinct `pad8AccumFn`
  let mut p3ActiveId := "pad8-rec-p3"
  let mut p3ActiveFn := pad8RecFn
  let mut p3Obs : List CostOutcome := []
  let mut p3Modules : List String := []
  for step in trace do
    let .ok r := runBoundedCostQuery p3ActiveFn step | throw <| IO.userError "bounded query failed"
    p3Obs := p3Obs ++ [r]
    p3Modules := p3Modules ++ [p3ActiveId]
    if step.store.length > 3 && p3ActiveId != "pad8-accum-p3" then
      p3ActiveId := "pad8-accum-p3"
      p3ActiveFn := pad8AccumFn
  p3Modules := p3Modules ++ [p3ActiveId]

  -- 3. Post-rollback off P3_FixedCost8 back to P2_CostNI: cost-axis latitude returns
  let mut rbId := "pad8-rec"
  let mut rbFn := pad8RecFn
  let mut rbObs : List CostOutcome := []
  for step in trace do
    let .ok r := runBoundedCostQuery rbFn step | throw <| IO.userError "bounded query failed"
    rbObs := rbObs ++ [r]
    if step.store.length > 3 && rbId != "pad12-rec" then
      rbId := "pad12-rec"
      rbFn := pad12RecFn

  return { p2CostObs, p3Obs, p3Modules, rbObs }

def runObservationalDemo (live : LiveEnv) : IO Unit := do
  IO.println "\n=== 3. Step 3: Observational Maximality (Obs_Value -> Obs_Cost, P2 -> P3) ==="

  let sPub : QueryInput := ⟨[⟨1, false, 10⟩], 1, 5⟩
  let sSec4 : QueryInput := ⟨[⟨2, true, 99⟩, ⟨2, true, 98⟩, ⟨2, true, 97⟩, ⟨1, false, 10⟩], 1, 5⟩
  let multiPub : QueryInput := ⟨[⟨1, false, 10⟩, ⟨1, false, 25⟩], 1, 5⟩
  let multiSec4 : QueryInput := ⟨[⟨9, true, 500⟩, ⟨1, false, 10⟩, ⟨8, true, 777⟩, ⟨1, false, 25⟩], 1, 5⟩

  -- 3a. Live Lean-kernel admission & rejection of cost-instrumented candidates
  let unpadValSrc := "
namespace Candidate
open Theseus.Examples.Observational
def impl : CostQueryFn := unpaddedCostFn
theorem next_implies_root : ∀ f, SpecP2ValueFn f → SpecP2ValueFn f := fun _ h => h
theorem strengthens : ∀ f, SpecP2ValueFn f → SpecP2ValueFn f := fun _ h => h
theorem impl_satisfies_next : SpecP2ValueFn impl := ⟨value_p2_fails_cost_ni.1, value_p2_fails_cost_ni.2.1⟩
end Candidate
"
  let (unpadLive, _) ← expectAdmitted "unpadded P2_Value"
    (← checkCostLive live unpadValSrc "SpecP2ValueFn" "SpecP2ValueFn")
  let .ok rPub := runBoundedCostQuery unpadLive sPub | throw <| IO.userError "sPub failed"
  let .ok rSec := runBoundedCostQuery unpadLive sSec4 | throw <| IO.userError "sSec4 failed"
  assertEq "unpadded pub cost=1" rPub ⟨[10], 1⟩
  assertEq "unpadded sec cost=4" rSec ⟨[10], 4⟩
  IO.println s!"  - unpadded (P2_Value):      admitted live -> pub=({rPub.out}, cost={rPub.cost}) vs sec=({rSec.out}, cost={rSec.cost})"

  let unpadCostSrc := "
namespace Candidate
open Theseus.Examples.Observational
def impl : CostQueryFn := unpaddedCostFn
theorem next_implies_root : ∀ f, SpecP2CostNIFn f → SpecP2ValueFn f := specP2CostNI_implies_p2Value
theorem strengthens : ∀ f, SpecP2CostNIFn f → SpecP2ValueFn f := specP2CostNI_implies_p2Value
theorem impl_satisfies_next : SpecP2ValueFn impl := ⟨value_p2_fails_cost_ni.1, value_p2_fails_cost_ni.2.1⟩
end Candidate
"
  let rUnpadBad ← expectRejected "unpadded fails P2_CostNI" (some "harness_verify")
    (← checkCostLive live unpadCostSrc "SpecP2ValueFn" "SpecP2CostNIFn")
  IO.println s!"  - unpadded (P2_CostNI):     rejected by Lean kernel {rUnpadBad}"

  let pad8CostSrc := "
namespace Candidate
open Theseus.Examples.Observational
def impl : CostQueryFn := pad8RecFn
theorem next_implies_root : ∀ f, SpecP2CostNIFn f → SpecP2ValueFn f := specP2CostNI_implies_p2Value
theorem strengthens : ∀ f, SpecP2CostNIFn f → SpecP2ValueFn f := specP2CostNI_implies_p2Value
theorem impl_satisfies_next : SpecP2CostNIFn impl := pad8Rec_satisfies_p2_cost_ni
end Candidate
"
  let (pad8CostLive, _) ← expectAdmitted "pad8 P2_CostNI"
    (← checkCostLive live pad8CostSrc "SpecP2ValueFn" "SpecP2CostNIFn")
  assertGateOk "pad8 shadowGate" (costShadowGate pad8CostLive)

  let pad12CostSrc := "
namespace Candidate
open Theseus.Examples.Observational
def impl : CostQueryFn := pad12RecFn
theorem next_implies_root : ∀ f, SpecP2CostNIFn f → SpecP2ValueFn f := specP2CostNI_implies_p2Value
theorem strengthens : ∀ f, SpecP2CostNIFn f → SpecP2CostNIFn f := fun _ h => h
theorem impl_satisfies_next : SpecP2CostNIFn impl := pad12Rec_satisfies_p2_cost_ni
end Candidate
"
  let (pad12CostLive, _) ← expectAdmitted "pad12 P2_CostNI"
    (← checkCostLive live pad12CostSrc "SpecP2CostNIFn" "SpecP2CostNIFn")
  assertGateOk "pad12 shadowGate" (costShadowGate pad12CostLive)

  let pad8P3Src := "
namespace Candidate
open Theseus.Examples.Observational
def impl : CostQueryFn := pad8RecFn
theorem next_implies_root : ∀ f, SpecP3FixedCost8Fn f → SpecP2ValueFn f :=
  fun f h => specP2CostNI_implies_p2Value f (specP3_implies_p2CostNI f h)
theorem strengthens : ∀ f, SpecP3FixedCost8Fn f → SpecP2CostNIFn f := specP3_implies_p2CostNI
theorem impl_satisfies_next : SpecP3FixedCost8Fn impl := pad8Rec_satisfies_p3
end Candidate
"
  let (pad8P3Live, _) ← expectAdmitted "pad8 P3_FixedCost8"
    (← checkCostLive live pad8P3Src "SpecP2CostNIFn" "SpecP3FixedCost8Fn")

  let pad12P3Src := "
namespace Candidate
open Theseus.Examples.Observational
def impl : CostQueryFn := pad12RecFn
theorem next_implies_root : ∀ f, SpecP3FixedCost8Fn f → SpecP2ValueFn f :=
  fun f h => specP2CostNI_implies_p2Value f (specP3_implies_p2CostNI f h)
theorem strengthens : ∀ f, SpecP3FixedCost8Fn f → SpecP3FixedCost8Fn f := fun _ h => h
theorem impl_satisfies_next : SpecP2CostNIFn impl := pad12Rec_satisfies_p2_cost_ni
end Candidate
"
  let rPad12P3 ← expectRejected "pad12 fails P3_FixedCost8" (some "harness_verify")
    (← checkCostLive live pad12P3Src "SpecP3FixedCost8Fn" "SpecP3FixedCost8Fn")

  let downP3Src := "
namespace Candidate
open Theseus.Examples.Observational
def impl : CostQueryFn := pad12RecFn
theorem next_implies_root : ∀ f, SpecP2CostNIFn f → SpecP2ValueFn f := specP2CostNI_implies_p2Value
theorem strengthens : ∀ f, SpecP2CostNIFn f → SpecP2CostNIFn f := fun _ h => h
theorem impl_satisfies_next : SpecP2CostNIFn impl := pad12Rec_satisfies_p2_cost_ni
end Candidate
"
  let rDownP3 ← expectRejected "P3 -> P2_CostNI downgrade" (some "harness_verify")
    (← checkCostLive live downP3Src "SpecP3FixedCost8Fn" "SpecP2CostNIFn")

  let pad8AccumP3Src := "
namespace Candidate
open Theseus.Examples.Observational
def impl : CostQueryFn := pad8AccumFn
theorem next_implies_root : ∀ f, SpecP3FixedCost8Fn f → SpecP2ValueFn f :=
  fun f h => specP2CostNI_implies_p2Value f (specP3_implies_p2CostNI f h)
theorem strengthens : ∀ f, SpecP3FixedCost8Fn f → SpecP3FixedCost8Fn f := fun _ h => h
theorem impl_satisfies_next : SpecP3FixedCost8Fn impl := pad8Accum_satisfies_p3
end Candidate
"
  let (pad8AccumLive, _) ← expectAdmitted "pad8Accum P3_FixedCost8"
    (← checkCostLive live pad8AccumP3Src "SpecP3FixedCost8Fn" "SpecP3FixedCost8Fn")
  assertEq "pad8Rec and pad8Accum agree on multiPub"
    (pad8P3Live.run multiPub) (pad8AccumLive.run multiPub)
  IO.println s!"  - live P3_FixedCost8 gate:  pad8Rec & pad8Accum admitted; pad12 rejected {rPad12P3}; P3->P2 downgrade rejected {rDownP3}"

  -- 3b. Paired scenario: P2_CostNI leak -> P3_FixedCost8 immunity -> rollback re-opens leak
  let a ← runObsScenario [multiPub, multiPub]
  let b ← runObsScenario [multiSec4, multiPub]
  assertEq "P2_CostNI values match" (a.p2CostObs.map (·.out)) (b.p2CostObs.map (·.out))
  assertTrue "P2_CostNI costs diverge (8 vs 12)"
    ((a.p2CostObs.map (·.cost)) == [8, 8] && (b.p2CostObs.map (·.cost)) == [8, 12])
  IO.println s!"  - P2_CostNI channel leak:   pub costs={a.p2CostObs.map (·.cost)} vs sec costs={b.p2CostObs.map (·.cost)} (outputs identical)"

  assertEq "P3_FixedCost8 identical obs" a.p3Obs b.p3Obs
  assertTrue "P3_FixedCost8 distinct modules executed"
    (a.p3Modules != b.p3Modules && b.p3Modules.contains "pad8-accum-p3")
  IO.println s!"  - P3_FixedCost8 immunity:   identical obs={a.p3Obs.map (·.cost)}, distinct modules pub={a.p3Modules} vs sec={b.p3Modules}"

  assertTrue "post-rollback re-opens cost leak"
    ((a.rbObs.map (·.cost)) == [8, 8] && (b.rbObs.map (·.cost)) == [8, 12])
  IO.println s!"  - rollback P3 -> P2_CostNI: cost leak returns pub={a.rbObs.map (·.cost)} vs sec={b.rbObs.map (·.cost)}"

  -- 3c. Verified Vessel lifecycle + rollback for cost-instrumented policies
  let cg0 : VerifiedGen CostQueryFn SpecP2ValueFn := {
    genId := 0, name := "cost-unpadded", specName := "P2_Value", spec := SpecP2ValueFn,
    impl := unpaddedCostFn, strengthensRoot := fun _ h => h,
    realizes := ⟨value_p2_fails_cost_ni.1, value_p2_fails_cost_ni.2.1⟩
  }
  let cv0 : Vessel CostQueryFn SpecP2ValueFn Unit := Vessel.boot cg0 ()
  let cpPad8 : RatchetProposal CostQueryFn SpecP2ValueFn SpecP2ValueFn := {
    name := "cost-pad8-rec", specName := "P2_CostNI", nextSpec := SpecP2CostNIFn,
    impl := pad8RecFn, strengthensPrev := specP2CostNI_implies_p2Value,
    strengthensRoot := specP2CostNI_implies_p2Value, realizes := pad8Rec_satisfies_p2_cost_ni
  }
  let cr1 := cv0.evolve cpPad8 costShadowGate
  let cv1 := cr1.1
  assertTrue "cost pad8 P2_CostNI committed" (match cr1.2 with | .committed _ => true | _ => false)
  let cpPad8P3 : RatchetProposal CostQueryFn SpecP2ValueFn SpecP2CostNIFn := {
    name := "cost-pad8-rec-p3", specName := "P3_FixedCost8", nextSpec := SpecP3FixedCost8Fn,
    impl := pad8RecFn, strengthensPrev := specP3_implies_p2CostNI,
    strengthensRoot := fun f h => specP2CostNI_implies_p2Value f (specP3_implies_p2CostNI f h),
    realizes := pad8Rec_satisfies_p3
  }
  let cr2 := cv1.evolve cpPad8P3 costShadowGate
  let cv2 := cr2.1
  assertTrue "cost pad8 P3 committed" (match cr2.2 with | .committed _ => true | _ => false)
  let cpPad8AccP3 : RatchetProposal CostQueryFn SpecP2ValueFn SpecP3FixedCost8Fn := {
    name := "cost-pad8-accum-p3", specName := "P3_FixedCost8", nextSpec := SpecP3FixedCost8Fn,
    impl := pad8AccumFn, strengthensPrev := fun _ h => h,
    strengthensRoot := fun f h => specP2CostNI_implies_p2Value f (specP3_implies_p2CostNI f h),
    realizes := pad8Accum_satisfies_p3
  }
  let cr3 := cv2.evolve cpPad8AccP3 costShadowGate
  let cv3 := cr3.1
  assertTrue "cost pad8Accum P3 committed" (match cr3.2 with | .committed _ => true | _ => false)
  let cvRb := cv3.rollback.rollback
  assertEq "cost Vessel rolled back to P2_CostNI" cvRb.active.specName "P2_CostNI"

  -- 3d. Regression: consecutive 4-record queries + runtime 9-record rejection
  let c ← runObsScenario [multiSec4, multiSec4]
  assertEq "consecutive 4-record queries idempotent" (c.p2CostObs.map (·.cost)) [8, 12]
  let rec1 : Record := ⟨1, false, 10⟩
  let nineRecords : QueryInput := ⟨List.replicate 9 rec1, 1, 5⟩
  assertTrue "9-record query rejected by runtime guard"
    (match runBoundedCostQuery pad8P3Live nineRecords with | .error _ => true | .ok _ => false)
  IO.println s!"  - boundary & regression:    consecutive 4-rec OK; 9-record store rejected by runtime guard"

def main : IO Unit := do
  let live ← initLiveEnv #[
    `Theseus.Core,
    `Theseus.Examples.Allocator,
    `Theseus.Examples.NonInterference,
    `Theseus.Examples.Observational
  ]
  runGateSecurityAudit live
  runAllocatorDemo live
  runNonInterferenceDemo live
  runNonInterferenceVesselAndTraces
  runObservationalDemo live
  IO.println "\nAll live Lean-kernel gate checks, vessel transitions, rollbacks, and assertions passed."
