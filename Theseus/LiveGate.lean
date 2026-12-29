import Lean
import Theseus.Core

namespace Theseus.LiveGate

open Lean

/-- Only Lean's three standard foundational axioms are permitted (never `sorryAx` or custom axioms). -/
def allowedAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

/-- Cached base `Environment` imported once from compiled `.olean` modules. -/
structure LiveEnv where
  baseEnv : Environment
  /-- Stores a snapshot and returns its ID -/
  insertSnapshot : Option (Json → IO Nat) := none
  /-- Loads snapshot and ancestors, oldest first -/
  loadSnapshotChain : Option (Nat → IO (Array Json)) := none

/-- Initialize `.olean` search path and import `modules` once for repeated fast live checks. -/
unsafe def initLiveEnvUnsafe (modules : Array Name) : IO LiveEnv := do
  Lean.enableInitializersExecution
  let sysroot ← Lean.findSysroot
  let cwd ← IO.currentDir
  let appDir ← IO.appDir
  let buildLibCwd := cwd / ".lake" / "build" / "lib" / "lean"
  let buildLibApp := appDir / ".." / "lib" / "lean"
  Lean.initSearchPath sysroot [buildLibApp, buildLibCwd]
  let imports := modules.map fun m => { module := m : Import }
  let env ← Lean.importModules imports {} 0 (loadExts := true)
  return { baseEnv := env }

@[implemented_by initLiveEnvUnsafe]
opaque initLiveEnv (modules : Array Name) : IO LiveEnv

/-- Existentially packaged kernel-checked `RatchetProposal` for nominal `evalConstCheck` extraction. -/
structure CheckedProposal (α : Type) where
  prevSpec : α → Prop
  prop     : RatchetProposal α prevSpec

/--
Domain binding connecting a typed `Vessel α RootSpec S` to Lean's dynamic kernel gate.
- `GenBox` is a zero-parameter nominal wrapper around `VerifiedGen α RootSpec` (used by `bootLive`).
- `PropBox` is a zero-parameter nominal wrapper around `CheckedProposal α` (used by `evolveLive`).
-/
structure LiveDomain (α : Type) (RootSpec : α → Prop) (GenBox PropBox : Type) where
  openNamespace : String
  implTypeExpr  : String
  rootSpecExpr  : String
  genBoxName    : Name
  genBoxExpr    : String
  genBoxCtor    : String
  unboxGen      : GenBox → VerifiedGen α RootSpec
  propBoxName   : Name
  propBoxExpr   : String
  propBoxCtor   : String
  unboxProp     : PropBox → CheckedProposal α

/--
A source-level self-modification proposal submitted to a live `Vessel`.
Candidates provide only:
- `Candidate.impl : <implType>`
- `Candidate.strengthens : ∀ f, NextSpec f → PrevSpec f`
- `Candidate.impl_satisfies_next : NextSpec Candidate.impl`
Root anchoring (`NextSpec → RootSpec`) is derived automatically by transitivity in `Vessel.evolve`
(and at Gen 0 boot `PrevSpec` is `RootSpec`, so `Candidate.strengthens` discharges it directly).
-/
structure SourceProposal where
  name        : String
  specName    : String
  specExpr    : String
  implSource  : String
  proofSource : String
  rawSource   : Option String := none

def SourceProposal.candidateSource (openNamespace : String) (p : SourceProposal) : String :=
  match p.rawSource with
  | some raw => raw
  | none =>
      s!"namespace Candidate\nopen {openNamespace}\n{p.implSource}\n{p.proofSource}\nend Candidate\n"

/-- Result of running Lean's elaborator, kernel, and axiom auditor on a `SourceProposal`. -/
inductive CheckResult (α : Type) where
  | admitted (val : α) (axioms : Array Name)
  | rejected (stage : String) (reason : String)

/-- Outcome of a full live two-gate transition (`preBootGate` in Lean kernel + `shadowGate`). -/
inductive LiveSwapOutcome where
  | committed (axioms : Array Name)
  | rejectedPreBoot (stage : String) (reason : String)
  | rejectedShadow (reason : String)
  deriving Repr, BEq, DecidableEq

/-- Format error messages from a Lean `MessageLog`. -/
def formatErrors (msgs : MessageLog) : IO String := do
  let mut parts : Array String := #[]
  for m in msgs.toList do
    if m.severity == .error then
      parts := parts.push (← m.toString)
  return String.intercalate "\n" parts.toList

/-- Guard against multiline / comment command injection in specification expressions. -/
def validateSpecExpr (label s : String) : Except String Unit := do
  let trimmed := s.trimAscii.toString
  if trimmed.isEmpty then
    throw s!"Empty {label} expression"
  if trimmed.contains '\n' || trimmed.contains '\r' then
    throw s!"Multi-line {label} expression is forbidden"
  if (trimmed.splitOn "--").length > 1 || (trimmed.splitOn "/-").length > 1 then
    throw s!"Comments in {label} expression are forbidden"
  return ()

/-- Audit every constant added between `prevEnv` and `env`: namespace confinement, no `unsafe`, `axiom`, `opaque`/`partial`, `@[implemented_by]`, `@[extern]`, or reserved name shadowing. -/
def auditAddedConstants (prevEnv env : Environment) (reservedDecls : List Name)
    (requiredPrefix : Option Name) (role : String) :
    Except String Unit := do
  for decl in reservedDecls do
    if env.contains decl then
      throw s!"{role} attempted to pre-define reserved harness declaration `{decl}`"
  for (name, cinfo) in env.constants.map₂.toList do
    if !prevEnv.contains name then
      if let some pfx := requiredPrefix then
        let userName := (Lean.privateToUserName? name).getD name
        if !pfx.isPrefixOf userName then
          throw s!"{role} added declaration `{name}` outside allowed namespace `{pfx}`"
      if cinfo.isUnsafe then
        throw s!"{role} introduced unsafe declaration `{name}`"
      match cinfo with
      | .axiomInfo _ =>
          throw s!"{role} introduced forbidden custom axiom `{name}`"
      | .opaqueInfo _ =>
          throw s!"{role} introduced forbidden opaque/partial declaration `{name}`"
      | _ => pure ()
      if (Lean.Compiler.getImplementedBy? env name).isSome then
        throw s!"{role} introduced forbidden `@[implemented_by]` on `{name}`"
      if Lean.isExtern env name then
        throw s!"{role} introduced forbidden `@[extern]` on `{name}`"
  return ()

/-- Audit a single constant's safety and transitive foundational axioms via `Lean.collectAxioms`. -/
def auditConstant (env : Environment) (declName : Name) (requireSafeDef : Bool := false) :
    IO (Except String (Array Name)) := do
  let some cinfo := env.find? declName
    | return .error s!"Missing required harness declaration `{declName}`"
  if cinfo.isUnsafe then
    return .error s!"Declaration `{declName}` is unsafe"
  if requireSafeDef then
    match cinfo with
    | .defnInfo di =>
        if di.safety != .safe then
          return .error s!"Declaration `{declName}` must be total and safe (not partial/unsafe)"
    | _ =>
        return .error s!"Declaration `{declName}` must be a computable `def`"
  let (axs, _) ← Core.CoreM.toIO (Lean.collectAxioms declName)
    { fileName := "<audit>", fileMap := default }
    { env := env }
  for ax in axs do
    if !allowedAxioms.contains ax then
      return .error s!"Forbidden axiom `{ax}` used by `{declName}`"
  return .ok axs

/--
Verify that `specExpr` elaborates cleanly as a closed predicate `<implTypeExpr> → Prop`
directly in `live.baseEnv` (independent of any candidate-local declarations!), adds no
forbidden constants, and uses only allowed foundational axioms.
-/
def verifySpecClosedInBaseEnv {α : Type} {RootSpec : α → Prop} {GenBox PropBox : Type}
    (live : LiveEnv) (domain : LiveDomain α RootSpec GenBox PropBox) (label specExpr : String) :
    IO (Except String Unit) := do
  if let .error e := validateSpecExpr label specExpr then
    return .error e
  let specCheckSrc :=
    s!"namespace HostSpecCheck\nopen {domain.openNamespace}\nabbrev Spec : {domain.implTypeExpr} → Prop := ({specExpr})\nend HostSpecCheck\n"
  let (envSpec, msgsSpec) ← Lean.Elab.process specCheckSrc live.baseEnv {} (some "spec_check.lean")
  if msgsSpec.hasErrors then
    return .error s!"{label} expression `{specExpr}` is not closed over the base environment:\n{← formatErrors msgsSpec}"
  match auditAddedConstants live.baseEnv envSpec [] (some `HostSpecCheck) "HostSpecCheck" with
  | .error e => return .error e
  | .ok () =>
      match ← auditConstant envSpec `HostSpecCheck.Spec (requireSafeDef := false) with
      | .error e => return .error e
      | .ok _ => return .ok ()

/-- Immutable host harness for Gen 0 boot (`PrevSpec := RootSpec`). -/
def mkBootHarness {α : Type} {RootSpec : α → Prop} {GenBox PropBox : Type}
    (domain : LiveDomain α RootSpec GenBox PropBox) (prop : SourceProposal) : String :=
  s!"
namespace HostHarness
open Theseus
open {domain.openNamespace}

abbrev RootSpec : {domain.implTypeExpr} → Prop := ({domain.rootSpecExpr})
abbrev NextSpec : {domain.implTypeExpr} → Prop := ({prop.specExpr})

def proposal : RatchetProposal {domain.implTypeExpr} RootSpec := \{
  name            := {reprStr prop.name}
  specName        := {reprStr prop.specName}
  specExpr        := {reprStr prop.specExpr}
  nextSpec        := NextSpec
  impl            := Candidate.impl
  strengthensPrev := Candidate.strengthens
  realizes        := Candidate.impl_satisfies_next
}

def gen0 : {domain.genBoxExpr} := {domain.genBoxCtor} \{
  name            := proposal.name
  specName        := proposal.specName
  specExpr        := proposal.specExpr
  spec            := proposal.nextSpec
  impl            := proposal.impl
  strengthensRoot := proposal.strengthensPrev
  realizes        := proposal.realizes
}
end HostHarness
"

/-- Immutable host harness for live evolution (`PrevSpec := v.active.specExpr`). -/
def mkRatchetHarness {α : Type} {RootSpec : α → Prop} {GenBox PropBox : Type}
    (domain : LiveDomain α RootSpec GenBox PropBox)
    (prevSpecExpr : String) (prop : SourceProposal) : String :=
  s!"
namespace HostHarness
open Theseus
open Theseus.LiveGate
open {domain.openNamespace}

abbrev PrevSpec : {domain.implTypeExpr} → Prop := ({prevSpecExpr})
abbrev NextSpec : {domain.implTypeExpr} → Prop := ({prop.specExpr})

def proposal : RatchetProposal {domain.implTypeExpr} PrevSpec := \{
  name            := {reprStr prop.name}
  specName        := {reprStr prop.specName}
  specExpr        := {reprStr prop.specExpr}
  nextSpec        := NextSpec
  impl            := Candidate.impl
  strengthensPrev := Candidate.strengthens
  realizes        := Candidate.impl_satisfies_next
}

def boxedProposal : {domain.propBoxExpr} := {domain.propBoxCtor} ⟨PrevSpec, proposal⟩
end HostHarness
"

/-- Shared two-phase elaborator + auditor helper returning the verified post-harness `Environment`. -/
private def checkCandidateAndHarness {α : Type} {RootSpec : α → Prop} {GenBox PropBox : Type}
    (live : LiveEnv) (domain : LiveDomain α RootSpec GenBox PropBox)
    (prevSpecExpr : String) (prop : SourceProposal)
    (harnessSrc : String) (auditDecls : List Name) :
    IO (CheckResult Environment) := do
  if let .error e := ← verifySpecClosedInBaseEnv live domain "rootSpec" domain.rootSpecExpr then
    return .rejected "spec_validate" e
  if let .error e := ← verifySpecClosedInBaseEnv live domain "prevSpec" prevSpecExpr then
    return .rejected "spec_validate" e
  if let .error e := ← verifySpecClosedInBaseEnv live domain "nextSpec" prop.specExpr then
    return .rejected "spec_validate" e
  let candSrc := prop.candidateSource domain.openNamespace
  let reserved := [`HostHarness.RootSpec, `HostHarness.PrevSpec, `HostHarness.NextSpec,
                   `HostHarness.proposal, `HostHarness.gen0, `HostHarness.boxedProposal]
  let (env1, msgs1) ← Lean.Elab.process candSrc live.baseEnv {} (some "candidate.lean")
  if msgs1.hasErrors then
    return .rejected "candidate_elab" (← formatErrors msgs1)
  match auditAddedConstants live.baseEnv env1 reserved (some `Candidate) "Candidate" with
  | .error e => return .rejected "candidate_audit" e
  | .ok () =>
      let (env2, msgs2) ← Lean.Elab.process harnessSrc env1 {} (some "harness.lean")
      if msgs2.hasErrors then
        return .rejected "harness_verify" (← formatErrors msgs2)
      match auditAddedConstants env1 env2 [] (some `HostHarness) "HostHarness" with
      | .error e => return .rejected "harness_audit" e
      | .ok () =>
          let mut allAxioms : Array Name := #[]
          for d in auditDecls do
            match ← auditConstant env2 d (requireSafeDef := true) with
            | .error e => return .rejected "axiom_audit" e
            | .ok axs =>
                for ax in axs do
                  if !allAxioms.contains ax then
                    allAxioms := allAxioms.push ax
          return .admitted env2 allAxioms

unsafe def verifyBootGenUnsafe {α : Type} {RootSpec : α → Prop} {GenBox PropBox : Type}
    (live : LiveEnv) (domain : LiveDomain α RootSpec GenBox PropBox) (prop : SourceProposal) :
    IO (CheckResult (VerifiedGen α RootSpec)) := do
  let harnessSrc := mkBootHarness domain prop
  match ← checkCandidateAndHarness live domain domain.rootSpecExpr prop harnessSrc
      [`HostHarness.proposal, `HostHarness.gen0] with
  | .rejected s r => return .rejected s r
  | .admitted env2 axs =>
      match env2.evalConstCheck GenBox {} domain.genBoxName `HostHarness.gen0 with
      | .error e => return .rejected "eval_const" e
      | .ok boxed => return .admitted (domain.unboxGen boxed) axs

@[implemented_by verifyBootGenUnsafe]
opaque verifyBootGen {α : Type} {RootSpec : α → Prop} {GenBox PropBox : Type}
    (live : LiveEnv) (domain : LiveDomain α RootSpec GenBox PropBox) (prop : SourceProposal) :
    IO (CheckResult (VerifiedGen α RootSpec))

/--
Verify `prop` against `v.active.specExpr` in Lean's kernel, extract `CheckedProposal α` via
`evalConstCheck`, and cast its phantom `PrevSpec` index to `v.active.spec` so `Core.Vessel.evolve`
derives `nextSpec → RootSpec` by transitivity with `v.active.strengthensRoot`.
-/
unsafe def verifyProposalForUnsafe {α : Type} {RootSpec : α → Prop} {GenBox PropBox : Type}
    (live : LiveEnv) (domain : LiveDomain α RootSpec GenBox PropBox)
    (active : VerifiedGen α RootSpec) (prop : SourceProposal) :
    IO (CheckResult (RatchetProposal α active.spec)) := do
  let harnessSrc := mkRatchetHarness domain active.specExpr prop
  match ← checkCandidateAndHarness live domain active.specExpr prop harnessSrc
      [`HostHarness.proposal, `HostHarness.boxedProposal] with
  | .rejected s r => return .rejected s r
  | .admitted env2 axs =>
      match env2.evalConstCheck PropBox {} domain.propBoxName `HostHarness.boxedProposal with
      | .error e => return .rejected "eval_const" e
      | .ok boxed =>
          let checked := domain.unboxProp boxed
          return .admitted (unsafeCast checked.prop) axs

@[implemented_by verifyProposalForUnsafe]
opaque verifyProposalFor {α : Type} {RootSpec : α → Prop} {GenBox PropBox : Type}
    (live : LiveEnv) (domain : LiveDomain α RootSpec GenBox PropBox)
    (active : VerifiedGen α RootSpec) (prop : SourceProposal) :
    IO (CheckResult (RatchetProposal α active.spec))

structure SnapshotRecord where
  /-- boot for first generation, evolve afterward -/
  event         : String
  /-- Generation name -/
  name          : String
  /-- Namespace opened around source -/
  openNamespace : String
  /-- Lean expression of the root spec -/
  rootSpecExpr  : String
  /-- Lean expression of previous spec, none at boot -/
  prevSpecExpr  : Option String
  /-- Display name of current spec -/
  specName      : String
  /-- Lean expression of current spec -/
  specExpr      : String
  /-- Parent snapshot ID, none at boot -/
  parent        : Option Nat
  /-- Lean implementation and proofs -/
  source        : String
  deriving ToJson, FromJson

def recordSnapshot (live : LiveEnv) (openNamespace rootSpecExpr : String)
    (prevSpecExpr : Option String) (parent : Option Nat) (prop : SourceProposal) :
    IO (Option Nat) := do
  let some write := live.insertSnapshot | return none
  some <$> write (toJson ({
      event := if prevSpecExpr.isNone then "boot" else "evolve", name := prop.name,
      openNamespace, rootSpecExpr, prevSpecExpr, specName := prop.specName,
      specExpr := prop.specExpr, parent, source := prop.candidateSource openNamespace
    } : SnapshotRecord))

/--
Boot a live `Vessel` at Generation 0 by verifying `gen0Prop` against `domain.rootSpecExpr`
in Lean's kernel and installing the extracted `VerifiedGen` as `active`.
-/
def bootLive {α : Type} {RootSpec : α → Prop} {GenBox PropBox : Type} {S : Type}
    (live : LiveEnv) (domain : LiveDomain α RootSpec GenBox PropBox)
    (gen0Prop : SourceProposal) (initState : S) :
    IO (Except String (Vessel α RootSpec S × Array Name)) := do
  match ← verifyBootGen live domain gen0Prop with
  | .rejected stage reason => return .error s!"Gen 0 boot rejected [{stage}]: {reason}"
  | .admitted g0 axs =>
      let snapshotId ← recordSnapshot live domain.openNamespace domain.rootSpecExpr none none gen0Prop
      return .ok ({ Vessel.boot g0 initState with activeSnapshotId := snapshotId }, axs)

/--
End-to-end live two-gate evolution on a running `Vessel`:
1. Reads `v.active.specExpr` directly from the active `Vessel` (never from caller).
2. Runs Lean's kernel (`verifyProposalFor`) BEFORE invoking the candidate (`preBootGate`).
3. Only if kernel verification and axiom audit succeed does it delegate directly to
   `Vessel.evolve v checkedProp shadowGate` (which derives `nextSpec → RootSpec` by
   transitivity, runs `shadowGate`, and commits to `v.active`).
-/
def evolveLive {α : Type} {RootSpec : α → Prop} {GenBox PropBox : Type} {S : Type}
    (live : LiveEnv) (domain : LiveDomain α RootSpec GenBox PropBox)
    (v : Vessel α RootSpec S)
    (prop : SourceProposal)
    (shadowGate : α → Except String Unit) :
    IO (Vessel α RootSpec S × LiveSwapOutcome) := do
  match ← verifyProposalFor live domain v.active prop with
  | .rejected stage reason =>
      return (v, .rejectedPreBoot stage reason)
  | .admitted checkedProp axs =>
      let (v', outcome) := v.evolve checkedProp shadowGate
      match outcome with
      | .committed =>
          let snapshotId ← recordSnapshot live domain.openNamespace domain.rootSpecExpr
            (some v.active.specExpr) v.activeSnapshotId prop
          return ({ v' with activeSnapshotId := snapshotId }, .committed axs)
      | .rejectedShadow msg  => return (v', .rejectedShadow msg)
      | .rejectedPreBoot s r => return (v', .rejectedPreBoot s r)

private def SnapshotRecord.toProposal (snapshot : SnapshotRecord) : SourceProposal :=
  { name := snapshot.name, specName := snapshot.specName, specExpr := snapshot.specExpr,
    implSource := "", proofSource := "", rawSource := some snapshot.source }

def restoreSnapshot {α : Type} {RootSpec : α → Prop} {GenBox PropBox : Type} {S : Type}
    (live : LiveEnv) (domain : LiveDomain α RootSpec GenBox PropBox)
    (v : Vessel α RootSpec S) (targetSnapshotId : Option Nat)
    (shadowGate : α → Except String Unit) : IO (Vessel α RootSpec S) := do
  let some snapshotId := targetSnapshotId
    | throw <| IO.userError "Restore failed: vessel has no active snapshot"
  let some loadChain := live.loadSnapshotChain
    | throw <| IO.userError "Restore failed: no snapshot store attached"
  let replayEnv : LiveEnv := { live with insertSnapshot := none }
  let snapshots ← (← loadChain snapshotId).mapM fun row =>
    IO.ofExcept (fromJson? row : Except String SnapshotRecord)
  for snapshot in snapshots do
    if snapshot.openNamespace != domain.openNamespace || snapshot.rootSpecExpr != domain.rootSpecExpr then
      throw <| IO.userError s!"Restore failed: snapshot `{snapshot.name}` belongs to another domain"
  let some root := snapshots[0]? | throw <| IO.userError "Restore failed: empty snapshot chain"
  if root.event != "boot" || root.prevSpecExpr.isSome then
    throw <| IO.userError s!"Restore failed: snapshot `{root.name}` is not a boot root"
  let mut replayed ← match ← bootLive replayEnv domain root.toProposal v.sessionState with
    | .ok (booted, _) => pure booted
    | .error e => throw <| IO.userError e
  for snapshot in snapshots[1:] do
    if snapshot.event != "evolve" || snapshot.prevSpecExpr != some replayed.active.specExpr then
      throw <| IO.userError s!"Restore failed: snapshot `{snapshot.name}` does not extend its parent"
    match ← evolveLive replayEnv domain replayed snapshot.toProposal shadowGate with
    | (next, .committed _) => replayed := next
    | (_, .rejectedPreBoot stage reason) =>
        throw <| IO.userError s!"Restore failed: `{snapshot.name}` rejected [{stage}]: {reason}"
    | (_, .rejectedShadow reason) =>
        throw <| IO.userError s!"Restore failed: `{snapshot.name}` rejected by shadow gate: {reason}"
  return v.restore replayed.active (some snapshotId)

end Theseus.LiveGate
