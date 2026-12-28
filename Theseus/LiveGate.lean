import Lean

namespace Theseus.LiveGate

open Lean

/-- Only Lean's three standard foundational axioms are permitted (never `sorryAx` or custom axioms). -/
def allowedAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

/-- Result of running Lean's elaborator, kernel, and axiom auditor on candidate source code. -/
inductive CheckResult (α : Type) where
  | admitted (val : α) (axioms : Array Name)
  | rejected (stage : String) (reason : String)

/-- Cached base `Environment` imported once from compiled `.olean` modules. -/
structure LiveEnv where
  baseEnv : Environment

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

/-- Format error messages from a Lean `MessageLog`. -/
def formatErrors (msgs : MessageLog) : IO String := do
  let mut parts : Array String := #[]
  for m in msgs.toList do
    if m.severity == .error then
      parts := parts.push (← m.toString)
  return String.intercalate "\n" parts.toList

/-- Audit a single constant: safe/non-unsafe, zero `sorryAx`/custom axioms, and no `@[extern]`/`@[implemented_by]` smuggling. -/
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
          return .error s!"Implementation `{declName}` must be total and safe (not partial/unsafe)"
    | _ =>
        return .error s!"Implementation `{declName}` must be a computable `def`"
  let (axs, _) ← Core.CoreM.toIO (Lean.collectAxioms declName)
    { fileName := "<audit>", fileMap := default }
    { env := env }
  for ax in axs do
    if !allowedAxioms.contains ax then
      return .error s!"Forbidden axiom `{ax}` used by `{declName}`"
  return .ok axs

/-- Check that no candidate-added constant uses `@[implemented_by]` or `@[extern]` smuggling. -/
def auditCandidateConstants (baseEnv env : Environment) (reservedDecls : List Name) :
    Except String Unit := do
  for decl in reservedDecls do
    if env.contains decl then
      throw s!"Candidate attempted to pre-define reserved harness declaration `{decl}`"
  for (name, cinfo) in env.constants.map₂.toList do
    if !baseEnv.contains name then
      if cinfo.isUnsafe then
        throw s!"Candidate introduced unsafe declaration `{name}`"
      match cinfo with
      | .axiomInfo _ =>
          throw s!"Candidate introduced forbidden custom axiom `{name}`"
      | .opaqueInfo _ =>
          throw s!"Candidate introduced forbidden opaque/partial declaration `{name}`"
      | _ => pure ()
      if (Lean.Compiler.getImplementedBy? env name).isSome then
        throw s!"Candidate introduced forbidden `@[implemented_by]` on `{name}`"
      if Lean.isExtern env name then
        throw s!"Candidate introduced forbidden `@[extern]` on `{name}`"
  return ()

/--
Two-phase Lean-kernel `preBootGate`:
1. Elaborates `candidateSource` in isolation on `live.baseEnv` (no `import` headers allowed),
   rejecting any syntax/type error, `unsafe`, `@[extern]`, `@[implemented_by]`, or pre-definition
   of reserved harness names (`HostHarness.*`).
2. Elaborates the immutable `harnessSource` in a fresh root command scope on top of `env1`,
   checking that the candidate satisfies all proof obligations in Lean's actual kernel.
3. Audits transitive axioms of `implDecl` and every declaration in `proofDecls` via
   `Lean.collectAxioms` (rejecting `sorryAx`, custom `axiom`, `Lean.ofReduceBool`, etc.).
4. ONLY after steps 1–3 pass does it extract the executable closure via `evalConstCheck`.
-/
unsafe def verifyAndLoadUnsafe (α : Type) (typeName : Name) (live : LiveEnv)
    (candidateSource harnessSource : String)
    (implDecl : Name) (proofDecls : List Name) : IO (CheckResult α) := do
  let (env1, msgs1) ← Lean.Elab.process candidateSource live.baseEnv {} (some "candidate.lean")
  if msgs1.hasErrors then
    return .rejected "candidate_elab" (← formatErrors msgs1)
  match auditCandidateConstants live.baseEnv env1 (implDecl :: proofDecls) with
  | .error e => return .rejected "candidate_audit" e
  | .ok () =>
      let (env2, msgs2) ← Lean.Elab.process harnessSource env1 {} (some "harness.lean")
      if msgs2.hasErrors then
        return .rejected "harness_verify" (← formatErrors msgs2)
      match ← auditConstant env2 implDecl (requireSafeDef := true) with
      | .error e => return .rejected "axiom_audit" e
      | .ok implAxioms =>
          let mut allAxioms := implAxioms
          for pDecl in proofDecls do
            match ← auditConstant env2 pDecl (requireSafeDef := false) with
            | .error e => return .rejected "axiom_audit" e
            | .ok axs =>
                for ax in axs do
                  if !allAxioms.contains ax then
                    allAxioms := allAxioms.push ax
          match env2.evalConstCheck α {} typeName implDecl with
          | .error e => return .rejected "eval_const" e
          | .ok val  => return .admitted val allAxioms

@[implemented_by verifyAndLoadUnsafe]
opaque verifyAndLoad (α : Type) (typeName : Name) (live : LiveEnv)
    (candidateSource harnessSource : String)
    (implDecl : Name) (proofDecls : List Name) : IO (CheckResult α)

end Theseus.LiveGate
