import Theseus.LiveGate
import SQLite.LowLevel

namespace Theseus

structure Vessel (α : Type u) (RootSpec : α → Prop) (S : Type v) extends Live α RootSpec S where
  gen0    : VerifiedGen α RootSpec
  history : List (VerifiedGen α RootSpec)

namespace Vessel

variable {α : Type u} {RootSpec : α → Prop} {S : Type v}

def boot (g0 : VerifiedGen α RootSpec) (initState : S) : Vessel α RootSpec S :=
  { active := g0, sessionState := initState, gen0 := g0, history := [] }

variable (v : Vessel α RootSpec S) (prop : RatchetProposal α v.active.spec)
  (shadowGate : α → Except String Unit)

def evolve : Vessel α RootSpec S × SwapOutcome :=
  let r := Live.evolve v.toLive prop shadowGate
  ({ v with
      toLive  := r.1
      history := (match r.2 with
        | .committed => v.active :: v.history
        | _          => v.history) },
    r.2)

def rollback : Vessel α RootSpec S :=
  match v.history with
  | prev :: rest => { v with active := prev, history := rest }
  | []           => { v with active := v.gen0, history := [] }

theorem active_satisfies_root : RootSpec v.active.impl :=
  Live.active_satisfies_root v.toLive

theorem evolve_monotone :
    ∀ x, (v.evolve prop shadowGate).1.active.spec x → v.active.spec x :=
  Live.evolve_monotone v.toLive prop shadowGate

theorem evolve_preserves_session :
    (v.evolve prop shadowGate).1.sessionState = v.sessionState :=
  Live.evolve_preserves_session v.toLive prop shadowGate

theorem rollback_preserves_root_and_session :
    RootSpec v.rollback.active.impl ∧ v.rollback.sessionState = v.sessionState := by
  unfold rollback
  cases v.history with
  | nil => exact ⟨v.gen0.satisfiesRoot, rfl⟩
  | cons prev rest => exact ⟨prev.satisfiesRoot, rfl⟩

theorem rollback_after_commit (hok : shadowGate prop.impl = .ok ()) :
    (v.evolve prop shadowGate).1.rollback.active = v.active := by
  simp [evolve, Live.evolve, rollback, hok]

end Vessel
end Theseus

namespace Theseus.LiveGate

open Lean

def bootLive {α : Type} {RootSpec : α → Prop} {GenBox PropBox : Type} {S : Type}
    (live : LiveEnv) (domain : LiveDomain α RootSpec GenBox PropBox)
    (gen0Prop : SourceProposal) (initState : S) :
    IO (Except String (Vessel α RootSpec S × Array Name)) := do
  match ← verifyBootGen live domain gen0Prop with
  | .rejected stage reason => return .error s!"Gen 0 boot rejected [{stage}]: {reason}"
  | .admitted g0 axs =>
      live.onAccept domain.openNamespace domain.rootSpecExpr none gen0Prop
      return .ok (Vessel.boot g0 initState, axs)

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
          live.onAccept domain.openNamespace domain.rootSpecExpr (some v.active.specExpr) prop
          return (v', .committed axs)
      | .rejectedShadow msg  => return (v', .rejectedShadow msg)
      | .rejectedPreBoot s r => return (v', .rejectedPreBoot s r)

end Theseus.LiveGate

namespace Theseus.Snapshot

open Lean Theseus.LiveGate

def attach (live : LiveEnv) : List String → IO LiveEnv
  | [] => return live
  | ["--snapshots", path] => do
    if path.isEmpty then throw <| IO.userError "Usage: theseus [--snapshots PATH]"
    let db ← SQLite.open path
    db.exec "PRAGMA busy_timeout = 5000"
    db.exec "CREATE TABLE IF NOT EXISTS snapshots (seq INTEGER PRIMARY KEY AUTOINCREMENT, created_at TEXT NOT NULL DEFAULT (strftime('%Y-%m-%dT%H:%M:%fZ', 'now')), payload TEXT NOT NULL)"
    return { live with
      onAccept := fun openNamespace rootSpecExpr prevSpecExpr prop => do
        let stmt ← db.prepare "INSERT INTO snapshots (seq, payload) VALUES (NULL, ?1)"
        stmt.bindText 1 <| (Json.mkObj [
          ("event", toJson (if prevSpecExpr.isNone then "boot" else "evolve")),
          ("name", toJson prop.name), ("openNamespace", toJson openNamespace),
          ("rootSpecExpr", toJson rootSpecExpr), ("prevSpecExpr", toJson prevSpecExpr),
          ("specName", toJson prop.specName), ("specExpr", toJson prop.specExpr),
          ("source", toJson (prop.candidateSource openNamespace))
        ]).compress
        stmt.exec }
  | _ => throw <| IO.userError "Usage: theseus [--snapshots PATH]"

end Theseus.Snapshot
