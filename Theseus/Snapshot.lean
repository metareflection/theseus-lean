import Theseus.Core

namespace Theseus

/--
Pure functional Vessel holding:
- `gen0`: permanent unbrickable Generation 0 keel
- `active`: currently serving verified generation (determines BOTH runtime execution and next `PrevSpec`)
- `history`: prior committed generations (head is the immediate rollback anchor)
- `sessionState`: durable session state preserved across swaps and rollbacks
-/
structure Vessel (α : Type u) (RootSpec : α → Prop) (S : Type v) extends Live α RootSpec S where
  gen0    : VerifiedGen α RootSpec
  history : List (VerifiedGen α RootSpec)

namespace Vessel

variable {α : Type u} {RootSpec : α → Prop} {S : Type v}

/-- Boot a Vessel at Generation 0 with initial durable session state. -/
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

/--
Host-only rollback: steps back to the previous committed generation (restoring BOTH its
executable implementation AND its active specification contract), falling back cleanly
to permanent `gen0` when history is empty (unbrickable rollback).
-/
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

/-- Law 4 (Unbrickable Rollback): Rollback preserves `RootSpec` and durable session state. -/
theorem rollback_preserves_root_and_session :
    RootSpec v.rollback.active.impl ∧ v.rollback.sessionState = v.sessionState := by
  unfold rollback
  cases v.history with
  | nil => exact ⟨v.gen0.satisfiesRoot, rfl⟩
  | cons prev rest => exact ⟨prev.satisfiesRoot, rfl⟩

/-- Rollback after a committed `evolve` restores the exact previous active generation (code AND spec). -/
theorem rollback_after_commit (hok : shadowGate prop.impl = .ok ()) :
    (v.evolve prop shadowGate).1.rollback.active = v.active := by
  simp [evolve, Live.evolve, rollback, hok]

end Vessel
end Theseus
