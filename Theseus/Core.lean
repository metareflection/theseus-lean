namespace Theseus

/-- Outcome of proposing a live generation swap through Theseus's two gates. -/
inductive SwapOutcome where
  | committed (genId : Nat)
  | rejectedPreBoot (stage : String) (reason : String)
  | rejectedShadow (reason : String)
  deriving Repr, BEq, DecidableEq

/--
A single verified generation anchored to an immutable domain `RootSpec`.
Carries:
- `genId`: monotonically increasing generation identifier (Gen 0 is permanent keel)
- `name`: human-readable module identifier
- `specName`: label of the active specification contract
- `specExpr`: closed Lean expression naming `spec` (read by `LiveGate` as the active `PrevSpec`)
- `spec`: active specification predicate on implementations of type `α`
- `impl`: the verified executable implementation
- `strengthensRoot`: proof that any implementation satisfying `spec` satisfies `RootSpec`
- `realizes`: constructive proof that `impl` satisfies `spec`
-/
structure VerifiedGen (α : Type u) (RootSpec : α → Prop) where
  genId           : Nat
  name            : String
  specName        : String
  specExpr        : String
  spec            : α → Prop
  impl            : α
  strengthensRoot : ∀ x, spec x → RootSpec x
  realizes        : spec impl

/-- Every verified generation's implementation satisfies the immutable `RootSpec`. -/
theorem VerifiedGen.satisfiesRoot {α : Type u} {RootSpec : α → Prop}
    (g : VerifiedGen α RootSpec) : RootSpec g.impl :=
  g.strengthensRoot g.impl g.realizes

/--
A proposal to evolve a running `Vessel` from its currently active specification `PrevSpec`
to a candidate `(impl, nextSpec)`. To pass `preBootGate` statically (or dynamically in
`Theseus.LiveGate`), a proposal must supply:
1. Monotone strengthening: `nextSpec` implies `PrevSpec` (cannot weaken active rules)
2. Root anchoring: `nextSpec` implies `RootSpec`
3. Constructive realizability: `impl` satisfies `nextSpec` (rules out vacuous `False`)
-/
structure RatchetProposal (α : Type u) (RootSpec PrevSpec : α → Prop) where
  name            : String
  specName        : String
  specExpr        : String
  nextSpec        : α → Prop
  impl            : α
  strengthensPrev : ∀ x, nextSpec x → PrevSpec x
  strengthensRoot : ∀ x, nextSpec x → RootSpec x
  realizes        : nextSpec impl

/--
Pure functional Vessel holding:
- `gen0`: permanent unbrickable Generation 0 keel
- `active`: currently serving verified generation (determines BOTH runtime execution and next `PrevSpec`)
- `history`: prior committed generations (head is the immediate rollback anchor)
- `nextGenId`: next generation counter
- `sessionState`: durable session state preserved across swaps and rollbacks
-/
structure Vessel (α : Type u) (RootSpec : α → Prop) (S : Type v) where
  gen0         : VerifiedGen α RootSpec
  active       : VerifiedGen α RootSpec
  history      : List (VerifiedGen α RootSpec)
  nextGenId    : Nat
  sessionState : S

namespace Vessel

/-- Boot a Vessel at Generation 0 with initial durable session state. -/
def boot {α : Type u} {RootSpec : α → Prop} {S : Type v}
    (g0 : VerifiedGen α RootSpec) (initState : S) : Vessel α RootSpec S :=
  { gen0 := g0, active := g0, history := [], nextGenId := g0.genId + 1, sessionState := initState }

/--
Gate 2 (`shadowGate`) + atomic commit for a candidate generation that has already passed
Gate 1 (`preBootGate`, either statically via `RatchetProposal` or dynamically via `LiveGate`).
Runs `shadowGate cand.impl` without mutating `v.sessionState`.
-/
def installChecked {α : Type u} {RootSpec : α → Prop} {S : Type v}
    (v : Vessel α RootSpec S)
    (cand : VerifiedGen α RootSpec)
    (shadowGate : α → Except String Unit) : Vessel α RootSpec S × SwapOutcome :=
  match shadowGate cand.impl with
  | .error msg =>
      ({ v with nextGenId := v.nextGenId + 1 }, .rejectedShadow msg)
  | .ok () =>
      ({ v with
          active    := cand
          history   := v.active :: v.history
          nextGenId := v.nextGenId + 1 },
        .committed cand.genId)

/--
Static two-gate admission:
- Gate 1 (`preBootGate`): discharged statically by `RatchetProposal`.
- Gate 2 (`shadowGate`): empirical predicate run on `prop.impl` without mutating `v.sessionState`.
-/
def evolve {α : Type u} {RootSpec : α → Prop} {S : Type v}
    (v : Vessel α RootSpec S)
    (prop : RatchetProposal α RootSpec v.active.spec)
    (shadowGate : α → Except String Unit) : Vessel α RootSpec S × SwapOutcome :=
  let cand : VerifiedGen α RootSpec := {
    genId           := v.nextGenId
    name            := prop.name
    specName        := prop.specName
    specExpr        := prop.specExpr
    spec            := prop.nextSpec
    impl            := prop.impl
    strengthensRoot := prop.strengthensRoot
    realizes        := prop.realizes
  }
  v.installChecked cand shadowGate

/--
Host-only rollback: steps back to the previous committed generation (restoring BOTH its
executable implementation AND its active specification contract), falling back cleanly
to permanent `gen0` when history is empty (unbrickable rollback).
-/
def rollback {α : Type u} {RootSpec : α → Prop} {S : Type v}
    (v : Vessel α RootSpec S) : Vessel α RootSpec S :=
  match v.history with
  | prev :: rest => { v with active := prev, history := rest }
  | []           => { v with active := v.gen0, history := [] }

/-- Law 1 (Root Preservation): Active implementation always satisfies immutable `RootSpec`. -/
theorem active_satisfies_root {α : Type u} {RootSpec : α → Prop} {S : Type v}
    (v : Vessel α RootSpec S) : RootSpec v.active.impl :=
  v.active.satisfiesRoot

/-- Law 2 (Monotone Specification Ratchet): Any committed `evolve` strengthens the active spec. -/
theorem evolve_monotone {α : Type u} {RootSpec : α → Prop} {S : Type v}
    (v : Vessel α RootSpec S)
    (prop : RatchetProposal α RootSpec v.active.spec)
    (shadowGate : α → Except String Unit) :
    ∀ x, (v.evolve prop shadowGate).1.active.spec x → v.active.spec x := by
  unfold evolve installChecked
  dsimp only
  cases h : shadowGate prop.impl with
  | error _ => intro x hx; exact hx
  | ok _ => intro x hx; exact prop.strengthensPrev x hx

/-- Law 3 (Shadow Isolation): Live session state is untouched by `installChecked` and `evolve`. -/
theorem installChecked_preserves_session {α : Type u} {RootSpec : α → Prop} {S : Type v}
    (v : Vessel α RootSpec S)
    (cand : VerifiedGen α RootSpec)
    (shadowGate : α → Except String Unit) :
    (v.installChecked cand shadowGate).1.sessionState = v.sessionState := by
  unfold installChecked
  cases shadowGate cand.impl <;> rfl

theorem evolve_preserves_session {α : Type u} {RootSpec : α → Prop} {S : Type v}
    (v : Vessel α RootSpec S)
    (prop : RatchetProposal α RootSpec v.active.spec)
    (shadowGate : α → Except String Unit) :
    (v.evolve prop shadowGate).1.sessionState = v.sessionState :=
  v.installChecked_preserves_session _ shadowGate

/-- Law 4 (Unbrickable Rollback): Rollback preserves `RootSpec` and durable session state. -/
theorem rollback_preserves_root_and_session {α : Type u} {RootSpec : α → Prop} {S : Type v}
    (v : Vessel α RootSpec S) :
    RootSpec v.rollback.active.impl ∧ v.rollback.sessionState = v.sessionState := by
  unfold rollback
  cases v.history with
  | nil => exact ⟨v.gen0.satisfiesRoot, rfl⟩
  | cons prev rest => exact ⟨prev.satisfiesRoot, rfl⟩

/-- Rollback after a committed `evolve` restores the exact previous active generation (code AND spec). -/
theorem rollback_after_commit {α : Type u} {RootSpec : α → Prop} {S : Type v}
    (v : Vessel α RootSpec S)
    (prop : RatchetProposal α RootSpec v.active.spec)
    (shadowGate : α → Except String Unit)
    (hok : shadowGate prop.impl = .ok ()) :
    (v.evolve prop shadowGate).1.rollback.active = v.active := by
  simp [evolve, installChecked, rollback, hok]

end Vessel
end Theseus
