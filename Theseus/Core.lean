namespace Theseus

/-- Outcome of proposing a live generation swap through Theseus's two gates. -/
inductive SwapOutcome where
  | committed
  | rejectedPreBoot (stage : String) (reason : String)
  | rejectedShadow (reason : String)
  deriving Repr, BEq, DecidableEq

/--
A single verified generation anchored to an immutable domain `RootSpec`.
Carries:
- `name`: human-readable module identifier
- `specName`: label of the active specification contract
- `specExpr`: closed Lean expression naming `spec` (read by `LiveGate` as the active `PrevSpec`)
- `spec`: active specification predicate on implementations of type `α`
- `impl`: the verified executable implementation
- `strengthensRoot`: proof that any implementation satisfying `spec` satisfies `RootSpec`
- `realizes`: constructive proof that `impl` satisfies `spec`
-/
structure VerifiedGen (α : Type u) (RootSpec : α → Prop) where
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
`Theseus.LiveGate`), a proposal supplies:
1. Monotone strengthening: `nextSpec` implies `PrevSpec` (cannot weaken active rules)
2. Constructive realizability: `impl` satisfies `nextSpec` (rules out vacuous `False`)

Root anchoring (`nextSpec → RootSpec`) is NOT carried separately — `Vessel.evolve` derives it
by transitivity from `v.active.strengthensRoot` and `prop.strengthensPrev`.
-/
structure RatchetProposal (α : Type u) (PrevSpec : α → Prop) where
  name            : String
  specName        : String
  specExpr        : String
  nextSpec        : α → Prop
  impl            : α
  strengthensPrev : ∀ x, nextSpec x → PrevSpec x
  realizes        : nextSpec impl

structure Live (α : Type u) (RootSpec : α → Prop) (S : Type v) where
  active       : VerifiedGen α RootSpec
  sessionState : S

namespace Live

/--
Two-gate admission:
- Gate 1 (`preBootGate`): discharged statically by `RatchetProposal` (or dynamically by
  Lean's kernel in `Theseus.LiveGate`). Root anchoring (`nextSpec → RootSpec`) is derived
  by transitivity from `v.active.strengthensRoot` and `prop.strengthensPrev`.
- Gate 2 (`shadowGate`): empirical predicate run on `prop.impl` without mutating `v.sessionState`.
-/
def evolve {α : Type u} {RootSpec : α → Prop} {S : Type v}
    (v : Live α RootSpec S)
    (prop : RatchetProposal α v.active.spec)
    (shadowGate : α → Except String Unit) : Live α RootSpec S × SwapOutcome :=
  match shadowGate prop.impl with
  | .error msg =>
      (v, .rejectedShadow msg)
  | .ok () =>
      let cand : VerifiedGen α RootSpec := {
        name            := prop.name
        specName        := prop.specName
        specExpr        := prop.specExpr
        spec            := prop.nextSpec
        impl            := prop.impl
        strengthensRoot := fun x hx => v.active.strengthensRoot x (prop.strengthensPrev x hx)
        realizes        := prop.realizes
      }
      ({ v with active := cand }, .committed)

/-- Law 1 (Root Preservation): Active implementation always satisfies immutable `RootSpec`. -/
theorem active_satisfies_root {α : Type u} {RootSpec : α → Prop} {S : Type v}
    (v : Live α RootSpec S) : RootSpec v.active.impl :=
  v.active.satisfiesRoot

/-- Law 2 (Monotone Specification Ratchet): Any committed `evolve` strengthens the active spec. -/
theorem evolve_monotone {α : Type u} {RootSpec : α → Prop} {S : Type v}
    (v : Live α RootSpec S)
    (prop : RatchetProposal α v.active.spec)
    (shadowGate : α → Except String Unit) :
    ∀ x, (v.evolve prop shadowGate).1.active.spec x → v.active.spec x := by
  unfold evolve
  cases h : shadowGate prop.impl with
  | error _ => intro x hx; exact hx
  | ok _ => intro x hx; exact prop.strengthensPrev x hx

/-- Law 3 (Shadow Isolation): Live session state is untouched by `evolve`. -/
theorem evolve_preserves_session {α : Type u} {RootSpec : α → Prop} {S : Type v}
    (v : Live α RootSpec S)
    (prop : RatchetProposal α v.active.spec)
    (shadowGate : α → Except String Unit) :
    (v.evolve prop shadowGate).1.sessionState = v.sessionState := by
  unfold evolve
  cases shadowGate prop.impl <;> rfl

end Live
end Theseus
