namespace Theseus

inductive SwapOutcome where
  | committed
  | rejectedPreBoot (stage : String) (reason : String)
  | rejectedShadow (reason : String)
  deriving Repr, BEq, DecidableEq

structure VerifiedGen (α : Type u) (RootSpec : α → Prop) where
  name            : String
  specName        : String
  specExpr        : String
  spec            : α → Prop
  impl            : α
  strengthensRoot : ∀ x, spec x → RootSpec x
  realizes        : spec impl

theorem VerifiedGen.satisfiesRoot {α : Type u} {RootSpec : α → Prop}
    (g : VerifiedGen α RootSpec) : RootSpec g.impl :=
  g.strengthensRoot g.impl g.realizes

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
