import Theseus.Core
import Theseus.Examples.Observational

namespace Theseus.Examples.ReflectiveContext

open Theseus
open Theseus.Examples.NonInterference
open Theseus.Examples.Observational

-- =========================================================================
-- 1. Bridging `Core.Vessel` to Dynamic Reflection (`DynamicProposal`, `tryEvolve`)
-- =========================================================================

/--
A candidate proposal submitted dynamically to a running `Vessel` without knowing
`v.active.spec` in advance. The host checks monotone strengthening against `v.active.spec`
before delegating to `Core.Vessel.evolve`.
-/
structure DynamicProposal (α : Type u) (RootSpec : α → Prop) where
  name            : String
  specName        : String
  specExpr        : String
  nextSpec        : α → Prop
  impl            : α
  strengthensRoot : ∀ x, nextSpec x → RootSpec x
  realizes        : nextSpec impl

open Classical in
/--
Host admission directly on `Core.Vessel`:
1. Checks whether `prop.nextSpec` strengthens `v.active.spec` (`preBootGate`).
2. If so, builds a `RatchetProposal α RootSpec v.active.spec` and delegates to `v.evolve`.
3. Otherwise rejects before booting, leaving `v.active` and `v.sessionState` unchanged.
-/
noncomputable def tryEvolve {α : Type u} {RootSpec : α → Prop} {S : Type v}
    (v : Vessel α RootSpec S)
    (prop : DynamicProposal α RootSpec)
    (shadowGate : α → Except String Unit) : Vessel α RootSpec S × SwapOutcome :=
  if h : ∀ x, prop.nextSpec x → v.active.spec x then
    v.evolve {
      name            := prop.name
      specName        := prop.specName
      specExpr        := prop.specExpr
      nextSpec        := prop.nextSpec
      impl            := prop.impl
      strengthensPrev := h
      strengthensRoot := prop.strengthensRoot
      realizes        := prop.realizes
    } shadowGate
  else
    ({ v with nextGenId := v.nextGenId + 1 },
     .rejectedPreBoot "strengthens" "proposed spec does not strengthen active spec")

theorem tryEvolve_monotone {α : Type u} {RootSpec : α → Prop} {S : Type v}
    (v : Vessel α RootSpec S) (prop : DynamicProposal α RootSpec)
    (shadowGate : α → Except String Unit) :
    ∀ x, (tryEvolve v prop shadowGate).1.active.spec x → v.active.spec x := by
  unfold tryEvolve
  split
  · exact v.evolve_monotone _ shadowGate
  · intro x hx; exact hx

theorem tryEvolve_preserves_anchor {α : Type u} {RootSpec Anchor : α → Prop} {S : Type v}
    {v : Vessel α RootSpec S} (hanc : ∀ x, v.active.spec x → Anchor x)
    (prop : DynamicProposal α RootSpec) (shadowGate : α → Except String Unit) :
    ∀ x, (tryEvolve v prop shadowGate).1.active.spec x → Anchor x :=
  fun x hx => hanc x (tryEvolve_monotone v prop shadowGate x hx)

theorem tryEvolve_preserves_session {α : Type u} {RootSpec : α → Prop} {S : Type v}
    (v : Vessel α RootSpec S) (prop : DynamicProposal α RootSpec)
    (shadowGate : α → Except String Unit) :
    (tryEvolve v prop shadowGate).1.sessionState = v.sessionState := by
  unfold tryEvolve
  split
  · exact v.evolve_preserves_session _ shadowGate
  · rfl

theorem tryEvolve_commits_when {α : Type u} {RootSpec : α → Prop} {S : Type v}
    (v : Vessel α RootSpec S) (prop : DynamicProposal α RootSpec)
    (shadowGate : α → Except String Unit)
    (hstr : ∀ x, prop.nextSpec x → v.active.spec x)
    (hok : shadowGate prop.impl = .ok ()) :
    (tryEvolve v prop shadowGate).1.active.impl = prop.impl ∧
    (tryEvolve v prop shadowGate).1.active.spec = prop.nextSpec ∧
    (tryEvolve v prop shadowGate).2 = .committed v.nextGenId := by
  unfold tryEvolve
  split
  · simp [Vessel.evolve, Vessel.installChecked, hok]
  · contradiction

theorem tryEvolve_rejects_when {α : Type u} {RootSpec : α → Prop} {S : Type v}
    (v : Vessel α RootSpec S) (prop : DynamicProposal α RootSpec)
    (shadowGate : α → Except String Unit)
    (hno : ¬ (∀ x, prop.nextSpec x → v.active.spec x)) :
    (tryEvolve v prop shadowGate).1.active = v.active ∧
    (tryEvolve v prop shadowGate).2 =
      .rejectedPreBoot "strengthens" "proposed spec does not strengthen active spec" := by
  unfold tryEvolve
  split
  · contradiction
  · exact ⟨rfl, rfl⟩

-- =========================================================================
-- 2. Direct `Core.Vessel` Trace Execution & Ratchet Immunity
-- =========================================================================

/-- Function-level observational tightness: any two implementations satisfying `Anchor`
    produce `obsEq`-equivalent outcomes on all low-equivalent bounded queries. -/
def FnSpecImpliesObsNI (Anchor : CostQueryFn → Prop) (obsEq : ObsEq) : Prop :=
  ∀ f1 f2 q1 q2, Anchor f1 → Anchor f2 →
    ValidBounded q1 → ValidBounded q2 → StepLowEq q1 q2 →
    obsEq (f1.run q1) (f2.run q2)

abbrev VesselTrigger (S : Type) :=
  Vessel CostQueryFn SpecP2ValueFn S → QueryInput → CostOutcome →
    Option (DynamicProposal CostQueryFn SpecP2ValueFn)

/-- Execute a query trace directly on a `Core.Vessel`, letting `trigger` inspect the full
    vessel state and propose dynamic replacements checked via `tryEvolve`. -/
noncomputable def runVesselTrace {S : Type}
    (v : Vessel CostQueryFn SpecP2ValueFn S)
    (trigger : VesselTrigger S)
    (shadowGate : CostQueryFn → Except String Unit) :
    List QueryInput → List CostOutcome × Vessel CostQueryFn SpecP2ValueFn S
  | [] => ([], v)
  | q :: qs =>
      let r := v.active.impl.run q
      let vNext :=
        match trigger v q r with
        | none      => v
        | some prop => (tryEvolve v prop shadowGate).1
      let (rest, vFinal) := runVesselTrace vNext trigger shadowGate qs
      (r :: rest, vFinal)

/--
Theorem (Direct `Core.Vessel` Observational Ratchet Immunity):
Once a `Vessel`'s active specification strengthens an `obsEq`-tight `Anchor`, every finite
execution of `runVesselTrace` is `obsEq`-non-interfering — with ZERO non-interference
assumptions on triggers, proposals, or shadow gates.
-/
theorem vessel_obs_ratchet_immunity {S : Type} {obsEq : ObsEq} {Anchor : CostQueryFn → Prop}
    (hani : FnSpecImpliesObsNI Anchor obsEq)
    {v1 v2 : Vessel CostQueryFn SpecP2ValueFn S}
    (h1 : ∀ f, v1.active.spec f → Anchor f)
    (h2 : ∀ f, v2.active.spec f → Anchor f)
    (t1 t2 : VesselTrigger S)
    (sg1 sg2 : CostQueryFn → Except String Unit)
    {tr1 tr2 : List QueryInput} (hb1 : TraceBounded tr1) (hb2 : TraceBounded tr2)
    (htr : TraceLowEq tr1 tr2) :
    TraceObsEq obsEq
      (runVesselTrace v1 t1 sg1 tr1).1
      (runVesselTrace v2 t2 sg2 tr2).1 := by
  induction htr generalizing v1 v2 with
  | nil => exact TraceObsEq.nil
  | @cons q1 q2 qs1 qs2 hstep _ ih =>
      cases hb1 with
      | cons hq1 hqs1 =>
          cases hb2 with
          | cons hq2 hqs2 =>
              have hobs : obsEq (v1.active.impl.run q1) (v2.active.impl.run q2) :=
                hani v1.active.impl v2.active.impl q1 q2
                  (h1 _ v1.active.realizes) (h2 _ v2.active.realizes) hq1 hq2 hstep
              have hn1 : ∀ f, (match t1 v1 q1 (v1.active.impl.run q1) with
                               | none => v1
                               | some prop => (tryEvolve v1 prop sg1).1).active.spec f → Anchor f := by
                cases t1 v1 q1 (v1.active.impl.run q1) with
                | none => exact h1
                | some prop => exact tryEvolve_preserves_anchor h1 prop sg1
              have hn2 : ∀ f, (match t2 v2 q2 (v2.active.impl.run q2) with
                               | none => v2
                               | some prop => (tryEvolve v2 prop sg2).1).active.spec f → Anchor f := by
                cases t2 v2 q2 (v2.active.impl.run q2) with
                | none => exact h2
                | some prop => exact tryEvolve_preserves_anchor h2 prop sg2
              simp only [runVesselTrace]
              exact TraceObsEq.cons hobs (ih hn1 hn2 hqs1 hqs2)

theorem specP2ValueFn_implies_obsValue_ni : FnSpecImpliesObsNI SpecP2ValueFn ObsValueEq := by
  intro f1 f2 q1 q2 h1 h2 hq1 hq2 hstep
  unfold ObsValueEq
  rw [(h1.1 q1 hq1).2, (h2.1 q2 hq2).2]
  exact publicMatches_ni hstep

theorem specP3FixedCost8Fn_implies_obsCost_ni : FnSpecImpliesObsNI SpecP3FixedCost8Fn ObsCostEq := by
  intro f1 f2 q1 q2 h1 h2 hq1 hq2 hstep
  exact ⟨by rw [(h1.1 q1 hq1).2.1, (h2.1 q2 hq2).2.1]; exact publicMatches_ni hstep,
         by rw [(h1.1 q1 hq1).2.2, (h2.1 q2 hq2).2.2]⟩

/-- Every `Vessel CostQueryFn SpecP2ValueFn S` is automatically `ObsValueEq`-immune. -/
theorem vessel_p2_value_immune {S : Type}
    (v1 v2 : Vessel CostQueryFn SpecP2ValueFn S)
    (t1 t2 : VesselTrigger S) (sg1 sg2 : CostQueryFn → Except String Unit)
    {tr1 tr2 : List QueryInput} (hb1 : TraceBounded tr1) (hb2 : TraceBounded tr2)
    (htr : TraceLowEq tr1 tr2) :
    TraceObsEq ObsValueEq
      (runVesselTrace v1 t1 sg1 tr1).1
      (runVesselTrace v2 t2 sg2 tr2).1 :=
  vessel_obs_ratchet_immunity specP2ValueFn_implies_obsValue_ni
    v1.active.strengthensRoot v2.active.strengthensRoot t1 t2 sg1 sg2 hb1 hb2 htr

/-- Any two vessels anchored at `SpecP3FixedCost8Fn` are `ObsCostEq`-immune. -/
theorem vessel_p3_cost_immune {S : Type}
    {v1 v2 : Vessel CostQueryFn SpecP2ValueFn S}
    (h1 : ∀ f, v1.active.spec f → SpecP3FixedCost8Fn f)
    (h2 : ∀ f, v2.active.spec f → SpecP3FixedCost8Fn f)
    (t1 t2 : VesselTrigger S) (sg1 sg2 : CostQueryFn → Except String Unit)
    {tr1 tr2 : List QueryInput} (hb1 : TraceBounded tr1) (hb2 : TraceBounded tr2)
    (htr : TraceLowEq tr1 tr2) :
    TraceObsEq ObsCostEq
      (runVesselTrace v1 t1 sg1 tr1).1
      (runVesselTrace v2 t2 sg2 tr2).1 :=
  vessel_obs_ratchet_immunity specP3FixedCost8Fn_implies_obsCost_ni
    h1 h2 t1 t2 sg1 sg2 hb1 hb2 htr

-- =========================================================================
-- 3. Reflective Contextual Equivalence ("Seeing More" vs. "Doing More")
-- =========================================================================

/-- Interactions an observing context can perform on a running `Vessel`. -/
inductive ContextStep (α : Type) (RootSpec : α → Prop) where
  | query (q : QueryInput) (hq : ValidBounded q)
  | propose (prop : DynamicProposal α RootSpec)

abbrev ReflectiveContext := List (ContextStep CostQueryFn SpecP2ValueFn)

/-- Context class restricted to queries only (cannot propose self-modifications). -/
def QueryOnlyContext (ctx : ReflectiveContext) : Prop :=
  ∀ s ∈ ctx, match s with | .query _ _ => True | .propose _ => False

/-- Unrestricted reflective context class (may interleave queries and proposals). -/
def AllContexts : ReflectiveContext → Prop := fun _ => True

/--
Run a reflective context against a `Vessel` with **hidden admission decisions**:
`.propose` emits no observation of its own — only `.query` steps emit `CostOutcome`s.
-/
noncomputable def runContextHidden {S : Type}
    (v : Vessel CostQueryFn SpecP2ValueFn S)
    (shadowGate : CostQueryFn → Except String Unit) :
    ReflectiveContext → List CostOutcome × Vessel CostQueryFn SpecP2ValueFn S
  | [] => ([], v)
  | .query q _ :: rest =>
      let r := v.active.impl.run q
      let (outs, vFinal) := runContextHidden v shadowGate rest
      (r :: outs, vFinal)
  | .propose prop :: rest =>
      let vNext := (tryEvolve v prop shadowGate).1
      runContextHidden vNext shadowGate rest

/--
Reflective contextual equivalence parameterized along two independent axes:
- `obsEq`: what the observer can **see** (`ObsValueEq` vs. `ObsCostEq`),
- `CtxClass`: what the observer can **do** (`QueryOnlyContext` vs. `AllContexts`).
-/
def ContextuallyEquiv {S : Type} (obsEq : ObsEq) (CtxClass : ReflectiveContext → Prop)
    (shadowGate : CostQueryFn → Except String Unit)
    (v1 v2 : Vessel CostQueryFn SpecP2ValueFn S) : Prop :=
  ∀ ctx, CtxClass ctx →
    TraceObsEq obsEq (runContextHidden v1 shadowGate ctx).1
                     (runContextHidden v2 shadowGate ctx).1

/-- Any two vessels whose active implementations agree modulo `obsEq` are indistinguishable
    to all query-only observers. -/
theorem same_impl_query_only_equiv {S : Type} {obsEq : ObsEq}
    (sg : CostQueryFn → Except String Unit)
    {v1 v2 : Vessel CostQueryFn SpecP2ValueFn S}
    (heq : ∀ q, ValidBounded q → obsEq (v1.active.impl.run q) (v2.active.impl.run q)) :
    ContextuallyEquiv obsEq QueryOnlyContext sg v1 v2 := by
  intro ctx hqonly
  induction ctx with
  | nil => exact TraceObsEq.nil
  | cons s rest ih =>
      have hs := hqonly s List.mem_cons_self
      have hrest : QueryOnlyContext rest := fun s' hs' => hqonly s' (List.mem_cons_of_mem s hs')
      cases s with
      | query q hq =>
          simp only [runContextHidden]
          exact TraceObsEq.cons (heq q hq) (ih hrest)
      | propose _ => exact False.elim hs

/-- Any two vessels anchored to an `obsEq`-tight `Anchor` are indistinguishable to ALL
    reflective contexts (even proposal-capable contexts, when admission decisions are hidden). -/
theorem anchor_contextually_equiv_all {S : Type} {obsEq : ObsEq} {Anchor : CostQueryFn → Prop}
    (hani : FnSpecImpliesObsNI Anchor obsEq)
    (sg : CostQueryFn → Except String Unit)
    {v1 v2 : Vessel CostQueryFn SpecP2ValueFn S}
    (h1 : ∀ f, v1.active.spec f → Anchor f)
    (h2 : ∀ f, v2.active.spec f → Anchor f) :
    ContextuallyEquiv obsEq AllContexts sg v1 v2 := by
  intro ctx hctx
  clear hctx
  induction ctx generalizing v1 v2 with
  | nil => exact TraceObsEq.nil
  | cons s rest ih =>
      cases s with
      | query q hq =>
          simp only [runContextHidden]
          have hobs := hani v1.active.impl v2.active.impl q q
            (h1 _ v1.active.realizes) (h2 _ v2.active.realizes) hq hq (StepLowEq.refl q)
          exact TraceObsEq.cons hobs (ih h1 h2)
      | propose prop =>
          simp only [runContextHidden]
          exact ih (tryEvolve_preserves_anchor h1 prop sg) (tryEvolve_preserves_anchor h2 prop sg)

/-- If two vessels have identical active generations (both `impl` and `spec`), they are
    `ObsCostEq`-contextually equivalent under all contexts. -/
theorem same_active_contextually_equiv {S : Type}
    (sg : CostQueryFn → Except String Unit)
    {v1 v2 : Vessel CostQueryFn SpecP2ValueFn S}
    (hact : v1.active.impl = v2.active.impl ∧ v1.active.spec = v2.active.spec) :
    ContextuallyEquiv ObsCostEq AllContexts sg v1 v2 := by
  intro ctx hctx
  clear hctx
  induction ctx generalizing v1 v2 with
  | nil => exact TraceObsEq.nil
  | cons s rest ih =>
      rcases hact with ⟨himpl, hspec⟩
      cases s with
      | query q _ =>
          simp only [runContextHidden, himpl]
          exact TraceObsEq.cons ⟨rfl, rfl⟩ (ih ⟨himpl, hspec⟩)
      | propose prop =>
          simp only [runContextHidden]
          by_cases hstr : ∀ x, prop.nextSpec x → v1.active.spec x
          · have hstr2 : ∀ x, prop.nextSpec x → v2.active.spec x := by simpa [hspec] using hstr
            cases hsg : sg prop.impl with
            | error e =>
                have ha1 : (tryEvolve v1 prop sg).1.active = v1.active := by
                  unfold tryEvolve; split
                  · simp [Vessel.evolve, Vessel.installChecked, hsg]
                  · contradiction
                have ha2 : (tryEvolve v2 prop sg).1.active = v2.active := by
                  unfold tryEvolve; split
                  · simp [Vessel.evolve, Vessel.installChecked, hsg]
                  · contradiction
                exact ih ⟨by rw [ha1, ha2, himpl], by rw [ha1, ha2, hspec]⟩
            | ok _ =>
                rcases tryEvolve_commits_when v1 prop sg hstr hsg with ⟨hi1, hs1, _⟩
                rcases tryEvolve_commits_when v2 prop sg hstr2 hsg with ⟨hi2, hs2, _⟩
                exact ih ⟨by rw [hi1, hi2], by rw [hs1, hs2]⟩
          · have hno2 : ¬ (∀ x, prop.nextSpec x → v2.active.spec x) := by simpa [hspec] using hstr
            have ha1 := (tryEvolve_rejects_when v1 prop sg hstr).1
            have ha2 := (tryEvolve_rejects_when v2 prop sg hno2).1
            exact ih ⟨by rw [ha1, ha2, himpl], by rw [ha1, ha2, hspec]⟩

-- =========================================================================
-- 4. Concrete `Core.Vessel` Instances & the 2×2 Contextual Equivalence Matrix
-- =========================================================================

def genUnpadded : VerifiedGen CostQueryFn SpecP2ValueFn := {
  genId           := 0
  name            := "cost-unpadded-p2-val"
  specName        := "P2_Value"
  specExpr        := "SpecP2ValueFn"
  spec            := SpecP2ValueFn
  impl            := unpaddedCostFn
  strengthensRoot := fun _ h => h
  realizes        := ⟨value_p2_fails_cost_ni.1, value_p2_fails_cost_ni.2.1⟩
}

def propPad8P2 : RatchetProposal CostQueryFn SpecP2ValueFn SpecP2ValueFn := {
  name            := "cost-pad8-rec-p2"
  specName        := "P2_CostNI"
  specExpr        := "SpecP2CostNIFn"
  nextSpec        := SpecP2CostNIFn
  impl            := pad8RecFn
  strengthensPrev := specP2CostNI_implies_p2Value
  strengthensRoot := specP2CostNI_implies_p2Value
  realizes        := pad8Rec_satisfies_p2_cost_ni
}

/-- Spec-only tightening: byte-identical `pad8RecFn`, strictly stronger contract `P3_FixedCost8`. -/
def propPad8P3 : RatchetProposal CostQueryFn SpecP2ValueFn SpecP2CostNIFn := {
  name            := "cost-pad8-rec-p3"
  specName        := "P3_FixedCost8"
  specExpr        := "SpecP3FixedCost8Fn"
  nextSpec        := SpecP3FixedCost8Fn
  impl            := pad8RecFn
  strengthensPrev := specP3_implies_p2CostNI
  strengthensRoot := fun f h => specP2CostNI_implies_p2Value f (specP3_implies_p2CostNI f h)
  realizes        := pad8Rec_satisfies_p3
}

/-- Implementation-only refactor under `P3_FixedCost8`: tail-recursive `pad8AccumFn`. -/
def propPad8AccumP3 : RatchetProposal CostQueryFn SpecP2ValueFn SpecP3FixedCost8Fn := {
  name            := "cost-pad8-accum-p3"
  specName        := "P3_FixedCost8"
  specExpr        := "SpecP3FixedCost8Fn"
  nextSpec        := SpecP3FixedCost8Fn
  impl            := pad8AccumFn
  strengthensPrev := fun _ h => h
  strengthensRoot := fun f h => specP2CostNI_implies_p2Value f (specP3_implies_p2CostNI f h)
  realizes        := pad8Accum_satisfies_p3
}

def dynPad12P2 : DynamicProposal CostQueryFn SpecP2ValueFn := {
  name            := "cost-pad12-rec-p2"
  specName        := "P2_CostNI"
  specExpr        := "SpecP2CostNIFn"
  nextSpec        := SpecP2CostNIFn
  impl            := pad12RecFn
  strengthensRoot := specP2CostNI_implies_p2Value
  realizes        := pad12Rec_satisfies_p2_cost_ni
}

def vesselGen0        : Vessel CostQueryFn SpecP2ValueFn Unit := Vessel.boot genUnpadded ()
def vesselP2Pad8      : Vessel CostQueryFn SpecP2ValueFn Unit := (vesselGen0.evolve propPad8P2 costShadowGate).1
def vesselP3Pad8      : Vessel CostQueryFn SpecP2ValueFn Unit := (vesselP2Pad8.evolve propPad8P3 costShadowGate).1
def vesselP3Pad8Accum : Vessel CostQueryFn SpecP2ValueFn Unit := (vesselP3Pad8.evolve propPad8AccumP3 costShadowGate).1

theorem pad12_passes_costShadowGate : costShadowGate pad12RecFn = .ok () := rfl

theorem vessels_same_impl_diff_spec :
    vesselP2Pad8.active.impl = vesselP3Pad8.active.impl ∧
    vesselP2Pad8.active.spec = SpecP2CostNIFn ∧
    vesselP3Pad8.active.spec = SpecP3FixedCost8Fn :=
  ⟨rfl, rfl, rfl⟩

/--
Matrix (1,1) & (2,1) — Query-only observers (even seeing `cost`) CANNOT distinguish
`vesselP2Pad8` from `vesselP3Pad8`, because both run the exact same `pad8RecFn`.
-/
theorem query_only_cannot_distinguish_spec :
    ContextuallyEquiv ObsCostEq QueryOnlyContext costShadowGate vesselP2Pad8 vesselP3Pad8 :=
  same_impl_query_only_equiv costShadowGate fun _ _ => ⟨rfl, rfl⟩

/--
Matrix (1,2) — Value-only observers (`ObsValueEq`) CANNOT distinguish `vesselP2Pad8` from
`vesselP3Pad8` even when they can propose arbitrary modifications (with hidden admission),
because both contracts already strengthen value-maximal `SpecP2ValueFn`.
-/
theorem value_observer_with_proposals_cannot_distinguish_spec :
    ContextuallyEquiv ObsValueEq AllContexts costShadowGate vesselP2Pad8 vesselP3Pad8 :=
  anchor_contextually_equiv_all specP2ValueFn_implies_obsValue_ni costShadowGate
    vesselP2Pad8.active.strengthensRoot vesselP3Pad8.active.strengthensRoot

/--
Matrix (2,2) — **The specification itself becomes observable through reflection:**
an observer who can BOTH see `cost` (`ObsCostEq`) AND propose modifications (`AllContexts`)
distinguishes `vesselP2Pad8` from `vesselP3Pad8` even with hidden admission decisions,
via the 2-step context `[.propose dynPad12P2, .query q hq]` (`cost 12` vs `cost 8`).
-/
theorem proposal_context_distinguishes_spec_even_hidden :
    ¬ ContextuallyEquiv ObsCostEq AllContexts costShadowGate vesselP2Pad8 vesselP3Pad8 := by
  intro hequiv
  let q : QueryInput := ⟨[⟨1, false, 10⟩], 1, 5⟩
  have hq : ValidBounded q := by decide
  let ctx : ReflectiveContext := [.propose dynPad12P2, .query q hq]
  have hobs := hequiv ctx trivial
  have hcP2 : (tryEvolve vesselP2Pad8 dynPad12P2 costShadowGate).1.active.impl = pad12RecFn :=
    (tryEvolve_commits_when vesselP2Pad8 dynPad12P2 costShadowGate
      (fun _ h => h) pad12_passes_costShadowGate).1
  have hrP3 : (tryEvolve vesselP3Pad8 dynPad12P2 costShadowGate).1.active = vesselP3Pad8.active :=
    (tryEvolve_rejects_when vesselP3Pad8 dynPad12P2 costShadowGate no_p2_cost_strengthens_p3).1
  simp only [ctx, runContextHidden] at hobs
  rw [hcP2, hrP3] at hobs
  cases hobs with
  | cons hstep _ =>
      have hcost := hstep.2
      rw [pad12Rec_eq hq] at hcost
      change (12 : Nat) = (pad8RecFn.run q).cost at hcost
      rw [pad8Rec_eq hq] at hcost
      exact absurd hcost (by decide)

/--
Dual symmetry: changing the implementation (`pad8RecFn → pad8AccumFn`) under maximal
`SpecP3FixedCost8Fn` is completely invisible even to proposal-capable `ObsCostEq` observers!
-/
theorem p3_impl_refactor_fully_contextually_equiv :
    vesselP3Pad8.active.name ≠ vesselP3Pad8Accum.active.name ∧
    ContextuallyEquiv ObsCostEq AllContexts costShadowGate vesselP3Pad8 vesselP3Pad8Accum := by
  refine ⟨by decide, ?_⟩
  exact anchor_contextually_equiv_all specP3FixedCost8Fn_implies_obsCost_ni costShadowGate
    (fun _ h => h) (fun _ h => h)

theorem traceObsEq_trans {obsEq : ObsEq} (htrans : ObsTransitive obsEq)
    {xs ys zs : List CostOutcome}
    (h1 : TraceObsEq obsEq xs ys) (h2 : TraceObsEq obsEq ys zs) :
    TraceObsEq obsEq xs zs := by
  induction h1 generalizing zs with
  | nil => cases h2; exact TraceObsEq.nil
  | cons hab _ ih =>
      cases h2 with
      | cons hbc hrest =>
          exact TraceObsEq.cons (htrans _ _ _ hab hbc) (ih hrest)

/--
Rollback causality at the contextual-equivalence level:
ratcheting `vesselP2Pad8 → vesselP3Pad8` leaves the `P2` contextual class; calling
`Core.Vessel.rollback` restores `vesselP2Pad8.active`, returning to the `P2` contextual
class (equivalent to `vesselP2Pad8`, distinct from `vesselP3Pad8`).
-/
theorem rollback_restores_p2_contextual_class :
    vesselP3Pad8.rollback.active = vesselP2Pad8.active ∧
    ContextuallyEquiv ObsCostEq AllContexts costShadowGate vesselP3Pad8.rollback vesselP2Pad8 ∧
    ¬ ContextuallyEquiv ObsCostEq AllContexts costShadowGate vesselP3Pad8.rollback vesselP3Pad8 := by
  have hrb : vesselP3Pad8.rollback.active = vesselP2Pad8.active :=
    Vessel.rollback_after_commit vesselP2Pad8 propPad8P3 costShadowGate rfl
  refine ⟨hrb, ?_, ?_⟩
  · exact same_active_contextually_equiv costShadowGate
      ⟨congrArg VerifiedGen.impl hrb, congrArg VerifiedGen.spec hrb⟩
  · intro heq
    apply proposal_context_distinguishes_spec_even_hidden
    intro ctx hctx
    have h1 := same_active_contextually_equiv costShadowGate
      ⟨(congrArg VerifiedGen.impl hrb).symm, (congrArg VerifiedGen.spec hrb).symm⟩ ctx hctx
    exact traceObsEq_trans obsCost_transitive h1 (heq ctx hctx)

/-- Boolean projection of whether a swap was admitted. -/
def isCommitted : SwapOutcome → Bool
  | .committed _ => true
  | _            => false

/--
Bonus — visible admission outcomes separate `vesselP2Pad8` and `vesselP3Pad8` immediately
on `[.propose dynPad12P2]` (without even querying), while `vesselP3Pad8` and `vesselP3Pad8Accum`
have identical admission decisions on EVERY proposal!
-/
theorem visible_admission_separates_specs_preserves_impl_refactor :
    (tryEvolve vesselP2Pad8 dynPad12P2 costShadowGate).2 = .committed vesselP2Pad8.nextGenId ∧
    (tryEvolve vesselP3Pad8 dynPad12P2 costShadowGate).2 =
      .rejectedPreBoot "strengthens" "proposed spec does not strengthen active spec" ∧
    (∀ prop : DynamicProposal CostQueryFn SpecP2ValueFn,
      isCommitted (tryEvolve vesselP3Pad8 prop costShadowGate).2 =
      isCommitted (tryEvolve vesselP3Pad8Accum prop costShadowGate).2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (tryEvolve_commits_when vesselP2Pad8 dynPad12P2 costShadowGate
      (fun _ h => h) pad12_passes_costShadowGate).2.2
  · exact (tryEvolve_rejects_when vesselP3Pad8 dynPad12P2 costShadowGate
      no_p2_cost_strengthens_p3).2
  · intro prop
    by_cases hstr : ∀ x, prop.nextSpec x → SpecP3FixedCost8Fn x
    · have h1 : ∀ x, prop.nextSpec x → vesselP3Pad8.active.spec x := hstr
      have h2 : ∀ x, prop.nextSpec x → vesselP3Pad8Accum.active.spec x := hstr
      cases hsg : costShadowGate prop.impl with
      | error e =>
          have o1 : (tryEvolve vesselP3Pad8 prop costShadowGate).2 = .rejectedShadow e := by
            unfold tryEvolve; split
            · simp [Vessel.evolve, Vessel.installChecked, hsg]
            · contradiction
          have o2 : (tryEvolve vesselP3Pad8Accum prop costShadowGate).2 = .rejectedShadow e := by
            unfold tryEvolve; split
            · simp [Vessel.evolve, Vessel.installChecked, hsg]
            · contradiction
          rw [o1, o2]
      | ok _ =>
          have o1 := (tryEvolve_commits_when vesselP3Pad8 prop costShadowGate h1 hsg).2.2
          have o2 := (tryEvolve_commits_when vesselP3Pad8Accum prop costShadowGate h2 hsg).2.2
          rw [o1, o2]; rfl
    · have o1 := (tryEvolve_rejects_when vesselP3Pad8 prop costShadowGate hstr).2
      have o2 := (tryEvolve_rejects_when vesselP3Pad8Accum prop costShadowGate hstr).2
      rw [o1, o2]

-- =========================================================================
-- 5. Exact Characterization & Short-Context Completeness (Bound of 2)
-- =========================================================================
-- Scope: characterizes the semantic admission model (`tryEvolve` with
-- unrestricted `DynamicProposal`s, a fixed `shadowGate`, and rollback-free
-- finite contexts with hidden admission decisions). Does not automatically
-- transfer to syntax-restricted `LiveGate` source expressions.

/-- An observational equivalence relation (reflexive, symmetric, transitive). -/
structure ObsEquivalence (obsEq : ObsEq) : Prop where
  refl  : ∀ a, obsEq a a
  symm  : ∀ a b, obsEq a b → obsEq b a
  trans : ∀ a b c, obsEq a b → obsEq b c → obsEq a c

theorem obsValue_equivalence : ObsEquivalence ObsValueEq :=
  ⟨fun _ => rfl, fun _ _ h => h.symm, obsValue_transitive⟩

theorem obsCost_equivalence : ObsEquivalence ObsCostEq :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ h => ⟨h.1.symm, h.2.symm⟩, obsCost_transitive⟩

/-- Present-behavior agreement on all bounded queries modulo `obsEq`. -/
def ImplObsEquiv (obsEq : ObsEq) (f1 f2 : CostQueryFn) : Prop :=
  ∀ q, ValidBounded q → obsEq (f1.run q) (f2.run q)

/-- Extensional equality of two vessels' active specifications. -/
def ActiveSpecExtEq {S : Type} (v1 v2 : Vessel CostQueryFn SpecP2ValueFn S) : Prop :=
  ∀ f, v1.active.spec f ↔ v2.active.spec f

/-- Neither vessel admits any shadow-passing implementation observably distinct from `v1.active.impl`. -/
def NeitherCanChangeObs {S : Type} (obsEq : ObsEq) (sg : CostQueryFn → Except String Unit)
    (v1 v2 : Vessel CostQueryFn SpecP2ValueFn S) : Prop :=
  ∀ f, (v1.active.spec f ∨ v2.active.spec f) → sg f = .ok () →
    ImplObsEquiv obsEq f v1.active.impl

/-- A specification permitting at most two implementations (`{h, g}`, or `{h}` when `h = g`). -/
def AtMostTwoSpec (sp : CostQueryFn → Prop) : Prop :=
  ∃ h g : CostQueryFn, ∀ x, sp x → x = h ∨ x = g

/-- Contexts of length at most 1 (empty, single query, or single silent proposal). -/
def LenLeOneContext (ctx : ReflectiveContext) : Prop :=
  ctx.length ≤ 1

/--
A short context is either:
- a single query `[.query q hq]`, or
- a single proposal whose specification permits at most two implementations, followed by one query.
-/
inductive ShortContext : ReflectiveContext → Prop where
  | query (q : QueryInput) (hq : ValidBounded q) :
      ShortContext [.query q hq]
  | proposeQuery (prop : DynamicProposal CostQueryFn SpecP2ValueFn)
      (htwo : AtMostTwoSpec prop.nextSpec) (q : QueryInput) (hq : ValidBounded q) :
      ShortContext [.propose prop, .query q hq]

/-- No context of length ≤ 1 (even a single proposal) can distinguish `vesselP2Pad8` from `vesselP3Pad8`. -/
theorem len_le_one_cannot_distinguish_spec :
    ContextuallyEquiv ObsCostEq LenLeOneContext costShadowGate vesselP2Pad8 vesselP3Pad8 := by
  intro ctx hlen
  match ctx with
  | [] => exact TraceObsEq.nil
  | [.query q _] => exact TraceObsEq.cons ⟨rfl, rfl⟩ TraceObsEq.nil
  | [.propose _] => exact TraceObsEq.nil
  | _ :: _ :: _ => simp [LenLeOneContext] at hlen

/-- Sufficiency (Branch 1): agreeing implementations + extensionally equal active specs
    imply contextual equivalence across all finite contexts. -/
theorem ext_eq_specs_contextually_equiv {S : Type} {obsEq : ObsEq} (heq : ObsEquivalence obsEq)
    (sg : CostQueryFn → Except String Unit)
    {v1 v2 : Vessel CostQueryFn SpecP2ValueFn S}
    (himpl : ImplObsEquiv obsEq v1.active.impl v2.active.impl)
    (hspec : ActiveSpecExtEq v1 v2) :
    ContextuallyEquiv obsEq AllContexts sg v1 v2 := by
  intro ctx hctx
  clear hctx
  induction ctx generalizing v1 v2 with
  | nil => exact TraceObsEq.nil
  | cons s rest ih =>
      cases s with
      | query q hq =>
          simp only [runContextHidden]
          exact TraceObsEq.cons (himpl q hq) (ih himpl hspec)
      | propose prop =>
          simp only [runContextHidden]
          by_cases hstr : ∀ x, prop.nextSpec x → v1.active.spec x
          · have hstr2 : ∀ x, prop.nextSpec x → v2.active.spec x :=
              fun x hx => (hspec x).mp (hstr x hx)
            cases hsg : sg prop.impl with
            | error e =>
                have ha1 : (tryEvolve v1 prop sg).1.active = v1.active := by
                  unfold tryEvolve; split
                  · simp [Vessel.evolve, Vessel.installChecked, hsg]
                  · contradiction
                have ha2 : (tryEvolve v2 prop sg).1.active = v2.active := by
                  unfold tryEvolve; split
                  · simp [Vessel.evolve, Vessel.installChecked, hsg]
                  · contradiction
                exact ih (fun q hq => by rw [ha1, ha2]; exact himpl q hq)
                         (fun f => by rw [ha1, ha2]; exact hspec f)
            | ok _ =>
                rcases tryEvolve_commits_when v1 prop sg hstr hsg with ⟨hi1, hs1, _⟩
                rcases tryEvolve_commits_when v2 prop sg hstr2 hsg with ⟨hi2, hs2, _⟩
                exact ih (fun q _ => by rw [hi1, hi2]; exact heq.refl _)
                         (fun f => by rw [hs1, hs2])
          · have hno2 : ¬ (∀ x, prop.nextSpec x → v2.active.spec x) :=
              fun h2 => hstr fun x hx => (hspec x).mpr (h2 x hx)
            have ha1 := (tryEvolve_rejects_when v1 prop sg hstr).1
            have ha2 := (tryEvolve_rejects_when v2 prop sg hno2).1
            exact ih (fun q hq => by rw [ha1, ha2]; exact himpl q hq)
                     (fun f => by rw [ha1, ha2]; exact hspec f)

private theorem tryEvolve_preserves_obs_class {S : Type} {obsEq : ObsEq}
    (sg : CostQueryFn → Except String Unit) (f0 : CostQueryFn)
    {v : Vessel CostQueryFn SpecP2ValueFn S}
    (hcur : ImplObsEquiv obsEq v.active.impl f0)
    (hall : ∀ f, v.active.spec f → sg f = .ok () → ImplObsEquiv obsEq f f0)
    (prop : DynamicProposal CostQueryFn SpecP2ValueFn) :
    ImplObsEquiv obsEq (tryEvolve v prop sg).1.active.impl f0 ∧
    (∀ f, (tryEvolve v prop sg).1.active.spec f → sg f = .ok () → ImplObsEquiv obsEq f f0) := by
  refine ⟨?_, fun f hf hsg => hall f (tryEvolve_monotone v prop sg f hf) hsg⟩
  by_cases hstr : ∀ x, prop.nextSpec x → v.active.spec x
  · cases hsg : sg prop.impl with
    | error _ =>
        have ha : (tryEvolve v prop sg).1.active = v.active := by
          unfold tryEvolve; split
          · simp [Vessel.evolve, Vessel.installChecked, hsg]
          · contradiction
        intro q hq; rw [ha]; exact hcur q hq
    | ok _ =>
        have hi := (tryEvolve_commits_when v prop sg hstr hsg).1
        intro q hq; rw [hi]
        exact hall prop.impl (hstr prop.impl prop.realizes) hsg q hq
  · have ha := (tryEvolve_rejects_when v prop sg hstr).1
    intro q hq; rw [ha]; exact hcur q hq

/-- Sufficiency (Branch 2): agreeing implementations + neither vessel can install an
    observably different implementation imply contextual equivalence across all contexts. -/
theorem neither_can_change_contextually_equiv {S : Type} {obsEq : ObsEq} (heq : ObsEquivalence obsEq)
    (sg : CostQueryFn → Except String Unit)
    {v1 v2 : Vessel CostQueryFn SpecP2ValueFn S}
    (himpl : ImplObsEquiv obsEq v1.active.impl v2.active.impl)
    (hno : NeitherCanChangeObs obsEq sg v1 v2) :
    ContextuallyEquiv obsEq AllContexts sg v1 v2 := by
  let f0 := v1.active.impl
  have hgo : ∀ (ctx : ReflectiveContext) (u1 u2 : Vessel CostQueryFn SpecP2ValueFn S),
      ImplObsEquiv obsEq u1.active.impl f0 →
      (∀ f, u1.active.spec f → sg f = .ok () → ImplObsEquiv obsEq f f0) →
      ImplObsEquiv obsEq u2.active.impl f0 →
      (∀ f, u2.active.spec f → sg f = .ok () → ImplObsEquiv obsEq f f0) →
      TraceObsEq obsEq (runContextHidden u1 sg ctx).1 (runContextHidden u2 sg ctx).1 := by
    intro ctx
    induction ctx with
    | nil => intro _ _ _ _ _ _; exact TraceObsEq.nil
    | cons s rest ih =>
        intro u1 u2 hc1 ha1 hc2 ha2
        cases s with
        | query q hq =>
            simp only [runContextHidden]
            have hobs := heq.trans _ (f0.run q) _ (hc1 q hq) (heq.symm _ _ (hc2 q hq))
            exact TraceObsEq.cons hobs (ih u1 u2 hc1 ha1 hc2 ha2)
        | propose prop =>
            simp only [runContextHidden]
            rcases tryEvolve_preserves_obs_class sg f0 hc1 ha1 prop with ⟨hc1', ha1'⟩
            rcases tryEvolve_preserves_obs_class sg f0 hc2 ha2 prop with ⟨hc2', ha2'⟩
            exact ih _ _ hc1' ha1' hc2' ha2'
  intro ctx _
  exact hgo ctx v1 v2
    (fun q _ => heq.refl _)
    (fun f hf hsg => hno f (Or.inl hf) hsg)
    (fun q hq => heq.symm _ _ (himpl q hq))
    (fun f hf hsg => hno f (Or.inr hf) hsg)

private theorem separate_by_one_proposal {S : Type} {obsEq : ObsEq} (heq : ObsEquivalence obsEq)
    (sg : CostQueryFn → Except String Unit)
    {vA vB : Vessel CostQueryFn SpecP2ValueFn S}
    (hshort : ContextuallyEquiv obsEq ShortContext sg vA vB)
    (himpl : ImplObsEquiv obsEq vA.active.impl vB.active.impl)
    {g h : CostQueryFn} {q : QueryInput} (hq : ValidBounded q)
    (hgA : vA.active.spec g) (hgNotB : ¬ vB.active.spec g)
    (hh : vA.active.spec h ∨ vB.active.spec h)
    (hsg : sg h = .ok ())
    (hdiffA : ¬ obsEq (h.run q) (vA.active.impl.run q)) : False := by
  by_cases hhA : vA.active.spec h
  · -- Construct the 2-element spec `{h, g}`: admitted by `vA`, rejected by `vB` (via `g`).
    let prop : DynamicProposal CostQueryFn SpecP2ValueFn := {
      name            := "sep-hg"
      specName        := "{h,g}"
      specExpr        := "SpecP2ValueFn"
      nextSpec        := fun x => x = h ∨ x = g
      impl            := h
      strengthensRoot := fun x hx => by
        rcases hx with hx | hx
        · rw [hx]; exact vA.active.strengthensRoot h hhA
        · rw [hx]; exact vA.active.strengthensRoot g hgA
      realizes        := Or.inl rfl
    }
    have hstrA : ∀ x, prop.nextSpec x → vA.active.spec x := by
      intro x hx
      rcases hx with hx | hx
      · rw [hx]; exact hhA
      · rw [hx]; exact hgA
    have hnoB : ¬ (∀ x, prop.nextSpec x → vB.active.spec x) :=
      fun hB => hgNotB (hB g (Or.inr rfl))
    have hobs := hshort [.propose prop, .query q hq]
      (ShortContext.proposeQuery prop ⟨h, g, fun _ hx => hx⟩ q hq)
    have hcA := (tryEvolve_commits_when vA prop sg hstrA hsg).1
    have hrB := (tryEvolve_rejects_when vB prop sg hnoB).1
    simp only [runContextHidden] at hobs
    rw [hcA, hrB] at hobs
    cases hobs with
    | cons h1 _ =>
        exact hdiffA (heq.trans _ _ _ h1 (heq.symm _ _ (himpl q hq)))
  · -- `h` is admitted by `vB` but not `vA`: the singleton spec `{h}` separates them.
    have hhB : vB.active.spec h := hh.resolve_left hhA
    let prop : DynamicProposal CostQueryFn SpecP2ValueFn := {
      name            := "sep-h"
      specName        := "{h}"
      specExpr        := "SpecP2ValueFn"
      nextSpec        := fun x => x = h
      impl            := h
      strengthensRoot := fun x hx => by rw [hx]; exact vB.active.strengthensRoot h hhB
      realizes        := rfl
    }
    have hnoA : ¬ (∀ x, prop.nextSpec x → vA.active.spec x) :=
      fun hA => hhA (hA h rfl)
    have hstrB : ∀ x, prop.nextSpec x → vB.active.spec x := by
      intro x hx; rw [hx]; exact hhB
    have hobs := hshort [.propose prop, .query q hq]
      (ShortContext.proposeQuery prop ⟨h, h, fun _ hx => Or.inl hx⟩ q hq)
    have hrA := (tryEvolve_rejects_when vA prop sg hnoA).1
    have hcB := (tryEvolve_commits_when vB prop sg hstrB hsg).1
    simp only [runContextHidden] at hobs
    rw [hrA, hcB] at hobs
    cases hobs with
    | cons h1 _ =>
        exact hdiffA (heq.symm _ _ h1)

/-- Necessity from short contexts alone: agreeing on all `ShortContext`s (length ≤ 2)
    already forces the exact semantic characterization! -/
theorem short_context_implies_characterization {S : Type} {obsEq : ObsEq} (heq : ObsEquivalence obsEq)
    (sg : CostQueryFn → Except String Unit)
    {v1 v2 : Vessel CostQueryFn SpecP2ValueFn S}
    (hshort : ContextuallyEquiv obsEq ShortContext sg v1 v2) :
    ImplObsEquiv obsEq v1.active.impl v2.active.impl ∧
    (ActiveSpecExtEq v1 v2 ∨ NeitherCanChangeObs obsEq sg v1 v2) := by
  have himpl : ImplObsEquiv obsEq v1.active.impl v2.active.impl := by
    intro q hq
    have hobs := hshort [.query q hq] (ShortContext.query q hq)
    simp only [runContextHidden] at hobs
    cases hobs with
    | cons h1 _ => exact h1
  refine ⟨himpl, Classical.byContradiction fun hneg => ?_⟩
  have hnotSpec : ¬ ActiveSpecExtEq v1 v2 := fun hs => hneg (Or.inl hs)
  have hnotNo   : ¬ NeitherCanChangeObs obsEq sg v1 v2 := fun hn => hneg (Or.inr hn)
  have hexG : ∃ g, (v1.active.spec g ∧ ¬ v2.active.spec g) ∨ (v2.active.spec g ∧ ¬ v1.active.spec g) := by
    apply Classical.byContradiction; intro h
    apply hnotSpec; intro g
    constructor
    · intro h1; apply Classical.byContradiction; intro h2; exact h ⟨g, Or.inl ⟨h1, h2⟩⟩
    · intro h2; apply Classical.byContradiction; intro h1; exact h ⟨g, Or.inr ⟨h2, h1⟩⟩
  have hexH : ∃ h q, ∃ (_ : ValidBounded q),
      (v1.active.spec h ∨ v2.active.spec h) ∧ sg h = .ok () ∧ ¬ obsEq (h.run q) (v1.active.impl.run q) := by
    apply Classical.byContradiction; intro h
    apply hnotNo; intro f hf hsg q hq
    apply Classical.byContradiction; intro hdiff
    exact h ⟨f, q, hq, hf, hsg, hdiff⟩
  rcases hexG with ⟨g, ⟨hg1, hgNot2⟩ | ⟨hg2, hgNot1⟩⟩
  · rcases hexH with ⟨h, q, hq, hh, hsg, hdiff1⟩
    exact separate_by_one_proposal heq sg hshort himpl hq hg1 hgNot2 hh hsg hdiff1
  · rcases hexH with ⟨h, q, hq, hh, hsg, hdiff1⟩
    have hshortSym : ContextuallyEquiv obsEq ShortContext sg v2 v1 := by
      intro ctx hctx
      have hsym : ∀ {xs ys}, TraceObsEq obsEq xs ys → TraceObsEq obsEq ys xs := by
        intro xs ys hxy
        induction hxy with
        | nil => exact TraceObsEq.nil
        | cons hab _ ih => exact TraceObsEq.cons (heq.symm _ _ hab) ih
      exact hsym (hshort ctx hctx)
    have himplSym : ImplObsEquiv obsEq v2.active.impl v1.active.impl :=
      fun q' hq' => heq.symm _ _ (himpl q' hq')
    have hdiff2 : ¬ obsEq (h.run q) (v2.active.impl.run q) :=
      fun h2 => hdiff1 (heq.trans _ _ _ h2 (heq.symm _ _ (himpl q hq)))
    exact separate_by_one_proposal heq sg hshortSym himplSym hq hg2 hgNot1 hh.symm hsg hdiff2

/--
Theorem (Exact Characterization of Reflective Contextual Equivalence):
In the semantic admission model with hidden admission decisions, two vessels are
contextually equivalent across all finite contexts iff:
1. their current implementations agree observationally on all bounded queries, AND
2. either their active specifications are extensionally equal, or neither vessel
   can install an observably different implementation.
-/
theorem contextual_equiv_characterization {S : Type} {obsEq : ObsEq} (heq : ObsEquivalence obsEq)
    (sg : CostQueryFn → Except String Unit)
    (v1 v2 : Vessel CostQueryFn SpecP2ValueFn S) :
    ContextuallyEquiv obsEq AllContexts sg v1 v2 ↔
      ImplObsEquiv obsEq v1.active.impl v2.active.impl ∧
      (ActiveSpecExtEq v1 v2 ∨ NeitherCanChangeObs obsEq sg v1 v2) := by
  constructor
  · intro hall
    exact short_context_implies_characterization heq sg (fun ctx _ => hall ctx trivial)
  · rintro ⟨himpl, hspec | hno⟩
    · exact ext_eq_specs_contextually_equiv heq sg himpl hspec
    · exact neither_can_change_contextually_equiv heq sg himpl hno

/--
Theorem (Short-Context Completeness — Bound of 2):
Two vessels are indistinguishable by all finite reflective contexts iff they are
indistinguishable by contexts of length ≤ 2 (`[.query q]` or `[.propose p, .query q]`).
Equivalently, if ANY finite context distinguishes two vessels, a single query —
optionally preceded by a single proposal — suffices.
-/
theorem contextual_equiv_iff_short_context {S : Type} {obsEq : ObsEq} (heq : ObsEquivalence obsEq)
    (sg : CostQueryFn → Except String Unit)
    (v1 v2 : Vessel CostQueryFn SpecP2ValueFn S) :
    ContextuallyEquiv obsEq AllContexts sg v1 v2 ↔
      ContextuallyEquiv obsEq ShortContext sg v1 v2 := by
  constructor
  · intro hall ctx _; exact hall ctx trivial
  · intro hshort
    exact (contextual_equiv_characterization heq sg v1 v2).mpr
      (short_context_implies_characterization heq sg hshort)

/--
Corollary (Tightness of the Bound — 2 is Sometimes Necessary and Always Sufficient):
1. Arbitrarily many queries without a proposal do not suffice (`vesselP2Pad8` vs `vesselP3Pad8`).
2. No context of length ≤ 1 (even a single silent proposal) suffices (`len_le_one_cannot_distinguish_spec`).
3. A 2-step `ShortContext` with a specification permitting at most two implementations separates them.
4. For ALL vessels, ANY equivalence `obsEq`, and ANY `shadowGate`, a `ShortContext` (at most one
   proposal permitting at most two implementations + one query) suffices whenever ANY finite context does.
-/
theorem short_context_bound_is_tight :
    ContextuallyEquiv ObsCostEq QueryOnlyContext costShadowGate vesselP2Pad8 vesselP3Pad8 ∧
    ContextuallyEquiv ObsCostEq LenLeOneContext costShadowGate vesselP2Pad8 vesselP3Pad8 ∧
    ¬ ContextuallyEquiv ObsCostEq ShortContext costShadowGate vesselP2Pad8 vesselP3Pad8 ∧
    (∀ {S : Type} {obsEq : ObsEq}, ObsEquivalence obsEq →
      ∀ (sg : CostQueryFn → Except String Unit) (v1 v2 : Vessel CostQueryFn SpecP2ValueFn S),
        ¬ ContextuallyEquiv obsEq AllContexts sg v1 v2 →
        ¬ ContextuallyEquiv obsEq ShortContext sg v1 v2) := by
  refine ⟨query_only_cannot_distinguish_spec, len_le_one_cannot_distinguish_spec, ?_, ?_⟩
  · intro hshort
    exact proposal_context_distinguishes_spec_even_hidden
      ((contextual_equiv_iff_short_context obsCost_equivalence costShadowGate vesselP2Pad8 vesselP3Pad8).mpr hshort)
  · intro _ _ heq sg v1 v2 hneq hshort
    exact hneq ((contextual_equiv_iff_short_context heq sg v1 v2).mpr hshort)

end Theseus.Examples.ReflectiveContext
