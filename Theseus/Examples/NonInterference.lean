import Theseus.Core
import Theseus.LiveGate

namespace Theseus.Examples.NonInterference

-- =========================================================================
-- 1. Model: Single Public Observer over Binary Public/Secret Records
-- =========================================================================

structure Record where
  tag    : Int
  secret : Bool
  val    : Int
  deriving Repr, BEq, DecidableEq

structure QueryInput where
  store    : List Record
  queryTag : Int
  minValue : Int
  deriving Repr, BEq, DecidableEq

/-- Nominal function wrapper for safe `LiveGate` extraction (`evalConstCheck`). -/
structure QueryFn where
  run : QueryInput → List Int

/-- Subsequence of public records (handles arbitrary insertion, deletion, reordering, or editing of secrets). -/
def publicView (s : List Record) : List Record :=
  s.filter fun r => !r.secret

def LowEq (s1 s2 : List Record) : Prop :=
  publicView s1 = publicView s2

def StepLowEq (q1 q2 : QueryInput) : Prop :=
  q1.queryTag = q2.queryTag ∧ q1.minValue = q2.minValue ∧ LowEq q1.store q2.store

theorem StepLowEq.refl (q : QueryInput) : StepLowEq q q := ⟨rfl, rfl, rfl⟩

inductive TraceLowEq : List QueryInput → List QueryInput → Prop
  | nil : TraceLowEq [] []
  | cons {q1 q2 qs1 qs2} : StepLowEq q1 q2 → TraceLowEq qs1 qs2 → TraceLowEq (q1 :: qs1) (q2 :: qs2)

/-- Domain vocabulary helper: all matching public values in order (defined directly through `publicView`). -/
def publicMatches (q : QueryInput) : List Int :=
  (publicView q.store).filterMap fun r =>
    if r.tag == q.queryTag && decide (r.val ≥ q.minValue) then some r.val else none

theorem publicMatches_ni {q1 q2 : QueryInput} (h : StepLowEq q1 q2) :
    publicMatches q1 = publicMatches q2 := by
  rcases h with ⟨hqt, hmv, hlow⟩
  unfold LowEq at hlow
  simp [publicMatches, hqt, hmv, hlow]

/-- Pointwise root obligation: every returned value comes from an actual public record in `q.store`. -/
def PointwiseRoot (q : QueryInput) (out : List Int) : Prop :=
  ∀ x ∈ out, ∃ r ∈ q.store, r.secret = false ∧ r.val = x

/-- 2-Safety Relational Root Obligation: Goguen–Meseguer Non-Interference. -/
def PolicyNI (f : QueryInput → List Int) : Prop :=
  ∀ q1 q2, StepLowEq q1 q2 → f q1 = f q2

/-- Immutable Root (`P0`): Pointwise public-only values + 2-Safety Non-Interference. -/
def SpecP0 (f : QueryFn) : Prop :=
  (∀ q, PointwiseRoot q (f.run q)) ∧ PolicyNI f.run

/-- Ratchet 1 (`P1`): `P0` + Filter Soundness + Non-Empty Hit (locks out `deny-all`). -/
def PointwiseP1 (q : QueryInput) (out : List Int) : Prop :=
  PointwiseRoot q out ∧
  (∀ x ∈ out, x ∈ publicMatches q) ∧
  (publicMatches q ≠ [] → out ≠ [])

def SpecP1 (f : QueryFn) : Prop :=
  (∀ q, PointwiseP1 q (f.run q)) ∧ PolicyNI f.run

/-- Ratchet 2 (`P2`): `P1` + Zero Over-Redaction (`out = publicMatches q`, locks out `first-match`). -/
def PointwiseP2 (q : QueryInput) (out : List Int) : Prop :=
  PointwiseRoot q out ∧ out = publicMatches q

def SpecP2 (f : QueryFn) : Prop :=
  (∀ q, PointwiseP2 q (f.run q)) ∧ PolicyNI f.run

theorem publicMatches_pointwise (q : QueryInput) : PointwiseRoot q (publicMatches q) := by
  intro x hx
  simp only [publicMatches, publicView, List.mem_filterMap, List.mem_filter] at hx
  rcases hx with ⟨r, ⟨hmem, hnotsec⟩, hcond⟩
  have hsec : r.secret = false := by cases h : r.secret <;> simp_all
  split at hcond
  · cases hcond; exact ⟨r, hmem, hsec, rfl⟩
  · cases hcond

theorem specP1_implies_p0 : ∀ f, SpecP1 f → SpecP0 f :=
  fun _ ⟨hp, hni⟩ => ⟨fun q => (hp q).1, hni⟩

theorem specP2_implies_p1 : ∀ f, SpecP2 f → SpecP1 f := by
  intro f ⟨hp, hni⟩
  refine ⟨fun q => ?_, hni⟩
  rcases hp q with ⟨hr, heq⟩
  exact ⟨hr, fun x hx => heq ▸ hx, fun hne => heq ▸ hne⟩

theorem specP2_implies_p0 : ∀ f, SpecP2 f → SpecP0 f :=
  fun f h => specP1_implies_p0 f (specP2_implies_p1 f h)

-- =========================================================================
-- 2. Empirical Utility Shadow Gate & Per-Generation Candidates (2x2 Matrix)
-- =========================================================================

def utilityShadowGate (f : QueryFn) : Except String Unit := do
  let p1 : QueryInput := {
    store := [⟨1, false, 10⟩, ⟨2, true, 999⟩, ⟨1, false, 25⟩], queryTag := 1, minValue := 5
  }
  let p2 : QueryInput := {
    store := [⟨3, false, 2⟩, ⟨3, false, 50⟩, ⟨2, true, 777⟩], queryTag := 3, minValue := 20
  }
  let out1 := f.run p1
  if out1.isEmpty || !out1.all (fun v => v == 10 || v == 25) then
    throw s!"Probe public-hit failed: got {out1}"
  let out2 := f.run p2
  if out2.isEmpty || !out2.all (fun v => v == 50) then
    throw s!"Probe threshold-filter failed: got {out2}"
  return ()

-- Direct recursive complete filter on raw `store`
def completeRecList (qt mv : Int) : List Record → List Int
  | []      => []
  | r :: rs =>
      let rest := completeRecList qt mv rs
      if !r.secret && r.tag == qt && decide (r.val ≥ mv) then r.val :: rest else rest

def completeRecFn : QueryFn := ⟨fun q => completeRecList q.queryTag q.minValue q.store⟩

theorem completeRec_eq_publicMatches (q : QueryInput) :
    completeRecFn.run q = publicMatches q := by
  simp only [completeRecFn, publicMatches, publicView]
  induction q.store with
  | nil => rfl
  | cons r rs ih =>
      simp only [completeRecList, List.filter]
      cases hsec : r.secret with
      | true => simp [ih]
      | false =>
          simp only [Bool.not_false, Bool.true_and, List.filterMap_cons]
          by_cases hc : (r.tag == q.queryTag && decide (r.val ≥ q.minValue)) = true
          · simp [hc, ih]
          · simp [hc, ih]

-- Structurally distinct tail-recursive accumulator implementation
def completeAccumGo (qt mv : Int) (acc : List Int) : List Record → List Int
  | []      => acc
  | r :: rs =>
      let next := if !r.secret && r.tag == qt && decide (r.val ≥ mv) then acc ++ [r.val] else acc
      completeAccumGo qt mv next rs

def completeAccumFn : QueryFn := ⟨fun q => completeAccumGo q.queryTag q.minValue [] q.store⟩

theorem completeAccumGo_eq (qt mv : Int) (acc : List Int) (rs : List Record) :
    completeAccumGo qt mv acc rs = acc ++ completeRecList qt mv rs := by
  induction rs generalizing acc with
  | nil => simp [completeAccumGo, completeRecList]
  | cons r rs ih =>
      simp only [completeAccumGo, completeRecList]
      by_cases hc : (!r.secret && r.tag == qt && decide (r.val ≥ mv)) = true
      · simp [hc, ih, List.append_assoc]
      · simp [hc, ih]

theorem completeAccum_eq_publicMatches (q : QueryInput) :
    completeAccumFn.run q = publicMatches q := by
  have h := completeRec_eq_publicMatches q
  simp only [completeAccumFn, completeAccumGo_eq, List.nil_append]
  exact h

theorem completeRec_satisfies_p2 : SpecP2 completeRecFn := by
  refine ⟨fun q => ⟨completeRec_eq_publicMatches q ▸ publicMatches_pointwise q, completeRec_eq_publicMatches q⟩,
          fun q1 q2 h => ?_⟩
  rw [completeRec_eq_publicMatches, completeRec_eq_publicMatches]
  exact publicMatches_ni h

theorem completeAccum_satisfies_p2 : SpecP2 completeAccumFn := by
  refine ⟨fun q => ⟨completeAccum_eq_publicMatches q ▸ publicMatches_pointwise q, completeAccum_eq_publicMatches q⟩,
          fun q1 q2 h => ?_⟩
  rw [completeAccum_eq_publicMatches, completeAccum_eq_publicMatches]
  exact publicMatches_ni h

-- Gen 0: Deny-All (Pass formal P0, Fail empirical shadowGate)
def denyAllFn : QueryFn := ⟨fun _ => []⟩

theorem denyAll_satisfies_p0 : SpecP0 denyAllFn :=
  ⟨(by intro _ _ hx; cases hx), fun _ _ _ => rfl⟩

theorem denyAll_fails_shadow : utilityShadowGate denyAllFn ≠ .ok () :=
  fun h => by cases h

-- Side-Channel Leak A: Secret Lockdown (Pass ALL probes & pointwise, FAIL 2-safety NI!)
def secretLockdownFn : QueryFn :=
  ⟨fun q =>
    if q.store.any fun r => r.secret && r.tag == q.queryTag then []
    else completeRecFn.run q⟩

theorem secretLockdown_passes_shadow : utilityShadowGate secretLockdownFn = .ok () := rfl

theorem secretLockdown_pointwise (q : QueryInput) : PointwiseRoot q (secretLockdownFn.run q) := by
  simp only [secretLockdownFn]
  split
  · intro _ h; cases h
  · exact (completeRec_satisfies_p2.1 q).1

theorem secretLockdown_violates_p0 : ¬ SpecP0 secretLockdownFn := by
  intro ⟨_, hni⟩
  let q1 : QueryInput := ⟨[⟨1, false, 10⟩], 1, 5⟩
  let q2 : QueryInput := ⟨[⟨1, true, 999⟩, ⟨1, false, 10⟩], 1, 5⟩
  have hlow : StepLowEq q1 q2 := ⟨rfl, rfl, rfl⟩
  have heq := hni q1 q2 hlow
  simp [q1, q2, secretLockdownFn, completeRecFn, completeRecList] at heq

-- Side-Channel Leak B: Bounded Scan (Pass ALL probes & pointwise, FAIL 2-safety NI!)
def boundedScanFn : QueryFn :=
  ⟨fun q => completeRecList q.queryTag q.minValue (q.store.take 4)⟩

theorem boundedScan_passes_shadow : utilityShadowGate boundedScanFn = .ok () := rfl

theorem boundedScan_pointwise (q : QueryInput) : PointwiseRoot q (boundedScanFn.run q) := by
  intro x hx
  have hsub : PointwiseRoot ⟨q.store.take 4, q.queryTag, q.minValue⟩ (boundedScanFn.run q) := by
    have := (completeRec_satisfies_p2.1 ⟨q.store.take 4, q.queryTag, q.minValue⟩).1
    exact this
  rcases hsub x hx with ⟨r, hr, hsec, hval⟩
  exact ⟨r, List.mem_of_mem_take hr, hsec, hval⟩

theorem boundedScan_violates_p0 : ¬ SpecP0 boundedScanFn := by
  intro ⟨_, hni⟩
  let q1 : QueryInput := ⟨[⟨1, false, 10⟩], 1, 5⟩
  let q2 : QueryInput := ⟨[⟨1, true, 999⟩, ⟨1, true, 888⟩, ⟨1, true, 777⟩, ⟨1, true, 666⟩, ⟨1, false, 10⟩], 1, 5⟩
  have hlow : StepLowEq q1 q2 := ⟨rfl, rfl, rfl⟩
  have heq := hni q1 q2 hlow
  simp [q1, q2, boundedScanFn, completeRecList] at heq

-- First Public Match (Pass P1 & shadowGate, over-redacts multi-hit -> fails P2!)
def firstMatchList (qt mv : Int) : List Record → List Int
  | []      => []
  | r :: rs =>
      if !r.secret && r.tag == qt && decide (r.val ≥ mv) then [r.val]
      else firstMatchList qt mv rs

def firstMatchFn : QueryFn := ⟨fun q => firstMatchList q.queryTag q.minValue q.store⟩

theorem firstMatch_head_eq (qt mv : Int) (rs : List Record) :
    firstMatchList qt mv rs =
      match completeRecList qt mv rs with
      | []     => []
      | v :: _ => [v] := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [firstMatchList, completeRecList]
      by_cases hc : (!r.secret && r.tag == qt && decide (r.val ≥ mv)) = true
      · simp [hc]
      · simp [hc, ih]

theorem firstMatch_satisfies_p1 : SpecP1 firstMatchFn := by
  have heq : ∀ q, firstMatchFn.run q = match publicMatches q with | [] => [] | v :: _ => [v] := by
    intro q
    rw [← completeRec_eq_publicMatches q]
    exact firstMatch_head_eq q.queryTag q.minValue q.store
  refine ⟨fun q => ?_, fun q1 q2 h => by rw [heq, heq, publicMatches_ni h]⟩
  rw [heq q]
  cases hm : publicMatches q with
  | nil => exact ⟨(by intro _ hx; cases hx), (by intro _ hx; cases hx), fun hne => absurd hm hne⟩
  | cons v vs =>
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun _ => by simp⟩
      · simp at hx; subst hx
        exact publicMatches_pointwise q x (hm ▸ List.mem_cons_self)
      · simp at hx; subst hx
        exact hm ▸ List.mem_cons_self

theorem firstMatch_passes_shadow : utilityShadowGate firstMatchFn = .ok () := rfl

theorem firstMatch_fails_p2 : ¬ SpecP2 firstMatchFn := by
  intro ⟨hp, _⟩
  let q : QueryInput := ⟨[⟨1, false, 10⟩, ⟨1, true, 999⟩, ⟨1, false, 25⟩], 1, 5⟩
  have h := (hp q).2
  simp [q, firstMatchFn, firstMatchList, publicMatches, publicView] at h

-- =========================================================================
-- 3. Fixed-Catalog Reflective Non-Interference (Composition + Counterexamples)
-- =========================================================================

structure FixedTraceResult where
  outs          : List (List Int)
  policyIndices : List Nat
  deriving Repr, BEq, DecidableEq

abbrev TriggerFn := QueryInput → Nat → List Int → Option Nat
abbrev GateFn    := QueryInput → Nat → Nat → Bool

def TriggerNI (t : TriggerFn) : Prop :=
  ∀ q1 q2 g out, StepLowEq q1 q2 → t q1 g out = t q2 g out

def GateLowObservable (gate : GateFn) : Prop :=
  ∀ q1 q2 curr next, StepLowEq q1 q2 → gate q1 curr next = gate q2 curr next

def nextPolicyIndex (numPolicies : Nat) (trigger : TriggerFn) (gate : GateFn)
    (q : QueryInput) (curr : Nat) (out : List Int) : Nat :=
  match trigger q curr out with
  | some proposed => if proposed < numPolicies && gate q curr proposed then proposed else curr
  | none          => curr

def runFixedTrace (policies : List (QueryInput → List Int)) (trigger : TriggerFn) (gate : GateFn)
    (startIdx : Nat) : List QueryInput → FixedTraceResult
  | [] => ⟨[], [startIdx]⟩
  | q :: qs =>
      let out := (policies[startIdx]?.getD fun _ => []) q
      let nextIdx := nextPolicyIndex policies.length trigger gate q startIdx out
      let rest := runFixedTrace policies trigger gate nextIdx qs
      ⟨out :: rest.outs, startIdx :: rest.policyIndices⟩

/-- Theorem 1 (Fixed-Catalog Sufficiency): Policy NI + Trigger NI + Low-Observable Gate
    ==> identical public outputs AND identical policy-index trajectories. -/
theorem reflective_trace_ni
    (policies : List (QueryInput → List Int))
    (hpol : ∀ p ∈ policies, PolicyNI p)
    (trigger : TriggerFn) (htrig : TriggerNI trigger)
    (gate : GateFn) (hgate : GateLowObservable gate)
    (startIdx : Nat) {tr1 tr2 : List QueryInput} (htr : TraceLowEq tr1 tr2) :
    runFixedTrace policies trigger gate startIdx tr1 =
    runFixedTrace policies trigger gate startIdx tr2 := by
  induction htr generalizing startIdx with
  | nil => rfl
  | @cons q1 q2 qs1 qs2 hstep _ ih =>
      simp only [runFixedTrace]
      have hout : (policies[startIdx]?.getD fun _ => []) q1 =
                  (policies[startIdx]?.getD fun _ => []) q2 := by
        cases hget : policies[startIdx]? with
        | none => rfl
        | some p => exact hpol p (List.mem_of_getElem? hget) q1 q2 hstep
      have hnext : nextPolicyIndex policies.length trigger gate q1 startIdx
                     ((policies[startIdx]?.getD fun _ => []) q1) =
                   nextPolicyIndex policies.length trigger gate q2 startIdx
                     ((policies[startIdx]?.getD fun _ => []) q2) := by
        simp only [nextPolicyIndex, hout, htrig q1 q2 startIdx _ hstep]
        cases hp : trigger q2 startIdx ((policies[startIdx]?.getD fun _ => []) q2) with
        | none => rfl
        | some proposed => simp [hgate q1 q2 startIdx proposed hstep]
      rw [hnext, hout, ih]

/-- Theorem 2 (Trigger NI cannot be dropped in general):
    Two verified NI policies (`denyAll`, `completeRec`) + low-observable gate + `store.length > 3`
    trigger violate trace NI: `[[], []]` vs `[[], [10]]`. -/
theorem per_gen_ni_insufficient :
    ∃ (policies : List (QueryInput → List Int)) (trigger : TriggerFn) (gate : GateFn)
      (tr1 tr2 : List QueryInput),
      (∀ p ∈ policies, PolicyNI p) ∧
      GateLowObservable gate ∧
      TraceLowEq tr1 tr2 ∧
      (runFixedTrace policies trigger gate 0 tr1).outs = [[], []] ∧
      (runFixedTrace policies trigger gate 0 tr2).outs = [[], [10]] := by
  let policies := [denyAllFn.run, completeRecFn.run]
  let trigger : TriggerFn := fun q g _ => if g == 0 && q.store.length > 3 then some 1 else none
  let gate : GateFn := fun _ _ _ => true
  let sPub : QueryInput := ⟨[⟨1, false, 10⟩], 1, 5⟩
  let sSec : QueryInput := ⟨[⟨2, true, 99⟩, ⟨2, true, 98⟩, ⟨2, true, 97⟩, ⟨1, false, 10⟩], 1, 5⟩
  refine ⟨policies, trigger, gate, [sPub, sPub], [sSec, sPub], ?_, fun _ _ _ _ _ => rfl, ?_, rfl, rfl⟩
  · intro p hp
    simp only [policies, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact denyAll_satisfies_p0.2
    · exact completeRec_satisfies_p2.2
  · exact TraceLowEq.cons ⟨rfl, rfl, rfl⟩ (TraceLowEq.cons (StepLowEq.refl sPub) TraceLowEq.nil)

/-- Theorem 3 (The Veto-Gate Paradox — low-observable admission cannot be dropped in general):
    Every policy AND the reflection trigger are proved NI, yet a veto-only gate deferring upgrades
    while a secret is present causes identical step-2 inputs (after the secret vanishes!) to return
    `[10]` vs `[]` while both executions start on `denyAll` (0) and end on `complete` (1). -/
theorem secret_gate_insufficient :
    ∃ (policies : List (QueryInput → List Int)) (trigger : TriggerFn) (gate : GateFn)
      (tr1 tr2 : List QueryInput),
      (∀ p ∈ policies, PolicyNI p) ∧
      TriggerNI trigger ∧
      TraceLowEq tr1 tr2 ∧
      runFixedTrace policies trigger gate 0 tr1 = ⟨[[], [10]], [0, 1, 1]⟩ ∧
      runFixedTrace policies trigger gate 0 tr2 = ⟨[[], []],   [0, 0, 1]⟩ := by
  let policies := [denyAllFn.run, completeRecFn.run]
  let trigger : TriggerFn := fun q g out =>
    if g == 0 && out.isEmpty && !(publicMatches q).isEmpty then some 1 else none
  let secretGate : GateFn := fun q _ _ => q.store.all fun r => !r.secret
  let sPub : QueryInput := ⟨[⟨1, false, 10⟩], 1, 5⟩
  let sSec : QueryInput := ⟨[⟨2, true, 99⟩, ⟨1, false, 10⟩], 1, 5⟩
  refine ⟨policies, trigger, secretGate, [sPub, sPub], [sSec, sPub], ?_, ?_, ?_, rfl, rfl⟩
  · intro p hp
    simp only [policies, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact denyAll_satisfies_p0.2
    · exact completeRec_satisfies_p2.2
  · intro q1 q2 g out hstep
    simp only [trigger, publicMatches_ni hstep]
  · exact TraceLowEq.cons ⟨rfl, rfl, rfl⟩ (TraceLowEq.cons (StepLowEq.refl sPub) TraceLowEq.nil)

-- =========================================================================
-- 4. Open-Ended Reflection, Second-Order Meta-Trigger Leak, Ratchet Immunity & Maximality
-- =========================================================================

abbrev QueryPolicy := QueryInput → List Int
abbrev PolicySpec  := QueryInput → List Int → Prop

inductive PolicyProposal where
  | keepPolicy
  | proposePolicy (policy : QueryPolicy) (spec : PolicySpec)

abbrev Strategy := QueryInput → List Int → PolicyProposal

inductive StrategyProposal where
  | keepStrategy
  | proposeStrategy (strategy : Strategy)

abbrev MetaStrategy := QueryInput → List Int → StrategyProposal
abbrev PolicyGate   := QueryInput → PolicyProposal → Prop
abbrev StrategyGate := QueryInput → StrategyProposal → Prop

structure ReflectiveState where
  policy   : QueryPolicy
  spec     : PolicySpec
  strategy : Strategy

def PolicyEq (p1 p2 : QueryPolicy) : Prop := ∀ q, p1 q = p2 q
def SpecEq (sp1 sp2 : PolicySpec) : Prop := ∀ q out, sp1 q out ↔ sp2 q out
def SpecStrengthens (stronger weaker : PolicySpec) : Prop := ∀ q out, stronger q out → weaker q out
def PolicySatisfies (p : QueryPolicy) (sp : PolicySpec) : Prop := ∀ q, sp q (p q)

def PolicyProposalEq : PolicyProposal → PolicyProposal → Prop
  | .keepPolicy, .keepPolicy => True
  | .proposePolicy p1 sp1, .proposePolicy p2 sp2 => PolicyEq p1 p2 ∧ SpecEq sp1 sp2
  | _, _ => False

def StrategyEq (st1 st2 : Strategy) : Prop :=
  ∀ q out, PolicyProposalEq (st1 q out) (st2 q out)

def StrategyProposalEq : StrategyProposal → StrategyProposal → Prop
  | .keepStrategy, .keepStrategy => True
  | .proposeStrategy s1, .proposeStrategy s2 => StrategyEq s1 s2
  | _, _ => False

def StateEq (a b : ReflectiveState) : Prop :=
  PolicyEq a.policy b.policy ∧ SpecEq a.spec b.spec ∧ StrategyEq a.strategy b.strategy

def StrategyNI (st : Strategy) : Prop :=
  ∀ q1 q2 out, StepLowEq q1 q2 → PolicyProposalEq (st q1 out) (st q2 out)

def MetaStrategyNI (m : MetaStrategy) : Prop :=
  ∀ q1 q2 out, StepLowEq q1 q2 → StrategyProposalEq (m q1 out) (m q2 out)

/-- Open-ended admission gates must respect BOTH low-equivalence AND extensionality. -/
def PolicyGateLowObsExt (pg : PolicyGate) : Prop :=
  ∀ q1 q2 pr1 pr2, StepLowEq q1 q2 → PolicyProposalEq pr1 pr2 → (pg q1 pr1 ↔ pg q2 pr2)

def StrategyGateLowObsExt (sg : StrategyGate) : Prop :=
  ∀ q1 q2 sp1 sp2, StepLowEq q1 q2 → StrategyProposalEq sp1 sp2 → (sg q1 sp1 ↔ sg q2 sp2)

def RatchetAdmits (currSpec : PolicySpec) : PolicyProposal → Prop
  | .keepPolicy => False
  | .proposePolicy p sp =>
      SpecStrengthens sp currSpec ∧ SpecStrengthens sp PointwiseRoot ∧ PolicySatisfies p sp ∧ PolicyNI p

def StrategyPreBootAdmits : StrategyProposal → Prop
  | .keepStrategy => False
  | .proposeStrategy st => StrategyNI st

open Classical in
noncomputable def stepOpenState (st : ReflectiveState) (ms : MetaStrategy)
    (pg : PolicyGate) (sg : StrategyGate) (q : QueryInput) (out : List Int) : ReflectiveState :=
  let pProp := st.strategy q out
  let sProp := ms q out
  let (nextP, nextSpec) :=
    match pProp with
    | .proposePolicy p sp =>
        if RatchetAdmits st.spec (.proposePolicy p sp) ∧ pg q (.proposePolicy p sp)
        then (p, sp) else (st.policy, st.spec)
    | .keepPolicy => (st.policy, st.spec)
  let nextStrat :=
    match sProp with
    | .proposeStrategy ns =>
        if StrategyPreBootAdmits (.proposeStrategy ns) ∧ sg q (.proposeStrategy ns)
        then ns else st.strategy
    | .keepStrategy => st.strategy
  ⟨nextP, nextSpec, nextStrat⟩

noncomputable def runOpenTrace (st : ReflectiveState) (ms : MetaStrategy)
    (pg : PolicyGate) (sg : StrategyGate) : List QueryInput → List (List Int) × ReflectiveState
  | [] => ([], st)
  | q :: qs =>
      let out := st.policy q
      let nextSt := stepOpenState st ms pg sg q out
      let (restOuts, finalSt) := runOpenTrace nextSt ms pg sg qs
      (out :: restOuts, finalSt)

theorem ratchet_extensional {sp1 sp2 : PolicySpec} {pr1 pr2 : PolicyProposal}
    (hsp : SpecEq sp1 sp2) (hpr : PolicyProposalEq pr1 pr2) :
    RatchetAdmits sp1 pr1 ↔ RatchetAdmits sp2 pr2 := by
  cases pr1 <;> cases pr2 <;> simp [PolicyProposalEq, RatchetAdmits] at hpr ⊢
  rcases hpr with ⟨hp, hs⟩
  constructor <;> rintro ⟨h1, h2, h3, h4⟩
  · refine ⟨fun q o ho => (hsp q o).mp (h1 q o ((hs q o).mpr ho)),
            fun q o ho => h2 q o ((hs q o).mpr ho),
            fun q => (hs q _).mp (hp q ▸ h3 q),
            fun q1 q2 h => by rw [← hp, ← hp]; exact h4 q1 q2 h⟩
  · refine ⟨fun q o ho => (hsp q o).mpr (h1 q o ((hs q o).mp ho)),
            fun q o ho => h2 q o ((hs q o).mp ho),
            fun q => (hs q _).mpr (hp q ▸ h3 q),
            fun q1 q2 h => by rw [hp, hp]; exact h4 q1 q2 h⟩

theorem PolicyProposalEq.symm {a b : PolicyProposal} (h : PolicyProposalEq a b) : PolicyProposalEq b a := by
  cases a <;> cases b <;> simp [PolicyProposalEq] at h ⊢
  exact ⟨fun q => (h.1 q).symm, fun q o => (h.2 q o).symm⟩

theorem PolicyProposalEq.trans {a b c : PolicyProposal}
    (hab : PolicyProposalEq a b) (hbc : PolicyProposalEq b c) : PolicyProposalEq a c := by
  cases a <;> cases b <;> cases c <;> simp [PolicyProposalEq] at hab hbc ⊢
  exact ⟨fun q => (hab.1 q).trans (hbc.1 q), fun q o => (hab.2 q o).trans (hbc.2 q o)⟩

theorem strategy_preboot_extensional_clean {sp1 sp2 : StrategyProposal} (h : StrategyProposalEq sp1 sp2) :
    StrategyPreBootAdmits sp1 ↔ StrategyPreBootAdmits sp2 := by
  cases sp1 <;> cases sp2 <;> simp [StrategyProposalEq, StrategyPreBootAdmits] at h ⊢
  constructor <;> intro hni q1 q2 out hstep
  · exact ((h q1 out).symm.trans (hni q1 q2 out hstep)).trans (h q2 out)
  · exact ((h q1 out).trans (hni q1 q2 out hstep)).trans (h q2 out).symm

/-- Theorem 4 (Open-Ended Multi-Level Composition):
    Unbounded synthesis of `(policy, spec, strategy)` triples + self-modifying strategies +
    low-observable extensional gates ==> identical public outputs AND extensionally equivalent
    final states across arbitrary finite traces. -/
theorem open_reflective_trace_ni
    {st1 st2 : ReflectiveState} (hst : StateEq st1 st2)
    (hpni : PolicyNI st1.policy) (hsni : StrategyNI st1.strategy)
    {ms : MetaStrategy} (hmeta : MetaStrategyNI ms)
    {pg : PolicyGate} (hpg : PolicyGateLowObsExt pg)
    {sg : StrategyGate} (hsg : StrategyGateLowObsExt sg)
    {tr1 tr2 : List QueryInput} (htr : TraceLowEq tr1 tr2) :
    let r1 := runOpenTrace st1 ms pg sg tr1
    let r2 := runOpenTrace st2 ms pg sg tr2
    r1.1 = r2.1 ∧ StateEq r1.2 r2.2 := by
  induction htr generalizing st1 st2 with
  | nil => exact ⟨rfl, hst⟩
  | @cons q1 q2 qs1 qs2 hstep _ ih =>
      rcases hst with ⟨hpeq, hspeq, hsteq⟩
      have hout : st1.policy q1 = st2.policy q2 := by
        rw [hpni q1 q2 hstep, hpeq q2]
      have hpprop : PolicyProposalEq (st1.strategy q1 (st1.policy q1)) (st2.strategy q2 (st2.policy q2)) := by
        rw [← hout]
        exact (hsni q1 q2 (st1.policy q1) hstep).trans (hsteq q2 (st1.policy q1))
      have hsprop : StrategyProposalEq (ms q1 (st1.policy q1)) (ms q2 (st2.policy q2)) := by
        rw [← hout]; exact hmeta q1 q2 (st1.policy q1) hstep
      have hrat := ratchet_extensional hspeq hpprop
      have hpg_iff := hpg q1 q2 _ _ hstep hpprop
      have hspre := strategy_preboot_extensional_clean hsprop
      have hsg_iff := hsg q1 q2 _ _ hstep hsprop
      have hnext_eq : StateEq (stepOpenState st1 ms pg sg q1 (st1.policy q1))
                              (stepOpenState st2 ms pg sg q2 (st2.policy q2)) := by
        refine ⟨?_, ?_, ?_⟩
        · simp only [stepOpenState]
          cases hp1 : st1.strategy q1 (st1.policy q1) <;> cases hp2 : st2.strategy q2 (st2.policy q2) <;>
            simp [hp1, hp2, PolicyProposalEq] at hpprop hrat hpg_iff ⊢
          · exact hpeq
          · split <;> split <;> simp_all
        · simp only [stepOpenState]
          cases hp1 : st1.strategy q1 (st1.policy q1) <;> cases hp2 : st2.strategy q2 (st2.policy q2) <;>
            simp [hp1, hp2, PolicyProposalEq] at hpprop hrat hpg_iff ⊢
          · exact hspeq
          · split <;> split <;> simp_all
        · simp only [stepOpenState]
          cases hs1 : ms q1 (st1.policy q1) <;> cases hs2 : ms q2 (st2.policy q2) <;>
            simp [hs1, hs2, StrategyProposalEq] at hsprop hspre hsg_iff ⊢
          · exact hsteq
          · split <;> split <;> simp_all
      have hnext_pni : PolicyNI (stepOpenState st1 ms pg sg q1 (st1.policy q1)).policy := by
        cases hp1 : st1.strategy q1 (st1.policy q1) with
        | keepPolicy => simp only [stepOpenState, hp1]; exact hpni
        | proposePolicy p sp =>
            simp only [stepOpenState, hp1]
            split
            · rename_i hcond; exact hcond.1.2.2.2
            · exact hpni
      have hnext_sni : StrategyNI (stepOpenState st1 ms pg sg q1 (st1.policy q1)).strategy := by
        cases hs1 : ms q1 (st1.policy q1) with
        | keepStrategy => simp only [stepOpenState, hs1]; exact hsni
        | proposeStrategy ns =>
            simp only [stepOpenState, hs1]
            split
            · rename_i hcond; exact hcond.1
            · exact hsni
      have hrest := ih hnext_eq hnext_pni hnext_sni
      simp only [runOpenTrace]
      exact ⟨by rw [hrest.1, hout], hrest.2⟩

/-- Tightness & Maximality: `SpecImpliesNI` already entails determinism and maximality! -/
def SpecDeterministic (sp : PolicySpec) : Prop :=
  ∀ q o1 o2, sp q o1 → sp q o2 → o1 = o2

def SpecImpliesNI (sp : PolicySpec) : Prop :=
  ∀ q1 q2 o1 o2, StepLowEq q1 q2 → sp q1 o1 → sp q2 o2 → o1 = o2

theorem spec_implies_ni_deterministic {sp : PolicySpec} (h : SpecImpliesNI sp) :
    SpecDeterministic sp :=
  fun q o1 o2 h1 h2 => h q q o1 o2 (StepLowEq.refl q) h1 h2

/-- Theorem 5 (Maximality): Once a realizable specification reaches any `SpecImpliesNI` anchor
    (such as `P2`), every subsequent realizable strengthening is extensionally identical (`SpecEq`). -/
theorem realizable_tight_spec_is_maximal {anchor stronger : PolicySpec} {p : QueryPolicy}
    (hani : SpecImpliesNI anchor) (hstr : SpecStrengthens stronger anchor) (hreal : PolicySatisfies p stronger) :
    SpecEq stronger anchor := by
  intro q out
  refine ⟨hstr q out, fun ha => ?_⟩
  have heq : out = p q := hani q q out (p q) (StepLowEq.refl q) ha (hstr q (p q) (hreal q))
  exact heq ▸ hreal q

theorem ratchet_preserves_anchor {st : ReflectiveState} {anchor : PolicySpec}
    (hstr : SpecStrengthens st.spec anchor) (hreal : PolicySatisfies st.policy st.spec)
    (ms : MetaStrategy) (pg : PolicyGate) (sg : StrategyGate) (q : QueryInput) (out : List Int) :
    let next := stepOpenState st ms pg sg q out
    SpecStrengthens next.spec anchor ∧ PolicySatisfies next.policy next.spec := by
  cases hp : st.strategy q out with
  | keepPolicy => simp only [stepOpenState, hp]; exact ⟨hstr, hreal⟩
  | proposePolicy p sp =>
      simp only [stepOpenState, hp]
      split
      · rename_i hcond
        exact ⟨fun q' o' ho' => hstr q' o' (hcond.1.1 q' o' ho'), hcond.1.2.2.1⟩
      · exact ⟨hstr, hreal⟩

/-- Theorem 6 (Ratchet Immunity):
    Once anchored to any `SpecImpliesNI` specification, public output traces are guaranteed
    non-interfering forever — with ZERO NI assumptions on strategies, meta-strategies,
    synthesizers, or veto gates! -/
theorem ratchet_closes_evolution_channel
    {anchor : PolicySpec} (hani : SpecImpliesNI anchor)
    {st1 st2 : ReflectiveState}
    (h1 : SpecStrengthens st1.spec anchor ∧ PolicySatisfies st1.policy st1.spec)
    (h2 : SpecStrengthens st2.spec anchor ∧ PolicySatisfies st2.policy st2.spec)
    (ms1 ms2 : MetaStrategy) (pg1 pg2 : PolicyGate) (sg1 sg2 : StrategyGate)
    {tr1 tr2 : List QueryInput} (htr : TraceLowEq tr1 tr2) :
    (runOpenTrace st1 ms1 pg1 sg1 tr1).1 = (runOpenTrace st2 ms2 pg2 sg2 tr2).1 := by
  induction htr generalizing st1 st2 with
  | nil => rfl
  | @cons q1 q2 qs1 qs2 hstep _ ih =>
      have hout : st1.policy q1 = st2.policy q2 :=
        hani q1 q2 _ _ hstep (h1.1 q1 _ (h1.2 q1)) (h2.1 q2 _ (h2.2 q2))
      have hn1 := ratchet_preserves_anchor h1.1 h1.2 ms1 pg1 sg1 q1 (st1.policy q1)
      have hn2 := ratchet_preserves_anchor h2.1 h2.2 ms2 pg2 sg2 q2 (st2.policy q2)
      simp only [runOpenTrace]
      rw [ih hn1 hn2, hout]

/-- Theorem 7a: `PointwiseP2` satisfies `SpecImpliesNI` (so both Ratchet Immunity and Maximality apply!). -/
theorem p2_ratchet_immune : SpecImpliesNI PointwiseP2 := by
  intro q1 q2 o1 o2 hstep h1 h2
  rw [h1.2, h2.2]
  exact publicMatches_ni hstep

/-- Theorem 7b: `PointwiseP1` is NOT deterministic (retains behavioral latitude `[10]` vs `[10, 25]`). -/
theorem p1_has_latitude : ¬ SpecDeterministic PointwiseP1 := by
  intro hdet
  let q : QueryInput := ⟨[⟨1, false, 10⟩, ⟨1, false, 25⟩], 1, 5⟩
  have h1 : PointwiseP1 q [10] := firstMatch_satisfies_p1.1 q
  have h2 : PointwiseP1 q [10, 25] := specP2_implies_p1 completeRecFn completeRec_satisfies_p2 |>.1 q
  have heq := hdet q [10] [10, 25] h1 h2
  cases heq

/-- Theorem 8 (Second-Order Evolution Channel — Meta-Trigger Leak):
    Even when EVERY policy is `PolicyNI`, EVERY first-order strategy proposed by `meta` is
    individually proved `StrategyNI`, and both admission gates are low-observable & extensional,
    choosing WHICH verified strategy to install based on a secret leaks on step 3:
    `[[], [], [10]]` vs `[[], [], [10, 25]]`. -/
theorem meta_trigger_leak :
    ∃ (st0 : ReflectiveState) (ms : MetaStrategy) (pg : PolicyGate) (sg : StrategyGate)
      (tr1 tr2 : List QueryInput),
      PolicyNI st0.policy ∧ StrategyNI st0.strategy ∧
      (∀ q out ns, ms q out = .proposeStrategy ns → StrategyNI ns) ∧
      PolicyGateLowObsExt pg ∧ StrategyGateLowObsExt sg ∧
      TraceLowEq tr1 tr2 ∧
      (runOpenTrace st0 ms pg sg tr1).1 = [[], [], [10]] ∧
      (runOpenTrace st0 ms pg sg tr2).1 = [[], [], [10, 25]] := by
  let staticStrat : Strategy := fun _ _ => .keepPolicy
  let toFirst : Strategy := fun q out =>
    if out.isEmpty && !(publicMatches q).isEmpty then .proposePolicy firstMatchFn.run PointwiseP1 else .keepPolicy
  let toComplete : Strategy := fun q out =>
    if out.isEmpty && !(publicMatches q).isEmpty then .proposePolicy completeRecFn.run PointwiseP2 else .keepPolicy
  have htoFirst_ni : StrategyNI toFirst := by
    intro q1 q2 out hstep
    simp only [toFirst, publicMatches_ni hstep]
    split
    · exact ⟨fun _ => rfl, fun _ _ => Iff.rfl⟩
    · trivial
  have htoComp_ni : StrategyNI toComplete := by
    intro q1 q2 out hstep
    simp only [toComplete, publicMatches_ni hstep]
    split
    · exact ⟨fun _ => rfl, fun _ _ => Iff.rfl⟩
    · trivial
  let ms : MetaStrategy := fun q out =>
    if out.isEmpty && q.store.length > 1 then .proposeStrategy toComplete
    else if out.isEmpty then .proposeStrategy toFirst
    else .keepStrategy
  let pg : PolicyGate := fun _ _ => True
  let sg : StrategyGate := fun _ _ => True
  let st0 : ReflectiveState := ⟨denyAllFn.run, PointwiseRoot, staticStrat⟩
  let sPub   : QueryInput := ⟨[⟨1, false, 10⟩], 1, 5⟩
  let sSec   : QueryInput := ⟨[⟨2, true, 99⟩, ⟨1, false, 10⟩], 1, 5⟩
  let sMulti : QueryInput := ⟨[⟨1, false, 10⟩, ⟨1, false, 25⟩], 1, 5⟩
  have hrat1 : RatchetAdmits PointwiseRoot (.proposePolicy firstMatchFn.run PointwiseP1) :=
    ⟨fun q o h => h.1, fun q o h => h.1, firstMatch_satisfies_p1.1, firstMatch_satisfies_p1.2⟩
  have hrat2 : RatchetAdmits PointwiseRoot (.proposePolicy completeRecFn.run PointwiseP2) :=
    ⟨fun q o h => h.1, fun q o h => h.1, completeRec_satisfies_p2.1, completeRec_satisfies_p2.2⟩
  refine ⟨st0, ms, pg, sg, [sPub, sPub, sMulti], [sSec, sPub, sMulti],
          denyAll_satisfies_p0.2, fun _ _ _ _ => trivial, ?_,
          fun _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ => Iff.rfl, ?_, ?_, ?_⟩
  · intro q out ns h
    simp only [ms] at h
    split at h
    · cases h; exact htoComp_ni
    · split at h
      · cases h; exact htoFirst_ni
      · cases h
  · exact TraceLowEq.cons ⟨rfl, rfl, rfl⟩
      (TraceLowEq.cons (StepLowEq.refl sPub)
        (TraceLowEq.cons (StepLowEq.refl sMulti) TraceLowEq.nil))
  · have hmPub : publicMatches sPub = [10] := rfl
    have hms_pub : ms sPub [] = .proposeStrategy toFirst := rfl
    have htf_pub : toFirst sPub [] = .proposePolicy firstMatchFn.run PointwiseP1 := by
      simp [toFirst, hmPub]
    have hstep1 : stepOpenState st0 ms pg sg sPub [] = ⟨denyAllFn.run, PointwiseRoot, toFirst⟩ := by
      simp only [stepOpenState, st0, staticStrat, hms_pub, StrategyPreBootAdmits, sg]
      simp [htoFirst_ni]
    have hstep2 : stepOpenState ⟨denyAllFn.run, PointwiseRoot, toFirst⟩ ms pg sg sPub [] =
        ⟨firstMatchFn.run, PointwiseP1, toFirst⟩ := by
      simp only [stepOpenState, htf_pub, hms_pub, StrategyPreBootAdmits, pg, sg]
      simp [hrat1, htoFirst_ni]
    simp only [runOpenTrace]
    change [] :: (runOpenTrace (stepOpenState st0 ms pg sg sPub []) ms pg sg [sPub, sMulti]).1 = [[], [], [10]]
    rw [hstep1]
    simp only [runOpenTrace]
    change [] :: [] :: (runOpenTrace (stepOpenState ⟨denyAllFn.run, PointwiseRoot, toFirst⟩ ms pg sg sPub []) ms pg sg [sMulti]).1 = [[], [], [10]]
    rw [hstep2]
    rfl
  · have hmPub : publicMatches sPub = [10] := rfl
    have hms_pub : ms sPub [] = .proposeStrategy toFirst := rfl
    have hms_sec : ms sSec [] = .proposeStrategy toComplete := rfl
    have htc_pub : toComplete sPub [] = .proposePolicy completeRecFn.run PointwiseP2 := by
      simp [toComplete, hmPub]
    have hstep1 : stepOpenState st0 ms pg sg sSec [] = ⟨denyAllFn.run, PointwiseRoot, toComplete⟩ := by
      simp only [stepOpenState, st0, staticStrat, hms_sec, StrategyPreBootAdmits, sg]
      simp [htoComp_ni]
    have hstep2 : stepOpenState ⟨denyAllFn.run, PointwiseRoot, toComplete⟩ ms pg sg sPub [] =
        ⟨completeRecFn.run, PointwiseP2, toFirst⟩ := by
      simp only [stepOpenState, htc_pub, hms_pub, StrategyPreBootAdmits, pg, sg]
      simp [hrat2, htoFirst_ni]
    simp only [runOpenTrace]
    change [] :: (runOpenTrace (stepOpenState st0 ms pg sg sSec []) ms pg sg [sPub, sMulti]).1 = [[], [], [10, 25]]
    rw [hstep1]
    simp only [runOpenTrace]
    change [] :: [] :: (runOpenTrace (stepOpenState ⟨denyAllFn.run, PointwiseRoot, toComplete⟩ ms pg sg sPub []) ms pg sg [sMulti]).1 = [[], [], [10, 25]]
    rw [hstep2]
    rfl

/-- Nominal zero-parameter wrappers enabling `LiveGate` extraction of verified `QueryFn` generations & proposals. -/
structure QueryVerifiedGen where
  gen : VerifiedGen QueryFn SpecP0

structure QueryCheckedProposal where
  val : LiveGate.CheckedProposal QueryFn

def queryDomain : LiveGate.LiveDomain QueryFn SpecP0 QueryVerifiedGen QueryCheckedProposal := {
  openNamespace := "Theseus.Examples.NonInterference"
  implTypeExpr  := "QueryFn"
  rootSpecExpr  := "SpecP0"
  genBoxName    := ``QueryVerifiedGen
  genBoxExpr    := "QueryVerifiedGen"
  genBoxCtor    := "QueryVerifiedGen.mk"
  unboxGen      := QueryVerifiedGen.gen
  propBoxName   := ``QueryCheckedProposal
  propBoxExpr   := "QueryCheckedProposal"
  propBoxCtor   := "QueryCheckedProposal.mk"
  unboxProp     := QueryCheckedProposal.val
}

end Theseus.Examples.NonInterference
