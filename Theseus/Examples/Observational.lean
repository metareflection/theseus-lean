import Theseus.Core
import Theseus.LiveGate
import Theseus.Examples.NonInterference

namespace Theseus.Examples.Observational

open Theseus.Examples.NonInterference

-- =========================================================================
-- 1. Bounded-Capacity Cost Observation Model & Refinement
-- =========================================================================

def MAX_STORE_LEN : Nat := 8

abbrev ValidBounded (q : QueryInput) : Prop :=
  q.store.length ≤ MAX_STORE_LEN

inductive TraceBounded : List QueryInput → Prop
  | nil : TraceBounded []
  | cons {q qs} : ValidBounded q → TraceBounded qs → TraceBounded (q :: qs)

structure CostOutcome where
  out  : List Int
  cost : Nat
  deriving Repr, BEq, DecidableEq

/-- Nominal function wrapper for safe `LiveGate` extraction (`evalConstCheck`). -/
structure CostQueryFn where
  run : QueryInput → CostOutcome

/-- Runtime domain guard enforcing `store.length ≤ MAX_STORE_LEN` before delegating to the policy. -/
def runBoundedCostQuery (f : CostQueryFn) (q : QueryInput) : Except String CostOutcome :=
  if q.store.length ≤ MAX_STORE_LEN then
    .ok (f.run q)
  else
    .error s!"Invalid store: length {q.store.length} exceeds bound {MAX_STORE_LEN}"

abbrev ObsEq := CostOutcome → CostOutcome → Prop

def ObsValueEq : ObsEq := fun a b => a.out = b.out
def ObsCostEq  : ObsEq := fun a b => a.out = b.out ∧ a.cost = b.cost

def ObsRefines (fine coarse : ObsEq) : Prop :=
  ∀ a b, fine a b → coarse a b

def ObsTransitive (obsEq : ObsEq) : Prop :=
  ∀ a b c, obsEq a b → obsEq b c → obsEq a c

theorem obsCost_refines_obsValue : ObsRefines ObsCostEq ObsValueEq :=
  fun _ _ h => h.1

theorem obsValue_transitive : ObsTransitive ObsValueEq :=
  fun _ _ _ h1 h2 => h1.trans h2

theorem obsCost_transitive : ObsTransitive ObsCostEq :=
  fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

inductive TraceObsEq (obsEq : ObsEq) : List CostOutcome → List CostOutcome → Prop
  | nil : TraceObsEq obsEq [] []
  | cons {a b as bs} : obsEq a b → TraceObsEq obsEq as bs → TraceObsEq obsEq (a :: as) (b :: bs)

-- =========================================================================
-- 2. Open-Ended Observational Reflection Model (Parameterized by ObsEq)
-- =========================================================================

abbrev CostPolicy := QueryInput → CostOutcome
abbrev CostSpec   := QueryInput → CostOutcome → Prop

inductive CostPolicyProposal where
  | keepPolicy
  | proposePolicy (policy : CostPolicy) (spec : CostSpec)

abbrev CostStrategy := QueryInput → CostOutcome → CostPolicyProposal

inductive CostStrategyProposal where
  | keepStrategy
  | proposeStrategy (strategy : CostStrategy)

abbrev CostMetaStrategy := QueryInput → CostOutcome → CostStrategyProposal
abbrev CostPolicyGate   := QueryInput → CostPolicyProposal → Prop
abbrev CostStrategyGate := QueryInput → CostStrategyProposal → Prop

structure CostReflectiveState where
  policy   : CostPolicy
  spec     : CostSpec
  strategy : CostStrategy

def CostSpecStrengthens (stronger weaker : CostSpec) : Prop :=
  ∀ q r, ValidBounded q → stronger q r → weaker q r

def CostSpecEq (sp1 sp2 : CostSpec) : Prop :=
  ∀ q r, ValidBounded q → (sp1 q r ↔ sp2 q r)

def AdmitsObsEquiv (sp : CostSpec) (obsEq : ObsEq) (q : QueryInput) (r : CostOutcome) : Prop :=
  ∃ r', sp q r' ∧ obsEq r r'

def SpecObsEq (sp1 sp2 : CostSpec) (obsEq : ObsEq) : Prop :=
  ∀ q r, ValidBounded q → (AdmitsObsEquiv sp1 obsEq q r ↔ AdmitsObsEquiv sp2 obsEq q r)

def CostPolicySatisfies (p : CostPolicy) (sp : CostSpec) : Prop :=
  ∀ q, ValidBounded q → sp q (p q)

def CostPolicyObsNI (p : CostPolicy) (obsEq : ObsEq) : Prop :=
  ∀ q1 q2, ValidBounded q1 → ValidBounded q2 → StepLowEq q1 q2 → obsEq (p q1) (p q2)

def SpecImpliesObsNI (sp : CostSpec) (obsEq : ObsEq) : Prop :=
  ∀ q1 q2 r1 r2, ValidBounded q1 → ValidBounded q2 → StepLowEq q1 q2 →
    sp q1 r1 → sp q2 r2 → obsEq r1 r2

def CostRatchetAdmits (currSpec : CostSpec) : CostPolicyProposal → Prop
  | .keepPolicy => False
  | .proposePolicy p sp => CostSpecStrengthens sp currSpec ∧ CostPolicySatisfies p sp

open Classical in
noncomputable def stepCostOpenState (st : CostReflectiveState) (ms : CostMetaStrategy)
    (pg : CostPolicyGate) (sg : CostStrategyGate) (q : QueryInput) (r : CostOutcome) :
    CostReflectiveState :=
  let pProp := st.strategy q r
  let sProp := ms q r
  let (nextP, nextSpec) :=
    match pProp with
    | .proposePolicy p sp =>
        if CostRatchetAdmits st.spec (.proposePolicy p sp) ∧ pg q (.proposePolicy p sp)
        then (p, sp) else (st.policy, st.spec)
    | .keepPolicy => (st.policy, st.spec)
  let nextStrat :=
    match sProp with
    | .proposeStrategy ns =>
        if sg q (.proposeStrategy ns) then ns else st.strategy
    | .keepStrategy => st.strategy
  ⟨nextP, nextSpec, nextStrat⟩

noncomputable def runCostOpenTrace (st : CostReflectiveState) (ms : CostMetaStrategy)
    (pg : CostPolicyGate) (sg : CostStrategyGate) :
    List QueryInput → List CostOutcome × CostReflectiveState
  | [] => ([], st)
  | q :: qs =>
      let r := st.policy q
      let nextSt := stepCostOpenState st ms pg sg q r
      let (restOuts, finalSt) := runCostOpenTrace nextSt ms pg sg qs
      (r :: restOuts, finalSt)

-- =========================================================================
-- 3. General Observational Theorems (Coarsening, Immunity, Unified Maximality)
-- =========================================================================

/-- Theorem 1: Trace NI under a finer observation relation implies trace NI under any coarser one. -/
theorem coarsening_preserves_trace_ni {fine coarse : ObsEq} {r1 r2 : List CostOutcome}
    (href : ObsRefines fine coarse) (htr : TraceObsEq fine r1 r2) :
    TraceObsEq coarse r1 r2 := by
  induction htr with
  | nil => exact TraceObsEq.nil
  | cons hab _ ih => exact TraceObsEq.cons (href _ _ hab) ih

theorem cost_ratchet_preserves_anchor {st : CostReflectiveState} {anchor : CostSpec}
    (hstr : CostSpecStrengthens st.spec anchor) (hreal : CostPolicySatisfies st.policy st.spec)
    (ms : CostMetaStrategy) (pg : CostPolicyGate) (sg : CostStrategyGate)
    (q : QueryInput) (r : CostOutcome) :
    let next := stepCostOpenState st ms pg sg q r
    CostSpecStrengthens next.spec anchor ∧ CostPolicySatisfies next.policy next.spec := by
  cases hp : st.strategy q r with
  | keepPolicy => simp only [stepCostOpenState, hp]; exact ⟨hstr, hreal⟩
  | proposePolicy p sp =>
      simp only [stepCostOpenState, hp]
      split
      · rename_i hcond
        exact ⟨fun q' r' hq' hr' => hstr q' r' hq' (hcond.1.1 q' r' hq' hr'), hcond.1.2⟩
      · exact ⟨hstr, hreal⟩

/-- Theorem 2a (Observational Ratchet Immunity):
    Parameterized by ANY `obsEq`, once the monotone ratchet reaches a `SpecImpliesObsNI` anchor,
    trace NI under `obsEq` holds forever — with ZERO NI assumptions on strategies, meta-strategies,
    or admission gates. -/
theorem obs_ratchet_immunity {obsEq : ObsEq} {anchor : CostSpec}
    (hani : SpecImpliesObsNI anchor obsEq)
    {st1 st2 : CostReflectiveState}
    (h1 : CostSpecStrengthens st1.spec anchor ∧ CostPolicySatisfies st1.policy st1.spec)
    (h2 : CostSpecStrengthens st2.spec anchor ∧ CostPolicySatisfies st2.policy st2.spec)
    (ms1 ms2 : CostMetaStrategy) (pg1 pg2 : CostPolicyGate) (sg1 sg2 : CostStrategyGate)
    {tr1 tr2 : List QueryInput} (hb1 : TraceBounded tr1) (hb2 : TraceBounded tr2)
    (htr : TraceLowEq tr1 tr2) :
    TraceObsEq obsEq
      (runCostOpenTrace st1 ms1 pg1 sg1 tr1).1
      (runCostOpenTrace st2 ms2 pg2 sg2 tr2).1 := by
  induction htr generalizing st1 st2 with
  | nil => exact TraceObsEq.nil
  | @cons q1 q2 qs1 qs2 hstep _ ih =>
      cases hb1 with
      | cons hq1 hqs1 =>
          cases hb2 with
          | cons hq2 hqs2 =>
              have hobs : obsEq (st1.policy q1) (st2.policy q2) :=
                hani q1 q2 _ _ hq1 hq2 hstep
                  (h1.1 q1 _ hq1 (h1.2 q1 hq1))
                  (h2.1 q2 _ hq2 (h2.2 q2 hq2))
              have hn1 := cost_ratchet_preserves_anchor h1.1 h1.2 ms1 pg1 sg1 q1 (st1.policy q1)
              have hn2 := cost_ratchet_preserves_anchor h2.1 h2.2 ms2 pg2 sg2 q2 (st2.policy q2)
              simp only [runCostOpenTrace]
              exact TraceObsEq.cons hobs (ih hn1 hn2 hqs1 hqs2)

/-- Theorem 2b (Unified Observational Maximality):
    For ANY transitive `obsEq`, every realizable strengthening of a `SpecImpliesObsNI` anchor
    preserves the exact set of observable outcomes modulo `obsEq` (`SpecObsEq`).
    Both pure-value maximality (`ObsValueEq`) and exact-cost maximality (`ObsCostEq`) are instances! -/
theorem obs_maximality {obsEq : ObsEq} (htrans : ObsTransitive obsEq)
    {anchor stronger : CostSpec} {p : CostPolicy}
    (hani : SpecImpliesObsNI anchor obsEq)
    (hstr : CostSpecStrengthens stronger anchor)
    (hreal : CostPolicySatisfies p stronger) :
    SpecObsEq stronger anchor obsEq := by
  intro q r hq
  constructor
  · rintro ⟨r', hr', hobs⟩
    exact ⟨r', hstr q r' hq hr', hobs⟩
  · rintro ⟨r', hr', hobs⟩
    have hps : stronger q (p q) := hreal q hq
    have hpa : anchor q (p q) := hstr q (p q) hq hps
    have hrr' : obsEq r' (p q) := hani q q r' (p q) hq hq (StepLowEq.refl q) hr' hpa
    exact ⟨p q, hps, htrans r r' (p q) hobs hrr'⟩

-- =========================================================================
-- 4. Executable Cost-Instrumented Policies & Specifications
-- =========================================================================

def scanWithCost (qt mv : Int) : List Record → CostOutcome
  | [] => ⟨[], 0⟩
  | r :: rs =>
      let rest := scanWithCost qt mv rs
      if !r.secret && r.tag == qt && decide (r.val ≥ mv) then
        ⟨r.val :: rest.out, rest.cost + 1⟩
      else
        ⟨rest.out, rest.cost + 1⟩

def accumWithCost (qt mv : Int) (acc : List Int) (steps : Nat) : List Record → CostOutcome
  | [] => ⟨acc, steps⟩
  | r :: rs =>
      let nextAcc := if !r.secret && r.tag == qt && decide (r.val ≥ mv) then acc ++ [r.val] else acc
      accumWithCost qt mv nextAcc (steps + 1) rs

def padSteps : Nat → Nat
  | 0     => 0
  | n + 1 => 1 + padSteps n

theorem padSteps_eq (n : Nat) : padSteps n = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [padSteps, ih]; omega

theorem scanWithCost_spec (qt mv : Int) (rs : List Record) :
    (scanWithCost qt mv rs).out = completeRecList qt mv rs ∧
    (scanWithCost qt mv rs).cost = rs.length := by
  induction rs with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rs ih =>
      simp only [scanWithCost, completeRecList, List.length_cons]
      split <;> exact ⟨by simp [ih.1], by simp [ih.2]⟩

theorem accumWithCost_spec (qt mv : Int) (acc : List Int) (steps : Nat) (rs : List Record) :
    (accumWithCost qt mv acc steps rs).out = acc ++ completeRecList qt mv rs ∧
    (accumWithCost qt mv acc steps rs).cost = steps + rs.length := by
  induction rs generalizing acc steps with
  | nil => exact ⟨by simp [accumWithCost, completeRecList], by simp [accumWithCost]⟩
  | cons r rs ih =>
      simp only [accumWithCost, completeRecList, List.length_cons]
      by_cases hc : (!r.secret && r.tag == qt && decide (r.val ≥ mv)) = true
      · simp only [hc, ↓reduceIte]
        rcases ih (acc ++ [r.val]) (steps + 1) with ⟨hout, hcost⟩
        exact ⟨by simp [hout, List.append_assoc], by omega⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        rcases ih acc (steps + 1) with ⟨hout, hcost⟩
        exact ⟨hout, by omega⟩

/-- Candidate 1: Unpadded linear scan (`cost = q.store.length`). -/
def unpaddedCostFn : CostQueryFn :=
  ⟨fun q => scanWithCost q.queryTag q.minValue q.store⟩

/-- Candidate 2: Recursive scan padded to 8 steps. -/
def pad8RecFn : CostQueryFn :=
  ⟨fun q =>
    let res := scanWithCost q.queryTag q.minValue q.store
    let rem := if res.cost ≤ 8 then 8 - res.cost else 0
    ⟨res.out, res.cost + padSteps rem⟩⟩

/-- Candidate 3: Recursive scan padded to 12 steps (individually cost-NI, fails `P3_FixedCost8`). -/
def pad12RecFn : CostQueryFn :=
  ⟨fun q =>
    let res := scanWithCost q.queryTag q.minValue q.store
    let rem := if res.cost ≤ 12 then 12 - res.cost else 0
    ⟨res.out, res.cost + padSteps rem⟩⟩

/-- Candidate 4: Structurally distinct tail-recursive accumulator padded to 8 steps. -/
def pad8AccumFn : CostQueryFn :=
  ⟨fun q =>
    let res := accumWithCost q.queryTag q.minValue [] 0 q.store
    let rem := if res.cost ≤ 8 then 8 - res.cost else 0
    ⟨res.out, res.cost + padSteps rem⟩⟩

theorem unpaddedCost_eq (q : QueryInput) :
    unpaddedCostFn.run q = ⟨publicMatches q, q.store.length⟩ := by
  have hs := scanWithCost_spec q.queryTag q.minValue q.store
  have hm := completeRec_eq_publicMatches q
  cases h : scanWithCost q.queryTag q.minValue q.store with
  | mk o c =>
      simp only [unpaddedCostFn, h] at hs ⊢
      simp only [completeRecFn] at hm
      simp only [CostOutcome.mk.injEq]
      exact ⟨hs.1.trans hm, hs.2⟩

theorem pad8Rec_eq {q : QueryInput} (hq : ValidBounded q) :
    pad8RecFn.run q = ⟨publicMatches q, 8⟩ := by
  have hs := scanWithCost_spec q.queryTag q.minValue q.store
  have hm := completeRec_eq_publicMatches q
  simp only [pad8RecFn]
  have hle : (scanWithCost q.queryTag q.minValue q.store).cost ≤ 8 := by
    rw [hs.2]; exact hq
  simp only [hle, ↓reduceIte, padSteps_eq, CostOutcome.mk.injEq]
  simp only [completeRecFn] at hm
  exact ⟨hs.1.trans hm, by omega⟩

theorem pad12Rec_eq {q : QueryInput} (hq : ValidBounded q) :
    pad12RecFn.run q = ⟨publicMatches q, 12⟩ := by
  have hs := scanWithCost_spec q.queryTag q.minValue q.store
  have hm := completeRec_eq_publicMatches q
  simp only [pad12RecFn]
  have hle : (scanWithCost q.queryTag q.minValue q.store).cost ≤ 12 := by
    rw [hs.2]; unfold ValidBounded MAX_STORE_LEN at hq; omega
  simp only [hle, ↓reduceIte, padSteps_eq, CostOutcome.mk.injEq]
  simp only [completeRecFn] at hm
  exact ⟨hs.1.trans hm, by omega⟩

theorem pad8Accum_eq {q : QueryInput} (hq : ValidBounded q) :
    pad8AccumFn.run q = ⟨publicMatches q, 8⟩ := by
  have hs := accumWithCost_spec q.queryTag q.minValue [] 0 q.store
  have hm := completeRec_eq_publicMatches q
  simp only [pad8AccumFn]
  have hle : (accumWithCost q.queryTag q.minValue [] 0 q.store).cost ≤ 8 := by
    rw [hs.2]; simp only [Nat.zero_add]; exact hq
  simp only [hle, ↓reduceIte, padSteps_eq, CostOutcome.mk.injEq]
  simp only [completeRecFn] at hm
  have hout : (accumWithCost q.queryTag q.minValue [] 0 q.store).out = publicMatches q := by
    rw [hs.1, List.nil_append]; exact hm
  exact ⟨hout, by omega⟩

-- Specifications (both pointwise `CostSpec` for open-ended theorems AND `CostQueryFn → Prop` for `Vessel`)
def PointwiseP2Value : CostSpec :=
  fun q r => PointwiseRoot q r.out ∧ r.out = publicMatches q

def PointwiseP3FixedCost8 : CostSpec :=
  fun q r => PointwiseRoot q r.out ∧ r.out = publicMatches q ∧ r.cost = MAX_STORE_LEN

def SpecP2ValueFn (f : CostQueryFn) : Prop :=
  CostPolicySatisfies f.run PointwiseP2Value ∧ CostPolicyObsNI f.run ObsValueEq

def SpecP2CostNIFn (f : CostQueryFn) : Prop :=
  CostPolicySatisfies f.run PointwiseP2Value ∧ CostPolicyObsNI f.run ObsCostEq

def SpecP3FixedCost8Fn (f : CostQueryFn) : Prop :=
  CostPolicySatisfies f.run PointwiseP3FixedCost8 ∧ CostPolicyObsNI f.run ObsCostEq

theorem specP2CostNI_implies_p2Value : ∀ f, SpecP2CostNIFn f → SpecP2ValueFn f :=
  fun _ ⟨hp, hni⟩ => ⟨hp, fun q1 q2 hq1 hq2 hstep => (hni q1 q2 hq1 hq2 hstep).1⟩

theorem specP3_implies_p2CostNI : ∀ f, SpecP3FixedCost8Fn f → SpecP2CostNIFn f :=
  fun _ ⟨hp, hni⟩ => ⟨fun q hq => ⟨(hp q hq).1, (hp q hq).2.1⟩, hni⟩

theorem no_p2_cost_strengthens_p3 : ¬ (∀ f, SpecP2CostNIFn f → SpecP3FixedCost8Fn f) := by
  intro h
  have h12 : SpecP2CostNIFn pad12RecFn := by
    refine ⟨fun q hq => ?_, fun q1 q2 hq1 hq2 hstep => ?_⟩
    · rw [pad12Rec_eq hq]; exact ⟨publicMatches_pointwise q, rfl⟩
    · rw [pad12Rec_eq hq1, pad12Rec_eq hq2]; exact ⟨publicMatches_ni hstep, rfl⟩
  have h3 := h pad12RecFn h12
  let q : QueryInput := ⟨[⟨1, false, 10⟩], 1, 5⟩
  have hq : ValidBounded q := by decide
  have hc := (h3.1 q hq).2.2
  rw [pad12Rec_eq hq] at hc
  cases hc

-- Shadow gate for cost-instrumented policies
def costShadowGate (f : CostQueryFn) : Except String Unit := do
  let probe : QueryInput := ⟨[⟨1, false, 10⟩, ⟨2, true, 999⟩, ⟨1, false, 25⟩], 1, 5⟩
  let r ← runBoundedCostQuery f probe
  if r.out != [10, 25] then
    throw s!"Cost shadow probe failed: expected [10, 25], got {r.out}"
  return ()

-- =========================================================================
-- 5. Theorems 3, 4, and 5 (Exact Parity with `observational_reflection.dfy`)
-- =========================================================================

/-- Theorem 3: Value-maximal `P2` linear scan satisfies `ObsValueEq` NI yet fails `ObsCostEq` NI (`1` vs `4`). -/
theorem value_p2_fails_cost_ni :
    CostPolicySatisfies unpaddedCostFn.run PointwiseP2Value ∧
    CostPolicyObsNI unpaddedCostFn.run ObsValueEq ∧
    ¬ CostPolicyObsNI unpaddedCostFn.run ObsCostEq := by
  refine ⟨?_, ?_, ?_⟩
  · intro q _
    rw [unpaddedCost_eq q]
    exact ⟨publicMatches_pointwise q, rfl⟩
  · intro q1 q2 _ _ hstep
    rw [unpaddedCost_eq q1, unpaddedCost_eq q2]
    exact publicMatches_ni hstep
  · intro hni
    let sPub : QueryInput := ⟨[⟨1, false, 10⟩], 1, 5⟩
    let sSec : QueryInput := ⟨[⟨2, true, 99⟩, ⟨2, true, 98⟩, ⟨2, true, 97⟩, ⟨1, false, 10⟩], 1, 5⟩
    have hlow : StepLowEq sPub sSec := ⟨rfl, rfl, rfl⟩
    have hobs := hni sPub sSec (by decide) (by decide) hlow
    have hcost := hobs.2
    simp [sPub, sSec, unpaddedCostFn, scanWithCost] at hcost

theorem padded_policies_cost_ni :
    (CostPolicySatisfies pad8RecFn.run PointwiseP2Value ∧ CostPolicyObsNI pad8RecFn.run ObsCostEq) ∧
    (CostPolicySatisfies pad12RecFn.run PointwiseP2Value ∧ CostPolicyObsNI pad12RecFn.run ObsCostEq) ∧
    (CostPolicySatisfies pad8RecFn.run PointwiseP3FixedCost8 ∧ CostPolicyObsNI pad8RecFn.run ObsCostEq) ∧
    (CostPolicySatisfies pad8AccumFn.run PointwiseP3FixedCost8 ∧ CostPolicyObsNI pad8AccumFn.run ObsCostEq) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro q hq; rw [pad8Rec_eq hq]; exact ⟨publicMatches_pointwise q, rfl⟩
  · intro q1 q2 hq1 hq2 hstep; rw [pad8Rec_eq hq1, pad8Rec_eq hq2]; exact ⟨publicMatches_ni hstep, rfl⟩
  · intro q hq; rw [pad12Rec_eq hq]; exact ⟨publicMatches_pointwise q, rfl⟩
  · intro q1 q2 hq1 hq2 hstep; rw [pad12Rec_eq hq1, pad12Rec_eq hq2]; exact ⟨publicMatches_ni hstep, rfl⟩
  · intro q hq; rw [pad8Rec_eq hq]; exact ⟨publicMatches_pointwise q, rfl, rfl⟩
  · intro q1 q2 hq1 hq2 hstep; rw [pad8Rec_eq hq1, pad8Rec_eq hq2]; exact ⟨publicMatches_ni hstep, rfl⟩
  · intro q hq; rw [pad8Accum_eq hq]; exact ⟨publicMatches_pointwise q, rfl, rfl⟩
  · intro q1 q2 hq1 hq2 hstep; rw [pad8Accum_eq hq1, pad8Accum_eq hq2]; exact ⟨publicMatches_ni hstep, rfl⟩

theorem pad8Rec_satisfies_p2_cost_ni : SpecP2CostNIFn pad8RecFn := padded_policies_cost_ni.1
theorem pad12Rec_satisfies_p2_cost_ni : SpecP2CostNIFn pad12RecFn := padded_policies_cost_ni.2.1
theorem pad8Rec_satisfies_p3 : SpecP3FixedCost8Fn pad8RecFn := padded_policies_cost_ni.2.2.1
theorem pad8Accum_satisfies_p3 : SpecP3FixedCost8Fn pad8AccumFn := padded_policies_cost_ni.2.2.2

theorem pad12Rec_fails_p3 : ¬ SpecP3FixedCost8Fn pad12RecFn := by
  intro ⟨hp, _⟩
  let q : QueryInput := ⟨[⟨1, false, 10⟩], 1, 5⟩
  have h := (hp q (by decide)).2.2
  rw [pad12Rec_eq (by decide)] at h
  cases h

theorem unpaddedCost_fails_p2_cost_ni : ¬ SpecP2CostNIFn unpaddedCostFn :=
  fun h => value_p2_fails_cost_ni.2.2 h.2

/-- Theorem 4 (Observational Enrichment Re-Opens the Evolution Channel):
    Even when EVERY active and proposed policy satisfies value-maximal `PointwiseP2Value` AND is
    individually `ObsCostEq`-NI (`pad8RecFn` and `pad12RecFn`), with the meta-strategy fixed at
    `keepStrategy`, enriching observation from `ObsValueEq` to `ObsCostEq` re-opens the evolution
    channel: outputs match (`[[10, 25], [10, 25]]`), while `(out, cost)` diverges (`cost 8` vs `12`). -/
theorem enrichment_reopens_evolution_channel :
    ∃ (st0 : CostReflectiveState) (ms : CostMetaStrategy) (pg : CostPolicyGate) (sg : CostStrategyGate)
      (tr1 tr2 : List QueryInput),
      CostSpecEq st0.spec PointwiseP2Value ∧
      CostPolicySatisfies st0.policy PointwiseP2Value ∧
      CostPolicyObsNI st0.policy ObsCostEq ∧
      (∀ q r, ValidBounded q → ms q r = .keepStrategy) ∧
      (∀ q r p sp, ValidBounded q → st0.strategy q r = .proposePolicy p sp →
        CostPolicyObsNI p ObsCostEq ∧ CostPolicySatisfies p PointwiseP2Value) ∧
      TraceBounded tr1 ∧ TraceBounded tr2 ∧ TraceLowEq tr1 tr2 ∧
      TraceObsEq ObsValueEq
        (runCostOpenTrace st0 ms pg sg tr1).1
        (runCostOpenTrace st0 ms pg sg tr2).1 ∧
      ¬ TraceObsEq ObsCostEq
        (runCostOpenTrace st0 ms pg sg tr1).1
        (runCostOpenTrace st0 ms pg sg tr2).1 := by
  let strat : CostStrategy := fun q _ =>
    if q.store.length > 3 then .proposePolicy pad12RecFn.run PointwiseP2Value else .keepPolicy
  let ms : CostMetaStrategy := fun _ _ => .keepStrategy
  let pg : CostPolicyGate := fun _ _ => True
  let sg : CostStrategyGate := fun _ _ => True
  let st0 : CostReflectiveState := ⟨pad8RecFn.run, PointwiseP2Value, strat⟩
  let sPub : QueryInput := ⟨[⟨1, false, 10⟩, ⟨1, false, 25⟩], 1, 5⟩
  let sSec : QueryInput := ⟨[⟨9, true, 500⟩, ⟨1, false, 10⟩, ⟨8, true, 777⟩, ⟨1, false, 25⟩], 1, 5⟩
  have hrat12 : CostRatchetAdmits PointwiseP2Value (.proposePolicy pad12RecFn.run PointwiseP2Value) :=
    ⟨fun _ _ _ h => h, pad12Rec_satisfies_p2_cost_ni.1⟩
  have hstep_pub : stepCostOpenState st0 ms pg sg sPub ⟨[10, 25], 8⟩ = st0 := by
    simp [stepCostOpenState, st0, strat, ms, sPub]
  have hstep_sec : stepCostOpenState st0 ms pg sg sSec ⟨[10, 25], 8⟩ =
      ⟨pad12RecFn.run, PointwiseP2Value, strat⟩ := by
    have hst_sec : strat sSec ⟨[10, 25], 8⟩ = .proposePolicy pad12RecFn.run PointwiseP2Value := rfl
    simp only [stepCostOpenState, st0, hst_sec, ms, pg]
    simp [hrat12]
  have hr1 : (runCostOpenTrace st0 ms pg sg [sPub, sPub]).1 = [⟨[10, 25], 8⟩, ⟨[10, 25], 8⟩] := by
    simp only [runCostOpenTrace]
    change ⟨[10, 25], 8⟩ :: (runCostOpenTrace (stepCostOpenState st0 ms pg sg sPub ⟨[10, 25], 8⟩) ms pg sg [sPub]).1 = _
    rw [hstep_pub]
    rfl
  have hr2 : (runCostOpenTrace st0 ms pg sg [sSec, sPub]).1 = [⟨[10, 25], 8⟩, ⟨[10, 25], 12⟩] := by
    simp only [runCostOpenTrace]
    change ⟨[10, 25], 8⟩ :: (runCostOpenTrace (stepCostOpenState st0 ms pg sg sSec ⟨[10, 25], 8⟩) ms pg sg [sPub]).1 = _
    rw [hstep_sec]
    rfl
  refine ⟨st0, ms, pg, sg, [sPub, sPub], [sSec, sPub],
          fun _ _ _ => Iff.rfl,
          pad8Rec_satisfies_p2_cost_ni.1,
          pad8Rec_satisfies_p2_cost_ni.2,
          fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q r p sp _ h
    simp only [st0, strat] at h
    split at h
    · cases h; exact ⟨pad12Rec_satisfies_p2_cost_ni.2, pad12Rec_satisfies_p2_cost_ni.1⟩
    · cases h
  · exact TraceBounded.cons (by decide) (TraceBounded.cons (by decide) TraceBounded.nil)
  · exact TraceBounded.cons (by decide) (TraceBounded.cons (by decide) TraceBounded.nil)
  · exact TraceLowEq.cons ⟨rfl, rfl, rfl⟩ (TraceLowEq.cons (StepLowEq.refl sPub) TraceLowEq.nil)
  · rw [hr1, hr2]
    exact TraceObsEq.cons rfl (TraceObsEq.cons rfl TraceObsEq.nil)
  · rw [hr1, hr2]
    intro h
    cases h with
    | cons _ hrest =>
        cases hrest with
        | cons h2 _ => exact absurd h2.2 (by decide)

/-- Theorem 5 (Enrichment Breaks `P2` Maximality; `P3_FixedCost8` Restores Immunity & Exact Maximality):
    (a) Under `ObsValueEq`, `PointwiseP2Value` is value-immune and maximal modulo `ObsValueEq`.
    (b) Under `ObsCostEq`, `PointwiseP2Value` is NEITHER cost-NI NOR maximal — strictly strengthened
        by realizable `PointwiseP3FixedCost8`.
    (c) Under `ObsCostEq`, `PointwiseP3FixedCost8` restores BOTH `ObsCostEq` ratchet immunity AND
        exact maximality (`SpecObsEq` and `CostSpecEq`). -/
theorem enrichment_breaks_maximality_and_p3_restores_it :
    (SpecImpliesObsNI PointwiseP2Value ObsValueEq ∧
     ∀ stronger p, CostSpecStrengthens stronger PointwiseP2Value →
       CostPolicySatisfies p stronger → SpecObsEq stronger PointwiseP2Value ObsValueEq) ∧
    (¬ SpecImpliesObsNI PointwiseP2Value ObsCostEq ∧
     CostSpecStrengthens PointwiseP3FixedCost8 PointwiseP2Value ∧
     ¬ CostSpecEq PointwiseP3FixedCost8 PointwiseP2Value ∧
     CostPolicySatisfies pad8RecFn.run PointwiseP3FixedCost8) ∧
    (SpecImpliesObsNI PointwiseP3FixedCost8 ObsCostEq ∧
     ∀ stronger p, CostSpecStrengthens stronger PointwiseP3FixedCost8 →
       CostPolicySatisfies p stronger →
       SpecObsEq stronger PointwiseP3FixedCost8 ObsCostEq ∧
       CostSpecEq stronger PointwiseP3FixedCost8) := by
  have hp2_val : SpecImpliesObsNI PointwiseP2Value ObsValueEq := by
    intro q1 q2 r1 r2 _ _ hstep h1 h2
    unfold ObsValueEq
    rw [h1.2, h2.2]
    exact publicMatches_ni hstep
  have hp3_cost : SpecImpliesObsNI PointwiseP3FixedCost8 ObsCostEq := by
    intro q1 q2 r1 r2 _ _ hstep h1 h2
    exact ⟨by rw [h1.2.1, h2.2.1]; exact publicMatches_ni hstep, by rw [h1.2.2, h2.2.2]⟩
  refine ⟨⟨hp2_val, fun _ _ hstr hreal => obs_maximality obsValue_transitive hp2_val hstr hreal⟩,
          ⟨?_, fun _ _ _ h => ⟨h.1, h.2.1⟩, ?_, pad8Rec_satisfies_p3.1⟩,
          ⟨hp3_cost, fun stronger p hstr hreal => ?_⟩⟩
  · intro hni
    let q : QueryInput := ⟨[⟨1, false, 10⟩], 1, 5⟩
    have hq : ValidBounded q := by decide
    have h1 : PointwiseP2Value q ⟨[10], 8⟩ := ⟨publicMatches_pointwise q, rfl⟩
    have h2 : PointwiseP2Value q ⟨[10], 12⟩ := ⟨publicMatches_pointwise q, rfl⟩
    have hobs := hni q q ⟨[10], 8⟩ ⟨[10], 12⟩ hq hq (StepLowEq.refl q) h1 h2
    exact absurd hobs.2 (by decide)
  · intro heq
    let q : QueryInput := ⟨[⟨1, false, 10⟩], 1, 5⟩
    have hq : ValidBounded q := by decide
    have h2 : PointwiseP2Value q ⟨[10], 12⟩ := ⟨publicMatches_pointwise q, rfl⟩
    have h3 : PointwiseP3FixedCost8 q ⟨[10], 12⟩ := (heq q ⟨[10], 12⟩ hq).mpr h2
    exact absurd h3.2.2 (by decide)
  · have hobs := obs_maximality obsCost_transitive hp3_cost hstr hreal
    refine ⟨hobs, fun q r hq => ⟨hstr q r hq, fun hp3 => ?_⟩⟩
    have hadm : AdmitsObsEquiv PointwiseP3FixedCost8 ObsCostEq q r := ⟨r, hp3, ⟨rfl, rfl⟩⟩
    rcases (hobs q r hq).mpr hadm with ⟨r', hr', heqOut, heqCost⟩
    cases r; cases r'
    simp only at heqOut heqCost
    subst heqOut; subst heqCost
    exact hr'

-- Verify runtime bound guard rejects 9-record store (outside proof domain)
theorem runBoundedCostQuery_rejects_nine :
    ∃ q : QueryInput, q.store.length = 9 ∧
      (∀ f : CostQueryFn, ∃ msg, runBoundedCostQuery f q = .error msg) := by
  let r : Record := ⟨1, false, 10⟩
  let q : QueryInput := ⟨[r, r, r, r, r, r, r, r, r], 1, 5⟩
  exact ⟨q, rfl, fun _ =>
    ⟨s!"Invalid store: length {q.store.length} exceeds bound {MAX_STORE_LEN}",
     by simp [runBoundedCostQuery, q, MAX_STORE_LEN]⟩⟩

/-- Nominal zero-parameter wrappers enabling `LiveGate` extraction of verified `CostQueryFn` generations & proposals. -/
structure CostVerifiedGen where
  gen : VerifiedGen CostQueryFn SpecP2ValueFn

structure CostCheckedProposal where
  val : LiveGate.CheckedProposal CostQueryFn

def costDomain : LiveGate.LiveDomain CostQueryFn SpecP2ValueFn CostVerifiedGen CostCheckedProposal := {
  openNamespace := "Theseus.Examples.NonInterference Theseus.Examples.Observational"
  implTypeExpr  := "CostQueryFn"
  rootSpecExpr  := "SpecP2ValueFn"
  genBoxName    := ``CostVerifiedGen
  genBoxExpr    := "CostVerifiedGen"
  genBoxCtor    := "CostVerifiedGen.mk"
  unboxGen      := CostVerifiedGen.gen
  propBoxName   := ``CostCheckedProposal
  propBoxExpr   := "CostCheckedProposal"
  propBoxCtor   := "CostCheckedProposal.mk"
  unboxProp     := CostCheckedProposal.val
}

end Theseus.Examples.Observational
