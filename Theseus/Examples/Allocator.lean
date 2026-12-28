import Theseus.Core
import Theseus.LiveGate

namespace Theseus.Examples.Allocator

/-- Nominal function wrapper for safe `LiveGate` extraction (`evalConstCheck`). -/
structure AllocatorFn where
  run : List Nat → Nat → List Nat

def listSum : List Nat → Nat
  | []      => 0
  | x :: xs => x + listSum xs

def listMinPos : List Nat → Nat
  | []      => 0
  | [x]     => x
  | x :: xs => min x (listMinPos xs)

/-- Pointwise `≤` on equal-length lists (implies `a.length = b.length` and `listSum a ≤ listSum b`). -/
def PointwiseLe : List Nat → List Nat → Prop
  | [], []           => True
  | a :: as, b :: bs => a ≤ b ∧ PointwiseLe as bs
  | _, _             => False

theorem PointwiseLe.refl : ∀ xs, PointwiseLe xs xs
  | []      => trivial
  | _ :: xs => ⟨Nat.le_refl _, PointwiseLe.refl xs⟩

theorem PointwiseLe.trans : ∀ {a b c}, PointwiseLe a b → PointwiseLe b c → PointwiseLe a c
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h1, t1⟩, ⟨h2, t2⟩ => ⟨Nat.le_trans h1 h2, PointwiseLe.trans t1 t2⟩

theorem PointwiseLe.length_eq : ∀ {a b}, PointwiseLe a b → a.length = b.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, t⟩ => congrArg Nat.succ (PointwiseLe.length_eq t)

theorem PointwiseLe.sum_le : ∀ {a b}, PointwiseLe a b → listSum a ≤ listSum b
  | [], [], _ => Nat.le_refl 0
  | _ :: _, _ :: _, ⟨h, t⟩ => Nat.add_le_add h (PointwiseLe.sum_le t)

/-- Immutable Root Obligation (`P0`): Boundedness, Budget Cap, and 2-Safety Resource Monotonicity. -/
def SpecP0 (f : AllocatorFn) : Prop :=
  (∀ req b, PointwiseLe (f.run req b) req ∧ listSum (f.run req b) ≤ b) ∧
  (∀ req b1 b2, b1 ≤ b2 → PointwiseLe (f.run req b1) (f.run req b2))

/-- Ratchet 1 (`P1`): `P0` + Work Conservation (zero wasted usable budget). -/
def SpecP1 (f : AllocatorFn) : Prop :=
  SpecP0 f ∧ ∀ req b, listSum (f.run req b) = min b (listSum req)

/-- Discrete Max-Min EF1 Fairness: if requester `i` is unsatisfied, no requester `j` gets more than `a[i] + 1`. -/
def MaxMinEF1 (req a : List Nat) : Prop :=
  ∀ i j, (hi : i < req.length) → (hj : j < a.length) →
    a[i]! < req[i]! → a[j]! ≤ a[i]! + 1

/-- Ratchet 2 (`P2`): `P1` + Max-Min EF1 Fairness. -/
def SpecP2 (f : AllocatorFn) : Prop :=
  SpecP1 f ∧ ∀ req b, MaxMinEF1 req (f.run req b)

theorem specP1_implies_p0 : ∀ f, SpecP1 f → SpecP0 f := fun _ h => h.1
theorem specP2_implies_p1 : ∀ f, SpecP2 f → SpecP1 f := fun _ h => h.1
theorem specP2_implies_p0 : ∀ f, SpecP2 f → SpecP0 f := fun _ h => h.1.1

-- =========================================================================
-- Empirical Fairness Shadow Gate (3 probes — mirrors examples/allocator/)
-- =========================================================================

def fairnessShadowGate (f : AllocatorFn) : Except String Unit := do
  let probes : List (String × List Nat × Nat × Nat) := [
    ("equal-3",  [10, 10, 10],     12, 2),
    ("equal-2",  [10, 10],         10, 4),
    ("equal-4",  [10, 10, 10, 10], 12, 2)
  ]
  for (label, req, b, minShare) in probes do
    let out := f.run req b
    if out.length != req.length then
      throw s!"Probe {label}: length mismatch"
    if listMinPos out < minShare then
      throw s!"Probe {label}: starvation (min={listMinPos out} < {minShare}, out={out})"
  return ()

-- =========================================================================
-- Candidate 1: Gen 0 Greedy (Pass P0 & P1, Fail shadowGate fairness & P2)
-- =========================================================================

def greedyRun : List Nat → Nat → List Nat
  | [], _      => []
  | r :: rs, b =>
      let g := min r b
      g :: greedyRun rs (b - g)

def greedyFn : AllocatorFn := ⟨greedyRun⟩

theorem greedy_bounds : ∀ req b, PointwiseLe (greedyRun req b) req ∧ listSum (greedyRun req b) ≤ b
  | [], _ => ⟨trivial, Nat.zero_le _⟩
  | r :: rs, b => by
      have ih := greedy_bounds rs (b - min r b)
      refine ⟨⟨Nat.min_le_left r b, ih.1⟩, ?_⟩
      simp only [greedyRun, listSum]
      have h1 : min r b ≤ b := Nat.min_le_right r b
      omega

theorem greedy_mono : ∀ req b1 b2, b1 ≤ b2 → PointwiseLe (greedyRun req b1) (greedyRun req b2)
  | [], _, _, _ => trivial
  | r :: rs, b1, b2, h => by
      simp only [greedyRun]
      refine ⟨by omega, greedy_mono rs (b1 - min r b1) (b2 - min r b2) (by omega)⟩

theorem greedy_work_conserving : ∀ req b, listSum (greedyRun req b) = min b (listSum req)
  | [], b => by simp [greedyRun, listSum]
  | r :: rs, b => by
      have ih := greedy_work_conserving rs (b - min r b)
      simp only [greedyRun, listSum]
      omega

theorem greedy_satisfies_p1 : SpecP1 greedyFn :=
  ⟨⟨greedy_bounds, greedy_mono⟩, greedy_work_conserving⟩

theorem greedy_fails_p2 : ¬ SpecP2 greedyFn := by
  intro h
  have hef := h.2 [10, 10, 10] 12 2 0 (by decide) (by decide) (by decide)
  simp [greedyFn, greedyRun] at hef

-- =========================================================================
-- Candidate 2: All-Zeros (Pass formal P0, Fail shadowGate & P1)
-- =========================================================================

def zerosRun (req : List Nat) (_ : Nat) : List Nat := req.map fun _ => 0
def zerosFn : AllocatorFn := ⟨zerosRun⟩

theorem zeros_satisfies_p0 : SpecP0 zerosFn := by
  refine ⟨fun req b => ?_, fun req _ _ _ => PointwiseLe.refl _⟩
  induction req with
  | nil => exact ⟨trivial, Nat.zero_le b⟩
  | cons r rs ih => exact ⟨⟨Nat.zero_le r, ih.1⟩, by simpa [zerosFn, zerosRun, listSum] using ih.2⟩

theorem zeros_fails_p1 : ¬ SpecP1 zerosFn := by
  intro h
  have hw := h.2 [10] 5
  simp [zerosFn, zerosRun, listSum] at hw

-- =========================================================================
-- Candidate 3: Non-Monotonic Hybrid (< 6 greedy, else equal-share)
--   Passes ALL 3 empirical shadowGate probes, yet FAILS P0 monotonicity!
-- =========================================================================

def equalShareRun (req : List Nat) (b : Nat) : List Nat :=
  let n := req.length
  if n == 0 then [] else req.map fun r => min r (b / n)

def hybridRun (req : List Nat) (b : Nat) : List Nat :=
  if b < 6 then greedyRun req b else equalShareRun req b

def hybridFn : AllocatorFn := ⟨hybridRun⟩

theorem hybrid_passes_shadow : fairnessShadowGate hybridFn = .ok () := rfl

theorem hybrid_violates_p0 : ¬ SpecP0 hybridFn := by
  intro h
  have hmono := h.2 [10, 10, 10] 5 6 (by decide)
  simp [hybridFn, hybridRun, greedyRun, equalShareRun, PointwiseLe] at hmono

-- =========================================================================
-- Candidate 4: Equal-Share (Pass P0 & shadowGate, Fail P1 work conservation)
-- =========================================================================

def equalShareFn : AllocatorFn := ⟨equalShareRun⟩

theorem equalShare_map_sum_le : ∀ (rs : List Nat) (s : Nat),
    listSum (rs.map fun r => min r s) ≤ rs.length * s
  | [], _ => by simp [listSum]
  | r :: rs, s => by
      have ih := equalShare_map_sum_le rs s
      simp only [List.map, listSum, List.length]
      have h1 : min r s ≤ s := Nat.min_le_right r s
      have h2 : (rs.length + 1) * s = s + rs.length * s := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega

theorem equalShare_map_bounded : ∀ (rs : List Nat) (s : Nat),
    PointwiseLe (rs.map fun r => min r s) rs
  | [], _ => trivial
  | r :: rs, s => ⟨Nat.min_le_left r s, equalShare_map_bounded rs s⟩

theorem equalShare_map_mono : ∀ (rs : List Nat) {s1 s2 : Nat},
    s1 ≤ s2 → PointwiseLe (rs.map fun r => min r s1) (rs.map fun r => min r s2)
  | [], _, _, _ => trivial
  | r :: rs, _, _, h => ⟨by dsimp; omega, equalShare_map_mono rs h⟩

theorem equalShare_satisfies_p0 : SpecP0 equalShareFn := by
  refine ⟨fun req b => ?_, fun req b1 b2 hb => ?_⟩
  · cases req with
    | nil => exact ⟨trivial, Nat.zero_le b⟩
    | cons r rs =>
        simp only [equalShareFn, equalShareRun, List.length_cons, beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte]
        refine ⟨equalShare_map_bounded (r :: rs) (b / (rs.length + 1)), ?_⟩
        have hs := equalShare_map_sum_le (r :: rs) (b / (rs.length + 1))
        have hdiv : (rs.length + 1) * (b / (rs.length + 1)) ≤ b := Nat.mul_div_le b (rs.length + 1)
        exact Nat.le_trans hs hdiv
  · cases req with
    | nil => trivial
    | cons r rs =>
        simp only [equalShareFn, equalShareRun, List.length_cons, beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte]
        exact equalShare_map_mono (r :: rs) (Nat.div_le_div_right hb)

theorem equalShare_passes_shadow : fairnessShadowGate equalShareFn = .ok () := rfl

theorem equalShare_wastes_budget : equalShareFn.run [1, 1, 10] 12 = [1, 1, 4] := by decide

theorem equalShare_fails_p1 : ¬ SpecP1 equalShareFn := by
  intro h
  have hw := h.2 [1, 1, 10] 12
  simp [equalShareFn, equalShareRun, listSum] at hw

-- =========================================================================
-- Candidate 5: Discrete Water-Filling (Identical across P1 and P2!)
--   Unit-by-unit allocation to the first unsaturated index with minimum current share.
-- =========================================================================

/-- Find the minimum current allocation among unsaturated indices (`a[i] < req[i]`), if any. -/
def minUnsat : List Nat → List Nat → Option Nat
  | [], [] => none
  | r :: rs, a :: as =>
      match minUnsat rs as with
      | none   => if a < r then some a else none
      | some m => if a < r then some (min a m) else some m
  | _, _ => none

/-- Increment the first unsaturated index whose allocation equals `target`. -/
def incFirstAt (target : Nat) : List Nat → List Nat → List Nat
  | [], [] => []
  | r :: rs, a :: as =>
      if a < r && a == target then (a + 1) :: as
      else a :: incFirstAt target rs as
  | _, as => as

def waterFillStep (req alloc : List Nat) : List Nat :=
  match minUnsat req alloc with
  | none   => alloc
  | some m => incFirstAt m req alloc

def waterFillIter (req : List Nat) : Nat → List Nat
  | 0     => req.map fun _ => 0
  | b + 1 => waterFillStep req (waterFillIter req b)

def waterFillFn : AllocatorFn := ⟨waterFillIter⟩

-- Helper lemmas for `minUnsat` and `incFirstAt`

theorem minUnsat_none_iff : ∀ {req a}, PointwiseLe a req →
    (minUnsat req a = none ↔ listSum a = listSum req)
  | [], [], _ => by simp [minUnsat, listSum]
  | r :: rs, a :: as, ⟨hle, htail⟩ => by
      have ih := minUnsat_none_iff htail
      have hsum := PointwiseLe.sum_le htail
      simp only [minUnsat, listSum]
      cases hm : minUnsat rs as with
      | none =>
          have heq : listSum as = listSum rs := ih.mp hm
          by_cases hlt : a < r
          · simp [hlt]; omega
          · simp [hlt]; omega
      | some m =>
          have hne : listSum as ≠ listSum rs := fun heq => by rw [ih.mpr heq] at hm; cases hm
          by_cases hlt : a < r <;> (simp [hlt]; omega)

theorem minUnsat_le : ∀ {req a m}, PointwiseLe a req → minUnsat req a = some m →
    ∀ i, i < req.length → a[i]! < req[i]! → m ≤ a[i]!
  | [], [], _, _, _, _, hi, _ => by simp at hi
  | r :: rs, a :: as, m, ⟨_, htail⟩, hm, i, hi, hlt => by
      simp only [minUnsat] at hm
      cases hmr : minUnsat rs as with
      | none =>
          rw [hmr] at hm
          by_cases h0 : a < r
          · simp only [h0, ↓reduceIte, Option.some.injEq] at hm
            cases i with
            | zero => simp [hm]
            | succ k =>
                have hnone := (minUnsat_none_iff htail).mp hmr
                -- If `as` sums to `rs` and `PointwiseLe as rs`, no tail index is `<`
                exfalso
                have : ∀ {xs ys}, PointwiseLe xs ys → listSum xs = listSum ys →
                    ∀ j, j < ys.length → ¬ (xs[j]! < ys[j]!) := by
                  intro xs ys hpw hsum
                  induction xs generalizing ys with
                  | nil => cases ys <;> simp [PointwiseLe] at hpw ⊢
                  | cons x xs' ihx =>
                      cases ys with
                      | nil => cases hpw
                      | cons y ys' =>
                          rcases hpw with ⟨hxy, hpw'⟩
                          have hsum' := PointwiseLe.sum_le hpw'
                          simp only [listSum] at hsum
                          intro j hj
                          cases j with
                          | zero => simp; omega
                          | succ j' => exact ihx hpw' (by omega) j' (Nat.lt_of_succ_lt_succ hj)
                exact this htail hnone k (Nat.lt_of_succ_lt_succ hi) hlt
          · simp [h0] at hm
      | some m' =>
          rw [hmr] at hm
          have ihr := minUnsat_le htail hmr
          by_cases h0 : a < r
          · simp only [h0, ↓reduceIte, Option.some.injEq] at hm
            cases i with
            | zero => simp [← hm, Nat.min_le_left]
            | succ k =>
                have hk := ihr k (Nat.lt_of_succ_lt_succ hi) hlt
                exact Nat.le_trans (by rw [← hm]; exact Nat.min_le_right a m') hk
          · simp only [h0, ↓reduceIte, Option.some.injEq] at hm
            cases i with
            | zero => simp at hlt; omega
            | succ k => rw [← hm]; exact ihr k (Nat.lt_of_succ_lt_succ hi) hlt

theorem minUnsat_exists : ∀ {req a m}, PointwiseLe a req → minUnsat req a = some m →
    ∃ i, i < req.length ∧ a[i]! < req[i]! ∧ a[i]! = m
  | [], [], _, _, hm => by simp [minUnsat] at hm
  | r :: rs, a :: as, m, ⟨_, htail⟩, hm => by
      simp only [minUnsat] at hm
      cases hmr : minUnsat rs as with
      | none =>
          rw [hmr] at hm
          by_cases h0 : a < r
          · simp only [h0, ↓reduceIte, Option.some.injEq] at hm
            exact ⟨0, Nat.succ_pos _, by simpa using h0, by simpa using hm⟩
          · simp [h0] at hm
      | some m' =>
          rw [hmr] at hm
          rcases minUnsat_exists htail hmr with ⟨k, hk, hlt, heq⟩
          by_cases h0 : a < r
          · simp only [h0, ↓reduceIte, Option.some.injEq] at hm
            by_cases hle : a ≤ m'
            · have : min a m' = a := Nat.min_eq_left hle
              rw [this] at hm
              exact ⟨0, Nat.succ_pos _, by simpa using h0, by simpa using hm⟩
            · have : min a m' = m' := Nat.min_eq_right (Nat.le_of_not_ge hle)
              rw [this] at hm
              exact ⟨k + 1, Nat.succ_lt_succ hk, hlt, by simpa [hm] using heq⟩
          · simp only [h0, ↓reduceIte, Option.some.injEq] at hm
            exact ⟨k + 1, Nat.succ_lt_succ hk, hlt, by simpa [hm] using heq⟩

theorem incFirstAt_props (m : Nat) : ∀ {req a}, PointwiseLe a req →
    PointwiseLe a (incFirstAt m req a) ∧
    PointwiseLe (incFirstAt m req a) req ∧
    ((∃ i, i < req.length ∧ a[i]! < req[i]! ∧ a[i]! = m) →
      listSum (incFirstAt m req a) = listSum a + 1) ∧
    (∀ j, j < a.length →
      (incFirstAt m req a)[j]! = a[j]! ∨ ((incFirstAt m req a)[j]! = a[j]! + 1 ∧ a[j]! = m))
  | [], [], _ => ⟨trivial, trivial, fun ⟨_, hi, _, _⟩ => by simp at hi, fun _ hj => by simp at hj⟩
  | r :: rs, a :: as, ⟨hle, htail⟩ => by
      rcases incFirstAt_props m htail with ⟨hge, hbd, hsum, hidx⟩
      simp only [incFirstAt]
      by_cases hhit : a < r ∧ a = m
      · have hcond : (decide (a < r) && (a == m)) = true := by
          rcases hhit with ⟨hlt, rfl⟩; simp [hlt]
        simp only [hcond, ↓reduceIte]
        refine ⟨⟨Nat.le_succ a, PointwiseLe.refl as⟩, ⟨hhit.1, htail⟩, fun _ => ?_, fun j hj => ?_⟩
        · simp [listSum]; omega
        · cases j with
          | zero => exact Or.inr ⟨rfl, hhit.2⟩
          | succ k => exact Or.inl rfl
      · have hcond : (decide (a < r) && (a == m)) = false := by
          cases h1 : decide (a < r) <;> cases h2 : (a == m) <;> simp_all
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨Nat.le_refl a, hge⟩, ⟨hle, hbd⟩, fun ⟨i, hi, hlt, heq⟩ => ?_, fun j hj => ?_⟩
        · cases i with
          | zero => exfalso; exact hhit ⟨hlt, heq⟩
          | succ k =>
              have hs := hsum ⟨k, Nat.lt_of_succ_lt_succ hi, hlt, heq⟩
              simp only [listSum]; omega
        · cases j with
          | zero => exact Or.inl rfl
          | succ k => exact hidx k (Nat.lt_of_succ_lt_succ hj)

theorem waterFillStep_props {req a : List Nat} (hpw : PointwiseLe a req) (hef : MaxMinEF1 req a) :
    PointwiseLe a (waterFillStep req a) ∧
    PointwiseLe (waterFillStep req a) req ∧
    listSum (waterFillStep req a) = min (listSum a + 1) (listSum req) ∧
    MaxMinEF1 req (waterFillStep req a) := by
  unfold waterFillStep
  cases hm : minUnsat req a with
  | none =>
      simp only
      have hfull := (minUnsat_none_iff hpw).mp hm
      refine ⟨PointwiseLe.refl a, hpw, ?_, hef⟩
      omega
  | some m =>
      simp only
      have hex := minUnsat_exists hpw hm
      have hmin := minUnsat_le hpw hm
      rcases incFirstAt_props m hpw with ⟨hge, hbd, hsum, hidx⟩
      have hinc := hsum hex
      have hlt_sum : listSum a < listSum req := by
        have hle_sum := PointwiseLe.sum_le hpw
        have hne : listSum a ≠ listSum req := fun heq => by
          rw [(minUnsat_none_iff hpw).mpr heq] at hm; cases hm
        omega
      refine ⟨hge, hbd, by omega, ?_⟩
      intro i j hi hj hlt'
      have hlen_a : a.length = req.length := PointwiseLe.length_eq hpw
      have hlen_a' : (incFirstAt m req a).length = req.length := PointwiseLe.length_eq hbd
      have hj_a : j < a.length := by omega
      have hi_a : i < a.length := by omega
      have hstep_i := hidx i hi_a
      have hstep_j := hidx j hj_a
      have hlt_a : a[i]! < req[i]! := by
        rcases hstep_i with heq | ⟨heq, _⟩ <;> omega
      have hm_le_i : m ≤ a[i]! := hmin i hi hlt_a
      have hef_ij : a[j]! ≤ a[i]! + 1 := hef i j hi hj_a hlt_a
      rcases hstep_j with hj_same | ⟨hj_inc, hj_eq_m⟩
      · rcases hstep_i with hi_same | ⟨hi_inc, _⟩ <;> omega
      · rcases hstep_i with hi_same | ⟨hi_inc, _⟩ <;> omega

theorem waterFill_inv (req : List Nat) : ∀ b,
    PointwiseLe (waterFillIter req b) req ∧
    listSum (waterFillIter req b) = min b (listSum req) ∧
    MaxMinEF1 req (waterFillIter req b)
  | 0 => by
      have hsum : listSum (req.map fun _ => 0) = 0 := by
        induction req with
        | nil => rfl
        | cons _ rs ih => simpa [listSum] using ih
      have hpw : PointwiseLe (req.map fun _ => 0) req := zeros_satisfies_p0.1 req 0 |>.1
      refine ⟨hpw, by simp [waterFillIter, hsum], ?_⟩
      intro i j hi hj _
      have hzero : ∀ (xs : List Nat) (k : Nat), (xs.map fun _ => 0)[k]! = 0 := by
        intro xs k
        induction xs generalizing k with
        | nil => simp
        | cons _ xs' ihx => cases k with | zero => simp | succ k' => exact ihx k'
      simp only [waterFillIter, hzero]
      omega
  | b + 1 => by
      rcases waterFill_inv req b with ⟨hpw, hsum, hef⟩
      rcases waterFillStep_props hpw hef with ⟨_, hbd, hsum', hef'⟩
      refine ⟨hbd, ?_, hef'⟩
      simp only [waterFillIter, hsum', hsum]
      omega

theorem waterFill_mono (req : List Nat) : ∀ b1 b2, b1 ≤ b2 →
    PointwiseLe (waterFillIter req b1) (waterFillIter req b2) := by
  intro b1 b2 hle
  induction b2 with
  | zero =>
      have : b1 = 0 := Nat.eq_zero_of_le_zero hle
      subst this; exact PointwiseLe.refl _
  | succ k ih =>
      by_cases heq : b1 = k + 1
      · subst heq; exact PointwiseLe.refl _
      · have hlt : b1 ≤ k := by omega
        rcases waterFill_inv req k with ⟨hpw, _, hef⟩
        rcases waterFillStep_props hpw hef with ⟨hstep, _, _, _⟩
        exact PointwiseLe.trans (ih hlt) hstep

/-- `waterFillFn` satisfies `P2` (and byte-identically satisfies `P1` and `P0`!). -/
theorem waterFill_satisfies_p2 : SpecP2 waterFillFn := by
  refine ⟨⟨⟨fun req b => ?_, waterFill_mono⟩, fun req b => (waterFill_inv req b).2.1⟩,
          fun req b => (waterFill_inv req b).2.2⟩
  rcases waterFill_inv req b with ⟨hpw, hsum, _⟩
  exact ⟨hpw, by simp only [waterFillFn]; omega⟩

theorem waterFill_satisfies_p1 : SpecP1 waterFillFn := specP2_implies_p1 waterFillFn waterFill_satisfies_p2
theorem waterFill_passes_shadow : fairnessShadowGate waterFillFn = .ok () := rfl

-- =========================================================================
-- Ratchet Demonstrations: P0 -> P1 -> P2, Anti-Downgrade, & Host Rollback
-- =========================================================================

def gen0Greedy : VerifiedGen AllocatorFn SpecP0 := {
  genId           := 0
  name            := "alloc-greedy"
  specName        := "P0:root"
  specExpr        := "SpecP0"
  spec            := SpecP0
  impl            := greedyFn
  strengthensRoot := fun _ h => h
  realizes        := specP1_implies_p0 greedyFn greedy_satisfies_p1
}

def propEqualShareP0 : RatchetProposal AllocatorFn SpecP0 := {
  name            := "alloc-equal-share"
  specName        := "P0:root"
  specExpr        := "SpecP0"
  nextSpec        := SpecP0
  impl            := equalShareFn
  strengthensPrev := fun _ h => h
  realizes        := equalShare_satisfies_p0
}

def propWaterFillP1 : RatchetProposal AllocatorFn SpecP0 := {
  name            := "alloc-water-fill"
  specName        := "P1:work-conserving"
  specExpr        := "SpecP1"
  nextSpec        := SpecP1
  impl            := waterFillFn
  strengthensPrev := specP1_implies_p0
  realizes        := waterFill_satisfies_p1
}

/-- Byte-identical implementation (`waterFillFn`) tightening ONLY the future contract `P1 -> P2`! -/
def propWaterFillP2 : RatchetProposal AllocatorFn SpecP1 := {
  name            := "alloc-water-fill"
  specName        := "P2:work-conserving+maxmin-ef1"
  specExpr        := "SpecP2"
  nextSpec        := SpecP2
  impl            := waterFillFn
  strengthensPrev := specP2_implies_p1
  realizes        := waterFill_satisfies_p2
}

/-- Anti-downgrade proof: no valid `P2 -> P1` strengthening exists (`greedy` satisfies `P1`, not `P2`). -/
theorem no_p1_strengthens_p2 : ¬ (∀ f, SpecP1 f → SpecP2 f) :=
  fun h => greedy_fails_p2 (h greedyFn greedy_satisfies_p1)

/-- Nominal zero-parameter wrappers enabling `LiveGate` extraction of verified `AllocatorFn` generations & proposals. -/
structure AllocVerifiedGen where
  gen : VerifiedGen AllocatorFn SpecP0

structure AllocCheckedProposal where
  val : LiveGate.CheckedProposal AllocatorFn

def allocDomain : LiveGate.LiveDomain AllocatorFn SpecP0 AllocVerifiedGen AllocCheckedProposal := {
  openNamespace := "Theseus.Examples.Allocator"
  implTypeExpr  := "AllocatorFn"
  rootSpecExpr  := "SpecP0"
  genBoxName    := ``AllocVerifiedGen
  genBoxExpr    := "AllocVerifiedGen"
  genBoxCtor    := "AllocVerifiedGen.mk"
  unboxGen      := AllocVerifiedGen.gen
  propBoxName   := ``AllocCheckedProposal
  propBoxExpr   := "AllocCheckedProposal"
  propBoxCtor   := "AllocCheckedProposal.mk"
  unboxProp     := AllocCheckedProposal.val
}

end Theseus.Examples.Allocator
