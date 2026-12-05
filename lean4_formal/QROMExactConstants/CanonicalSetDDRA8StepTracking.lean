/-
CanonicalSetDDRA8StepTracking.lean
Round 19 (Module 32a) — Exact 8-Step Rescaled 3-Sector Evolution, Closed-Form Radical Trace,
and Weighted-L1 `O(1/R)` Tracking Bound for our 2-Pythagorean-Angle `T = 8` Canonical-Set DDRA.

Proved exclusively in pure standard axioms (`[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `Lean.ofReduceBool`, zero `native_decide`, zero `maxHeartbeats`).

Highlights:
  - Uses ONLY TWO tiny Pythagorean rotations across all 8 queries:
      `t = 3`: `(3/5, -4/5)` (3-4-5 triangle!)
      `t = 4`: `(-21/29, -20/29)` (20-21-29 triangle!)
    Every other coin is a pure signed swap (`0, ±1`), with ZERO idle port!
  - Exact closed-form final amplitude:
      `(idealState 8).s2 4 2 = (32 + 12 √2 + 137 √6) / 29 ≥ 13259 / 1000`,
    giving `(13.259)^2 / 1024 = 0.171700... > 20/117 = 0.170940... > 17/100 > 1/6`!
  - Exact weighted-L1 `(16, 4, 1)` tracking proves for ALL `R ≥ 100`:
      `13259 / 1000 - 6000000 / R ≤ (exactState R 8).s2 4 2`!
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace QROMExactConstants.CanonicalSetDDRA8StepTracking

open BigOperators Real

/-! ### Part 1: Rescaled 3-Sector State (`(1, √R, R)` Normalization) & Exact Step Operator -/

/-- Rescaled 3-sector symmetric state on subset sizes `r ∈ Fin 9` (`0..8`):
    - `s0 r`: `[F_out, √R · F_pair, R_out]` (sector `k = 0`)
    - `s1 r`: `[√R · F_out, R · F_mate, √R · R_out, √R · R_pair]` (sector `k = 1`)
    - `s2 r`: `[R · F_out, R · R_out, R · R_pair]` (sector `k = 2`) -/
@[ext]
structure SymState where
  s0 : Fin 9 → Fin 3 → ℝ
  s1 : Fin 9 → Fin 4 → ℝ
  s2 : Fin 9 → Fin 3 → ℝ

def SymState.zero : SymState :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩

def SymState.sub (x y : SymState) : SymState :=
  ⟨fun r p => x.s0 r p - y.s0 r p,
   fun r p => x.s1 r p - y.s1 r p,
   fun r p => x.s2 r p - y.s2 r p⟩

/-- Clean coin `(cc t, sc t)` at query `t`: pure signed swaps (`0, ±1`)! -/
def cleanCos (t : Nat) : ℝ :=
  if t = 1 ∨ t = 2 ∨ t = 3 then 0 else 1

def cleanSin (t : Nat) : ℝ :=
  if t = 1 ∨ t = 3 then 1 else if t = 2 then -1 else 0

lemma clean_cs_cases (t : Nat) :
    (cleanCos t = 1 ∧ cleanSin t = 0) ∨
    (cleanCos t = 0 ∧ cleanSin t = 1) ∨
    (cleanCos t = 0 ∧ cleanSin t = -1) := by
  unfold cleanCos cleanSin
  by_cases h1 : t = 1
  · subst h1; right; left; norm_num
  · by_cases h2 : t = 2
    · subst h2; right; right; norm_num
    · by_cases h3 : t = 3
      · subst h3; right; left; norm_num
      · left; simp [h1, h2, h3]

/-- Exact finite-`R` rescaled coin step on sector `k = 0`, size `r`. -/
noncomputable def coinK0Exact (R : ℝ) (t r : Nat) (a b d : ℝ) : ℝ × ℝ × ℝ :=
  let u0 := Real.sqrt ((R - 2 - (r : ℝ)) / (R - (r : ℝ)))
  let u1s := Real.sqrt (2 * R / (R - (r : ℝ)))
  let cF := u0 * a + (u1s / R) * b
  let cFp_s := -u1s * a + u0 * b
  let cc := if r = 0 then (1 : ℝ) else cleanCos t
  let sc := if r = 0 then (0 : ℝ) else cleanSin t
  let cFn := cc * cF - sc * d
  let dn := sc * cF + cc * d
  let cFpn_s := -cFp_s
  (u0 * cFn - (u1s / R) * cFpn_s, u1s * cFn + u0 * cFpn_s, dn)

/-- Ideal `R → ∞` rescaled coin step on sector `k = 0`, size `r`. -/
noncomputable def coinK0Ideal (t r : Nat) (a b d : ℝ) : ℝ × ℝ × ℝ :=
  let cc := if r = 0 then (1 : ℝ) else cleanCos t
  let sc := if r = 0 then (0 : ℝ) else cleanSin t
  let an := cc * a - sc * d
  let dn := sc * a + cc * d
  (an, Real.sqrt 2 * (an + a) - b, dn)

/-- Exact finite-`R` rescaled coin step on sector `k = 1`, size `r ≥ 1`. -/
noncomputable def coinK1Exact (R : ℝ) (t r : Nat) (a b d0 d1 : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  if r = 0 then (0, 0, 0, 0) else
  let u0 := Real.sqrt ((R - 1 - (r : ℝ)) / (R - (r : ℝ)))
  let u1s := Real.sqrt (R / (R - (r : ℝ)))
  let w0 := Real.sqrt (((r : ℝ) - 1) / (r : ℝ))
  let w1 := Real.sqrt (1 / (r : ℝ))
  let cF := u0 * a + (u1s / R) * b
  let cFp_s := -u1s * a + u0 * b
  let cR := w0 * d0 + w1 * d1
  let cRp := -w1 * d0 + w0 * d1
  let cc := cleanCos t
  let sc := cleanSin t
  let cFn := cc * cF - sc * cR
  let cRn := sc * cF + cc * cR
  let cFpn_s := -cFp_s
  (u0 * cFn - (u1s / R) * cFpn_s,
   u1s * cFn + u0 * cFpn_s,
   w0 * cRn - w1 * cRp,
   w1 * cRn + w0 * cRp)

/-- Ideal `R → ∞` rescaled coin step on sector `k = 1`, size `r ≥ 1`. -/
noncomputable def coinK1Ideal (t r : Nat) (a b d0 d1 : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  if r = 0 then (0, 0, 0, 0) else
  let w0 := Real.sqrt (((r : ℝ) - 1) / (r : ℝ))
  let w1 := Real.sqrt (1 / (r : ℝ))
  let cR := w0 * d0 + w1 * d1
  let cRp := -w1 * d0 + w0 * d1
  let cc := cleanCos t
  let sc := cleanSin t
  let an := cc * a - sc * cR
  let cRn := sc * a + cc * cR
  (an, (an + a) - b, w0 * cRn - w1 * cRp, w1 * cRn + w0 * cRp)

/-- Exact marked coin step on sector `k = 2`, size `r ≥ 2` (INDEPENDENT of `R`!).
    Uses ONLY `(3/5, -4/5)` at `t = 3` and `(-21/29, -20/29)` at `t = 4`! -/
noncomputable def coinK2 (t r : Nat) (ff r1 r2 : ℝ) : ℝ × ℝ × ℝ :=
  if r < 2 then (0, 0, 0)
  else if t = 2 then (r2, r1, -ff)
  else if t = 3 ∧ 3 ≤ r then
    let r1' := (3 / 5 : ℝ) * r1 + (4 / 5 : ℝ) * r2
    let r2' := -(4 / 5 : ℝ) * r1 + (3 / 5 : ℝ) * r2
    (-r1', ff, r2')
  else if t = 4 ∧ 3 ≤ r then
    (ff, -(21 / 29 : ℝ) * r1 + (20 / 29 : ℝ) * r2, -(20 / 29 : ℝ) * r1 - (21 / 29 : ℝ) * r2)
  else if t = 6 then (ff, r1, -r2)
  else (ff, r1, r2)

/-- Exact XOR toggle permutation on `SymState` (purely rearranges amplitudes across `r ± 1`,
    zeroing out impossible ports and boundary `r = 8 -> 9`). -/
def toggleSym (y : SymState) : SymState where
  s0 r p := match p with
    | ⟨0, _⟩ => if h : r.val + 1 < 9 then y.s0 ⟨r.val + 1, h⟩ 2 else 0
    | ⟨1, _⟩ => if h : r.val + 1 < 9 then y.s1 ⟨r.val + 1, h⟩ 3 else 0
    | ⟨2, _⟩ => if h : 0 < r.val then y.s0 ⟨r.val - 1, by omega⟩ 0 else 0
  s1 r p := match p with
    | ⟨0, _⟩ => if h : r.val + 1 < 9 ∧ 1 ≤ r.val then y.s1 ⟨r.val + 1, h.1⟩ 2 else 0
    | ⟨1, _⟩ => if h : r.val + 1 < 9 ∧ 1 ≤ r.val then y.s2 ⟨r.val + 1, h.1⟩ 2 else 0
    | ⟨2, _⟩ => if h : 2 ≤ r.val then y.s1 ⟨r.val - 1, by omega⟩ 0 else 0
    | ⟨3, _⟩ => if h : 1 ≤ r.val then y.s0 ⟨r.val - 1, by omega⟩ 1 else 0
  s2 r p := match p with
    | ⟨0, _⟩ => if h : r.val + 1 < 9 ∧ 2 ≤ r.val then y.s2 ⟨r.val + 1, h.1⟩ 1 else 0
    | ⟨1, _⟩ => if h : 3 ≤ r.val then y.s2 ⟨r.val - 1, by omega⟩ 0 else 0
    | ⟨2, _⟩ => if h : 2 ≤ r.val then y.s1 ⟨r.val - 1, by omega⟩ 1 else 0

/-- Full coin layer (exact finite-`R`). -/
noncomputable def applyCoinExact (R : ℝ) (t : Nat) (x : SymState) : SymState where
  s0 r p :=
    let res := coinK0Exact R t r.val (x.s0 r 0) (x.s0 r 1) (x.s0 r 2)
    match p with | ⟨0, _⟩ => res.1 | ⟨1, _⟩ => res.2.1 | ⟨2, _⟩ => res.2.2
  s1 r p :=
    let res := coinK1Exact R t r.val (x.s1 r 0) (x.s1 r 1) (x.s1 r 2) (x.s1 r 3)
    match p with | ⟨0, _⟩ => res.1 | ⟨1, _⟩ => res.2.1 | ⟨2, _⟩ => res.2.2.1 | ⟨3, _⟩ => res.2.2.2
  s2 r p :=
    let res := coinK2 t r.val (x.s2 r 0) (x.s2 r 1) (x.s2 r 2)
    match p with | ⟨0, _⟩ => res.1 | ⟨1, _⟩ => res.2.1 | ⟨2, _⟩ => res.2.2

/-- Full coin layer (ideal `R → ∞`). -/
noncomputable def applyCoinIdeal (t : Nat) (x : SymState) : SymState where
  s0 r p :=
    let res := coinK0Ideal t r.val (x.s0 r 0) (x.s0 r 1) (x.s0 r 2)
    match p with | ⟨0, _⟩ => res.1 | ⟨1, _⟩ => res.2.1 | ⟨2, _⟩ => res.2.2
  s1 r p :=
    let res := coinK1Ideal t r.val (x.s1 r 0) (x.s1 r 1) (x.s1 r 2) (x.s1 r 3)
    match p with | ⟨0, _⟩ => res.1 | ⟨1, _⟩ => res.2.1 | ⟨2, _⟩ => res.2.2.1 | ⟨3, _⟩ => res.2.2.2
  s2 r p :=
    let res := coinK2 t r.val (x.s2 r 0) (x.s2 r 1) (x.s2 r 2)
    match p with | ⟨0, _⟩ => res.1 | ⟨1, _⟩ => res.2.1 | ⟨2, _⟩ => res.2.2

noncomputable def stepExact (R : ℝ) (t : Nat) (x : SymState) : SymState :=
  toggleSym (applyCoinExact R t x)

noncomputable def stepIdeal (t : Nat) (x : SymState) : SymState :=
  toggleSym (applyCoinIdeal t x)

/-- Exact finite-`R` initial state (`r = 0`, uniform over `Fin R`). -/
noncomputable def initExact (R : ℝ) : SymState where
  s0 r p := if r.val = 0 then (if p.val = 0 then Real.sqrt ((R - 2) / R) else if p.val = 1 then Real.sqrt 2 else 0) else 0
  s1 _ _ := 0
  s2 _ _ := 0

/-- Exact finite-`R` trajectory after `t` queries. -/
noncomputable def exactState (R : ℝ) : Nat → SymState
  | 0 => initExact R
  | t + 1 => stepExact R t (exactState R t)

/-! ### Part 2: Explicit 6-Nonzero Closed-Form Ideal Trajectory (`t = 0..8`) -/

/-- Closed-form ideal trajectory `idealState t` (`0 ≤ t ≤ 8`). Every step has at most 6 nonzeros! -/
noncomputable def idealState : Nat → SymState
  | 0 =>
    { s0 := fun r p => if r.val = 0 ∧ p.val = 0 then 1 else if r.val = 0 ∧ p.val = 1 then Real.sqrt 2 else 0
      s1 := fun _ _ => 0
      s2 := fun _ _ => 0 }
  | 1 =>
    { s0 := fun r p => if r.val = 1 ∧ p.val = 2 then 1 else 0
      s1 := fun r p => if r.val = 1 ∧ p.val = 3 then Real.sqrt 2 else 0
      s2 := fun _ _ => 0 }
  | 2 =>
    { s0 := fun r p => if r.val = 2 ∧ p.val = 2 then -1 else 0
      s1 := fun r p => if r.val = 2 ∧ (p.val = 2 ∨ p.val = 3) then -Real.sqrt 2 else 0
      s2 := fun r p => if r.val = 2 ∧ p.val = 2 then -Real.sqrt 2 else 0 }
  | 3 =>
    { s0 := fun r p => if r.val = 3 ∧ p.val = 2 then -1 else 0
      s1 := fun r p => if r.val = 3 ∧ p.val = 2 then -2 else if r.val = 3 ∧ p.val = 3 then -Real.sqrt 2 else 0
      s2 := fun r p => if r.val = 3 ∧ p.val = 1 then -Real.sqrt 2 else if r.val = 3 ∧ p.val = 2 then -2 else 0 }
  | 4 =>
    { s0 := fun r p => if r.val = 4 ∧ p.val = 2 then 1 else 0
      s1 := fun r p =>
        if r.val = 2 ∧ p.val = 1 then -(6 / 5 : ℝ) + 4 * Real.sqrt 2 / 5
        else if r.val = 4 ∧ p.val = 2 then Real.sqrt 6
        else if r.val = 4 ∧ p.val = 3 then Real.sqrt 2 else 0
      s2 := fun r p =>
        if r.val = 4 ∧ p.val = 1 then 8 / 5 + 3 * Real.sqrt 2 / 5
        else if r.val = 4 ∧ p.val = 2 then Real.sqrt 6 else 0 }
  | 5 =>
    { s0 := fun r p =>
        if r.val = 3 ∧ p.val = 0 then 1 else if r.val = 3 ∧ p.val = 1 then Real.sqrt 2 else 0
      s1 := fun r p =>
        if r.val = 3 ∧ p.val = 0 then Real.sqrt 6
        else if r.val = 3 ∧ p.val = 1 then -(32 + 12 * Real.sqrt 2 + 21 * Real.sqrt 6) / 29 else 0
      s2 := fun r p =>
        if r.val = 3 ∧ p.val = 0 then (-168 - 63 * Real.sqrt 2 + 100 * Real.sqrt 6) / 145
        else if r.val = 3 ∧ p.val = 2 then 6 / 5 - 4 * Real.sqrt 2 / 5 else 0 }
  | 6 =>
    { s0 := fun r p => if r.val = 4 ∧ p.val = 2 then 1 else 0
      s1 := fun r p =>
        if r.val = 2 ∧ p.val = 1 then 6 / 5 - 4 * Real.sqrt 2 / 5
        else if r.val = 4 ∧ p.val = 2 then Real.sqrt 6
        else if r.val = 4 ∧ p.val = 3 then Real.sqrt 2 else 0
      s2 := fun r p =>
        if r.val = 4 ∧ p.val = 1 then (-168 - 63 * Real.sqrt 2 + 100 * Real.sqrt 6) / 145
        else if r.val = 4 ∧ p.val = 2 then (32 + 12 * Real.sqrt 2 + 79 * Real.sqrt 6) / 29 else 0 }
  | 7 =>
    { s0 := fun r p =>
        if r.val = 3 ∧ p.val = 0 then 1 else if r.val = 3 ∧ p.val = 1 then Real.sqrt 2 else 0
      s1 := fun r p =>
        if r.val = 3 ∧ p.val = 0 then Real.sqrt 6
        else if r.val = 3 ∧ p.val = 1 then -(32 + 12 * Real.sqrt 2 + 79 * Real.sqrt 6) / 29 else 0
      s2 := fun r p =>
        if r.val = 3 ∧ p.val = 0 then (-168 - 63 * Real.sqrt 2 + 100 * Real.sqrt 6) / 145
        else if r.val = 3 ∧ p.val = 2 then -(6 / 5 : ℝ) + 4 * Real.sqrt 2 / 5 else 0 }
  | _ =>
    { s0 := fun r p => if r.val = 4 ∧ p.val = 2 then 1 else 0
      s1 := fun r p =>
        if r.val = 2 ∧ p.val = 1 then -(6 / 5 : ℝ) + 4 * Real.sqrt 2 / 5
        else if r.val = 4 ∧ p.val = 2 then Real.sqrt 6
        else if r.val = 4 ∧ p.val = 3 then Real.sqrt 2 else 0
      s2 := fun r p =>
        if r.val = 4 ∧ p.val = 1 then (-168 - 63 * Real.sqrt 2 + 100 * Real.sqrt 6) / 145
        else if r.val = 4 ∧ p.val = 2 then (32 + 12 * Real.sqrt 2 + 137 * Real.sqrt 6) / 29 else 0 }

-- Helper radical simplification identities for `r = 1, 2, 3, 4`!
private lemma sqrt_aux_radicals :
    Real.sqrt (1 / 2 : ℝ) * Real.sqrt 2 = 1 ∧
    Real.sqrt (1 / 2 : ℝ) * (-Real.sqrt 2) = -1 ∧
    Real.sqrt (2 / 3 : ℝ) * Real.sqrt 6 = 2 ∧
    Real.sqrt (1 / 3 : ℝ) * Real.sqrt 6 = Real.sqrt 2 ∧
    Real.sqrt (2 / 3 : ℝ) * (-2 : ℝ) + Real.sqrt (1 / 3 : ℝ) * (-Real.sqrt 2) = -Real.sqrt 6 ∧
    -Real.sqrt (1 / 3 : ℝ) * (-2 : ℝ) + Real.sqrt (2 / 3 : ℝ) * (-Real.sqrt 2) = 0 ∧
    Real.sqrt (3 / 4 : ℝ) * Real.sqrt 6 + Real.sqrt (1 / 4 : ℝ) * Real.sqrt 2 = 2 * Real.sqrt 2 ∧
    -Real.sqrt (1 / 4 : ℝ) * Real.sqrt 6 + Real.sqrt (3 / 4 : ℝ) * Real.sqrt 2 = 0 ∧
    Real.sqrt (3 / 4 : ℝ) * (2 * Real.sqrt 2) = Real.sqrt 6 ∧
    Real.sqrt (1 / 4 : ℝ) * (2 * Real.sqrt 2) = Real.sqrt 2 := by
  have h12 : Real.sqrt (1 / 2 : ℝ) * Real.sqrt 2 = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h23 : Real.sqrt (2 / 3 : ℝ) * Real.sqrt 6 = 2 := by
    rw [← Real.sqrt_mul (by norm_num)]
    rw [show (2 / 3 : ℝ) * 6 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h13 : Real.sqrt (1 / 3 : ℝ) * Real.sqrt 6 = Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h13_2 : Real.sqrt (1 / 3 : ℝ) * Real.sqrt 2 = Real.sqrt (2 / 3 : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h23_2 : Real.sqrt (2 / 3 : ℝ) * Real.sqrt 2 = 2 * Real.sqrt (1 / 3 : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    have : (2 / 3 : ℝ) * 2 = 2 ^ 2 * (1 / 3) := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h3_23 : 3 * Real.sqrt (2 / 3 : ℝ) = Real.sqrt 6 := by
    have : (6 : ℝ) = 3 ^ 2 * (2 / 3) := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h34_6 : Real.sqrt (3 / 4 : ℝ) * Real.sqrt 6 = (3 / 2) * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num)]
    have : (3 / 4 : ℝ) * 6 = (3 / 2) ^ 2 * 2 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h34_2 : Real.sqrt (3 / 4 : ℝ) * Real.sqrt 2 = (1 / 2) * Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]
    have : (3 / 4 : ℝ) * 2 = (1 / 2) ^ 2 * 6 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  refine ⟨h12, by linarith, h23, h13, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [h13_2, h3_23]
  · linarith only [h23_2]
  · rw [h14, h34_6]; ring
  · rw [h14, h34_2]; ring
  · have : Real.sqrt (3 / 4 : ℝ) * (2 * Real.sqrt 2) = 2 * (Real.sqrt (3 / 4 : ℝ) * Real.sqrt 2) := by ring
    rw [this, h34_2]; ring
  · rw [h14]; ring

-- Fast explicit step-by-step proofs (ZERO `simp` blowup: direct `dsimp only` + `norm_num` / `ring`!)
private lemma coinK0Ideal_zero (t r : Nat) : coinK0Ideal t r 0 0 0 = (0, 0, 0) := by
  unfold coinK0Ideal; simp

private lemma coinK1Ideal_zero (t r : Nat) : coinK1Ideal t r 0 0 0 0 = (0, 0, 0, 0) := by
  unfold coinK1Ideal; split_ifs <;> simp

private lemma coinK2_zero (t r : Nat) : coinK2 t r 0 0 0 = (0, 0, 0) := by
  unfold coinK2; split_ifs <;> simp

private noncomputable def coinState : Nat → SymState
  | 0 =>
    { s0 := fun r p => if r.val = 0 ∧ p.val = 0 then 1 else if r.val = 0 ∧ p.val = 1 then Real.sqrt 2 else 0
      s1 := fun _ _ => 0
      s2 := fun _ _ => 0 }
  | 1 =>
    { s0 := fun r p => if r.val = 1 ∧ p.val = 0 then -1 else if r.val = 1 ∧ p.val = 1 then -Real.sqrt 2 else 0
      s1 := fun r p => if r.val = 1 ∧ (p.val = 0 ∨ p.val = 1) then -Real.sqrt 2 else 0
      s2 := fun _ _ => 0 }
  | 2 =>
    { s0 := fun r p => if r.val = 2 ∧ p.val = 0 then -1 else if r.val = 2 ∧ p.val = 1 then -Real.sqrt 2 else 0
      s1 := fun r p => if r.val = 2 ∧ (p.val = 0 ∨ p.val = 1) then -2 else 0
      s2 := fun r p => if r.val = 2 ∧ p.val = 0 then -Real.sqrt 2 else 0 }
  | 3 =>
    { s0 := fun r p => if r.val = 3 ∧ p.val = 0 then 1 else if r.val = 3 ∧ p.val = 1 then Real.sqrt 2 else 0
      s1 := fun r p => if r.val = 3 ∧ (p.val = 0 ∨ p.val = 1) then Real.sqrt 6 else 0
      s2 := fun r p =>
        if r.val = 3 ∧ p.val = 0 then 8 / 5 + 3 * Real.sqrt 2 / 5
        else if r.val = 3 ∧ p.val = 2 then -(6 / 5 : ℝ) + 4 * Real.sqrt 2 / 5 else 0 }
  | 4 =>
    { s0 := fun r p => if r.val = 4 ∧ p.val = 2 then 1 else 0
      s1 := fun r p =>
        if r.val = 2 ∧ p.val = 1 then 6 / 5 - 4 * Real.sqrt 2 / 5
        else if r.val = 4 ∧ p.val = 2 then Real.sqrt 6
        else if r.val = 4 ∧ p.val = 3 then Real.sqrt 2 else 0
      s2 := fun r p =>
        if r.val = 4 ∧ p.val = 1 then (-168 - 63 * Real.sqrt 2 + 100 * Real.sqrt 6) / 145
        else if r.val = 4 ∧ p.val = 2 then -(32 + 12 * Real.sqrt 2 + 21 * Real.sqrt 6) / 29 else 0 }
  | 5 =>
    { s0 := fun r p => if r.val = 3 ∧ p.val = 0 then 1 else if r.val = 3 ∧ p.val = 1 then Real.sqrt 2 else 0
      s1 := fun r p =>
        if r.val = 3 ∧ p.val = 0 then Real.sqrt 6
        else if r.val = 3 ∧ p.val = 1 then (32 + 12 * Real.sqrt 2 + 79 * Real.sqrt 6) / 29 else 0
      s2 := fun r p =>
        if r.val = 3 ∧ p.val = 0 then (-168 - 63 * Real.sqrt 2 + 100 * Real.sqrt 6) / 145
        else if r.val = 3 ∧ p.val = 2 then 6 / 5 - 4 * Real.sqrt 2 / 5 else 0 }
  | 6 =>
    { s0 := fun r p => if r.val = 4 ∧ p.val = 2 then 1 else 0
      s1 := fun r p =>
        if r.val = 2 ∧ p.val = 1 then -(6 / 5 : ℝ) + 4 * Real.sqrt 2 / 5
        else if r.val = 4 ∧ p.val = 2 then Real.sqrt 6
        else if r.val = 4 ∧ p.val = 3 then Real.sqrt 2 else 0
      s2 := fun r p =>
        if r.val = 4 ∧ p.val = 1 then (-168 - 63 * Real.sqrt 2 + 100 * Real.sqrt 6) / 145
        else if r.val = 4 ∧ p.val = 2 then -(32 + 12 * Real.sqrt 2 + 79 * Real.sqrt 6) / 29 else 0 }
  | _ =>
    { s0 := fun r p => if r.val = 3 ∧ p.val = 0 then 1 else if r.val = 3 ∧ p.val = 1 then Real.sqrt 2 else 0
      s1 := fun r p =>
        if r.val = 3 ∧ p.val = 0 then Real.sqrt 6
        else if r.val = 3 ∧ p.val = 1 then (32 + 12 * Real.sqrt 2 + 137 * Real.sqrt 6) / 29 else 0
      s2 := fun r p =>
        if r.val = 3 ∧ p.val = 0 then (-168 - 63 * Real.sqrt 2 + 100 * Real.sqrt 6) / 145
        else if r.val = 3 ∧ p.val = 2 then -(6 / 5 : ℝ) + 4 * Real.sqrt 2 / 5 else 0 }

private lemma applyCoinIdeal_eq_0 : applyCoinIdeal 0 (idealState 0) = coinState 0 := by
  ext r p
  · by_cases hr : r.val = 0
    · fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK0Ideal, cleanCos, cleanSin, hr,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff, and_true, and_false, ↓reduceIte] <;> ring
    · simp only [applyCoinIdeal, idealState, coinState, hr, false_and, ↓reduceIte, coinK0Ideal_zero]
      fin_cases p <;> rfl
  · simp only [applyCoinIdeal, idealState, coinState, coinK1Ideal_zero]; fin_cases p <;> rfl
  · simp only [applyCoinIdeal, idealState, coinState, coinK2_zero]; fin_cases p <;> rfl

private lemma applyCoinIdeal_eq_1 : applyCoinIdeal 1 (idealState 1) = coinState 1 := by
  ext r p
  · by_cases hr : r.val = 1
    · fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK0Ideal, cleanCos, cleanSin, hr,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff, and_true, and_false, or_true, true_or, ↓reduceIte] <;> ring
    · simp only [applyCoinIdeal, idealState, coinState, hr, false_and, ↓reduceIte, coinK0Ideal_zero]
      fin_cases p <;> rfl
  · by_cases hr : r.val = 1
    · fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK1Ideal, cleanCos, cleanSin, hr,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
        Nat.reduceEqDiff, and_true, and_false, or_true, true_or, or_false, false_or, ↓reduceIte,
        Nat.cast_one, sub_self, zero_div, div_one, Real.sqrt_zero, Real.sqrt_one] <;> ring
    · simp only [applyCoinIdeal, idealState, coinState, hr, false_and, ↓reduceIte, coinK1Ideal_zero]
      fin_cases p <;> rfl
  · simp only [applyCoinIdeal, idealState, coinState, coinK2_zero]; fin_cases p <;> rfl

private lemma applyCoinIdeal_eq_2 : applyCoinIdeal 2 (idealState 2) = coinState 2 := by
  have hr := sqrt_aux_radicals
  have h12m : Real.sqrt (1 / 2 : ℝ) * -Real.sqrt 2 = -1 := hr.2.1
  ext r p
  · by_cases hr2 : r.val = 2
    · fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK0Ideal, cleanCos, cleanSin, hr2,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff, and_true, and_false, or_true, true_or, or_false, false_or, ↓reduceIte] <;> ring
    · simp only [applyCoinIdeal, idealState, coinState, hr2, false_and, ↓reduceIte, coinK0Ideal_zero]
      fin_cases p <;> rfl
  · by_cases hr2 : r.val = 2
    · have h21 : ((2 : ℝ) - 1) / 2 = 1 / 2 := by norm_num
      fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK1Ideal, cleanCos, cleanSin, hr2,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
        Nat.reduceEqDiff, and_true, and_false, or_true, true_or, or_false, false_or, ↓reduceIte,
        Nat.cast_ofNat, h21] <;>
        (try rw [show Real.sqrt (1 / 2 : ℝ) * -Real.sqrt 2 = -1 from h12m]) <;>
        (try rw [show -Real.sqrt (1 / 2 : ℝ) * -Real.sqrt 2 = 1 by linarith only [h12m]]) <;> ring
    · simp only [applyCoinIdeal, idealState, coinState, hr2, false_and, ↓reduceIte, coinK1Ideal_zero]
      fin_cases p <;> rfl
  · by_cases hr2 : r.val = 2
    · fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK2, hr2,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff, and_true, and_false, false_and, lt_self_iff_false, ↓reduceIte]
      ring
    · simp only [applyCoinIdeal, idealState, coinState, hr2, false_and, ↓reduceIte, coinK2_zero]
      fin_cases p <;> rfl

private lemma applyCoinIdeal_eq_3 : applyCoinIdeal 3 (idealState 3) = coinState 3 := by
  have hr := sqrt_aux_radicals
  have h23_1 : Real.sqrt (2 / 3 : ℝ) * (-2 : ℝ) + Real.sqrt (1 / 3 : ℝ) * -Real.sqrt 2 = -Real.sqrt 6 := hr.2.2.2.2.1
  have h23_0 : -Real.sqrt (1 / 3 : ℝ) * (-2 : ℝ) + Real.sqrt (2 / 3 : ℝ) * -Real.sqrt 2 = 0 := hr.2.2.2.2.2.1
  ext r p
  · by_cases hr3 : r.val = 3
    · fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK0Ideal, cleanCos, cleanSin, hr3,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff, and_true, and_false, or_true, true_or, or_false, false_or, ↓reduceIte] <;> ring
    · simp only [applyCoinIdeal, idealState, coinState, hr3, false_and, ↓reduceIte, coinK0Ideal_zero]
      fin_cases p <;> rfl
  · by_cases hr3 : r.val = 3
    · have h31 : ((3 : ℝ) - 1) / 3 = 2 / 3 := by norm_num
      fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK1Ideal, cleanCos, cleanSin, hr3,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
        Nat.reduceEqDiff, and_true, and_false, or_true, true_or, or_false, false_or, ↓reduceIte,
        Nat.cast_ofNat, h31] <;>
        (try rw [h23_1]) <;> (try rw [h23_0]) <;> ring
    · simp only [applyCoinIdeal, idealState, coinState, hr3, false_and, ↓reduceIte, coinK1Ideal_zero]
      fin_cases p <;> rfl
  · by_cases hr3 : r.val = 3
    · fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK2, hr3,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff, and_true, and_false,
        show ¬ (3 : Nat) < 2 by omega, show (3 : Nat) ≤ 3 by omega, ↓reduceIte] <;> ring
    · simp only [applyCoinIdeal, idealState, coinState, hr3, false_and, ↓reduceIte, coinK2_zero]
      fin_cases p <;> rfl

private lemma applyCoinIdeal_eq_4 : applyCoinIdeal 4 (idealState 4) = coinState 4 := by
  have hr := sqrt_aux_radicals
  have hcR : Real.sqrt (3 / 4 : ℝ) * Real.sqrt 6 + Real.sqrt (1 / 4 : ℝ) * Real.sqrt 2 = 2 * Real.sqrt 2 := hr.2.2.2.2.2.2.1
  have hcRp : -Real.sqrt (1 / 4 : ℝ) * Real.sqrt 6 + Real.sqrt (3 / 4 : ℝ) * Real.sqrt 2 = 0 := hr.2.2.2.2.2.2.2.1
  have h34 := hr.2.2.2.2.2.2.2.2.1
  have h14 := hr.2.2.2.2.2.2.2.2.2
  ext r p
  · by_cases hr4 : r.val = 4
    · fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK0Ideal, cleanCos, cleanSin, hr4,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff, and_true, and_false, or_self, ↓reduceIte] <;> ring
    · simp only [applyCoinIdeal, idealState, coinState, hr4, false_and, ↓reduceIte, coinK0Ideal_zero]
      fin_cases p <;> rfl
  · by_cases hr2 : r.val = 2
    · fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK1Ideal, cleanCos, cleanSin, hr2,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
        Nat.reduceEqDiff, and_true, and_false, false_and, or_self, ↓reduceIte] <;> ring
    · by_cases hr4 : r.val = 4
      · have h41 : ((4 : ℝ) - 1) / 4 = 3 / 4 := by norm_num
        fin_cases p
        · simp only [applyCoinIdeal, idealState, coinState, coinK1Ideal, cleanCos, cleanSin, hr4, hr2,
            Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
            Nat.reduceEqDiff, and_true, and_false, false_and, or_self, ↓reduceIte, Nat.cast_ofNat, h41]; ring
        · simp only [applyCoinIdeal, idealState, coinState, coinK1Ideal, cleanCos, cleanSin, hr4, hr2,
            Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
            Nat.reduceEqDiff, and_true, and_false, false_and, or_self, ↓reduceIte, Nat.cast_ofNat, h41]; ring
        · simp only [applyCoinIdeal, idealState, coinState, coinK1Ideal, cleanCos, cleanSin, hr4, hr2,
            Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
            Nat.reduceEqDiff, and_true, and_false, false_and, or_self, ↓reduceIte, Nat.cast_ofNat, h41]
          rw [hcR, hcRp]; ring_nf; linarith only [h34]
        · simp only [applyCoinIdeal, idealState, coinState, coinK1Ideal, cleanCos, cleanSin, hr4, hr2,
            Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
            Nat.reduceEqDiff, and_true, and_false, false_and, or_self, ↓reduceIte, Nat.cast_ofNat, h41]
          rw [hcR, hcRp]; ring_nf; linarith only [h14]
      · simp only [applyCoinIdeal, idealState, coinState, hr2, hr4, false_and, ↓reduceIte, coinK1Ideal_zero]
        fin_cases p <;> rfl
  · by_cases hr4 : r.val = 4
    · fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK2, hr4,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff, and_true, and_false, false_and,
        show ¬ (4 : Nat) < 2 by omega, show (3 : Nat) ≤ 4 by omega, ↓reduceIte] <;> ring
    · simp only [applyCoinIdeal, idealState, coinState, hr4, false_and, ↓reduceIte, coinK2_zero]
      fin_cases p <;> rfl

private lemma applyCoinIdeal_eq_5 : applyCoinIdeal 5 (idealState 5) = coinState 5 := by
  ext r p
  · by_cases hr3 : r.val = 3
    · fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK0Ideal, cleanCos, cleanSin, hr3,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff, and_true, and_false, or_self, ↓reduceIte] <;> ring
    · simp only [applyCoinIdeal, idealState, coinState, hr3, false_and, ↓reduceIte, coinK0Ideal_zero]
      fin_cases p <;> rfl
  · by_cases hr3 : r.val = 3
    · fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK1Ideal, cleanCos, cleanSin, hr3,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
        Nat.reduceEqDiff, and_true, and_false, or_self, ↓reduceIte] <;> ring
    · simp only [applyCoinIdeal, idealState, coinState, hr3, false_and, ↓reduceIte, coinK1Ideal_zero]
      fin_cases p <;> rfl
  · by_cases hr3 : r.val = 3
    · fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK2, hr3,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff, and_true, and_false, false_and,
        show ¬ (3 : Nat) < 2 by omega, ↓reduceIte]
    · simp only [applyCoinIdeal, idealState, coinState, hr3, false_and, ↓reduceIte, coinK2_zero]
      fin_cases p <;> rfl

private lemma applyCoinIdeal_eq_6 : applyCoinIdeal 6 (idealState 6) = coinState 6 := by
  have hr := sqrt_aux_radicals
  have hcR : Real.sqrt (3 / 4 : ℝ) * Real.sqrt 6 + Real.sqrt (1 / 4 : ℝ) * Real.sqrt 2 = 2 * Real.sqrt 2 := hr.2.2.2.2.2.2.1
  have hcRp : -Real.sqrt (1 / 4 : ℝ) * Real.sqrt 6 + Real.sqrt (3 / 4 : ℝ) * Real.sqrt 2 = 0 := hr.2.2.2.2.2.2.2.1
  have h34 := hr.2.2.2.2.2.2.2.2.1
  have h14 := hr.2.2.2.2.2.2.2.2.2
  ext r p
  · by_cases hr4 : r.val = 4
    · fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK0Ideal, cleanCos, cleanSin, hr4,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff, and_true, and_false, or_self, ↓reduceIte] <;> ring
    · simp only [applyCoinIdeal, idealState, coinState, hr4, false_and, ↓reduceIte, coinK0Ideal_zero]
      fin_cases p <;> rfl
  · by_cases hr2 : r.val = 2
    · fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK1Ideal, cleanCos, cleanSin, hr2,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
        Nat.reduceEqDiff, and_true, and_false, false_and, or_self, ↓reduceIte] <;> ring
    · by_cases hr4 : r.val = 4
      · have h41 : ((4 : ℝ) - 1) / 4 = 3 / 4 := by norm_num
        fin_cases p
        · simp only [applyCoinIdeal, idealState, coinState, coinK1Ideal, cleanCos, cleanSin, hr4, hr2,
            Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
            Nat.reduceEqDiff, and_true, and_false, false_and, or_self, ↓reduceIte, Nat.cast_ofNat, h41]; ring
        · simp only [applyCoinIdeal, idealState, coinState, coinK1Ideal, cleanCos, cleanSin, hr4, hr2,
            Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
            Nat.reduceEqDiff, and_true, and_false, false_and, or_self, ↓reduceIte, Nat.cast_ofNat, h41]; ring
        · simp only [applyCoinIdeal, idealState, coinState, coinK1Ideal, cleanCos, cleanSin, hr4, hr2,
            Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
            Nat.reduceEqDiff, and_true, and_false, false_and, or_self, ↓reduceIte, Nat.cast_ofNat, h41]
          rw [hcR, hcRp]; ring_nf; linarith only [h34]
        · simp only [applyCoinIdeal, idealState, coinState, coinK1Ideal, cleanCos, cleanSin, hr4, hr2,
            Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
            Nat.reduceEqDiff, and_true, and_false, false_and, or_self, ↓reduceIte, Nat.cast_ofNat, h41]
          rw [hcR, hcRp]; ring_nf; linarith only [h14]
      · simp only [applyCoinIdeal, idealState, coinState, hr2, hr4, false_and, ↓reduceIte, coinK1Ideal_zero]
        fin_cases p <;> rfl
  · by_cases hr4 : r.val = 4
    · fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK2, hr4,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff, and_true, and_false, false_and,
        show ¬ (4 : Nat) < 2 by omega, ↓reduceIte]
      ring
    · simp only [applyCoinIdeal, idealState, coinState, hr4, false_and, ↓reduceIte, coinK2_zero]
      fin_cases p <;> rfl

private lemma applyCoinIdeal_eq_7 : applyCoinIdeal 7 (idealState 7) = coinState 7 := by
  ext r p
  · by_cases hr3 : r.val = 3
    · fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK0Ideal, cleanCos, cleanSin, hr3,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff, and_true, and_false, or_self, ↓reduceIte] <;> ring
    · simp only [applyCoinIdeal, idealState, coinState, hr3, false_and, ↓reduceIte, coinK0Ideal_zero]
      fin_cases p <;> rfl
  · by_cases hr3 : r.val = 3
    · fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK1Ideal, cleanCos, cleanSin, hr3,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
        Nat.reduceEqDiff, and_true, and_false, or_self, ↓reduceIte] <;> ring
    · simp only [applyCoinIdeal, idealState, coinState, hr3, false_and, ↓reduceIte, coinK1Ideal_zero]
      fin_cases p <;> rfl
  · by_cases hr3 : r.val = 3
    · fin_cases p <;> simp only [applyCoinIdeal, idealState, coinState, coinK2, hr3,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff, and_true, and_false, false_and,
        show ¬ (3 : Nat) < 2 by omega, ↓reduceIte]
    · simp only [applyCoinIdeal, idealState, coinState, hr3, false_and, ↓reduceIte, coinK2_zero]
      fin_cases p <;> rfl

private lemma toggleSym_coinState_eq (t : Nat) (ht : t < 8) :
    toggleSym (coinState t) = idealState (t + 1) := by
  interval_cases t <;>
    (ext r p <;> fin_cases p <;>
      simp only [toggleSym, coinState, idealState, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl, Nat.reduceEqDiff, and_true, and_false, false_and,
        or_self, or_true, true_or, or_false, false_or, ↓reduceIte] <;>
      split_ifs <;> first | rfl | omega)

lemma stepIdeal_idealState (t : Nat) (ht : t < 8) :
    stepIdeal t (idealState t) = idealState (t + 1) := by
  unfold stepIdeal
  have h1 : applyCoinIdeal t (idealState t) = coinState t := by
    interval_cases t
    · exact applyCoinIdeal_eq_0
    · exact applyCoinIdeal_eq_1
    · exact applyCoinIdeal_eq_2
    · exact applyCoinIdeal_eq_3
    · exact applyCoinIdeal_eq_4
    · exact applyCoinIdeal_eq_5
    · exact applyCoinIdeal_eq_6
    · exact applyCoinIdeal_eq_7
  rw [h1]
  exact toggleSym_coinState_eq t ht

/-- Numerical lower bound on the final ideal collision amplitude `(idealState 8).s2 4 2 ≥ 13259/1000`! -/
theorem idealState8_s2_4_2_ge : (13259 / 1000 : ℝ) ≤ (idealState 8).s2 4 2 := by
  change (13259 / 1000 : ℝ) ≤ (32 + 12 * Real.sqrt 2 + 137 * Real.sqrt 6) / 29
  have hs2 : (14142 / 10000 : ℝ) ≤ Real.sqrt 2 := by
    have h : (14142 / 10000 : ℝ) ^ 2 ≤ 2 := by norm_num
    have := Real.sqrt_le_sqrt h; rwa [Real.sqrt_sq (by norm_num)] at this
  have hs6 : (24494 / 10000 : ℝ) ≤ Real.sqrt 6 := by
    have h : (24494 / 10000 : ℝ) ^ 2 ≤ 6 := by norm_num
    have := Real.sqrt_le_sqrt h; rwa [Real.sqrt_sq (by norm_num)] at this
  linarith

/-! ### Part 3: Weighted-L1 `(16, 4, 1)` Tracking Bound (`≤ 6,000,000 / R`) -/

/-- Weighted L1 norm `wNorm x` with sector weights `(16, 4, 1)`. -/
def wNorm (x : SymState) : ℝ :=
  16 * (∑ r : Fin 9, (|x.s0 r 0| + |x.s0 r 2|)) +
   4 * (∑ r : Fin 9, (|x.s0 r 1| + |x.s1 r 0| + |x.s1 r 2| + |x.s1 r 3|)) +
   1 * (∑ r : Fin 9, (|x.s1 r 1| + |x.s2 r 0| + |x.s2 r 1| + |x.s2 r 2|))

lemma wNorm_nonneg (x : SymState) : 0 ≤ wNorm x := by
  unfold wNorm
  have h1 : 0 ≤ ∑ r : Fin 9, (|x.s0 r 0| + |x.s0 r 2|) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have h2 : 0 ≤ ∑ r : Fin 9, (|x.s0 r 1| + |x.s1 r 0| + |x.s1 r 2| + |x.s1 r 3|) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have h3 : 0 ≤ ∑ r : Fin 9, (|x.s1 r 1| + |x.s2 r 0| + |x.s2 r 1| + |x.s2 r 2|) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  linarith

lemma abs_s2_4_2_le_wNorm (x : SymState) : |x.s2 4 2| ≤ wNorm x := by
  unfold wNorm
  have h1 : 0 ≤ ∑ r : Fin 9, (|x.s0 r 0| + |x.s0 r 2|) := Finset.sum_nonneg (fun _ _ => by positivity)
  have h2 : 0 ≤ ∑ r : Fin 9, (|x.s0 r 1| + |x.s1 r 0| + |x.s1 r 2| + |x.s1 r 3|) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have h3 : |x.s1 4 1| + |x.s2 4 0| + |x.s2 4 1| + |x.s2 4 2| ≤
      ∑ r : Fin 9, (|x.s1 r 1| + |x.s2 r 0| + |x.s2 r 1| + |x.s2 r 2|) :=
    Finset.single_le_sum (f := fun r : Fin 9 => |x.s1 r 1| + |x.s2 r 0| + |x.s2 r 1| + |x.s2 r 2|)
      (fun _ _ => by positivity) (Finset.mem_univ (4 : Fin 9))
  have h4 : |x.s2 4 2| ≤ |x.s1 4 1| + |x.s2 4 0| + |x.s2 4 1| + |x.s2 4 2| := by
    have := abs_nonneg (x.s1 4 1); have := abs_nonneg (x.s2 4 0); have := abs_nonneg (x.s2 4 1); linarith
  linarith

lemma wNorm_sub_triangle (x y z : SymState) :
    wNorm (x.sub z) ≤ wNorm (x.sub y) + wNorm (y.sub z) := by
  unfold wNorm SymState.sub
  have htri : ∀ a b c : ℝ, |a - c| ≤ |a - b| + |b - c| := fun a b c => abs_sub_le a b c
  have hs1 : ∑ r : Fin 9, (|x.s0 r 0 - z.s0 r 0| + |x.s0 r 2 - z.s0 r 2|) ≤
      (∑ r : Fin 9, (|x.s0 r 0 - y.s0 r 0| + |x.s0 r 2 - y.s0 r 2|)) +
      (∑ r : Fin 9, (|y.s0 r 0 - z.s0 r 0| + |y.s0 r 2 - z.s0 r 2|)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun r _ => by linarith only [htri (x.s0 r 0) (y.s0 r 0) (z.s0 r 0), htri (x.s0 r 2) (y.s0 r 2) (z.s0 r 2)])
  have hs2 : ∑ r : Fin 9, (|x.s0 r 1 - z.s0 r 1| + |x.s1 r 0 - z.s1 r 0| + |x.s1 r 2 - z.s1 r 2| + |x.s1 r 3 - z.s1 r 3|) ≤
      (∑ r : Fin 9, (|x.s0 r 1 - y.s0 r 1| + |x.s1 r 0 - y.s1 r 0| + |x.s1 r 2 - y.s1 r 2| + |x.s1 r 3 - y.s1 r 3|)) +
      (∑ r : Fin 9, (|y.s0 r 1 - z.s0 r 1| + |y.s1 r 0 - z.s1 r 0| + |y.s1 r 2 - z.s1 r 2| + |y.s1 r 3 - z.s1 r 3|)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun r _ => by
      linarith only [htri (x.s0 r 1) (y.s0 r 1) (z.s0 r 1), htri (x.s1 r 0) (y.s1 r 0) (z.s1 r 0),
        htri (x.s1 r 2) (y.s1 r 2) (z.s1 r 2), htri (x.s1 r 3) (y.s1 r 3) (z.s1 r 3)])
  have hs3 : ∑ r : Fin 9, (|x.s1 r 1 - z.s1 r 1| + |x.s2 r 0 - z.s2 r 0| + |x.s2 r 1 - z.s2 r 1| + |x.s2 r 2 - z.s2 r 2|) ≤
      (∑ r : Fin 9, (|x.s1 r 1 - y.s1 r 1| + |x.s2 r 0 - y.s2 r 0| + |x.s2 r 1 - y.s2 r 1| + |x.s2 r 2 - y.s2 r 2|)) +
      (∑ r : Fin 9, (|y.s1 r 1 - z.s1 r 1| + |y.s2 r 0 - z.s2 r 0| + |y.s2 r 1 - z.s2 r 1| + |y.s2 r 2 - z.s2 r 2|)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun r _ => by
      linarith only [htri (x.s1 r 1) (y.s1 r 1) (z.s1 r 1), htri (x.s2 r 0) (y.s2 r 0) (z.s2 r 0),
        htri (x.s2 r 1) (y.s2 r 1) (z.s2 r 1), htri (x.s2 r 2) (y.s2 r 2) (z.s2 r 2)])
  linarith

private lemma sum_fin9 (f : Fin 9 → ℝ) :
    ∑ r : Fin 9, f r = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ + f ⟨8, by decide⟩ := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + (f ⟨2, by decide⟩ + (f ⟨3, by decide⟩ +
      (f ⟨4, by decide⟩ + (f ⟨5, by decide⟩ + (f ⟨6, by decide⟩ + (f ⟨7, by decide⟩ + f ⟨8, by decide⟩))))))) = _
  ring

private lemma sum_fin9_shift_up (g : Fin 9 → ℝ) (hg : ∀ r, 0 ≤ g r) (P : Nat → Prop) [DecidablePred P] :
    ∑ r : Fin 9, (if h : r.val + 1 < 9 ∧ P r.val then g ⟨r.val + 1, h.1⟩ else 0) ≤ ∑ r : Fin 9, g r := by
  have hle : ∑ r : Fin 9, (if h : r.val + 1 < 9 ∧ P r.val then g ⟨r.val + 1, h.1⟩ else 0) ≤
      ∑ r : Fin 9, (if h : r.val + 1 < 9 then g ⟨r.val + 1, h⟩ else 0) := by
    refine Finset.sum_le_sum (fun r _ => ?_)
    by_cases hA : r.val + 1 < 9
    · by_cases hP : P r.val
      · rw [dif_pos ⟨hA, hP⟩, dif_pos hA]
      · rw [dif_neg (fun h => hP h.2), dif_pos hA]; exact hg ⟨r.val + 1, hA⟩
    · rw [dif_neg (fun h => hA h.1), dif_neg hA]
  refine le_trans hle ?_
  set S : Finset (Fin 9) := Finset.univ.filter (fun r : Fin 9 => r.val + 1 < 9)
  have hbij : ∑ r : Fin 9, (if h : r.val + 1 < 9 then g ⟨r.val + 1, h⟩ else 0) =
      ∑ y ∈ S.image (fun r : Fin 9 => if h : r.val + 1 < 9 then (⟨r.val + 1, h⟩ : Fin 9) else 0), g y := by
    rw [Finset.sum_image]
    · rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl (fun r hr => ?_)
        have hlt : r.val + 1 < 9 := (Finset.mem_filter.mp hr).2
        rw [dif_pos hlt, dif_pos hlt]
      · intro r _ hnot
        have hlt : ¬ (r.val + 1 < 9) := by simpa [S] using hnot
        rw [dif_neg hlt]
    · intro r₁ hr₁ r₂ hr₂ h
      have h1 : r₁.val + 1 < 9 := (Finset.mem_filter.mp hr₁).2
      have h2 : r₂.val + 1 < 9 := (Finset.mem_filter.mp hr₂).2
      rw [dif_pos h1, dif_pos h2] at h
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  rw [hbij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun r _ _ => hg r)

private lemma sum_fin9_shift_dn (g : Fin 9 → ℝ) (hg : ∀ r, 0 ≤ g r) (k : Nat) (hk : 1 ≤ k) :
    ∑ r : Fin 9, (if _h : k ≤ r.val then g ⟨r.val - 1, by omega⟩ else 0) ≤ ∑ r : Fin 9, g r := by
  set S : Finset (Fin 9) := Finset.univ.filter (fun r : Fin 9 => k ≤ r.val)
  have hbij : ∑ r : Fin 9, (if _h : k ≤ r.val then g ⟨r.val - 1, by omega⟩ else 0) =
      ∑ y ∈ S.image (fun r : Fin 9 => if _h : k ≤ r.val then (⟨r.val - 1, by omega⟩ : Fin 9) else 0), g y := by
    rw [Finset.sum_image]
    · rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl (fun r hr => ?_)
        have hge : k ≤ r.val := (Finset.mem_filter.mp hr).2
        rw [dif_pos hge, dif_pos hge]
      · intro r _ hnot
        have hge : ¬ (k ≤ r.val) := by simpa [S] using hnot
        rw [dif_neg hge]
    · intro r₁ hr₁ r₂ hr₂ h
      have h1 : k ≤ r₁.val := (Finset.mem_filter.mp hr₁).2
      have h2 : k ≤ r₂.val := (Finset.mem_filter.mp hr₂).2
      rw [dif_pos h1, dif_pos h2] at h
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  rw [hbij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun r _ _ => hg r)

/-- Toggle never increases `wNorm` (`toggleSym` is a pure partial permutation within each weight class!). -/
lemma wNorm_toggleSym_le (y : SymState) : wNorm (toggleSym y) ≤ wNorm y := by
  unfold wNorm toggleSym
  have habs_dite : ∀ (P : Prop) [Decidable P] (f : P → ℝ),
      |if h : P then f h else 0| = if h : P then |f h| else 0 := fun P _ f => by split_ifs <;> simp
  have h1 : ∑ r : Fin 9, (|if h : r.val + 1 < 9 then y.s0 ⟨r.val + 1, h⟩ 2 else 0| +
      |if h : 0 < r.val then y.s0 ⟨r.val - 1, by omega⟩ 0 else 0|) ≤
      ∑ r : Fin 9, (|y.s0 r 0| + |y.s0 r 2|) := by
    simp only [Finset.sum_add_distrib]
    have ha : ∑ r : Fin 9, |if h : r.val + 1 < 9 then y.s0 ⟨r.val + 1, h⟩ 2 else 0| ≤ ∑ r : Fin 9, |y.s0 r 2| := by
      have hrew : ∀ r : Fin 9, |if h : r.val + 1 < 9 then y.s0 ⟨r.val + 1, h⟩ 2 else 0| =
          if h : r.val + 1 < 9 ∧ True then |y.s0 ⟨r.val + 1, h.1⟩ 2| else 0 := fun r => by split_ifs <;> simp_all
      simp_rw [hrew]; exact sum_fin9_shift_up (fun r => |y.s0 r 2|) (fun _ => abs_nonneg _) (fun _ => True)
    have hb : ∑ r : Fin 9, |if h : 0 < r.val then y.s0 ⟨r.val - 1, by omega⟩ 0 else 0| ≤ ∑ r : Fin 9, |y.s0 r 0| := by
      have hrew : ∀ r : Fin 9, |if h : 0 < r.val then y.s0 ⟨r.val - 1, by omega⟩ 0 else 0| =
          if h : 1 ≤ r.val then |y.s0 ⟨r.val - 1, by omega⟩ 0| else 0 := fun r => by
        by_cases h : 1 ≤ r.val
        · rw [dif_pos (by omega), dif_pos h]
        · rw [dif_neg (by omega), dif_neg h, abs_zero]
      simp_rw [hrew]; exact sum_fin9_shift_dn (fun r => |y.s0 r 0|) (fun _ => abs_nonneg _) 1 (le_refl 1)
    linarith
  have h2 : ∑ r : Fin 9, (|if h : r.val + 1 < 9 then y.s1 ⟨r.val + 1, h⟩ 3 else 0| +
      |if h : r.val + 1 < 9 ∧ 1 ≤ r.val then y.s1 ⟨r.val + 1, h.1⟩ 2 else 0| +
      |if h : 2 ≤ r.val then y.s1 ⟨r.val - 1, by omega⟩ 0 else 0| +
      |if h : 1 ≤ r.val then y.s0 ⟨r.val - 1, by omega⟩ 1 else 0|) ≤
      ∑ r : Fin 9, (|y.s0 r 1| + |y.s1 r 0| + |y.s1 r 2| + |y.s1 r 3|) := by
    simp only [Finset.sum_add_distrib]
    have ha : ∑ r : Fin 9, |if h : r.val + 1 < 9 then y.s1 ⟨r.val + 1, h⟩ 3 else 0| ≤ ∑ r : Fin 9, |y.s1 r 3| := by
      have hrew : ∀ r : Fin 9, |if h : r.val + 1 < 9 then y.s1 ⟨r.val + 1, h⟩ 3 else 0| =
          if h : r.val + 1 < 9 ∧ True then |y.s1 ⟨r.val + 1, h.1⟩ 3| else 0 := fun r => by split_ifs <;> simp_all
      simp_rw [hrew]; exact sum_fin9_shift_up (fun r => |y.s1 r 3|) (fun _ => abs_nonneg _) (fun _ => True)
    have hb : ∑ r : Fin 9, |if h : r.val + 1 < 9 ∧ 1 ≤ r.val then y.s1 ⟨r.val + 1, h.1⟩ 2 else 0| ≤ ∑ r : Fin 9, |y.s1 r 2| := by
      simp_rw [habs_dite]; exact sum_fin9_shift_up (fun r => |y.s1 r 2|) (fun _ => abs_nonneg _) (fun n => 1 ≤ n)
    have hc : ∑ r : Fin 9, |if h : 2 ≤ r.val then y.s1 ⟨r.val - 1, by omega⟩ 0 else 0| ≤ ∑ r : Fin 9, |y.s1 r 0| := by
      simp_rw [habs_dite]; exact sum_fin9_shift_dn (fun r => |y.s1 r 0|) (fun _ => abs_nonneg _) 2 (by omega)
    have hd : ∑ r : Fin 9, |if h : 1 ≤ r.val then y.s0 ⟨r.val - 1, by omega⟩ 1 else 0| ≤ ∑ r : Fin 9, |y.s0 r 1| := by
      simp_rw [habs_dite]; exact sum_fin9_shift_dn (fun r => |y.s0 r 1|) (fun _ => abs_nonneg _) 1 (le_refl 1)
    linarith
  have h3 : ∑ r : Fin 9, (|if h : r.val + 1 < 9 ∧ 1 ≤ r.val then y.s2 ⟨r.val + 1, h.1⟩ 2 else 0| +
      |if h : r.val + 1 < 9 ∧ 2 ≤ r.val then y.s2 ⟨r.val + 1, h.1⟩ 1 else 0| +
      |if h : 3 ≤ r.val then y.s2 ⟨r.val - 1, by omega⟩ 0 else 0| +
      |if h : 2 ≤ r.val then y.s1 ⟨r.val - 1, by omega⟩ 1 else 0|) ≤
      ∑ r : Fin 9, (|y.s1 r 1| + |y.s2 r 0| + |y.s2 r 1| + |y.s2 r 2|) := by
    simp only [Finset.sum_add_distrib]
    have ha : ∑ r : Fin 9, |if h : r.val + 1 < 9 ∧ 1 ≤ r.val then y.s2 ⟨r.val + 1, h.1⟩ 2 else 0| ≤ ∑ r : Fin 9, |y.s2 r 2| := by
      simp_rw [habs_dite]; exact sum_fin9_shift_up (fun r => |y.s2 r 2|) (fun _ => abs_nonneg _) (fun n => 1 ≤ n)
    have hb : ∑ r : Fin 9, |if h : r.val + 1 < 9 ∧ 2 ≤ r.val then y.s2 ⟨r.val + 1, h.1⟩ 1 else 0| ≤ ∑ r : Fin 9, |y.s2 r 1| := by
      simp_rw [habs_dite]; exact sum_fin9_shift_up (fun r => |y.s2 r 1|) (fun _ => abs_nonneg _) (fun n => 2 ≤ n)
    have hc : ∑ r : Fin 9, |if h : 3 ≤ r.val then y.s2 ⟨r.val - 1, by omega⟩ 0 else 0| ≤ ∑ r : Fin 9, |y.s2 r 0| := by
      simp_rw [habs_dite]; exact sum_fin9_shift_dn (fun r => |y.s2 r 0|) (fun _ => abs_nonneg _) 3 (by omega)
    have hd : ∑ r : Fin 9, |if h : 2 ≤ r.val then y.s1 ⟨r.val - 1, by omega⟩ 1 else 0| ≤ ∑ r : Fin 9, |y.s1 r 1| := by
      simp_rw [habs_dite]; exact sum_fin9_shift_dn (fun r => |y.s1 r 1|) (fun _ => abs_nonneg _) 2 (by omega)
    linarith
  linarith

lemma stepExact_sub (R : ℝ) (t : Nat) (x y : SymState) :
    (stepExact R t x).sub (stepExact R t y) = stepExact R t (x.sub y) := by
  ext r p
  · unfold SymState.sub stepExact toggleSym applyCoinExact coinK0Exact coinK1Exact
    fin_cases p <;> dsimp only <;> split_ifs <;> ring
  · unfold SymState.sub stepExact toggleSym applyCoinExact coinK0Exact coinK1Exact coinK2
    fin_cases p <;> dsimp only <;> split_ifs <;> ring
  · unfold SymState.sub stepExact toggleSym applyCoinExact coinK1Exact coinK2
    fin_cases p <;> dsimp only <;> split_ifs <;> ring

lemma stepExact_sub_stepIdeal (R : ℝ) (t : Nat) (x : SymState) :
    (stepExact R t x).sub (stepIdeal t x) =
      toggleSym ((applyCoinExact R t x).sub (applyCoinIdeal t x)) := by
  ext r p <;> unfold SymState.sub stepExact stepIdeal toggleSym <;>
    fin_cases p <;> dsimp only <;> split_ifs <;> ring

-- Elementary sqrt bounds for `R ≥ 100` and `r ≤ 8`!
private lemma sqrt_R_bounds {R : ℝ} (hR : 100 ≤ R) {r : Nat} (hr : r ≤ 8) :
    let u0_0 := Real.sqrt ((R - 2 - (r : ℝ)) / (R - (r : ℝ)))
    let u1s_0 := Real.sqrt (2 * R / (R - (r : ℝ)))
    let u0_1 := Real.sqrt ((R - 1 - (r : ℝ)) / (R - (r : ℝ)))
    let u1s_1 := Real.sqrt (R / (R - (r : ℝ)))
    (0 ≤ u0_0 ∧ u0_0 ≤ 1 ∧ 0 ≤ 1 - u0_0 ∧ 1 - u0_0 ≤ 4 / R ∧ 1 - u0_0 ^ 2 ≤ 4 / R) ∧
    (Real.sqrt 2 ≤ u1s_0 ∧ u1s_0 ≤ 3 / 2 ∧ u1s_0 - Real.sqrt 2 ≤ 32 / R ∧ u1s_0 ^ 2 / R ≤ 4 / R) ∧
    (0 ≤ u0_1 ∧ u0_1 ≤ 1 ∧ 0 ≤ 1 - u0_1 ∧ 1 - u0_1 ≤ 2 / R ∧ 1 - u0_1 ^ 2 ≤ 2 / R) ∧
    (1 ≤ u1s_1 ∧ u1s_1 ≤ 6 / 5 ∧ u1s_1 - 1 ≤ 16 / R ∧ u1s_1 ^ 2 / R ≤ 2 / R) := by
  dsimp only
  have hrR : (r : ℝ) ≤ 8 := by exact_mod_cast hr
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by positivity
  have hR_pos : 0 < R := by linarith
  have hRmr_pos : 0 < R - (r : ℝ) := by linarith
  have hRmr_ge : R / 2 ≤ R - (r : ℝ) := by linarith
  have hs2_le : Real.sqrt 2 ≤ 3 / 2 := by
    have h : (2 : ℝ) ≤ (3 / 2) ^ 2 := by norm_num
    have := Real.sqrt_le_sqrt h; rwa [Real.sqrt_sq (by norm_num)] at this
  -- u0_0 bounds
  have hu00_sq : Real.sqrt ((R - 2 - (r : ℝ)) / (R - (r : ℝ))) ^ 2 = (R - 2 - (r : ℝ)) / (R - (r : ℝ)) :=
    Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hRmr_pos))
  have hu00_le1 : Real.sqrt ((R - 2 - (r : ℝ)) / (R - (r : ℝ))) ≤ 1 := by
    calc Real.sqrt ((R - 2 - (r : ℝ)) / (R - (r : ℝ))) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (by rw [div_le_one hRmr_pos]; linarith)
      _ = 1 := Real.sqrt_one
  have h1mu00_sq : 1 - Real.sqrt ((R - 2 - (r : ℝ)) / (R - (r : ℝ))) ^ 2 ≤ 4 / R := by
    rw [hu00_sq]
    have heq : 1 - (R - 2 - (r : ℝ)) / (R - (r : ℝ)) = 2 / (R - (r : ℝ)) := by
      field_simp [ne_of_gt hRmr_pos]
    rw [heq, div_le_div_iff₀ hRmr_pos hR_pos]; linarith
  have h1mu00 : 1 - Real.sqrt ((R - 2 - (r : ℝ)) / (R - (r : ℝ))) ≤ 4 / R := by
    have hnn := Real.sqrt_nonneg ((R - 2 - (r : ℝ)) / (R - (r : ℝ)))
    nlinarith only [hu00_le1, h1mu00_sq, hnn]
  -- u1s_0 bounds
  have hu10_sq : Real.sqrt (2 * R / (R - (r : ℝ))) ^ 2 = 2 * R / (R - (r : ℝ)) :=
    Real.sq_sqrt (div_nonneg (by positivity) (le_of_lt hRmr_pos))
  have hu10_ge : Real.sqrt 2 ≤ Real.sqrt (2 * R / (R - (r : ℝ))) :=
    Real.sqrt_le_sqrt (by rw [le_div_iff₀ hRmr_pos]; linarith)
  have hu10_le : Real.sqrt (2 * R / (R - (r : ℝ))) ≤ 3 / 2 := by
    have h : 2 * R / (R - (r : ℝ)) ≤ (3 / 2) ^ 2 := by rw [div_le_iff₀ hRmr_pos]; linarith
    have := Real.sqrt_le_sqrt h; rwa [Real.sqrt_sq (by norm_num)] at this
  have hu10_diff : Real.sqrt (2 * R / (R - (r : ℝ))) - Real.sqrt 2 ≤ 32 / R := by
    have hsq : Real.sqrt (2 * R / (R - (r : ℝ))) ^ 2 - Real.sqrt 2 ^ 2 = 2 * (r : ℝ) / (R - (r : ℝ)) := by
      rw [hu10_sq, Real.sq_sqrt (by norm_num)]; field_simp [ne_of_gt hRmr_pos]; ring
    have h2r : 2 * (r : ℝ) / (R - (r : ℝ)) ≤ 32 / R := by
      rw [div_le_div_iff₀ hRmr_pos hR_pos]; nlinarith only [hrR, hr_nn, hR, hRmr_pos]
    have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ^ 2 ≤ 2 by norm_num); rwa [Real.sqrt_sq (by norm_num)] at this
    nlinarith only [hsq, h2r, hu10_ge, hs2_ge1]
  have hu10_div : Real.sqrt (2 * R / (R - (r : ℝ))) ^ 2 / R ≤ 4 / R := by
    rw [hu10_sq]
    have heq : 2 * R / (R - (r : ℝ)) / R = 2 / (R - (r : ℝ)) := by field_simp [ne_of_gt hR_pos, ne_of_gt hRmr_pos]; ring
    rw [heq, div_le_div_iff₀ hRmr_pos hR_pos]; linarith
  -- u0_1 bounds
  have hu01_sq : Real.sqrt ((R - 1 - (r : ℝ)) / (R - (r : ℝ))) ^ 2 = (R - 1 - (r : ℝ)) / (R - (r : ℝ)) :=
    Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hRmr_pos))
  have hu01_le1 : Real.sqrt ((R - 1 - (r : ℝ)) / (R - (r : ℝ))) ≤ 1 := by
    calc Real.sqrt ((R - 1 - (r : ℝ)) / (R - (r : ℝ))) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (by rw [div_le_one hRmr_pos]; linarith)
      _ = 1 := Real.sqrt_one
  have h1mu01_sq : 1 - Real.sqrt ((R - 1 - (r : ℝ)) / (R - (r : ℝ))) ^ 2 ≤ 2 / R := by
    rw [hu01_sq]
    have heq : 1 - (R - 1 - (r : ℝ)) / (R - (r : ℝ)) = 1 / (R - (r : ℝ)) := by
      field_simp [ne_of_gt hRmr_pos]
    rw [heq, div_le_div_iff₀ hRmr_pos hR_pos]; linarith
  have h1mu01 : 1 - Real.sqrt ((R - 1 - (r : ℝ)) / (R - (r : ℝ))) ≤ 2 / R := by
    have hnn := Real.sqrt_nonneg ((R - 1 - (r : ℝ)) / (R - (r : ℝ)))
    nlinarith only [hu01_le1, h1mu01_sq, hnn]
  -- u1s_1 bounds
  have hu11_sq : Real.sqrt (R / (R - (r : ℝ))) ^ 2 = R / (R - (r : ℝ)) :=
    Real.sq_sqrt (div_nonneg (le_of_lt hR_pos) (le_of_lt hRmr_pos))
  have hu11_ge : 1 ≤ Real.sqrt (R / (R - (r : ℝ))) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (R / (R - (r : ℝ))) := Real.sqrt_le_sqrt (by rw [one_le_div hRmr_pos]; linarith)
  have hu11_le : Real.sqrt (R / (R - (r : ℝ))) ≤ 6 / 5 := by
    have h : R / (R - (r : ℝ)) ≤ (6 / 5) ^ 2 := by rw [div_le_iff₀ hRmr_pos]; linarith
    have := Real.sqrt_le_sqrt h; rwa [Real.sqrt_sq (by norm_num)] at this
  have hu11_diff : Real.sqrt (R / (R - (r : ℝ))) - 1 ≤ 16 / R := by
    have hsq : Real.sqrt (R / (R - (r : ℝ))) ^ 2 - 1 = (r : ℝ) / (R - (r : ℝ)) := by
      rw [hu11_sq]; field_simp [ne_of_gt hRmr_pos]
    have h1r : (r : ℝ) / (R - (r : ℝ)) ≤ 16 / R := by
      rw [div_le_div_iff₀ hRmr_pos hR_pos]; nlinarith only [hrR, hr_nn, hR, hRmr_pos]
    nlinarith only [hsq, h1r, hu11_ge]
  have hu11_div : Real.sqrt (R / (R - (r : ℝ))) ^ 2 / R ≤ 2 / R := by
    rw [hu11_sq]
    have heq : R / (R - (r : ℝ)) / R = 1 / (R - (r : ℝ)) := by field_simp [ne_of_gt hR_pos, ne_of_gt hRmr_pos]; ring
    rw [heq, div_le_div_iff₀ hRmr_pos hR_pos]; linarith
  exact ⟨⟨Real.sqrt_nonneg _, hu00_le1, by linarith, h1mu00, h1mu00_sq⟩,
    ⟨hu10_ge, hu10_le, hu10_diff, hu10_div⟩,
    ⟨Real.sqrt_nonneg _, hu01_le1, by linarith, h1mu01, h1mu01_sq⟩,
    ⟨hu11_ge, hu11_le, hu11_diff, hu11_div⟩⟩

private lemma hk0_lip {R : ℝ} (hR : 100 ≤ R) (t : Nat) (x : SymState) (r : Fin 9) :
    let res := coinK0Exact R t r.val (x.s0 r 0) (x.s0 r 1) (x.s0 r 2)
    16 * (|res.1| + |res.2.2|) + 4 * |res.2.1| ≤
      3 * (16 * (|x.s0 r 0| + |x.s0 r 2|) + 4 * |x.s0 r 1|) := by
    dsimp only [coinK0Exact]
    have hb := (sqrt_R_bounds hR (by omega : r.val ≤ 8))
    set u0 := Real.sqrt ((R - 2 - (r.val : ℝ)) / (R - (r.val : ℝ)))
    set u1s := Real.sqrt (2 * R / (R - (r.val : ℝ)))
    have hu0_0 : 0 ≤ u0 := hb.1.1
    have hu0_1 : u0 ≤ 1 := hb.1.2.1
    have hu1_0 : 0 ≤ u1s := le_trans (Real.sqrt_nonneg 2) hb.2.1.1
    have hu1_le : u1s ≤ 3 / 2 := hb.2.1.2.1
    have hu1_div : u1s / R ≤ 2 / 100 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hu1s_sq_R : u1s ^ 2 / R ≤ 4 / 100 := by
      have h1 := hb.2.1.2.2.2
      have h2 : 4 / R ≤ 4 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR
      linarith
    set a := x.s0 r 0; set b := x.s0 r 1; set d := x.s0 r 2
    have hcs : (if r.val = 0 then (1 : ℝ) else cleanCos t) = 1 ∧ (if r.val = 0 then (0 : ℝ) else cleanSin t) = 0 ∨
        (if r.val = 0 then (1 : ℝ) else cleanCos t) = 0 ∧ (if r.val = 0 then (0 : ℝ) else cleanSin t) = 1 ∨
        (if r.val = 0 then (1 : ℝ) else cleanCos t) = 0 ∧ (if r.val = 0 then (0 : ℝ) else cleanSin t) = -1 := by
      by_cases hr0 : r.val = 0
      · left; simp [hr0]
      · simp only [hr0, ↓reduceIte]; exact clean_cs_cases t
    rcases hcs with ⟨hc, hs⟩ | ⟨hc, hs⟩ | ⟨hc, hs⟩ <;> rw [hc, hs]
    · -- (cc, sc) = (1, 0)
      have ha1 : |u0 * (1 * (u0 * a + u1s / R * b) - 0 * d) - u1s / R * -(-u1s * a + u0 * b)| ≤
          (1 + 4 / 100) * |a| + (4 / 100) * |b| := by
        have heq : u0 * (1 * (u0 * a + u1s / R * b) - 0 * d) - u1s / R * -(-u1s * a + u0 * b) =
            (u0 ^ 2 - u1s ^ 2 / R) * a + (2 * u0 * (u1s / R)) * b := by ring
        rw [heq]
        have h1 : |u0 ^ 2 - u1s ^ 2 / R| ≤ 1 + 4 / 100 := by
          rw [abs_le]; constructor <;> nlinarith only [hu0_0, hu0_1, hu1s_sq_R, show 0 ≤ u1s ^ 2 / R by positivity]
        have h2 : |2 * u0 * (u1s / R)| ≤ 4 / 100 := by
          rw [abs_of_nonneg (by positivity)]; nlinarith only [hu0_0, hu0_1, hu1_div, show 0 ≤ u1s / R by positivity]
        calc |(u0 ^ 2 - u1s ^ 2 / R) * a + 2 * u0 * (u1s / R) * b|
            ≤ |(u0 ^ 2 - u1s ^ 2 / R) * a| + |2 * u0 * (u1s / R) * b| := abs_add_le _ _
          _ = |u0 ^ 2 - u1s ^ 2 / R| * |a| + |2 * u0 * (u1s / R)| * |b| := by rw [abs_mul, abs_mul]
          _ ≤ (1 + 4 / 100) * |a| + (4 / 100) * |b| := by
              nlinarith only [h1, h2, abs_nonneg a, abs_nonneg b]
      have hb1 : |u1s * (1 * (u0 * a + u1s / R * b) - 0 * d) + u0 * -(-u1s * a + u0 * b)| ≤
          3 * |a| + (1 + 4 / 100) * |b| := by
        have heq : u1s * (1 * (u0 * a + u1s / R * b) - 0 * d) + u0 * -(-u1s * a + u0 * b) =
            (2 * u1s * u0) * a + (u1s ^ 2 / R - u0 ^ 2) * b := by ring
        rw [heq]
        have h1 : |2 * u1s * u0| ≤ 3 := by rw [abs_of_nonneg (by positivity)]; nlinarith only [hu0_0, hu0_1, hu1_0, hu1_le]
        have h2 : |u1s ^ 2 / R - u0 ^ 2| ≤ 1 + 4 / 100 := by rw [abs_le]; constructor <;> nlinarith only [hu0_0, hu0_1, hu1s_sq_R, show 0 ≤ u1s ^ 2 / R by positivity]
        calc |2 * u1s * u0 * a + (u1s ^ 2 / R - u0 ^ 2) * b|
            ≤ |2 * u1s * u0| * |a| + |u1s ^ 2 / R - u0 ^ 2| * |b| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ 3 * |a| + (1 + 4 / 100) * |b| := by nlinarith only [h1, h2, abs_nonneg a, abs_nonneg b]
      have hd1 : |0 * (u0 * a + u1s / R * b) + 1 * d| = |d| := by ring_nf
      linarith only [ha1, hb1, hd1, abs_nonneg a, abs_nonneg b, abs_nonneg d]
    · -- (cc, sc) = (0, 1)
      have ha1 : |u0 * (0 * (u0 * a + u1s / R * b) - 1 * d) - u1s / R * -(-u1s * a + u0 * b)| ≤
          (4 / 100) * |a| + (2 / 100) * |b| + 1 * |d| := by
        have heq : u0 * (0 * (u0 * a + u1s / R * b) - 1 * d) - u1s / R * -(-u1s * a + u0 * b) =
            -(u1s ^ 2 / R) * a + (u0 * (u1s / R)) * b + (-u0) * d := by ring
        rw [heq]
        have h1 : |-(u1s ^ 2 / R)| ≤ 4 / 100 := by rw [abs_neg, abs_of_nonneg (by positivity)]; exact hu1s_sq_R
        have h2 : |u0 * (u1s / R)| ≤ 2 / 100 := by rw [abs_of_nonneg (by positivity)]; nlinarith only [hu0_0, hu0_1, hu1_div, show 0 ≤ u1s / R by positivity]
        have h3 : |-u0| ≤ 1 := by rw [abs_neg, abs_of_nonneg hu0_0]; exact hu0_1
        calc |-(u1s ^ 2 / R) * a + u0 * (u1s / R) * b + -u0 * d|
            ≤ |-(u1s ^ 2 / R) * a + u0 * (u1s / R) * b| + |-u0 * d| := abs_add_le _ _
          _ ≤ |-(u1s ^ 2 / R)| * |a| + |u0 * (u1s / R)| * |b| + |-u0| * |d| := by
              have := abs_add_le (-(u1s ^ 2 / R) * a) (u0 * (u1s / R) * b)
              simp only [abs_mul] at this ⊢; linarith
          _ ≤ (4 / 100) * |a| + (2 / 100) * |b| + 1 * |d| := by
              nlinarith only [h1, h2, h3, abs_nonneg a, abs_nonneg b, abs_nonneg d]
      have hb1 : |u1s * (0 * (u0 * a + u1s / R * b) - 1 * d) + u0 * -(-u1s * a + u0 * b)| ≤
          (3 / 2) * |a| + 1 * |b| + (3 / 2) * |d| := by
        have heq : u1s * (0 * (u0 * a + u1s / R * b) - 1 * d) + u0 * -(-u1s * a + u0 * b) =
            (u0 * u1s) * a + (-u0 ^ 2) * b + (-u1s) * d := by ring
        rw [heq]
        have h1 : |u0 * u1s| ≤ 3 / 2 := by rw [abs_of_nonneg (by positivity)]; nlinarith only [hu0_0, hu0_1, hu1_0, hu1_le]
        have h2 : |-u0 ^ 2| ≤ 1 := by rw [abs_neg, abs_of_nonneg (sq_nonneg u0)]; nlinarith only [hu0_0, hu0_1]
        have h3 : |-u1s| ≤ 3 / 2 := by rw [abs_neg, abs_of_nonneg hu1_0]; exact hu1_le
        calc |u0 * u1s * a + -u0 ^ 2 * b + -u1s * d|
            ≤ |u0 * u1s| * |a| + |-u0 ^ 2| * |b| + |-u1s| * |d| := by
              have hA := abs_add_le (u0 * u1s * a + -u0 ^ 2 * b) (-u1s * d)
              have hB := abs_add_le (u0 * u1s * a) (-u0 ^ 2 * b)
              simp only [abs_mul] at hA hB ⊢; linarith
          _ ≤ (3 / 2) * |a| + 1 * |b| + (3 / 2) * |d| := by
              nlinarith only [h1, h2, h3, abs_nonneg a, abs_nonneg b, abs_nonneg d]
      have hd1 : |1 * (u0 * a + u1s / R * b) + 0 * d| ≤ 1 * |a| + (2 / 100) * |b| := by
        have heq : 1 * (u0 * a + u1s / R * b) + 0 * d = u0 * a + (u1s / R) * b := by ring
        rw [heq]
        have h1 := abs_add_le (u0 * a) ((u1s / R) * b)
        rw [abs_mul, abs_mul, abs_of_nonneg hu0_0, abs_of_nonneg (by positivity : 0 ≤ u1s / R)] at h1
        nlinarith only [h1, hu0_1, hu1_div, abs_nonneg a, abs_nonneg b]
      linarith only [ha1, hb1, hd1, abs_nonneg a, abs_nonneg b, abs_nonneg d]
    · -- (cc, sc) = (0, -1)
      have ha1 : |u0 * (0 * (u0 * a + u1s / R * b) - -1 * d) - u1s / R * -(-u1s * a + u0 * b)| ≤
          (4 / 100) * |a| + (2 / 100) * |b| + 1 * |d| := by
        have heq : u0 * (0 * (u0 * a + u1s / R * b) - -1 * d) - u1s / R * -(-u1s * a + u0 * b) =
            -(u1s ^ 2 / R) * a + (u0 * (u1s / R)) * b + u0 * d := by ring
        rw [heq]
        have h1 : |-(u1s ^ 2 / R)| ≤ 4 / 100 := by rw [abs_neg, abs_of_nonneg (by positivity)]; exact hu1s_sq_R
        have h2 : |u0 * (u1s / R)| ≤ 2 / 100 := by rw [abs_of_nonneg (by positivity)]; nlinarith only [hu0_0, hu0_1, hu1_div, show 0 ≤ u1s / R by positivity]
        have h3 : |u0| ≤ 1 := by rw [abs_of_nonneg hu0_0]; exact hu0_1
        calc |-(u1s ^ 2 / R) * a + u0 * (u1s / R) * b + u0 * d|
            ≤ |-(u1s ^ 2 / R)| * |a| + |u0 * (u1s / R)| * |b| + |u0| * |d| := by
              have hA := abs_add_le (-(u1s ^ 2 / R) * a + u0 * (u1s / R) * b) (u0 * d)
              have hB := abs_add_le (-(u1s ^ 2 / R) * a) (u0 * (u1s / R) * b)
              simp only [abs_mul] at hA hB ⊢; linarith
          _ ≤ (4 / 100) * |a| + (2 / 100) * |b| + 1 * |d| := by
              nlinarith only [h1, h2, h3, abs_nonneg a, abs_nonneg b, abs_nonneg d]
      have hb1 : |u1s * (0 * (u0 * a + u1s / R * b) - -1 * d) + u0 * -(-u1s * a + u0 * b)| ≤
          (3 / 2) * |a| + 1 * |b| + (3 / 2) * |d| := by
        have heq : u1s * (0 * (u0 * a + u1s / R * b) - -1 * d) + u0 * -(-u1s * a + u0 * b) =
            (u0 * u1s) * a + (-u0 ^ 2) * b + u1s * d := by ring
        rw [heq]
        have h1 : |u0 * u1s| ≤ 3 / 2 := by rw [abs_of_nonneg (by positivity)]; nlinarith only [hu0_0, hu0_1, hu1_0, hu1_le]
        have h2 : |-u0 ^ 2| ≤ 1 := by rw [abs_neg, abs_of_nonneg (sq_nonneg u0)]; nlinarith only [hu0_0, hu0_1]
        have h3 : |u1s| ≤ 3 / 2 := by rw [abs_of_nonneg hu1_0]; exact hu1_le
        calc |u0 * u1s * a + -u0 ^ 2 * b + u1s * d|
            ≤ |u0 * u1s| * |a| + |-u0 ^ 2| * |b| + |u1s| * |d| := by
              have hA := abs_add_le (u0 * u1s * a + -u0 ^ 2 * b) (u1s * d)
              have hB := abs_add_le (u0 * u1s * a) (-u0 ^ 2 * b)
              simp only [abs_mul] at hA hB ⊢; linarith
          _ ≤ (3 / 2) * |a| + 1 * |b| + (3 / 2) * |d| := by
              nlinarith only [h1, h2, h3, abs_nonneg a, abs_nonneg b, abs_nonneg d]
      have hd1 : |-1 * (u0 * a + u1s / R * b) + 0 * d| ≤ 1 * |a| + (2 / 100) * |b| := by
        have heq : -1 * (u0 * a + u1s / R * b) + 0 * d = (-u0) * a + (-(u1s / R)) * b := by ring
        rw [heq]
        have h1 := abs_add_le ((-u0) * a) ((-(u1s / R)) * b)
        rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_of_nonneg hu0_0, abs_of_nonneg (by positivity : 0 ≤ u1s / R)] at h1
        nlinarith only [h1, hu0_1, hu1_div, abs_nonneg a, abs_nonneg b]
      linarith only [ha1, hb1, hd1, abs_nonneg a, abs_nonneg b, abs_nonneg d]

private lemma hk1_lip_0s {R u0 u1s w0 w1 a b d0 d1 s : ℝ}
    (hu0_0 : 0 ≤ u0) (hu0_1 : u0 ≤ 1) (hu1_0 : 0 ≤ u1s) (hu1_le : u1s ≤ 6 / 5)
    (hu1_div : u1s / R ≤ 2 / 100) (hu1_div_nn : 0 ≤ u1s / R)
    (hu1s_sq_R : u1s ^ 2 / R ≤ 2 / 100) (hu1s_sq_nn : 0 ≤ u1s ^ 2 / R)
    (hw0_0 : 0 ≤ w0) (hw1_0 : 0 ≤ w1) (hw_sum_le : w0 + w1 ≤ 3 / 2)
    (hcR_le : |w0 * d0 + w1 * d1| ≤ |d0| + |d1|)
    (hcRp_rot : |w1 * (-w1 * d0 + w0 * d1)| + |w0 * (-w1 * d0 + w0 * d1)| ≤ (3 / 2) * (|d0| + |d1|))
    (hs : s = 1 ∨ s = -1) :
    let cF := u0 * a + u1s / R * b
    let cR := w0 * d0 + w1 * d1
    let cRp := -w1 * d0 + w0 * d1
    4 * (|u0 * (0 * cF - s * cR) - u1s / R * -(-u1s * a + u0 * b)| +
         |w0 * (s * cF + 0 * cR) - w1 * cRp| +
         |w1 * (s * cF + 0 * cR) + w0 * cRp|) +
      |u1s * (0 * cF - s * cR) + u0 * -(-u1s * a + u0 * b)| ≤
      3 * (4 * (|a| + |d0| + |d1|) + |b|) := by
  dsimp only
  set cR := w0 * d0 + w1 * d1; set cRp := -w1 * d0 + w0 * d1
  have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have ha1 : |u0 * (0 * (u0 * a + u1s / R * b) - s * cR) - u1s / R * -(-u1s * a + u0 * b)| ≤
      (2 / 100) * |a| + (2 / 100) * |b| + 1 * (|d0| + |d1|) := by
    have heq : u0 * (0 * (u0 * a + u1s / R * b) - s * cR) - u1s / R * -(-u1s * a + u0 * b) =
        -(u1s ^ 2 / R) * a + (u0 * (u1s / R)) * b + (-s * u0) * cR := by ring
    rw [heq]
    have h1 : |-(u1s ^ 2 / R)| ≤ 2 / 100 := by rw [abs_neg, abs_of_nonneg hu1s_sq_nn]; exact hu1s_sq_R
    have h2 : |u0 * (u1s / R)| ≤ 2 / 100 := by rw [abs_of_nonneg (mul_nonneg hu0_0 hu1_div_nn)]; nlinarith only [hu0_0, hu0_1, hu1_div, hu1_div_nn]
    have h3 : |-s * u0| ≤ 1 := by rw [abs_mul, abs_neg, habs_s, one_mul, abs_of_nonneg hu0_0]; exact hu0_1
    calc |-(u1s ^ 2 / R) * a + u0 * (u1s / R) * b + (-s * u0) * cR|
        ≤ |-(u1s ^ 2 / R)| * |a| + |u0 * (u1s / R)| * |b| + |-s * u0| * |cR| := by
          rw [← abs_mul, ← abs_mul, ← abs_mul]; exact le_trans (abs_add_le _ _) (add_le_add_right (abs_add_le _ _) _)
      _ ≤ (2 / 100) * |a| + (2 / 100) * |b| + 1 * (|d0| + |d1|) := by
          nlinarith only [h1, h2, h3, abs_nonneg a, abs_nonneg b, abs_nonneg cR, hcR_le]
  have hb1 : |u1s * (0 * (u0 * a + u1s / R * b) - s * cR) + u0 * -(-u1s * a + u0 * b)| ≤
      (6 / 5) * |a| + 1 * |b| + (6 / 5) * (|d0| + |d1|) := by
    have heq : u1s * (0 * (u0 * a + u1s / R * b) - s * cR) + u0 * -(-u1s * a + u0 * b) =
        (u0 * u1s) * a + (-u0 ^ 2) * b + (-s * u1s) * cR := by ring
    rw [heq]
    have h1 : |u0 * u1s| ≤ 6 / 5 := by rw [abs_of_nonneg (mul_nonneg hu0_0 hu1_0)]; nlinarith only [hu0_0, hu0_1, hu1_0, hu1_le]
    have h2 : |-u0 ^ 2| ≤ 1 := by rw [abs_neg, abs_of_nonneg (sq_nonneg u0)]; nlinarith only [hu0_0, hu0_1]
    have h3 : |-s * u1s| ≤ 6 / 5 := by rw [abs_mul, abs_neg, habs_s, one_mul, abs_of_nonneg hu1_0]; exact hu1_le
    calc |u0 * u1s * a + -u0 ^ 2 * b + (-s * u1s) * cR|
        ≤ |u0 * u1s| * |a| + |-u0 ^ 2| * |b| + |-s * u1s| * |cR| := by
          rw [← abs_mul, ← abs_mul, ← abs_mul]; exact le_trans (abs_add_le _ _) (add_le_add_right (abs_add_le _ _) _)
      _ ≤ (6 / 5) * |a| + 1 * |b| + (6 / 5) * (|d0| + |d1|) := by
          nlinarith only [h1, h2, h3, abs_nonneg a, abs_nonneg b, abs_nonneg cR, hcR_le]
  have hcF_le : |s * (u0 * a + u1s / R * b) + 0 * cR| ≤ |a| + (2 / 100) * |b| := by
    have heq : s * (u0 * a + u1s / R * b) + 0 * cR = s * (u0 * a + (u1s / R) * b) := by ring
    rw [heq, abs_mul, habs_s, one_mul]
    have h := abs_add_le (u0 * a) ((u1s / R) * b)
    rw [abs_mul, abs_mul, abs_of_nonneg hu0_0, abs_of_nonneg hu1_div_nn] at h
    nlinarith only [h, hu0_1, hu1_div, abs_nonneg a, abs_nonneg b]
  have hd_sum : |w0 * (s * (u0 * a + u1s / R * b) + 0 * cR) - w1 * cRp| +
      |w1 * (s * (u0 * a + u1s / R * b) + 0 * cR) + w0 * cRp| ≤
      (3 / 2) * (|a| + (2 / 100) * |b|) + (3 / 2) * (|d0| + |d1|) := by
    have hA := abs_sub (w0 * (s * (u0 * a + u1s / R * b) + 0 * cR)) (w1 * cRp)
    have hB := abs_add_le (w1 * (s * (u0 * a + u1s / R * b) + 0 * cR)) (w0 * cRp)
    rw [abs_mul, abs_of_nonneg hw0_0] at hA
    rw [abs_mul, abs_of_nonneg hw1_0] at hB
    nlinarith only [hA, hB, hcF_le, hcRp_rot, hw_sum_le, abs_nonneg (s * (u0 * a + u1s / R * b) + 0 * cR)]
  linarith only [ha1, hb1, hd_sum, abs_nonneg a, abs_nonneg b, abs_nonneg d0, abs_nonneg d1]

private lemma hk1_lip {R : ℝ} (hR : 100 ≤ R) (t : Nat) (x : SymState) (r : Fin 9) :
    let res := coinK1Exact R t r.val (x.s1 r 0) (x.s1 r 1) (x.s1 r 2) (x.s1 r 3)
    4 * (|res.1| + |res.2.2.1| + |res.2.2.2|) + |res.2.1| ≤
      3 * (4 * (|x.s1 r 0| + |x.s1 r 2| + |x.s1 r 3|) + |x.s1 r 1|) := by
    dsimp only [coinK1Exact]
    by_cases hr0 : r.val = 0
    · simp only [hr0, ↓reduceIte, abs_zero]
      have := abs_nonneg (x.s1 r 0); have := abs_nonneg (x.s1 r 1)
      have := abs_nonneg (x.s1 r 2); have := abs_nonneg (x.s1 r 3); linarith
    · simp only [hr0, ↓reduceIte]
      have hb := (sqrt_R_bounds hR (by omega : r.val ≤ 8))
      set u0 := Real.sqrt ((R - 1 - (r.val : ℝ)) / (R - (r.val : ℝ)))
      set u1s := Real.sqrt (R / (R - (r.val : ℝ)))
      set w0 := Real.sqrt (((r.val : ℝ) - 1) / (r.val : ℝ))
      set w1 := Real.sqrt (1 / (r.val : ℝ))
      have hu0_0 : 0 ≤ u0 := hb.2.2.1.1
      have hu0_1 : u0 ≤ 1 := hb.2.2.1.2.1
      have hu1_0 : 0 ≤ u1s := by linarith [hb.2.2.2.1]
      have hu1_le : u1s ≤ 6 / 5 := hb.2.2.2.2.1
      have hu1_div : u1s / R ≤ 2 / 100 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hu1s_sq_R : u1s ^ 2 / R ≤ 2 / 100 := by
        have h1 := hb.2.2.2.2.2.2
        have h2 : 2 / R ≤ 2 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR
        linarith
      have hr_pos : (0 : ℝ) < (r.val : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
      have hr_ge1 : (1 : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
      have hw0_sq : w0 ^ 2 = ((r.val : ℝ) - 1) / (r.val : ℝ) := Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hr_pos))
      have hw1_sq : w1 ^ 2 = 1 / (r.val : ℝ) := Real.sq_sqrt (by positivity)
      have hw_sum_sq : w0 ^ 2 + w1 ^ 2 = 1 := by rw [hw0_sq, hw1_sq]; field_simp [ne_of_gt hr_pos]
      have hw0_0 : 0 ≤ w0 := Real.sqrt_nonneg _
      have hw1_0 : 0 ≤ w1 := Real.sqrt_nonneg _
      have hw_sum_le : w0 + w1 ≤ 3 / 2 := by
        have hsq : (w0 + w1) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith only [sq_nonneg (w0 - w1), hw_sum_sq]
        have := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at this
      have hw0_le1 : w0 ≤ 1 := by nlinarith only [hw_sum_sq, hw1_0, hw0_0]
      have hw1_le1 : w1 ≤ 1 := by nlinarith only [hw_sum_sq, hw0_0, hw1_0]
      set a := x.s1 r 0; set b := x.s1 r 1; set d0 := x.s1 r 2; set d1 := x.s1 r 3
      set cR := w0 * d0 + w1 * d1
      set cRp := -w1 * d0 + w0 * d1
      have hcR_le : |cR| ≤ |d0| + |d1| := by
        calc |w0 * d0 + w1 * d1| ≤ |w0| * |d0| + |w1| * |d1| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ 1 * |d0| + 1 * |d1| := by
              rw [abs_of_nonneg hw0_0, abs_of_nonneg hw1_0]; nlinarith only [hw0_le1, hw1_le1, abs_nonneg d0, abs_nonneg d1]
          _ = |d0| + |d1| := by ring
      have hcRp_rot : |w1 * cRp| + |w0 * cRp| ≤ (3 / 2) * (|d0| + |d1|) := by
        have h1 : |w1 * cRp| ≤ w1 ^ 2 * |d0| + (w0 * w1) * |d1| := by
          have heq : w1 * cRp = -(w1 ^ 2) * d0 + (w0 * w1) * d1 := by simp only [cRp]; ring
          rw [heq]
          have h := abs_add_le (-(w1 ^ 2) * d0) ((w0 * w1) * d1)
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg w1), abs_of_nonneg (mul_nonneg hw0_0 hw1_0)] at h
          exact h
        have h2 : |w0 * cRp| ≤ (w0 * w1) * |d0| + w0 ^ 2 * |d1| := by
          have heq : w0 * cRp = -(w0 * w1) * d0 + w0 ^ 2 * d1 := by simp only [cRp]; ring
          rw [heq]
          have h := abs_add_le (-(w0 * w1) * d0) (w0 ^ 2 * d1)
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hw0_0 hw1_0), abs_of_nonneg (sq_nonneg w0)] at h
          exact h
        have hww : w1 ^ 2 + w0 * w1 ≤ 3 / 2 ∧ w0 ^ 2 + w0 * w1 ≤ 3 / 2 := by
          constructor <;> nlinarith only [hw_sum_sq, sq_nonneg (w0 - w1)]
        nlinarith only [h1, h2, hww.1, hww.2, abs_nonneg d0, abs_nonneg d1]
      rcases clean_cs_cases t with ⟨hc, hs⟩ | ⟨hc, hs⟩ | ⟨hc, hs⟩ <;> rw [hc, hs]
      · -- (cc, sc) = (1, 0): `cRn = cR` so `d0n = d0, d1n = d1`!
        have hd0_eq : w0 * (0 * (u0 * a + u1s / R * b) + 1 * cR) - w1 * cRp = d0 := by
          have : w0 * cR - w1 * cRp = (w0 ^ 2 + w1 ^ 2) * d0 := by simp only [cR, cRp]; ring
          calc w0 * (0 * (u0 * a + u1s / R * b) + 1 * cR) - w1 * cRp
              = w0 * cR - w1 * cRp := by ring
            _ = (w0 ^ 2 + w1 ^ 2) * d0 := this
            _ = d0 := by rw [hw_sum_sq, one_mul]
        have hd1_eq : w1 * (0 * (u0 * a + u1s / R * b) + 1 * cR) + w0 * cRp = d1 := by
          have : w1 * cR + w0 * cRp = (w0 ^ 2 + w1 ^ 2) * d1 := by simp only [cR, cRp]; ring
          calc w1 * (0 * (u0 * a + u1s / R * b) + 1 * cR) + w0 * cRp
              = w1 * cR + w0 * cRp := by ring
            _ = (w0 ^ 2 + w1 ^ 2) * d1 := this
            _ = d1 := by rw [hw_sum_sq, one_mul]
        rw [hd0_eq, hd1_eq]
        have ha1 : |u0 * (1 * (u0 * a + u1s / R * b) - 0 * cR) - u1s / R * -(-u1s * a + u0 * b)| ≤
            (1 + 2 / 100) * |a| + (4 / 100) * |b| := by
          have heq : u0 * (1 * (u0 * a + u1s / R * b) - 0 * cR) - u1s / R * -(-u1s * a + u0 * b) =
              (u0 ^ 2 - u1s ^ 2 / R) * a + (2 * u0 * (u1s / R)) * b := by ring
          rw [heq]
          have h1 : |u0 ^ 2 - u1s ^ 2 / R| ≤ 1 + 2 / 100 := by rw [abs_le]; constructor <;> nlinarith only [hu0_0, hu0_1, hu1s_sq_R, show 0 ≤ u1s ^ 2 / R by positivity]
          have h2 : |2 * u0 * (u1s / R)| ≤ 4 / 100 := by rw [abs_of_nonneg (by positivity)]; nlinarith only [hu0_0, hu0_1, hu1_div, show 0 ≤ u1s / R by positivity]
          calc |(u0 ^ 2 - u1s ^ 2 / R) * a + 2 * u0 * (u1s / R) * b|
              ≤ |u0 ^ 2 - u1s ^ 2 / R| * |a| + |2 * u0 * (u1s / R)| * |b| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ (1 + 2 / 100) * |a| + (4 / 100) * |b| := by nlinarith only [h1, h2, abs_nonneg a, abs_nonneg b]
        have hb1 : |u1s * (1 * (u0 * a + u1s / R * b) - 0 * cR) + u0 * -(-u1s * a + u0 * b)| ≤
            (12 / 5) * |a| + (1 + 2 / 100) * |b| := by
          have heq : u1s * (1 * (u0 * a + u1s / R * b) - 0 * cR) + u0 * -(-u1s * a + u0 * b) =
              (2 * u1s * u0) * a + (u1s ^ 2 / R - u0 ^ 2) * b := by ring
          rw [heq]
          have h1 : |2 * u1s * u0| ≤ 12 / 5 := by rw [abs_of_nonneg (by positivity)]; nlinarith only [hu0_0, hu0_1, hu1_0, hu1_le]
          have h2 : |u1s ^ 2 / R - u0 ^ 2| ≤ 1 + 2 / 100 := by rw [abs_le]; constructor <;> nlinarith only [hu0_0, hu0_1, hu1s_sq_R, show 0 ≤ u1s ^ 2 / R by positivity]
          calc |2 * u1s * u0 * a + (u1s ^ 2 / R - u0 ^ 2) * b|
              ≤ |2 * u1s * u0| * |a| + |u1s ^ 2 / R - u0 ^ 2| * |b| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ (12 / 5) * |a| + (1 + 2 / 100) * |b| := by nlinarith only [h1, h2, abs_nonneg a, abs_nonneg b]
        linarith only [ha1, hb1, abs_nonneg a, abs_nonneg b, abs_nonneg d0, abs_nonneg d1]
      · exact hk1_lip_0s hu0_0 hu0_1 hu1_0 hu1_le hu1_div (by positivity) hu1s_sq_R (by positivity)
          hw0_0 hw1_0 hw_sum_le hcR_le hcRp_rot (Or.inl rfl)
      · exact hk1_lip_0s hu0_0 hu0_1 hu1_0 hu1_le hu1_div (by positivity) hu1s_sq_R (by positivity)
          hw0_0 hw1_0 hw_sum_le hcR_le hcRp_rot (Or.inr rfl)

private lemma hk2_lip (t : Nat) (x : SymState) (r : Fin 9) :
    let res := coinK2 t r.val (x.s2 r 0) (x.s2 r 1) (x.s2 r 2)
    |res.1| + |res.2.1| + |res.2.2| ≤ 3 * (|x.s2 r 0| + |x.s2 r 1| + |x.s2 r 2|) := by
    dsimp only [coinK2]
    set ff := x.s2 r 0; set r1 := x.s2 r 1; set r2 := x.s2 r 2
    split_ifs <;> simp only [abs_zero, abs_neg]
    · linarith [abs_nonneg ff, abs_nonneg r1, abs_nonneg r2]
    · linarith [abs_nonneg ff, abs_nonneg r1, abs_nonneg r2]
    · have h1 : |(3 / 5 : ℝ) * r1 + (4 / 5) * r2| ≤ (3 / 5) * |r1| + (4 / 5) * |r2| := by
        simpa [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5)]
          using abs_add_le ((3 / 5 : ℝ) * r1) ((4 / 5 : ℝ) * r2)
      have h2 : |-(4 / 5 : ℝ) * r1 + (3 / 5) * r2| ≤ (4 / 5) * |r1| + (3 / 5) * |r2| := by
        simpa [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5)]
          using abs_add_le (-(4 / 5 : ℝ) * r1) ((3 / 5 : ℝ) * r2)
      linarith [abs_nonneg ff, abs_nonneg r1, abs_nonneg r2]
    · have h1 : |-(21 / 29 : ℝ) * r1 + (20 / 29) * r2| ≤ (21 / 29) * |r1| + (20 / 29) * |r2| := by
        simpa [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 21 / 29), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 20 / 29)]
          using abs_add_le (-(21 / 29 : ℝ) * r1) ((20 / 29 : ℝ) * r2)
      have h2 : |-(20 / 29 : ℝ) * r1 - (21 / 29) * r2| ≤ (20 / 29) * |r1| + (21 / 29) * |r2| := by
        have := abs_sub (-(20 / 29 : ℝ) * r1) ((21 / 29 : ℝ) * r2)
        simpa [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 21 / 29), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 20 / 29)] using this
      linarith [abs_nonneg ff, abs_nonneg r1, abs_nonneg r2]
    · linarith [abs_nonneg ff, abs_nonneg r1, abs_nonneg r2]
    · linarith [abs_nonneg ff, abs_nonneg r1, abs_nonneg r2]

/-- **Weighted-L1 Lipschitz Bound (`L = 3`):**
    For ALL `R ≥ 100`, ALL `t`, and ALL `x : SymState`, `wNorm (stepExact R t x) ≤ 3 * wNorm x`! -/
theorem wNorm_stepExact_le {R : ℝ} (hR : 100 ≤ R) (t : Nat) (x : SymState) :
    wNorm (stepExact R t x) ≤ 3 * wNorm x := by
  refine le_trans (wNorm_toggleSym_le _) ?_
  unfold wNorm applyCoinExact
  have hsum : ∑ r : Fin 9,
      ((16 * (|(coinK0Exact R t r.val (x.s0 r 0) (x.s0 r 1) (x.s0 r 2)).1| +
              |(coinK0Exact R t r.val (x.s0 r 0) (x.s0 r 1) (x.s0 r 2)).2.2|) +
         4 * |(coinK0Exact R t r.val (x.s0 r 0) (x.s0 r 1) (x.s0 r 2)).2.1|) +
       (4 * (|(coinK1Exact R t r.val (x.s1 r 0) (x.s1 r 1) (x.s1 r 2) (x.s1 r 3)).1| +
             |(coinK1Exact R t r.val (x.s1 r 0) (x.s1 r 1) (x.s1 r 2) (x.s1 r 3)).2.2.1| +
             |(coinK1Exact R t r.val (x.s1 r 0) (x.s1 r 1) (x.s1 r 2) (x.s1 r 3)).2.2.2|) +
         |(coinK1Exact R t r.val (x.s1 r 0) (x.s1 r 1) (x.s1 r 2) (x.s1 r 3)).2.1|) +
       (|(coinK2 t r.val (x.s2 r 0) (x.s2 r 1) (x.s2 r 2)).1| +
        |(coinK2 t r.val (x.s2 r 0) (x.s2 r 1) (x.s2 r 2)).2.1| +
        |(coinK2 t r.val (x.s2 r 0) (x.s2 r 1) (x.s2 r 2)).2.2|)) ≤
      ∑ r : Fin 9, 3 * ((16 * (|x.s0 r 0| + |x.s0 r 2|) + 4 * |x.s0 r 1|) +
        (4 * (|x.s1 r 0| + |x.s1 r 2| + |x.s1 r 3|) + |x.s1 r 1|) +
        (|x.s2 r 0| + |x.s2 r 1| + |x.s2 r 2|)) :=
    Finset.sum_le_sum (fun r _ => by linarith only [hk0_lip hR t x r, hk1_lip hR t x r, hk2_lip t x r])
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum ⊢
  linarith only [hsum]

private lemma hk0_def_0s {R u0 u1s a b d s : ℝ}
    (hRi : 0 ≤ R⁻¹) (hu0_0 : 0 ≤ u0) (hu0_1 : u0 ≤ 1)
    (h1mu0 : 1 - u0 ≤ 4 * R⁻¹) (h1mu0_sq : 1 - u0 ^ 2 ≤ 4 * R⁻¹) (h1mu0_sq_nn : 0 ≤ 1 - u0 ^ 2)
    (hu1_ge : Real.sqrt 2 ≤ u1s) (hu1_le : u1s ≤ 3 / 2) (hu1_0 : 0 ≤ u1s)
    (hu1_diff : u1s - Real.sqrt 2 ≤ 32 * R⁻¹) (hu1_sq_R : u1s ^ 2 * R⁻¹ ≤ 4 * R⁻¹)
    (hu1u0_diff : |u1s * u0 - Real.sqrt 2| ≤ 40 * R⁻¹) (hs : s = 1 ∨ s = -1) :
    let cF := u0 * a + u1s / R * b
    16 * (|u0 * (0 * cF - s * d) - u1s / R * -(-u1s * a + u0 * b) - (0 * a - s * d)| +
          |s * cF + 0 * d - (s * a + 0 * d)|) +
      4 * |u1s * (0 * cF - s * d) + u0 * -(-u1s * a + u0 * b) - (Real.sqrt 2 * (0 * a - s * d + a) - b)| ≤
      (36 * R⁻¹) * (16 * (|a| + |d|) + 4 * |b|) := by
  dsimp only
  have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hu1_sq_nn : 0 ≤ u1s ^ 2 * R⁻¹ := mul_nonneg (sq_nonneg u1s) hRi
  have ha1 : |u0 * (0 * (u0 * a + u1s / R * b) - s * d) - u1s / R * -(-u1s * a + u0 * b) - (0 * a - s * d)| ≤
      (4 * R⁻¹) * |a| + (2 * R⁻¹) * |b| + (4 * R⁻¹) * |d| := by
    have heq : u0 * (0 * (u0 * a + u1s / R * b) - s * d) - u1s / R * -(-u1s * a + u0 * b) - (0 * a - s * d) =
        -(u1s ^ 2 * R⁻¹) * a + (u0 * u1s * R⁻¹) * b + (s * (1 - u0)) * d := by simp only [div_eq_mul_inv]; ring
    rw [heq]
    have h1 : |-(u1s ^ 2 * R⁻¹)| ≤ 4 * R⁻¹ := by rw [abs_neg, abs_of_nonneg hu1_sq_nn]; exact hu1_sq_R
    have h2 : |u0 * u1s * R⁻¹| ≤ 2 * R⁻¹ := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hu0_0 hu1_0) hRi)]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hu0_0, hu0_1, hu1_0, hu1_le]) hRi
    have h3 : |s * (1 - u0)| ≤ 4 * R⁻¹ := by rw [abs_mul, habs_s, one_mul, abs_of_nonneg (by linarith only [hu0_1])]; exact h1mu0
    calc |-(u1s ^ 2 * R⁻¹) * a + u0 * u1s * R⁻¹ * b + s * (1 - u0) * d|
        ≤ |-(u1s ^ 2 * R⁻¹)| * |a| + |u0 * u1s * R⁻¹| * |b| + |s * (1 - u0)| * |d| := by
          rw [← abs_mul, ← abs_mul, ← abs_mul]; exact le_trans (abs_add_le _ _) (add_le_add_right (abs_add_le _ _) _)
      _ ≤ (4 * R⁻¹) * |a| + (2 * R⁻¹) * |b| + (4 * R⁻¹) * |d| := by nlinarith only [h1, h2, h3, abs_nonneg a, abs_nonneg b, abs_nonneg d]
  have hb1 : |u1s * (0 * (u0 * a + u1s / R * b) - s * d) + u0 * -(-u1s * a + u0 * b) - (Real.sqrt 2 * (0 * a - s * d + a) - b)| ≤
      (40 * R⁻¹) * |a| + (4 * R⁻¹) * |b| + (32 * R⁻¹) * |d| := by
    have heq : u1s * (0 * (u0 * a + u1s / R * b) - s * d) + u0 * -(-u1s * a + u0 * b) - (Real.sqrt 2 * (0 * a - s * d + a) - b) =
        (u1s * u0 - Real.sqrt 2) * a + (1 - u0 ^ 2) * b + (-s * (u1s - Real.sqrt 2)) * d := by ring
    rw [heq]
    have h2 : |1 - u0 ^ 2| ≤ 4 * R⁻¹ := by rw [abs_of_nonneg h1mu0_sq_nn]; exact h1mu0_sq
    have h3 : |-s * (u1s - Real.sqrt 2)| ≤ 32 * R⁻¹ := by
      rw [abs_mul, abs_neg, habs_s, one_mul, abs_of_nonneg (by linarith only [hu1_ge])]; exact hu1_diff
    calc |(u1s * u0 - Real.sqrt 2) * a + (1 - u0 ^ 2) * b + -s * (u1s - Real.sqrt 2) * d|
        ≤ |u1s * u0 - Real.sqrt 2| * |a| + |1 - u0 ^ 2| * |b| + |-s * (u1s - Real.sqrt 2)| * |d| := by
          rw [← abs_mul, ← abs_mul, ← abs_mul]; exact le_trans (abs_add_le _ _) (add_le_add_right (abs_add_le _ _) _)
      _ ≤ (40 * R⁻¹) * |a| + (4 * R⁻¹) * |b| + (32 * R⁻¹) * |d| := by nlinarith only [hu1u0_diff, h2, h3, abs_nonneg a, abs_nonneg b, abs_nonneg d]
  have hd1 : |s * (u0 * a + u1s / R * b) + 0 * d - (s * a + 0 * d)| ≤ (4 * R⁻¹) * |a| + (2 * R⁻¹) * |b| := by
    have heq : s * (u0 * a + u1s / R * b) + 0 * d - (s * a + 0 * d) = s * (-(1 - u0) * a + (u1s * R⁻¹) * b) := by simp only [div_eq_mul_inv]; ring
    rw [heq, abs_mul, habs_s, one_mul]
    have h1 : |-(1 - u0)| ≤ 4 * R⁻¹ := by rw [abs_neg, abs_of_nonneg (by linarith only [hu0_1])]; exact h1mu0
    have h2 : |u1s * R⁻¹| ≤ 2 * R⁻¹ := by rw [abs_of_nonneg (mul_nonneg hu1_0 hRi)]; nlinarith only [hu1_le, hRi]
    calc |-(1 - u0) * a + u1s * R⁻¹ * b| ≤ |-(1 - u0)| * |a| + |u1s * R⁻¹| * |b| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (4 * R⁻¹) * |a| + (2 * R⁻¹) * |b| := by nlinarith only [h1, h2, abs_nonneg a, abs_nonneg b]
  nlinarith only [ha1, hb1, hd1, abs_nonneg a, abs_nonneg b, abs_nonneg d, hRi]

private lemma hk0_def {R : ℝ} (hR : 100 ≤ R) (t : Nat) (x : SymState) (r : Fin 9) :
    let ex := coinK0Exact R t r.val (x.s0 r 0) (x.s0 r 1) (x.s0 r 2)
    let id := coinK0Ideal t r.val (x.s0 r 0) (x.s0 r 1) (x.s0 r 2)
    16 * (|ex.1 - id.1| + |ex.2.2 - id.2.2|) + 4 * |ex.2.1 - id.2.1| ≤
      (36 / R) * (16 * (|x.s0 r 0| + |x.s0 r 2|) + 4 * |x.s0 r 1|) := by
    have hRi : 0 ≤ R⁻¹ := inv_nonneg.mpr (by linarith)
    dsimp only [coinK0Exact, coinK0Ideal]
    rw [show (36 : ℝ) / R = 36 * R⁻¹ by rw [div_eq_mul_inv]]
    have hb := sqrt_R_bounds hR (by omega : r.val ≤ 8)
    set u0 := Real.sqrt ((R - 2 - (r.val : ℝ)) / (R - (r.val : ℝ)))
    set u1s := Real.sqrt (2 * R / (R - (r.val : ℝ)))
    have hu0_0 : 0 ≤ u0 := hb.1.1
    have hu0_1 : u0 ≤ 1 := hb.1.2.1
    have h1mu0 : 1 - u0 ≤ 4 * R⁻¹ := by simpa [div_eq_mul_inv] using hb.1.2.2.2.1
    have h1mu0_sq : 1 - u0 ^ 2 ≤ 4 * R⁻¹ := by simpa [div_eq_mul_inv] using hb.1.2.2.2.2
    have hu1_ge : Real.sqrt 2 ≤ u1s := hb.2.1.1
    have hu1_le : u1s ≤ 3 / 2 := hb.2.1.2.1
    have hu1_diff : u1s - Real.sqrt 2 ≤ 32 * R⁻¹ := by simpa [div_eq_mul_inv] using hb.2.1.2.2.1
    have hu1_sq_R : u1s ^ 2 * R⁻¹ ≤ 4 * R⁻¹ := by simpa [div_eq_mul_inv] using hb.2.1.2.2.2
    have hu1_0 : 0 ≤ u1s := le_trans (Real.sqrt_nonneg 2) hu1_ge
    have hs2_le : Real.sqrt 2 ≤ 3 / 2 := by
      have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ (3 / 2) ^ 2 by norm_num); rwa [Real.sqrt_sq (by norm_num)] at this
    have hu1u0_diff : |u1s * u0 - Real.sqrt 2| ≤ 40 * R⁻¹ := by
      have heq : u1s * u0 - Real.sqrt 2 = (u1s - Real.sqrt 2) * u0 - Real.sqrt 2 * (1 - u0) := by ring
      rw [heq]
      have h1 := abs_sub ((u1s - Real.sqrt 2) * u0) (Real.sqrt 2 * (1 - u0))
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu1_ge), abs_of_nonneg hu0_0,
          abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_nonneg (sub_nonneg.mpr hu0_1)] at h1
      nlinarith only [h1, hu0_0, hu0_1, hu1_diff, hs2_le, h1mu0, hu1_ge, Real.sqrt_nonneg 2, hRi]
    have h1mu0_sq_nn : 0 ≤ 1 - u0 ^ 2 := by nlinarith only [hu0_0, hu0_1]
    set a := x.s0 r 0; set b := x.s0 r 1; set d := x.s0 r 2
    have hcs : (if r.val = 0 then (1 : ℝ) else cleanCos t) = 1 ∧ (if r.val = 0 then (0 : ℝ) else cleanSin t) = 0 ∨
        (if r.val = 0 then (1 : ℝ) else cleanCos t) = 0 ∧ (if r.val = 0 then (0 : ℝ) else cleanSin t) = 1 ∨
        (if r.val = 0 then (1 : ℝ) else cleanCos t) = 0 ∧ (if r.val = 0 then (0 : ℝ) else cleanSin t) = -1 := by
      by_cases hr0 : r.val = 0
      · left; simp [hr0]
      · simp only [hr0, ↓reduceIte]; exact clean_cs_cases t
    rcases hcs with ⟨hc, hs⟩ | ⟨hc, hs⟩ | ⟨hc, hs⟩ <;> rw [hc, hs]
    · -- (1, 0)
      have hu1_sq_nn : 0 ≤ u1s ^ 2 * R⁻¹ := mul_nonneg (sq_nonneg u1s) hRi
      have ha1 : |u0 * (1 * (u0 * a + u1s / R * b) - 0 * d) - u1s / R * -(-u1s * a + u0 * b) - (1 * a - 0 * d)| ≤
          (8 * R⁻¹) * |a| + (4 * R⁻¹) * |b| := by
        have heq : u0 * (1 * (u0 * a + u1s / R * b) - 0 * d) - u1s / R * -(-u1s * a + u0 * b) - (1 * a - 0 * d) =
            ((u0 ^ 2 - 1) - u1s ^ 2 * R⁻¹) * a + (2 * u0 * u1s * R⁻¹) * b := by simp only [div_eq_mul_inv]; ring
        rw [heq]
        have h1 : |(u0 ^ 2 - 1) - u1s ^ 2 * R⁻¹| ≤ 8 * R⁻¹ := by rw [abs_le]; constructor <;> linarith only [h1mu0_sq, h1mu0_sq_nn, hu1_sq_R, hu1_sq_nn, hRi]
        have h2 : |2 * u0 * u1s * R⁻¹| ≤ 4 * R⁻¹ := by
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu0_0) hu1_0) hRi)]
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hu0_0, hu0_1, hu1_0, hu1_le]) hRi
        calc |((u0 ^ 2 - 1) - u1s ^ 2 * R⁻¹) * a + 2 * u0 * u1s * R⁻¹ * b|
            ≤ |(u0 ^ 2 - 1) - u1s ^ 2 * R⁻¹| * |a| + |2 * u0 * u1s * R⁻¹| * |b| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ (8 * R⁻¹) * |a| + (4 * R⁻¹) * |b| := by nlinarith only [h1, h2, abs_nonneg a, abs_nonneg b]
      have hb1 : |u1s * (1 * (u0 * a + u1s / R * b) - 0 * d) + u0 * -(-u1s * a + u0 * b) - (Real.sqrt 2 * (1 * a - 0 * d + a) - b)| ≤
          (80 * R⁻¹) * |a| + (8 * R⁻¹) * |b| := by
        have heq : u1s * (1 * (u0 * a + u1s / R * b) - 0 * d) + u0 * -(-u1s * a + u0 * b) - (Real.sqrt 2 * (1 * a - 0 * d + a) - b) =
            (2 * (u1s * u0 - Real.sqrt 2)) * a + ((1 - u0 ^ 2) + u1s ^ 2 * R⁻¹) * b := by simp only [div_eq_mul_inv]; ring
        rw [heq]
        have h1 : |2 * (u1s * u0 - Real.sqrt 2)| ≤ 80 * R⁻¹ := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith only [hu1u0_diff]
        have h2 : |(1 - u0 ^ 2) + u1s ^ 2 * R⁻¹| ≤ 8 * R⁻¹ := by
          rw [abs_of_nonneg (add_nonneg h1mu0_sq_nn hu1_sq_nn)]; linarith only [h1mu0_sq, hu1_sq_R]
        calc |2 * (u1s * u0 - Real.sqrt 2) * a + (1 - u0 ^ 2 + u1s ^ 2 * R⁻¹) * b|
            ≤ |2 * (u1s * u0 - Real.sqrt 2)| * |a| + |1 - u0 ^ 2 + u1s ^ 2 * R⁻¹| * |b| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ (80 * R⁻¹) * |a| + (8 * R⁻¹) * |b| := by nlinarith only [h1, h2, abs_nonneg a, abs_nonneg b]
      have hd1 : |0 * (u0 * a + u1s / R * b) + 1 * d - (0 * a + 1 * d)| = 0 := by ring_nf; simp
      nlinarith only [ha1, hb1, hd1, abs_nonneg a, abs_nonneg b, abs_nonneg d, hRi]
    · exact hk0_def_0s hRi hu0_0 hu0_1 h1mu0 h1mu0_sq h1mu0_sq_nn hu1_ge hu1_le hu1_0 hu1_diff hu1_sq_R hu1u0_diff (Or.inl rfl)
    · exact hk0_def_0s hRi hu0_0 hu0_1 h1mu0 h1mu0_sq h1mu0_sq_nn hu1_ge hu1_le hu1_0 hu1_diff hu1_sq_R hu1u0_diff (Or.inr rfl)

private lemma hk1_def_0s {R u0 u1s w0 w1 a b d0 d1 s : ℝ}
    (hRi : 0 ≤ R⁻¹) (hu0_0 : 0 ≤ u0) (hu0_1 : u0 ≤ 1)
    (h1mu0 : 1 - u0 ≤ 2 * R⁻¹) (h1mu0_sq : 1 - u0 ^ 2 ≤ 2 * R⁻¹) (h1mu0_sq_nn : 0 ≤ 1 - u0 ^ 2)
    (hu1_ge : 1 ≤ u1s) (hu1_le : u1s ≤ 6 / 5) (hu1_0 : 0 ≤ u1s)
    (hu1_diff : u1s - 1 ≤ 16 * R⁻¹) (hu1_sq_R : u1s ^ 2 * R⁻¹ ≤ 2 * R⁻¹)
    (hu1u0_diff : |u1s * u0 - 1| ≤ 18 * R⁻¹)
    (hw0_0 : 0 ≤ w0) (hw1_0 : 0 ≤ w1) (hw0_le1 : w0 ≤ 1) (hw1_le1 : w1 ≤ 1)
    (hcR_le : |w0 * d0 + w1 * d1| ≤ |d0| + |d1|) (hs : s = 1 ∨ s = -1) :
    let cF := u0 * a + u1s / R * b
    let cR := w0 * d0 + w1 * d1
    let cRp := -w1 * d0 + w0 * d1
    4 * (|u0 * (0 * cF - s * cR) - u1s / R * -(-u1s * a + u0 * b) - (0 * a - s * cR)| +
         |(w0 * (s * cF + 0 * cR) - w1 * cRp) - (w0 * (s * a + 0 * cR) - w1 * cRp)| +
         |(w1 * (s * cF + 0 * cR) + w0 * cRp) - (w1 * (s * a + 0 * cR) + w0 * cRp)|) +
      |u1s * (0 * cF - s * cR) + u0 * -(-u1s * a + u0 * b) - (0 * a - s * cR + a - b)| ≤
      (36 * R⁻¹) * (4 * (|a| + |d0| + |d1|) + |b|) := by
  dsimp only
  set cR := w0 * d0 + w1 * d1; set cRp := -w1 * d0 + w0 * d1
  have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hu1_sq_nn : 0 ≤ u1s ^ 2 * R⁻¹ := mul_nonneg (sq_nonneg u1s) hRi
  have ha1 : |u0 * (0 * (u0 * a + u1s / R * b) - s * cR) - u1s / R * -(-u1s * a + u0 * b) - (0 * a - s * cR)| ≤
      (2 * R⁻¹) * |a| + (2 * R⁻¹) * |b| + (2 * R⁻¹) * (|d0| + |d1|) := by
    have heq : u0 * (0 * (u0 * a + u1s / R * b) - s * cR) - u1s / R * -(-u1s * a + u0 * b) - (0 * a - s * cR) =
        -(u1s ^ 2 * R⁻¹) * a + (u0 * u1s * R⁻¹) * b + (s * (1 - u0)) * cR := by simp only [div_eq_mul_inv]; ring
    rw [heq]
    have h1 : |-(u1s ^ 2 * R⁻¹)| ≤ 2 * R⁻¹ := by rw [abs_neg, abs_of_nonneg hu1_sq_nn]; exact hu1_sq_R
    have h2 : |u0 * u1s * R⁻¹| ≤ 2 * R⁻¹ := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hu0_0 hu1_0) hRi)]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hu0_0, hu0_1, hu1_0, hu1_le]) hRi
    have h3 : |s * (1 - u0)| ≤ 2 * R⁻¹ := by rw [abs_mul, habs_s, one_mul, abs_of_nonneg (by linarith only [hu0_1])]; exact h1mu0
    calc |-(u1s ^ 2 * R⁻¹) * a + u0 * u1s * R⁻¹ * b + s * (1 - u0) * cR|
        ≤ |-(u1s ^ 2 * R⁻¹)| * |a| + |u0 * u1s * R⁻¹| * |b| + |s * (1 - u0)| * |cR| := by
          rw [← abs_mul, ← abs_mul, ← abs_mul]; exact le_trans (abs_add_le _ _) (add_le_add_right (abs_add_le _ _) _)
      _ ≤ (2 * R⁻¹) * |a| + (2 * R⁻¹) * |b| + (2 * R⁻¹) * (|d0| + |d1|) := by nlinarith only [h1, h2, h3, abs_nonneg a, abs_nonneg b, abs_nonneg cR, hcR_le, hRi]
  have hb1 : |u1s * (0 * (u0 * a + u1s / R * b) - s * cR) + u0 * -(-u1s * a + u0 * b) - (0 * a - s * cR + a - b)| ≤
      (18 * R⁻¹) * |a| + (2 * R⁻¹) * |b| + (16 * R⁻¹) * (|d0| + |d1|) := by
    have heq : u1s * (0 * (u0 * a + u1s / R * b) - s * cR) + u0 * -(-u1s * a + u0 * b) - (0 * a - s * cR + a - b) =
        (u1s * u0 - 1) * a + (1 - u0 ^ 2) * b + (-s * (u1s - 1)) * cR := by ring
    rw [heq]
    have h2 : |1 - u0 ^ 2| ≤ 2 * R⁻¹ := by rw [abs_of_nonneg h1mu0_sq_nn]; exact h1mu0_sq
    have h3 : |-s * (u1s - 1)| ≤ 16 * R⁻¹ := by rw [abs_mul, abs_neg, habs_s, one_mul, abs_of_nonneg (by linarith only [hu1_ge])]; exact hu1_diff
    calc |(u1s * u0 - 1) * a + (1 - u0 ^ 2) * b + -s * (u1s - 1) * cR|
        ≤ |u1s * u0 - 1| * |a| + |1 - u0 ^ 2| * |b| + |-s * (u1s - 1)| * |cR| := by
          rw [← abs_mul, ← abs_mul, ← abs_mul]; exact le_trans (abs_add_le _ _) (add_le_add_right (abs_add_le _ _) _)
      _ ≤ (18 * R⁻¹) * |a| + (2 * R⁻¹) * |b| + (16 * R⁻¹) * (|d0| + |d1|) := by nlinarith only [hu1u0_diff, h2, h3, abs_nonneg a, abs_nonneg b, abs_nonneg cR, hcR_le, hRi]
  have hdiff_cF : |(s * (u0 * a + u1s / R * b) + 0 * cR) - (s * a + 0 * cR)| ≤ (2 * R⁻¹) * |a| + (2 * R⁻¹) * |b| := by
    have heq : (s * (u0 * a + u1s / R * b) + 0 * cR) - (s * a + 0 * cR) = s * (-(1 - u0) * a + (u1s * R⁻¹) * b) := by simp only [div_eq_mul_inv]; ring
    rw [heq, abs_mul, habs_s, one_mul]
    have h1 : |-(1 - u0)| ≤ 2 * R⁻¹ := by rw [abs_neg, abs_of_nonneg (by linarith only [hu0_1])]; exact h1mu0
    have h2 : |u1s * R⁻¹| ≤ 2 * R⁻¹ := by rw [abs_of_nonneg (mul_nonneg hu1_0 hRi)]; nlinarith only [hu1_le, hRi]
    calc |-(1 - u0) * a + u1s * R⁻¹ * b| ≤ |-(1 - u0)| * |a| + |u1s * R⁻¹| * |b| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (2 * R⁻¹) * |a| + (2 * R⁻¹) * |b| := by nlinarith only [h1, h2, abs_nonneg a, abs_nonneg b]
  have hd0_d : |(w0 * (s * (u0 * a + u1s / R * b) + 0 * cR) - w1 * cRp) - (w0 * (s * a + 0 * cR) - w1 * cRp)| ≤
      (2 * R⁻¹) * |a| + (2 * R⁻¹) * |b| := by
    have heq : (w0 * (s * (u0 * a + u1s / R * b) + 0 * cR) - w1 * cRp) - (w0 * (s * a + 0 * cR) - w1 * cRp) =
        w0 * ((s * (u0 * a + u1s / R * b) + 0 * cR) - (s * a + 0 * cR)) := by ring
    rw [heq, abs_mul, abs_of_nonneg hw0_0]; nlinarith only [hw0_0, hw0_le1, hdiff_cF, abs_nonneg ((s * (u0 * a + u1s / R * b) + 0 * cR) - (s * a + 0 * cR))]
  have hd1_d : |(w1 * (s * (u0 * a + u1s / R * b) + 0 * cR) + w0 * cRp) - (w1 * (s * a + 0 * cR) + w0 * cRp)| ≤
      (2 * R⁻¹) * |a| + (2 * R⁻¹) * |b| := by
    have heq : (w1 * (s * (u0 * a + u1s / R * b) + 0 * cR) + w0 * cRp) - (w1 * (s * a + 0 * cR) + w0 * cRp) =
        w1 * ((s * (u0 * a + u1s / R * b) + 0 * cR) - (s * a + 0 * cR)) := by ring
    rw [heq, abs_mul, abs_of_nonneg hw1_0]; nlinarith only [hw1_0, hw1_le1, hdiff_cF, abs_nonneg ((s * (u0 * a + u1s / R * b) + 0 * cR) - (s * a + 0 * cR))]
  nlinarith only [ha1, hb1, hd0_d, hd1_d, abs_nonneg a, abs_nonneg b, abs_nonneg d0, abs_nonneg d1, hRi]

private lemma hk1_def {R : ℝ} (hR : 100 ≤ R) (t : Nat) (x : SymState) (r : Fin 9) :
    let ex := coinK1Exact R t r.val (x.s1 r 0) (x.s1 r 1) (x.s1 r 2) (x.s1 r 3)
    let id := coinK1Ideal t r.val (x.s1 r 0) (x.s1 r 1) (x.s1 r 2) (x.s1 r 3)
    4 * (|ex.1 - id.1| + |ex.2.2.1 - id.2.2.1| + |ex.2.2.2 - id.2.2.2|) + |ex.2.1 - id.2.1| ≤
      (36 / R) * (4 * (|x.s1 r 0| + |x.s1 r 2| + |x.s1 r 3|) + |x.s1 r 1|) := by
    have hRi : 0 ≤ R⁻¹ := inv_nonneg.mpr (by linarith)
    dsimp only [coinK1Exact, coinK1Ideal]
    rw [show (36 : ℝ) / R = 36 * R⁻¹ by rw [div_eq_mul_inv]]
    by_cases hr0 : r.val = 0
    · simp only [hr0, ↓reduceIte, sub_self, abs_zero]
      have hnn : 0 ≤ 4 * (|x.s1 r 0| + |x.s1 r 2| + |x.s1 r 3|) + |x.s1 r 1| := by positivity
      have := mul_nonneg (show (0 : ℝ) ≤ 36 * R⁻¹ by positivity) hnn; linarith
    · simp only [hr0, ↓reduceIte]
      have hb := sqrt_R_bounds hR (by omega : r.val ≤ 8)
      set u0 := Real.sqrt ((R - 1 - (r.val : ℝ)) / (R - (r.val : ℝ)))
      set u1s := Real.sqrt (R / (R - (r.val : ℝ)))
      set w0 := Real.sqrt (((r.val : ℝ) - 1) / (r.val : ℝ))
      set w1 := Real.sqrt (1 / (r.val : ℝ))
      have hu0_0 : 0 ≤ u0 := hb.2.2.1.1
      have hu0_1 : u0 ≤ 1 := hb.2.2.1.2.1
      have h1mu0 : 1 - u0 ≤ 2 * R⁻¹ := by simpa [div_eq_mul_inv] using hb.2.2.1.2.2.2.1
      have h1mu0_sq : 1 - u0 ^ 2 ≤ 2 * R⁻¹ := by simpa [div_eq_mul_inv] using hb.2.2.1.2.2.2.2
      have hu1_ge : 1 ≤ u1s := hb.2.2.2.1
      have hu1_le : u1s ≤ 6 / 5 := hb.2.2.2.2.1
      have hu1_diff : u1s - 1 ≤ 16 * R⁻¹ := by simpa [div_eq_mul_inv] using hb.2.2.2.2.2.1
      have hu1_sq_R : u1s ^ 2 * R⁻¹ ≤ 2 * R⁻¹ := by simpa [div_eq_mul_inv] using hb.2.2.2.2.2.2
      have hu1_0 : 0 ≤ u1s := by linarith
      have h1mu0_sq_nn : 0 ≤ 1 - u0 ^ 2 := by nlinarith only [hu0_0, hu0_1]
      have hu1u0_diff : |u1s * u0 - 1| ≤ 18 * R⁻¹ := by
        have heq : u1s * u0 - 1 = (u1s - 1) * u0 - (1 - u0) := by ring
        rw [heq]
        have h1 := abs_sub ((u1s - 1) * u0) (1 - u0)
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hu1_ge), abs_of_nonneg hu0_0, abs_of_nonneg (sub_nonneg.mpr hu0_1)] at h1
        nlinarith only [h1, hu0_0, hu0_1, hu1_diff, h1mu0, hu1_ge, hRi]
      have hr_pos : (0 : ℝ) < (r.val : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
      have hr_ge1 : (1 : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
      have hw0_sq : w0 ^ 2 = ((r.val : ℝ) - 1) / (r.val : ℝ) := Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hr_pos))
      have hw1_sq : w1 ^ 2 = 1 / (r.val : ℝ) := Real.sq_sqrt (by positivity)
      have hw_sum_sq : w0 ^ 2 + w1 ^ 2 = 1 := by rw [hw0_sq, hw1_sq]; field_simp [ne_of_gt hr_pos]
      have hw0_0 : 0 ≤ w0 := Real.sqrt_nonneg _; have hw1_0 : 0 ≤ w1 := Real.sqrt_nonneg _
      have hw0_le1 : w0 ≤ 1 := by nlinarith only [hw_sum_sq, hw1_0, hw0_0]
      have hw1_le1 : w1 ≤ 1 := by nlinarith only [hw_sum_sq, hw0_0, hw1_0]
      set a := x.s1 r 0; set b := x.s1 r 1; set d0 := x.s1 r 2; set d1 := x.s1 r 3
      set cR := w0 * d0 + w1 * d1; set cRp := -w1 * d0 + w0 * d1
      have hcR_le : |cR| ≤ |d0| + |d1| := by
        calc |w0 * d0 + w1 * d1| ≤ |w0| * |d0| + |w1| * |d1| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ 1 * |d0| + 1 * |d1| := by rw [abs_of_nonneg hw0_0, abs_of_nonneg hw1_0]; nlinarith only [hw0_le1, hw1_le1, abs_nonneg d0, abs_nonneg d1]
          _ = |d0| + |d1| := by ring
      rcases clean_cs_cases t with ⟨hc, hs⟩ | ⟨hc, hs⟩ | ⟨hc, hs⟩ <;> rw [hc, hs]
      · -- (1, 0): d0, d1 differences are identically 0!
        have hu1_sq_nn : 0 ≤ u1s ^ 2 * R⁻¹ := mul_nonneg (sq_nonneg u1s) hRi
        have hd0_z : (w0 * (0 * (u0 * a + u1s / R * b) + 1 * cR) - w1 * cRp) - (w0 * (0 * a + 1 * cR) - w1 * cRp) = 0 := by ring
        have hd1_z : (w1 * (0 * (u0 * a + u1s / R * b) + 1 * cR) + w0 * cRp) - (w1 * (0 * a + 1 * cR) + w0 * cRp) = 0 := by ring
        rw [hd0_z, hd1_z, abs_zero]
        have ha1 : |u0 * (1 * (u0 * a + u1s / R * b) - 0 * cR) - u1s / R * -(-u1s * a + u0 * b) - (1 * a - 0 * cR)| ≤
            (4 * R⁻¹) * |a| + (4 * R⁻¹) * |b| := by
          have heq : u0 * (1 * (u0 * a + u1s / R * b) - 0 * cR) - u1s / R * -(-u1s * a + u0 * b) - (1 * a - 0 * cR) =
              ((u0 ^ 2 - 1) - u1s ^ 2 * R⁻¹) * a + (2 * u0 * u1s * R⁻¹) * b := by simp only [div_eq_mul_inv]; ring
          rw [heq]
          have h1 : |(u0 ^ 2 - 1) - u1s ^ 2 * R⁻¹| ≤ 4 * R⁻¹ := by rw [abs_le]; constructor <;> linarith only [h1mu0_sq, h1mu0_sq_nn, hu1_sq_R, hu1_sq_nn, hRi]
          have h2 : |2 * u0 * u1s * R⁻¹| ≤ 4 * R⁻¹ := by
            rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu0_0) hu1_0) hRi)]
            exact mul_le_mul_of_nonneg_right (by nlinarith only [hu0_0, hu0_1, hu1_0, hu1_le]) hRi
          calc |((u0 ^ 2 - 1) - u1s ^ 2 * R⁻¹) * a + 2 * u0 * u1s * R⁻¹ * b|
              ≤ |(u0 ^ 2 - 1) - u1s ^ 2 * R⁻¹| * |a| + |2 * u0 * u1s * R⁻¹| * |b| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ (4 * R⁻¹) * |a| + (4 * R⁻¹) * |b| := by nlinarith only [h1, h2, abs_nonneg a, abs_nonneg b]
        have hb1 : |u1s * (1 * (u0 * a + u1s / R * b) - 0 * cR) + u0 * -(-u1s * a + u0 * b) - (1 * a - 0 * cR + a - b)| ≤
            (36 * R⁻¹) * |a| + (4 * R⁻¹) * |b| := by
          have heq : u1s * (1 * (u0 * a + u1s / R * b) - 0 * cR) + u0 * -(-u1s * a + u0 * b) - (1 * a - 0 * cR + a - b) =
              (2 * (u1s * u0 - 1)) * a + ((1 - u0 ^ 2) + u1s ^ 2 * R⁻¹) * b := by simp only [div_eq_mul_inv]; ring
          rw [heq]
          have h1 : |2 * (u1s * u0 - 1)| ≤ 36 * R⁻¹ := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith only [hu1u0_diff]
          have h2 : |(1 - u0 ^ 2) + u1s ^ 2 * R⁻¹| ≤ 4 * R⁻¹ := by rw [abs_of_nonneg (add_nonneg h1mu0_sq_nn hu1_sq_nn)]; linarith only [h1mu0_sq, hu1_sq_R]
          calc |2 * (u1s * u0 - 1) * a + (1 - u0 ^ 2 + u1s ^ 2 * R⁻¹) * b|
              ≤ |2 * (u1s * u0 - 1)| * |a| + |1 - u0 ^ 2 + u1s ^ 2 * R⁻¹| * |b| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ (36 * R⁻¹) * |a| + (4 * R⁻¹) * |b| := by nlinarith only [h1, h2, abs_nonneg a, abs_nonneg b]
        nlinarith only [ha1, hb1, abs_nonneg a, abs_nonneg b, abs_nonneg d0, abs_nonneg d1, hRi]
      · exact hk1_def_0s hRi hu0_0 hu0_1 h1mu0 h1mu0_sq h1mu0_sq_nn hu1_ge hu1_le hu1_0 hu1_diff hu1_sq_R hu1u0_diff
          hw0_0 hw1_0 hw0_le1 hw1_le1 hcR_le (Or.inl rfl)
      · exact hk1_def_0s hRi hu0_0 hu0_1 h1mu0 h1mu0_sq h1mu0_sq_nn hu1_ge hu1_le hu1_0 hu1_diff hu1_sq_R hu1u0_diff
          hw0_0 hw1_0 hw0_le1 hw1_le1 hcR_le (Or.inr rfl)

/-- **One-Step Defect Bound (`≤ 36 / R * wNorm x`):**
    For ALL `R ≥ 100`, ALL `t`, and ALL `x : SymState`,
    `wNorm ((stepExact R t x).sub (stepIdeal t x)) ≤ (36 / R) * wNorm x`! -/
theorem wNorm_stepExact_sub_ideal {R : ℝ} (hR : 100 ≤ R) (t : Nat) (x : SymState) :
    wNorm ((stepExact R t x).sub (stepIdeal t x)) ≤ (36 / R) * wNorm x := by
  rw [stepExact_sub_stepIdeal]
  refine le_trans (wNorm_toggleSym_le _) ?_
  unfold wNorm SymState.sub applyCoinExact applyCoinIdeal
  have hsum : ∑ r : Fin 9,
      ((16 * (|(coinK0Exact R t r.val (x.s0 r 0) (x.s0 r 1) (x.s0 r 2)).1 - (coinK0Ideal t r.val (x.s0 r 0) (x.s0 r 1) (x.s0 r 2)).1| +
              |(coinK0Exact R t r.val (x.s0 r 0) (x.s0 r 1) (x.s0 r 2)).2.2 - (coinK0Ideal t r.val (x.s0 r 0) (x.s0 r 1) (x.s0 r 2)).2.2|) +
         4 * |(coinK0Exact R t r.val (x.s0 r 0) (x.s0 r 1) (x.s0 r 2)).2.1 - (coinK0Ideal t r.val (x.s0 r 0) (x.s0 r 1) (x.s0 r 2)).2.1|) +
       (4 * (|(coinK1Exact R t r.val (x.s1 r 0) (x.s1 r 1) (x.s1 r 2) (x.s1 r 3)).1 - (coinK1Ideal t r.val (x.s1 r 0) (x.s1 r 1) (x.s1 r 2) (x.s1 r 3)).1| +
             |(coinK1Exact R t r.val (x.s1 r 0) (x.s1 r 1) (x.s1 r 2) (x.s1 r 3)).2.2.1 - (coinK1Ideal t r.val (x.s1 r 0) (x.s1 r 1) (x.s1 r 2) (x.s1 r 3)).2.2.1| +
             |(coinK1Exact R t r.val (x.s1 r 0) (x.s1 r 1) (x.s1 r 2) (x.s1 r 3)).2.2.2 - (coinK1Ideal t r.val (x.s1 r 0) (x.s1 r 1) (x.s1 r 2) (x.s1 r 3)).2.2.2|) +
         |(coinK1Exact R t r.val (x.s1 r 0) (x.s1 r 1) (x.s1 r 2) (x.s1 r 3)).2.1 - (coinK1Ideal t r.val (x.s1 r 0) (x.s1 r 1) (x.s1 r 2) (x.s1 r 3)).2.1|)) ≤
      ∑ r : Fin 9, (36 / R) * ((16 * (|x.s0 r 0| + |x.s0 r 2|) + 4 * |x.s0 r 1|) +
        (4 * (|x.s1 r 0| + |x.s1 r 2| + |x.s1 r 3|) + |x.s1 r 1|) +
        (|x.s2 r 0| + |x.s2 r 1| + |x.s2 r 2|)) :=
    Finset.sum_le_sum (fun r _ => by
      have h2nn : 0 ≤ (36 / R) * (|x.s2 r 0| + |x.s2 r 1| + |x.s2 r 2|) := by positivity
      linarith only [hk0_def hR t x r, hk1_def hR t x r, h2nn])
  simp only [sub_self, abs_zero, add_zero, Finset.sum_const_zero, mul_zero] at *
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum ⊢
  linarith only [hsum]

lemma wNorm_idealState_le (t : Nat) (ht : t < 8) : wNorm (idealState t) ≤ 45 := by
  have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ^ 2 ≤ 2 by norm_num); rwa [Real.sqrt_sq (by norm_num)] at this
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ (3 / 2) ^ 2 by norm_num); rwa [Real.sqrt_sq (by norm_num)] at this
  have hs6 : Real.sqrt 6 ≤ 5 / 2 := by
    have := Real.sqrt_le_sqrt (show (6 : ℝ) ≤ (5 / 2) ^ 2 by norm_num); rwa [Real.sqrt_sq (by norm_num)] at this
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs6_nn : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  have ha1 : |-(6 / 5 : ℝ) + 4 * Real.sqrt 2 / 5| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have ha2 : |(6 / 5 : ℝ) - 4 * Real.sqrt 2 / 5| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have ha3 : |(8 / 5 : ℝ) + 3 * Real.sqrt 2 / 5| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  have ha4 : |-(32 + 12 * Real.sqrt 2 + 21 * Real.sqrt 6) / 29| ≤ 4 := by rw [abs_le]; constructor <;> linarith
  have ha5 : |(-168 - 63 * Real.sqrt 2 + 100 * Real.sqrt 6) / 145| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have ha6 : |(32 + 12 * Real.sqrt 2 + 79 * Real.sqrt 6) / 29| ≤ 9 := by rw [abs_le]; constructor <;> linarith
  have ha7 : |-(32 + 12 * Real.sqrt 2 + 79 * Real.sqrt 6) / 29| ≤ 9 := by rw [abs_le]; constructor <;> linarith
  interval_cases t <;>
    (unfold wNorm idealState; rw [sum_fin9, sum_fin9, sum_fin9];
      simp only [Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
        Nat.reduceEqDiff, and_true, and_false, false_and, or_self, or_true, true_or, or_false, false_or,
        ↓reduceIte, abs_zero, abs_one, abs_neg, abs_of_nonneg hs2_nn, abs_of_nonneg hs6_nn,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)];
      linarith)

lemma wNorm_init_sub {R : ℝ} (hR : 100 ≤ R) :
    wNorm ((exactState R 0).sub (idealState 0)) ≤ 64 / R := by
  have hb := (sqrt_R_bounds hR (by omega : 0 ≤ 8)).1
  have h1m : |Real.sqrt ((R - 2) / R) - 1| ≤ 4 / R := by
    have h0 : Real.sqrt ((R - 2 - (0 : Nat)) / (R - (0 : Nat))) = Real.sqrt ((R - 2) / R) := by simp
    rw [h0] at hb
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hb.2.1])]
    exact hb.2.2.2.1
  unfold wNorm SymState.sub exactState initExact idealState
  rw [sum_fin9, sum_fin9, sum_fin9]
  simp only [Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Nat.reduceEqDiff, and_true, and_false, false_and, ↓reduceIte, sub_self, abs_zero]
  have h64 : 16 * (4 / R) = 64 / R := by ring
  linarith

/-- **MASTER 8-STEP TRACKING THEOREM:**
    For EVERY `R ≥ 100`, our exact finite-`R` 8-query amplitude `(exactState R 8).s2 4 2` satisfies:
      `13259 / 1000 - 6000000 / R ≤ (exactState R 8).s2 4 2`! -/
theorem exactState8_s2_4_2_ge {R : ℝ} (hR : 100 ≤ R) :
    (13259 / 1000 : ℝ) - 6000000 / R ≤ (exactState R 8).s2 4 2 := by
  have hstep : ∀ t, t < 8 →
      wNorm ((exactState R (t + 1)).sub (idealState (t + 1))) ≤
        3 * wNorm ((exactState R t).sub (idealState t)) + 1620 / R := by
    intro t ht
    have heq : (exactState R (t + 1)).sub (idealState (t + 1)) =
        (stepExact R t (exactState R t)).sub (stepIdeal t (idealState t)) := by
      rw [exactState, stepIdeal_idealState t ht]
    rw [heq]
    have htri := wNorm_sub_triangle (stepExact R t (exactState R t)) (stepExact R t (idealState t)) (stepIdeal t (idealState t))
    rw [stepExact_sub] at htri
    have hlip := wNorm_stepExact_le hR t ((exactState R t).sub (idealState t))
    have hdef := wNorm_stepExact_sub_ideal hR t (idealState t)
    have hid := wNorm_idealState_le t ht
    have hmul : (36 / R) * wNorm (idealState t) ≤ (36 / R) * 45 :=
      mul_le_mul_of_nonneg_left hid (by positivity)
    have h1620 : (36 / R) * 45 = 1620 / R := by ring
    linarith only [htri, hlip, hdef, hmul, h1620]
  have e0 := wNorm_init_sub hR
  have e1 := hstep 0 (by omega)
  have e2 := hstep 1 (by omega)
  have e3 := hstep 2 (by omega)
  have e4 := hstep 3 (by omega)
  have e5 := hstep 4 (by omega)
  have e6 := hstep 5 (by omega)
  have e7 := hstep 6 (by omega)
  have e8 := hstep 7 (by omega)
  norm_num at e1 e2 e3 e4 e5 e6 e7 e8
  have hbound : wNorm ((exactState R 8).sub (idealState 8)) ≤ 6000000 / R := by
    have hRi : (0 : ℝ) < R⁻¹ := by positivity
    simp only [div_eq_mul_inv] at e0 e1 e2 e3 e4 e5 e6 e7 e8 ⊢
    linarith only [e0, e1, e2, e3, e4, e5, e6, e7, e8, hRi]
  have habs := abs_s2_4_2_le_wNorm ((exactState R 8).sub (idealState 8))
  have hsub : |(exactState R 8).s2 4 2 - (idealState 8).s2 4 2| ≤ 6000000 / R :=
    le_trans habs hbound
  have hge_id := idealState8_s2_4_2_ge
  have hlo := (abs_le.mp hsub).1
  linarith

end QROMExactConstants.CanonicalSetDDRA8StepTracking
