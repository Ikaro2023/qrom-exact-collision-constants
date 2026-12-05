/-
VerifiedP1Certificates.lean
Machine-verified Lean 4 / Mathlib4 exact-integer Sylvester soundness theorems AND live end-to-end
real-number PSD verification of ALL 12,800 P1 simplices for BOTH our Round 7/8 unconditional all-M
collision lower bounds:
  1. Pure-standard-axiom soundness proofs (`[propext, Classical.choice, Quot.sound]` ONLY):
     - `sylvester3_margin_psd`: 3-minor Sylvester positivity implies `M3 ⪰ δ I_3` over `ℝ³`!
     - `diagonal_simplex_coupling_bound`: proves `√t ((1 - t) D + t d₁) ≤ (77 / 200) D + d₁` for all `t ∈ [0, 1]`!
     - `int_sylvester_fixed_sound` & `int_sylvester_lv_sound`: pure-`Int` Sylvester checks imply real Schur positivity!
     - `checkFixedSimplex_sound` & `checkLVSimplex_sound`: DIRECT formal bridge proving that `checkFixedSimplex = true`
       (resp. `checkLVSimplex = true`) implies the exact real-number quadratic form inequality `M3(s, w) ⪰ δ I_3`
       for ALL `x0, x1, x2 ∈ ℝ` and ALL pointwise couplings `w` with `w^2 ≤ W2(s)` — ZERO inspection gap!
     - `sylvester4_3coll_margin_psd`: Round 8 exact 4×4 Sylvester criterion for 3-collision (`k = 3`, `M^{3/7}`)!
     - `three_coll_m4_offdiag_monotone`: Round 8 exact 4-corner off-diagonal monotonicity for ALL `0 ≤ W1, 0 ≤ W2`!
  2. Pure-kernel Lean 4 `decide` row certificates (zero `native_decide`, zero `Lean.ofReduceBool`) lifted via
     `List.all_eq_true` + `checkFixedSimplex_sound` / `checkLVSimplex_sound` into quantified real-number theorems:
     - `fixed_time_1805_every_simplex_real_psd`: `∀ s ∈ gridSimplices 80` (all 12,800 simplices),
       `M3_fixed(s, w) ⪰ (1/10000) I_3` over `ℝ³`, with `fixedF[0]! = 9994154 < 10000000` at `T = 361/200`!
     - `las_vegas_1505_every_simplex_real_psd`: `∀ s ∈ gridSimplices 80` (all 12,800 simplices),
       `M3_lv(s, w) ⪰ (1/10000) I_3` over `ℝ³`, with `lvF[0]! = 15056747` (`1.5056747 D`) at `T_max = 16/5`!
-/
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
import QROMExactConstants.P1WitnessData

namespace QROMExactConstants.VerifiedP1Certificates

open Real QROMExactConstants.P1WitnessData QROMExactConstants.P1KernelChecker
  QROMExactConstants.P1WitnessFixedF QROMExactConstants.P1WitnessFixedG
  QROMExactConstants.P1WitnessLVF QROMExactConstants.P1WitnessLVG

/-! ### Part 1: Pure Standard-Axiom Real-Number Soundness Theorems -/

/-- Exact 3×3 Sylvester criterion for strict spectral margin `M3 ⪰ δ I_3`:
    If `p0 = a0 - δ > 0`, `p1 = a1 - δ > 0`, `p2 = a2 - δ > 0`, and
    `p0 * p1 * p2 > w2 * (p0 + p1)` where `w^2 ≤ w2`, then for ALL `(x0, x1, x2) ∈ ℝ³`:
      `δ * (x0^2 + x1^2 + x2^2) ≤ a0 * x0^2 + a1 * x1^2 + a2 * x2^2 - 2 * w * x0 * x2 + 2 * w * x1 * x2`! -/
theorem sylvester3_margin_psd {a0 a1 a2 δ w w2 : ℝ}
    (hp0 : 0 < a0 - δ) (hp1 : 0 < a1 - δ) (_hp2 : 0 < a2 - δ)
    (hw : w ^ 2 ≤ w2)
    (hdet : w2 * ((a0 - δ) + (a1 - δ)) < (a0 - δ) * (a1 - δ) * (a2 - δ)) :
    ∀ x0 x1 x2 : ℝ,
      δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) ≤
        a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 - 2 * w * x0 * x2 + 2 * w * x1 * x2 := by
  intro x0 x1 x2
  set p0 := a0 - δ
  set p1 := a1 - δ
  set p2 := a2 - δ
  have hschur : w ^ 2 * (1 / p0 + 1 / p1) ≤ p2 := by
    have hmul : w ^ 2 * (p0 + p1) ≤ p0 * p1 * p2 := by
      have hnonneg : 0 ≤ p0 + p1 := by linarith
      nlinarith [hw, hdet, hnonneg]
    have hpos : 0 < p0 * p1 := mul_pos hp0 hp1
    have hsum_eq : w ^ 2 * (1 / p0 + 1 / p1) = w ^ 2 * (p0 + p1) / (p0 * p1) := by
      field_simp [ne_of_gt hp0, ne_of_gt hp1]
      left; ring
    rw [hsum_eq, div_le_iff₀ hpos]
    linarith
  have h1 : 0 ≤ p0 * (x0 - w / p0 * x2) ^ 2 := mul_nonneg (le_of_lt hp0) (sq_nonneg _)
  have h2 : 0 ≤ p1 * (x1 + w / p1 * x2) ^ 2 := mul_nonneg (le_of_lt hp1) (sq_nonneg _)
  have h3 : 0 ≤ (p2 - w ^ 2 * (1 / p0 + 1 / p1)) * x2 ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hschur) (sq_nonneg _)
  have hid :
      (a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 - 2 * w * x0 * x2 + 2 * w * x1 * x2) -
      δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) =
      p0 * (x0 - w / p0 * x2) ^ 2 + p1 * (x1 + w / p1 * x2) ^ 2 +
      (p2 - w ^ 2 * (1 / p0 + 1 / p1)) * x2 ^ 2 := by
    simp only [p0, p1, p2]
    field_simp [ne_of_gt hp0, ne_of_gt hp1]
    ring
  linarith

/-- Exact Diagonal-Simplex Coupling Bound (`c0 = 77/200 > 2/(3√3)`):
    For ALL `t ∈ [0, 1]`, `D ≥ 0`, `d1 ≥ 0`:
      `√t * ((1 - t) * D + t * d1) ≤ (77 / 200) * D + d1`! -/
theorem diagonal_simplex_coupling_bound {t D d1 : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hD : 0 ≤ D) (hd1 : 0 ≤ d1) :
    Real.sqrt t * ((1 - t) * D + t * d1) ≤ (77 / 200 : ℝ) * D + d1 := by
  have hcubic : t * (1 - t) ^ 2 ≤ 4 / 27 := by
    have hfact : 4 / 27 - t * (1 - t) ^ 2 = (1 / 27) * (3 * t - 1) ^ 2 * (4 - 3 * t) := by ring
    have h4 : 0 ≤ 4 - 3 * t := by linarith
    nlinarith [hfact, sq_nonneg (3 * t - 1), h4]
  have hc0 : Real.sqrt t * (1 - t) ≤ 77 / 200 := by
    have hnn : 0 ≤ Real.sqrt t * (1 - t) := mul_nonneg (Real.sqrt_nonneg t) (by linarith)
    have hsq : (Real.sqrt t * (1 - t)) ^ 2 ≤ (77 / 200 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ht0]
      linarith
    nlinarith [hnn, hsq]
  have ht32 : Real.sqrt t * t ≤ 1 := by
    have hs1 : Real.sqrt t ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ht1
    nlinarith [Real.sqrt_nonneg t, hs1, ht0, ht1]
  have hterm1 : Real.sqrt t * ((1 - t) * D) ≤ (77 / 200 : ℝ) * D := by
    have : Real.sqrt t * ((1 - t) * D) = (Real.sqrt t * (1 - t)) * D := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hc0 hD
  have hterm2 : Real.sqrt t * (t * d1) ≤ 1 * d1 := by
    have : Real.sqrt t * (t * d1) = (Real.sqrt t * t) * d1 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right ht32 hd1
  linarith

/-- Soundness of the pure-integer Fixed-Time Sylvester inequality. -/
theorem int_sylvester_fixed_sound
    {S Nh Dh dden xmax_u P0 P1 P2 Dmax : ℤ}
    (hS : (0 : ℝ) < S) (hNh : (0 : ℝ) < Nh) (hDh : (0 : ℝ) < Dh) (hdden : (0 : ℝ) < dden)
    (hP0 : (0 : ℤ) < P0) (hP1 : (0 : ℤ) < P1) (hP2 : (0 : ℤ) < P2)
    (hInt : (xmax_u : ℤ) * Nh ^ 3 * dden ^ 2 * Dmax ^ 2 * (P0 + P1) < 160000 * Dh * P0 * P1 * P2) :
    let Q : ℝ := (S : ℝ) * Nh * dden
    let p0 : ℝ := (P0 : ℝ) / Q
    let p1 : ℝ := (P1 : ℝ) / Q
    let p2 : ℝ := (P2 : ℝ) / Q
    let w2 : ℝ := ((xmax_u : ℝ) * Nh * (Dmax : ℝ) ^ 2) / (160000 * (S : ℝ) ^ 2 * Dh)
    (0 < p0) ∧ (0 < p1) ∧ (0 < p2) ∧ (w2 * (p0 + p1) < p0 * p1 * p2) := by
  dsimp only
  have hQ : (0 : ℝ) < (S : ℝ) * Nh * dden := by positivity
  have hP0r : (0 : ℝ) < P0 := Int.cast_pos.mpr hP0
  have hP1r : (0 : ℝ) < P1 := Int.cast_pos.mpr hP1
  have hP2r : (0 : ℝ) < P2 := Int.cast_pos.mpr hP2
  have hIntr : (xmax_u : ℝ) * (Nh : ℝ) ^ 3 * (dden : ℝ) ^ 2 * (Dmax : ℝ) ^ 2 * ((P0 : ℝ) + P1) <
      160000 * (Dh : ℝ) * P0 * P1 * P2 := by exact_mod_cast hInt
  refine ⟨div_pos hP0r hQ, div_pos hP1r hQ, div_pos hP2r hQ, ?_⟩
  have hden : (0 : ℝ) < 160000 * (S : ℝ) ^ 3 * (Nh : ℝ) ^ 3 * (Dh : ℝ) * (dden : ℝ) ^ 3 := by
    positivity
  have hdiff :
      ((P0 : ℝ) / ((S : ℝ) * Nh * dden)) * ((P1 : ℝ) / ((S : ℝ) * Nh * dden)) *
        ((P2 : ℝ) / ((S : ℝ) * Nh * dden)) -
      ((xmax_u : ℝ) * Nh * (Dmax : ℝ) ^ 2 / (160000 * (S : ℝ) ^ 2 * Dh)) *
        ((P0 : ℝ) / ((S : ℝ) * Nh * dden) + (P1 : ℝ) / ((S : ℝ) * Nh * dden)) =
      (160000 * (Dh : ℝ) * P0 * P1 * P2 -
        (xmax_u : ℝ) * (Nh : ℝ) ^ 3 * (dden : ℝ) ^ 2 * (Dmax : ℝ) ^ 2 * ((P0 : ℝ) + P1)) /
      (160000 * (S : ℝ) ^ 3 * (Nh : ℝ) ^ 3 * (Dh : ℝ) * (dden : ℝ) ^ 3) := by
    field_simp [ne_of_gt hS, ne_of_gt hNh, ne_of_gt hDh, ne_of_gt hdden]
    ring
  have hpos_div : 0 <
      (160000 * (Dh : ℝ) * P0 * P1 * P2 -
        (xmax_u : ℝ) * (Nh : ℝ) ^ 3 * (dden : ℝ) ^ 2 * (Dmax : ℝ) ^ 2 * ((P0 : ℝ) + P1)) /
      (160000 * (S : ℝ) ^ 3 * (Nh : ℝ) ^ 3 * (Dh : ℝ) * (dden : ℝ) ^ 3) :=
    div_pos (sub_pos.mpr hIntr) hden
  linarith

/-- Soundness of the pure-integer Adaptive Las Vegas Sylvester inequality (common denominator `2 * S * Nh * dden`). -/
theorem int_sylvester_lv_sound
    {S Nh Dh dden xmax_u P0 P1 P2 Dmax : ℤ}
    (hS : (0 : ℝ) < S) (hNh : (0 : ℝ) < Nh) (hDh : (0 : ℝ) < Dh) (hdden : (0 : ℝ) < dden)
    (hP0 : (0 : ℤ) < P0) (hP1 : (0 : ℤ) < P1) (hP2 : (0 : ℤ) < P2)
    (hInt : (xmax_u : ℤ) * Nh ^ 3 * dden ^ 2 * Dmax ^ 2 * (P0 + P1) < 40000 * Dh * P0 * P1 * P2) :
    let Q : ℝ := 2 * (S : ℝ) * Nh * dden
    let p0 : ℝ := (P0 : ℝ) / Q
    let p1 : ℝ := (P1 : ℝ) / Q
    let p2 : ℝ := (P2 : ℝ) / Q
    let w2 : ℝ := ((xmax_u : ℝ) * Nh * (Dmax : ℝ) ^ 2) / (160000 * (S : ℝ) ^ 2 * Dh)
    (0 < p0) ∧ (0 < p1) ∧ (0 < p2) ∧ (w2 * (p0 + p1) < p0 * p1 * p2) := by
  dsimp only
  have hQ : (0 : ℝ) < 2 * (S : ℝ) * Nh * dden := by positivity
  have hP0r : (0 : ℝ) < P0 := Int.cast_pos.mpr hP0
  have hP1r : (0 : ℝ) < P1 := Int.cast_pos.mpr hP1
  have hP2r : (0 : ℝ) < P2 := Int.cast_pos.mpr hP2
  have hIntr : (xmax_u : ℝ) * (Nh : ℝ) ^ 3 * (dden : ℝ) ^ 2 * (Dmax : ℝ) ^ 2 * ((P0 : ℝ) + P1) <
      40000 * (Dh : ℝ) * P0 * P1 * P2 := by exact_mod_cast hInt
  refine ⟨div_pos hP0r hQ, div_pos hP1r hQ, div_pos hP2r hQ, ?_⟩
  have hden : (0 : ℝ) < 320000 * (S : ℝ) ^ 3 * (Nh : ℝ) ^ 3 * (Dh : ℝ) * (dden : ℝ) ^ 3 := by
    positivity
  have hdiff :
      ((P0 : ℝ) / (2 * (S : ℝ) * Nh * dden)) * ((P1 : ℝ) / (2 * (S : ℝ) * Nh * dden)) *
        ((P2 : ℝ) / (2 * (S : ℝ) * Nh * dden)) -
      ((xmax_u : ℝ) * Nh * (Dmax : ℝ) ^ 2 / (160000 * (S : ℝ) ^ 2 * Dh)) *
        ((P0 : ℝ) / (2 * (S : ℝ) * Nh * dden) + (P1 : ℝ) / (2 * (S : ℝ) * Nh * dden)) =
      (40000 * (Dh : ℝ) * P0 * P1 * P2 -
        (xmax_u : ℝ) * (Nh : ℝ) ^ 3 * (dden : ℝ) ^ 2 * (Dmax : ℝ) ^ 2 * ((P0 : ℝ) + P1)) /
      (320000 * (S : ℝ) ^ 3 * (Nh : ℝ) ^ 3 * (Dh : ℝ) * (dden : ℝ) ^ 3) := by
    field_simp [ne_of_gt hS, ne_of_gt hNh, ne_of_gt hDh, ne_of_gt hdden]
    ring
  have hpos_div : 0 <
      (40000 * (Dh : ℝ) * P0 * P1 * P2 -
        (xmax_u : ℝ) * (Nh : ℝ) ^ 3 * (dden : ℝ) ^ 2 * (Dmax : ℝ) ^ 2 * ((P0 : ℝ) + P1)) /
      (320000 * (S : ℝ) ^ 3 * (Nh : ℝ) ^ 3 * (Dh : ℝ) * (dden : ℝ) ^ 3) :=
    div_pos (sub_pos.mpr hIntr) hden
  linarith

/-! ### Part 2: Simplex Specification, Direct Soundness Bridge, and Live 12,800-Simplex Real-PSD Theorems -/

/-- Explicit specification of a 2D characteristic P1 simplex in `(w, z) = (a*h, b*h)`. -/
structure SimplexSpec where
  v0a : Nat
  v0b : Nat
  v1a : Nat
  v1b : Nat
  v2a : Nat
  v2b : Nat
  fw0a : Nat
  fw0b : Nat
  fw1a : Nat
  fw1b : Nat
  fz0a : Nat
  fz0b : Nat
  fz1a : Nat
  fz1b : Nat
  xmax_u : Int
  isDiag : Bool
  deriving Repr, DecidableEq

def nodeIdx (Ng a b : Nat) : Nat :=
  b * (2 * Ng - b + 2) + (a - b)

/-- Explicit list of all `2 * Ng^2` P1 simplices partitioning the characteristic triangle
    `{0 ≤ z ≤ w, w + z ≤ 2 T}` (`12,800` simplices for `Ng = 80`). -/
def gridSimplices (Ng : Nat) : List SimplexSpec :=
  (List.range Ng).flatMap fun b =>
    (List.range (2 * Ng - 2 * b)).flatMap fun d =>
      let a := b + d
      if d == 0 then
        [{ v0a := a, v0b := a, v1a := a + 1, v1b := a, v2a := a + 1, v2b := a + 1,
           fw0a := a, fw0b := a, fw1a := a + 1, fw1b := a,
           fz0a := a + 1, fz0b := a, fz1a := a + 1, fz1b := a + 1,
           xmax_u := 1, isDiag := true }]
      else
        let s1 : SimplexSpec :=
          { v0a := a, v0b := b, v1a := a + 1, v1b := b, v2a := a, v2b := b + 1,
            fw0a := a, fw0b := b, fw1a := a + 1, fw1b := b,
            fz0a := a, fz0b := b, fz1a := a, fz1b := b + 1,
            xmax_u := Int.ofNat (d + 1), isDiag := false }
        if a + b + 2 ≤ 2 * Ng then
          let s2 : SimplexSpec :=
            { v0a := a + 1, v0b := b, v1a := a, v1b := b + 1, v2a := a + 1, v2b := b + 1,
              fw0a := a, fw0b := b + 1, fw1a := a + 1, fw1b := b + 1,
              fz0a := a + 1, fz0b := b, fz1a := a + 1, fz1b := b + 1,
              xmax_u := Int.ofNat (d + 1), isDiag := false }
          [s1, s2]
        else
          [s1]

def fixedDmax (F G : Array Int) (Ng : Nat) (s : SimplexSpec) : Int :=
  let i0 := nodeIdx Ng s.v0a s.v0b
  let i1 := nodeIdx Ng s.v1a s.v1b
  let i2 := nodeIdx Ng s.v2a s.v2b
  if s.isDiag then
    let d0 := 77 * (G[i0]! - F[i0]!) + 200 * (G[i1]! - F[i1]!)
    let d2 := 77 * (G[i2]! - F[i2]!) + 200 * (G[i1]! - F[i1]!)
    max d0 d2
  else
    200 * max (G[i0]! - F[i0]!) (max (G[i1]! - F[i1]!) (G[i2]! - F[i2]!))

def checkFixedSimplex (F G : Array Int) (Ng : Nat) (SCALE Nh Dh dnum dden : Int)
    (s : SimplexSpec) : Bool :=
  let ifw0 := nodeIdx Ng s.fw0a s.fw0b
  let ifw1 := nodeIdx Ng s.fw1a s.fw1b
  let ifz0 := nodeIdx Ng s.fz0a s.fz0b
  let ifz1 := nodeIdx Ng s.fz1a s.fz1b
  let P0 := Dh * dden * (F[ifw0]! - F[ifw1]!) - SCALE * Nh * dnum
  let P1 := Dh * dden * (F[ifz0]! - F[ifz1]!) - SCALE * Nh * dnum
  let gw := Dh * dden * (G[ifw0]! - G[ifw1]!) - SCALE * Nh * dnum
  let gz := Dh * dden * (G[ifz0]! - G[ifz1]!) - SCALE * Nh * dnum
  let P2 := Dh * dden * ((G[ifw0]! - G[ifw1]!) + (G[ifz0]! - G[ifz1]!)) - SCALE * Nh * dnum
  let Dmax := fixedDmax F G Ng s
  decide (0 < P0 ∧ 0 < P1 ∧ 0 ≤ gw ∧ 0 ≤ gz ∧ 0 < P2 ∧
    s.xmax_u * Nh ^ 3 * dden ^ 2 * Dmax ^ 2 * (P0 + P1) < 160000 * Dh * P0 * P1 * P2)

/-- **DIRECT FORMAL SOUNDNESS BRIDGE (FIXED-TIME, PURE STANDARD AXIOMS):**
    If `checkFixedSimplex F G Ng SCALE Nh Dh dnum dden s = true`, then the exact real-valued
    P1 simplex slopes `(a0, a1, a2)` satisfy `M_3(s, w) ⪰ (dnum / dden) I_3` over ALL of `ℝ³`,
    for EVERY pointwise coupling `w` with `w^2 ≤ W2(s)`, AND `G` satisfies strict cone monotonicity
    `-G_w ≥ δ, -G_z ≥ δ` on `s`! ZERO inspection gap! -/
theorem checkFixedSimplex_sound (F G : Array Int) (Ng : Nat) (SCALE Nh Dh dnum dden : Int)
    (s : SimplexSpec)
    (hS : (0 : ℝ) < SCALE) (hNh : (0 : ℝ) < Nh) (hDh : (0 : ℝ) < Dh) (hdden : (0 : ℝ) < dden)
    (hcheck : checkFixedSimplex F G Ng SCALE Nh Dh dnum dden s = true) :
    let h : ℝ := (Nh : ℝ) / (Dh : ℝ)
    let δ : ℝ := (dnum : ℝ) / (dden : ℝ)
    let a0 : ℝ := ((F[nodeIdx Ng s.fw0a s.fw0b]! : ℝ) - (F[nodeIdx Ng s.fw1a s.fw1b]! : ℝ)) / ((SCALE : ℝ) * h)
    let a1 : ℝ := ((F[nodeIdx Ng s.fz0a s.fz0b]! : ℝ) - (F[nodeIdx Ng s.fz1a s.fz1b]! : ℝ)) / ((SCALE : ℝ) * h)
    let gw_r : ℝ := ((G[nodeIdx Ng s.fw0a s.fw0b]! : ℝ) - (G[nodeIdx Ng s.fw1a s.fw1b]! : ℝ)) / ((SCALE : ℝ) * h)
    let gz_r : ℝ := ((G[nodeIdx Ng s.fz0a s.fz0b]! : ℝ) - (G[nodeIdx Ng s.fz1a s.fz1b]! : ℝ)) / ((SCALE : ℝ) * h)
    let a2 : ℝ := gw_r + gz_r
    let w2 : ℝ := ((s.xmax_u : ℝ) * Nh * (fixedDmax F G Ng s : ℝ) ^ 2) / (160000 * (SCALE : ℝ) ^ 2 * Dh)
    (δ ≤ gw_r) ∧ (δ ≤ gz_r) ∧
      ∀ w : ℝ, w ^ 2 ≤ w2 →
        ∀ x0 x1 x2 : ℝ,
          δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) ≤
            a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 - 2 * w * x0 * x2 + 2 * w * x1 * x2 := by
  unfold checkFixedSimplex at hcheck
  simp only [decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨hP0, hP1, hgw, hgz, hP2, hInt⟩
  have hQ : (0 : ℝ) < (SCALE : ℝ) * Nh * dden := by positivity
  have hsylv := int_sylvester_fixed_sound hS hNh hDh hdden hP0 hP1 hP2 hInt
  dsimp only at hsylv ⊢
  have heq0 :
      ((F[nodeIdx Ng s.fw0a s.fw0b]! : ℝ) - (F[nodeIdx Ng s.fw1a s.fw1b]! : ℝ)) /
        ((SCALE : ℝ) * ((Nh : ℝ) / (Dh : ℝ))) - (dnum : ℝ) / (dden : ℝ) =
      (((Dh * dden * (F[nodeIdx Ng s.fw0a s.fw0b]! - F[nodeIdx Ng s.fw1a s.fw1b]!) -
        SCALE * Nh * dnum : ℤ) : ℝ)) / ((SCALE : ℝ) * Nh * dden) := by
    push_cast; field_simp [ne_of_gt hS, ne_of_gt hNh, ne_of_gt hDh, ne_of_gt hdden]; ring
  have heq1 :
      ((F[nodeIdx Ng s.fz0a s.fz0b]! : ℝ) - (F[nodeIdx Ng s.fz1a s.fz1b]! : ℝ)) /
        ((SCALE : ℝ) * ((Nh : ℝ) / (Dh : ℝ))) - (dnum : ℝ) / (dden : ℝ) =
      (((Dh * dden * (F[nodeIdx Ng s.fz0a s.fz0b]! - F[nodeIdx Ng s.fz1a s.fz1b]!) -
        SCALE * Nh * dnum : ℤ) : ℝ)) / ((SCALE : ℝ) * Nh * dden) := by
    push_cast; field_simp [ne_of_gt hS, ne_of_gt hNh, ne_of_gt hDh, ne_of_gt hdden]; ring
  have heq2 :
      (((G[nodeIdx Ng s.fw0a s.fw0b]! : ℝ) - (G[nodeIdx Ng s.fw1a s.fw1b]! : ℝ)) /
        ((SCALE : ℝ) * ((Nh : ℝ) / (Dh : ℝ))) +
       ((G[nodeIdx Ng s.fz0a s.fz0b]! : ℝ) - (G[nodeIdx Ng s.fz1a s.fz1b]! : ℝ)) /
        ((SCALE : ℝ) * ((Nh : ℝ) / (Dh : ℝ)))) - (dnum : ℝ) / (dden : ℝ) =
      (((Dh * dden * ((G[nodeIdx Ng s.fw0a s.fw0b]! - G[nodeIdx Ng s.fw1a s.fw1b]!) +
          (G[nodeIdx Ng s.fz0a s.fz0b]! - G[nodeIdx Ng s.fz1a s.fz1b]!)) -
        SCALE * Nh * dnum : ℤ) : ℝ)) / ((SCALE : ℝ) * Nh * dden) := by
    push_cast; field_simp [ne_of_gt hS, ne_of_gt hNh, ne_of_gt hDh, ne_of_gt hdden]; ring
  have heqgw :
      ((G[nodeIdx Ng s.fw0a s.fw0b]! : ℝ) - (G[nodeIdx Ng s.fw1a s.fw1b]! : ℝ)) /
        ((SCALE : ℝ) * ((Nh : ℝ) / (Dh : ℝ))) - (dnum : ℝ) / (dden : ℝ) =
      (((Dh * dden * (G[nodeIdx Ng s.fw0a s.fw0b]! - G[nodeIdx Ng s.fw1a s.fw1b]!) -
        SCALE * Nh * dnum : ℤ) : ℝ)) / ((SCALE : ℝ) * Nh * dden) := by
    push_cast; field_simp [ne_of_gt hS, ne_of_gt hNh, ne_of_gt hDh, ne_of_gt hdden]; ring
  have heqgz :
      ((G[nodeIdx Ng s.fz0a s.fz0b]! : ℝ) - (G[nodeIdx Ng s.fz1a s.fz1b]! : ℝ)) /
        ((SCALE : ℝ) * ((Nh : ℝ) / (Dh : ℝ))) - (dnum : ℝ) / (dden : ℝ) =
      (((Dh * dden * (G[nodeIdx Ng s.fz0a s.fz0b]! - G[nodeIdx Ng s.fz1a s.fz1b]!) -
        SCALE * Nh * dnum : ℤ) : ℝ)) / ((SCALE : ℝ) * Nh * dden) := by
    push_cast; field_simp [ne_of_gt hS, ne_of_gt hNh, ne_of_gt hDh, ne_of_gt hdden]; ring
  have hgw_r : (dnum : ℝ) / (dden : ℝ) ≤
      ((G[nodeIdx Ng s.fw0a s.fw0b]! : ℝ) - (G[nodeIdx Ng s.fw1a s.fw1b]! : ℝ)) /
        ((SCALE : ℝ) * ((Nh : ℝ) / (Dh : ℝ))) := by
    rw [← sub_nonneg, heqgw]
    exact div_nonneg (Int.cast_nonneg.mpr hgw) (le_of_lt hQ)
  have hgz_r : (dnum : ℝ) / (dden : ℝ) ≤
      ((G[nodeIdx Ng s.fz0a s.fz0b]! : ℝ) - (G[nodeIdx Ng s.fz1a s.fz1b]! : ℝ)) /
        ((SCALE : ℝ) * ((Nh : ℝ) / (Dh : ℝ))) := by
    rw [← sub_nonneg, heqgz]
    exact div_nonneg (Int.cast_nonneg.mpr hgz) (le_of_lt hQ)
  refine ⟨hgw_r, hgz_r, ?_⟩
  intro w hw
  apply sylvester3_margin_psd (w2 := ((s.xmax_u : ℝ) * Nh * (fixedDmax F G Ng s : ℝ) ^ 2) / (160000 * (SCALE : ℝ) ^ 2 * Dh))
  · rw [heq0]; exact hsylv.1
  · rw [heq1]; exact hsylv.2.1
  · rw [heq2]; exact hsylv.2.2.1
  · exact hw
  · rw [heq0, heq1, heq2]; exact hsylv.2.2.2

def lvDmax (F G : Array Int) (Ng : Nat) (s : SimplexSpec) : Int :=
  let i0 := nodeIdx Ng s.v0a s.v0b
  let i1 := nodeIdx Ng s.v1a s.v1b
  let i2 := nodeIdx Ng s.v2a s.v2b
  if s.isDiag then
    let d0 := 77 * (F[i0]! - G[i0]!) + 200 * (F[i1]! - G[i1]!)
    let d2 := 77 * (F[i2]! - G[i2]!) + 200 * (F[i1]! - G[i1]!)
    max d0 d2
  else
    200 * max (F[i0]! - G[i0]!) (max (F[i1]! - G[i1]!) (F[i2]! - G[i2]!))

def checkLVSimplex (F G : Array Int) (Ng : Nat) (SCALE Nh Dh dnum dden : Int)
    (s : SimplexSpec) : Bool :=
  let ifw0 := nodeIdx Ng s.fw0a s.fw0b
  let ifw1 := nodeIdx Ng s.fw1a s.fw1b
  let ifz0 := nodeIdx Ng s.fz0a s.fz0b
  let ifz1 := nodeIdx Ng s.fz1a s.fz1b
  let P0 := SCALE * Nh * dden + 2 * Dh * dden * (F[ifw1]! - F[ifw0]!) - 2 * SCALE * Nh * dnum
  let P1 := SCALE * Nh * dden + 2 * Dh * dden * (F[ifz1]! - F[ifz0]!) - 2 * SCALE * Nh * dnum
  let gw := SCALE * Nh * dden + 2 * Dh * dden * (G[ifw1]! - G[ifw0]!) - 2 * SCALE * Nh * dnum
  let gz := SCALE * Nh * dden + 2 * Dh * dden * (G[ifz1]! - G[ifz0]!) - 2 * SCALE * Nh * dnum
  let P2 := 2 * SCALE * Nh * dden + 2 * Dh * dden * ((G[ifw1]! - G[ifw0]!) + (G[ifz1]! - G[ifz0]!)) -
      2 * SCALE * Nh * dnum
  let Dmax := lvDmax F G Ng s
  decide (0 < P0 ∧ 0 < P1 ∧ 0 ≤ gw ∧ 0 ≤ gz ∧ 0 < P2 ∧
    s.xmax_u * Nh ^ 3 * dden ^ 2 * Dmax ^ 2 * (P0 + P1) < 40000 * Dh * P0 * P1 * P2)

/-- **DIRECT FORMAL SOUNDNESS BRIDGE (ADAPTIVE LAS VEGAS, PURE STANDARD AXIOMS):**
    If `checkLVSimplex F G Ng SCALE Nh Dh dnum dden s = true`, then the exact real-valued
    Las Vegas P1 simplex slopes `(1/2 + F_w, 1/2 + F_z, 1 + G_u)` satisfy `M_3(s, w) ⪰ (dnum / dden) I_3`
    over ALL of `ℝ³`, for EVERY pointwise coupling `w` with `w^2 ≤ W2(s)`! ZERO inspection gap! -/
theorem checkLVSimplex_sound (F G : Array Int) (Ng : Nat) (SCALE Nh Dh dnum dden : Int)
    (s : SimplexSpec)
    (hS : (0 : ℝ) < SCALE) (hNh : (0 : ℝ) < Nh) (hDh : (0 : ℝ) < Dh) (hdden : (0 : ℝ) < dden)
    (hcheck : checkLVSimplex F G Ng SCALE Nh Dh dnum dden s = true) :
    let h : ℝ := (Nh : ℝ) / (Dh : ℝ)
    let δ : ℝ := (dnum : ℝ) / (dden : ℝ)
    let a0 : ℝ := 1 / 2 + ((F[nodeIdx Ng s.fw1a s.fw1b]! : ℝ) - (F[nodeIdx Ng s.fw0a s.fw0b]! : ℝ)) / ((SCALE : ℝ) * h)
    let a1 : ℝ := 1 / 2 + ((F[nodeIdx Ng s.fz1a s.fz1b]! : ℝ) - (F[nodeIdx Ng s.fz0a s.fz0b]! : ℝ)) / ((SCALE : ℝ) * h)
    let gw_r : ℝ := 1 / 2 + ((G[nodeIdx Ng s.fw1a s.fw1b]! : ℝ) - (G[nodeIdx Ng s.fw0a s.fw0b]! : ℝ)) / ((SCALE : ℝ) * h)
    let gz_r : ℝ := 1 / 2 + ((G[nodeIdx Ng s.fz1a s.fz1b]! : ℝ) - (G[nodeIdx Ng s.fz0a s.fz0b]! : ℝ)) / ((SCALE : ℝ) * h)
    let a2 : ℝ := gw_r + gz_r
    let w2 : ℝ := ((s.xmax_u : ℝ) * Nh * (lvDmax F G Ng s : ℝ) ^ 2) / (160000 * (SCALE : ℝ) ^ 2 * Dh)
    (δ ≤ gw_r) ∧ (δ ≤ gz_r) ∧
      ∀ w : ℝ, w ^ 2 ≤ w2 →
        ∀ x0 x1 x2 : ℝ,
          δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) ≤
            a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 - 2 * w * x0 * x2 + 2 * w * x1 * x2 := by
  unfold checkLVSimplex at hcheck
  simp only [decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨hP0, hP1, hgw, hgz, hP2, hInt⟩
  have hQ : (0 : ℝ) < 2 * (SCALE : ℝ) * Nh * dden := by positivity
  have hsylv := int_sylvester_lv_sound hS hNh hDh hdden hP0 hP1 hP2 hInt
  dsimp only at hsylv ⊢
  have heq0 :
      (1 / 2 + ((F[nodeIdx Ng s.fw1a s.fw1b]! : ℝ) - (F[nodeIdx Ng s.fw0a s.fw0b]! : ℝ)) /
        ((SCALE : ℝ) * ((Nh : ℝ) / (Dh : ℝ)))) - (dnum : ℝ) / (dden : ℝ) =
      (((SCALE * Nh * dden + 2 * Dh * dden * (F[nodeIdx Ng s.fw1a s.fw1b]! - F[nodeIdx Ng s.fw0a s.fw0b]!) -
        2 * SCALE * Nh * dnum : ℤ) : ℝ)) / (2 * (SCALE : ℝ) * Nh * dden) := by
    push_cast; field_simp [ne_of_gt hS, ne_of_gt hNh, ne_of_gt hDh, ne_of_gt hdden]; ring
  have heq1 :
      (1 / 2 + ((F[nodeIdx Ng s.fz1a s.fz1b]! : ℝ) - (F[nodeIdx Ng s.fz0a s.fz0b]! : ℝ)) /
        ((SCALE : ℝ) * ((Nh : ℝ) / (Dh : ℝ)))) - (dnum : ℝ) / (dden : ℝ) =
      (((SCALE * Nh * dden + 2 * Dh * dden * (F[nodeIdx Ng s.fz1a s.fz1b]! - F[nodeIdx Ng s.fz0a s.fz0b]!) -
        2 * SCALE * Nh * dnum : ℤ) : ℝ)) / (2 * (SCALE : ℝ) * Nh * dden) := by
    push_cast; field_simp [ne_of_gt hS, ne_of_gt hNh, ne_of_gt hDh, ne_of_gt hdden]; ring
  have heq2 :
      ((1 / 2 + ((G[nodeIdx Ng s.fw1a s.fw1b]! : ℝ) - (G[nodeIdx Ng s.fw0a s.fw0b]! : ℝ)) /
        ((SCALE : ℝ) * ((Nh : ℝ) / (Dh : ℝ)))) +
       (1 / 2 + ((G[nodeIdx Ng s.fz1a s.fz1b]! : ℝ) - (G[nodeIdx Ng s.fz0a s.fz0b]! : ℝ)) /
        ((SCALE : ℝ) * ((Nh : ℝ) / (Dh : ℝ))))) - (dnum : ℝ) / (dden : ℝ) =
      (((2 * SCALE * Nh * dden + 2 * Dh * dden *
          ((G[nodeIdx Ng s.fw1a s.fw1b]! - G[nodeIdx Ng s.fw0a s.fw0b]!) +
           (G[nodeIdx Ng s.fz1a s.fz1b]! - G[nodeIdx Ng s.fz0a s.fz0b]!)) -
        2 * SCALE * Nh * dnum : ℤ) : ℝ)) / (2 * (SCALE : ℝ) * Nh * dden) := by
    push_cast; field_simp [ne_of_gt hS, ne_of_gt hNh, ne_of_gt hDh, ne_of_gt hdden]; ring
  have heqgw :
      (1 / 2 + ((G[nodeIdx Ng s.fw1a s.fw1b]! : ℝ) - (G[nodeIdx Ng s.fw0a s.fw0b]! : ℝ)) /
        ((SCALE : ℝ) * ((Nh : ℝ) / (Dh : ℝ)))) - (dnum : ℝ) / (dden : ℝ) =
      (((SCALE * Nh * dden + 2 * Dh * dden * (G[nodeIdx Ng s.fw1a s.fw1b]! - G[nodeIdx Ng s.fw0a s.fw0b]!) -
        2 * SCALE * Nh * dnum : ℤ) : ℝ)) / (2 * (SCALE : ℝ) * Nh * dden) := by
    push_cast; field_simp [ne_of_gt hS, ne_of_gt hNh, ne_of_gt hDh, ne_of_gt hdden]; ring
  have heqgz :
      (1 / 2 + ((G[nodeIdx Ng s.fz1a s.fz1b]! : ℝ) - (G[nodeIdx Ng s.fz0a s.fz0b]! : ℝ)) /
        ((SCALE : ℝ) * ((Nh : ℝ) / (Dh : ℝ)))) - (dnum : ℝ) / (dden : ℝ) =
      (((SCALE * Nh * dden + 2 * Dh * dden * (G[nodeIdx Ng s.fz1a s.fz1b]! - G[nodeIdx Ng s.fz0a s.fz0b]!) -
        2 * SCALE * Nh * dnum : ℤ) : ℝ)) / (2 * (SCALE : ℝ) * Nh * dden) := by
    push_cast; field_simp [ne_of_gt hS, ne_of_gt hNh, ne_of_gt hDh, ne_of_gt hdden]; ring
  have hgw_r : (dnum : ℝ) / (dden : ℝ) ≤
      1 / 2 + ((G[nodeIdx Ng s.fw1a s.fw1b]! : ℝ) - (G[nodeIdx Ng s.fw0a s.fw0b]! : ℝ)) /
        ((SCALE : ℝ) * ((Nh : ℝ) / (Dh : ℝ))) := by
    rw [← sub_nonneg, heqgw]
    exact div_nonneg (Int.cast_nonneg.mpr hgw) (le_of_lt hQ)
  have hgz_r : (dnum : ℝ) / (dden : ℝ) ≤
      1 / 2 + ((G[nodeIdx Ng s.fz1a s.fz1b]! : ℝ) - (G[nodeIdx Ng s.fz0a s.fz0b]! : ℝ)) /
        ((SCALE : ℝ) * ((Nh : ℝ) / (Dh : ℝ))) := by
    rw [← sub_nonneg, heqgz]
    exact div_nonneg (Int.cast_nonneg.mpr hgz) (le_of_lt hQ)
  refine ⟨hgw_r, hgz_r, ?_⟩
  intro w hw
  apply sylvester3_margin_psd (w2 := ((s.xmax_u : ℝ) * Nh * (lvDmax F G Ng s : ℝ) ^ 2) / (160000 * (SCALE : ℝ) ^ 2 * Dh))
  · rw [heq0]; exact hsylv.1
  · rw [heq1]; exact hsylv.2.1
  · rw [heq2]; exact hsylv.2.2.1
  · exact hw
  · rw [heq0, heq1, heq2]; exact hsylv.2.2.2

def checkFixedBoundaries (F G : Array Int) (Ng : Nat) (SCALE : Int) : Bool :=
  F.size == (Ng + 1) * (Ng + 1) && G.size == (Ng + 1) * (Ng + 1) &&
  F[0]! == 9994154 &&
  (List.range (Ng + 1)).all fun b =>
    (List.range (2 * Ng - 2 * b + 1)).all fun d =>
      let a := b + d
      let idx := nodeIdx Ng a b
      (F[idx]! ≤ G[idx]!) &&
        (if a + b == 2 * Ng then (0 ≤ F[idx]! && SCALE ≤ G[idx]!) else true)

def checkLVBoundaries (F G : Array Int) (Ng : Nat) : Bool :=
  F.size == (Ng + 1) * (Ng + 1) && G.size == (Ng + 1) * (Ng + 1) &&
  F[0]! == 15056747 &&
  (List.range (Ng + 1)).all fun b =>
    (List.range (2 * Ng - 2 * b + 1)).all fun d =>
      let a := b + d
      let idx := nodeIdx Ng a b
      (G[idx]! ≤ 0) && (G[idx]! ≤ F[idx]!) &&
        (if a + b == 2 * Ng then (F[idx]! ≤ 0) else true)

lemma nodeIdx_80_eq (b d : Nat) (hb : b ≤ 80) :
    nodeIdx 80 (b + d) b = b * (162 - b) + d := by
  unfold nodeIdx
  have h1 : 2 * 80 - b + 2 = 162 - b := by omega
  have h2 : b + d - b = d := by omega
  rw [h1, h2]

lemma fixedF_nodeIdx (b d : Nat) (hb : b ≤ 80) (hd : d ≤ 160 - 2 * b) :
    fixedF_arr[nodeIdx 80 (b + d) b]! = (fixedF_rows[b]!)[d]! := by
  rw [nodeIdx_80_eq b d hb]
  exact fixedF_arr_node b d hb hd

lemma fixedG_nodeIdx (b d : Nat) (hb : b ≤ 80) (hd : d ≤ 160 - 2 * b) :
    fixedG_arr[nodeIdx 80 (b + d) b]! = (fixedG_rows[b]!)[d]! := by
  rw [nodeIdx_80_eq b d hb]
  exact fixedG_arr_node b d hb hd

lemma lvF_nodeIdx (b d : Nat) (hb : b ≤ 80) (hd : d ≤ 160 - 2 * b) :
    lvF_arr[nodeIdx 80 (b + d) b]! = (lvF_rows[b]!)[d]! := by
  rw [nodeIdx_80_eq b d hb]
  exact lvF_arr_node b d hb hd

lemma lvG_nodeIdx (b d : Nat) (hb : b ≤ 80) (hd : d ≤ 160 - 2 * b) :
    lvG_arr[nodeIdx 80 (b + d) b]! = (lvG_rows[b]!)[d]! := by
  rw [nodeIdx_80_eq b d hb]
  exact lvG_arr_node b d hb hd

lemma fixed_node_bounds (b d : Nat) (hb : b ≤ 80) (hd : d ≤ 160 - 2 * b) :
    0 ≤ fixedF_arr[nodeIdx 80 (b + d) b]! ∧
    fixedF_arr[nodeIdx 80 (b + d) b]! ≤ 9994154 ∧
    10000000 ≤ fixedG_arr[nodeIdx 80 (b + d) b]! ∧
    fixedG_arr[nodeIdx 80 (b + d) b]! ≤ 50000000 := by
  rw [fixedF_nodeIdx b d hb hd, fixedG_nodeIdx b d hb hd]
  have hlen : (fixedF_rows[b]!).length = 161 - 2 * b := fixedF_row_len b (by omega)
  exact checkFixedNodes_sound _ _ (fixed_all_nodes_ok b (by omega)) d (by omega)

lemma lv_node_bounds (b d : Nat) (hb : b ≤ 80) (hd : d ≤ 160 - 2 * b) :
    lvG_arr[nodeIdx 80 (b + d) b]! ≤ 0 ∧
    lvG_arr[nodeIdx 80 (b + d) b]! ≤ lvF_arr[nodeIdx 80 (b + d) b]! ∧
    -1500000 ≤ lvF_arr[nodeIdx 80 (b + d) b]! ∧
    lvF_arr[nodeIdx 80 (b + d) b]! ≤ 15056747 ∧
    -250000000 ≤ lvG_arr[nodeIdx 80 (b + d) b]! ∧
    (d = 160 - 2 * b → lvF_arr[nodeIdx 80 (b + d) b]! ≤ 0) := by
  rw [lvF_nodeIdx b d hb hd, lvG_nodeIdx b d hb hd]
  have hlen : (lvF_rows[b]!).length = 161 - 2 * b := lvF_row_len b (by omega)
  have h := checkLVNodes_sound _ _ (lv_all_nodes_ok b (by omega)) d (by omega)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun hd_eq => h.2.2.2.2.2 (by omega)⟩

lemma mem_gridSimplices_80_cases {s : SimplexSpec} (hs : s ∈ gridSimplices 80) :
    ∃ b < 80,
      (s = { v0a := b, v0b := b, v1a := b + 1, v1b := b, v2a := b + 1, v2b := b + 1,
             fw0a := b, fw0b := b, fw1a := b + 1, fw1b := b,
             fz0a := b + 1, fz0b := b, fz1a := b + 1, fz1b := b + 1,
             xmax_u := 1, isDiag := true }) ∨
      (∃ d, 1 ≤ d ∧ d < 160 - 2 * b ∧
        s = { v0a := b + d, v0b := b, v1a := b + d + 1, v1b := b, v2a := b + d, v2b := b + 1,
              fw0a := b + d, fw0b := b, fw1a := b + d + 1, fw1b := b,
              fz0a := b + d, fz0b := b, fz1a := b + d, fz1b := b + 1,
              xmax_u := Int.ofNat (d + 1), isDiag := false }) ∨
      (∃ d, 1 ≤ d ∧ d + 1 < 160 - 2 * b ∧
        s = { v0a := b + d + 1, v0b := b, v1a := b + d, v1b := b + 1, v2a := b + d + 1, v2b := b + 1,
              fw0a := b + d, fw0b := b + 1, fw1a := b + d + 1, fw1b := b + 1,
              fz0a := b + d + 1, fz0b := b, fz1a := b + d + 1, fz1b := b + 1,
              xmax_u := Int.ofNat (d + 1), isDiag := false }) := by
  unfold gridSimplices at hs
  rw [List.mem_flatMap] at hs
  rcases hs with ⟨b, hb_mem, hs⟩
  rw [List.mem_range] at hb_mem
  rw [List.mem_flatMap] at hs
  rcases hs with ⟨d, hd_mem, hs⟩
  rw [List.mem_range] at hd_mem
  refine ⟨b, hb_mem, ?_⟩
  by_cases hd0 : d = 0
  · subst hd0; simp only [Nat.add_zero, beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hs
    exact Or.inl hs
  · have hbeq : (d == 0) = false := beq_false_of_ne hd0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hs
    by_cases hcond : b + d + b + 2 ≤ 2 * 80
    · rw [if_pos hcond] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact Or.inr (Or.inl ⟨d, by omega, by omega, rfl⟩)
      · exact Or.inr (Or.inr ⟨d, by omega, by omega, rfl⟩)
    · rw [if_neg hcond, List.mem_singleton] at hs
      exact Or.inr (Or.inl ⟨d, by omega, by omega, hs⟩)

theorem gridSimplices_80_length : (gridSimplices 80).length = 12800 := by
  unfold gridSimplices
  have hrow : ∀ b < 80,
      ((List.range (2 * 80 - 2 * b)).flatMap fun d =>
        let a := b + d
        if d == 0 then
          [{ v0a := a, v0b := a, v1a := a + 1, v1b := a, v2a := a + 1, v2b := a + 1,
             fw0a := a, fw0b := a, fw1a := a + 1, fw1b := a,
             fz0a := a + 1, fz0b := a, fz1a := a + 1, fz1b := a + 1,
             xmax_u := 1, isDiag := true }]
        else
          let s1 : SimplexSpec :=
            { v0a := a, v0b := b, v1a := a + 1, v1b := b, v2a := a, v2b := b + 1,
              fw0a := a, fw0b := b, fw1a := a + 1, fw1b := b,
              fz0a := a, fz0b := b, fz1a := a, fz1b := b + 1,
              xmax_u := Int.ofNat (d + 1), isDiag := false }
          if a + b + 2 ≤ 2 * 80 then
            let s2 : SimplexSpec :=
              { v0a := a + 1, v0b := b, v1a := a, v1b := b + 1, v2a := a + 1, v2b := b + 1,
                fw0a := a, fw0b := b + 1, fw1a := a + 1, fw1b := b + 1,
                fz0a := a + 1, fz0b := b, fz1a := a + 1, fz1b := b + 1,
                xmax_u := Int.ofNat (d + 1), isDiag := false }
            [s1, s2]
          else
            [s1]).length = 318 - 4 * b := by
    intro b hb
    rw [List.length_flatMap]
    have hmap : ∀ d ∈ List.range (2 * 80 - 2 * b),
        (let a := b + d
         if d == 0 then
           [{ v0a := a, v0b := a, v1a := a + 1, v1b := a, v2a := a + 1, v2b := a + 1,
              fw0a := a, fw0b := a, fw1a := a + 1, fw1b := a,
              fz0a := a + 1, fz0b := a, fz1a := a + 1, fz1b := a + 1,
              xmax_u := 1, isDiag := true }]
         else
           let s1 : SimplexSpec :=
             { v0a := a, v0b := b, v1a := a + 1, v1b := b, v2a := a, v2b := b + 1,
               fw0a := a, fw0b := b, fw1a := a + 1, fw1b := b,
               fz0a := a, fz0b := b, fz1a := a, fz1b := b + 1,
               xmax_u := Int.ofNat (d + 1), isDiag := false }
           if a + b + 2 ≤ 2 * 80 then
             let s2 : SimplexSpec :=
               { v0a := a + 1, v0b := b, v1a := a, v1b := b + 1, v2a := a + 1, v2b := b + 1,
                 fw0a := a, fw0b := b + 1, fw1a := a + 1, fw1b := b + 1,
                 fz0a := a + 1, fz0b := b, fz1a := a + 1, fz1b := b + 1,
                 xmax_u := Int.ofNat (d + 1), isDiag := false }
             [s1, s2]
           else
             [s1]).length = (if d = 0 ∨ d = 159 - 2 * b then 1 else 2) := by
      intro d hd
      rw [List.mem_range] at hd
      by_cases hd0 : d = 0
      · subst hd0; simp
      · have hbeq : (d == 0) = false := beq_false_of_ne hd0
        dsimp only; rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hlast : d = 159 - 2 * b
        · have hnot : ¬ (b + d + b + 2 ≤ 2 * 80) := by omega
          rw [if_neg hnot, if_pos (Or.inr hlast)]; rfl
        · have hok : b + d + b + 2 ≤ 2 * 80 := by omega
          rw [if_pos hok, if_neg (by omega)]; rfl
    simp only [Function.comp_def]
    rw [List.map_congr_left hmap]
    have hsum_aux : ∀ m : Nat, 2 ≤ m →
        ((List.range m).map (fun d => if d = 0 ∨ d = m - 1 then 1 else 2)).sum = 2 * m - 2 := by
      intro m hm
      have h1 : List.range m = 0 :: (List.range (m - 1)).map (· + 1) := by
        cases m with
        | zero => omega
        | succ k => simp [List.range_succ_eq_map]
      rw [h1, List.map_cons, List.sum_cons, if_pos (Or.inl rfl), List.map_map]
      have h2 : List.range (m - 1) = List.range (m - 2) ++ [m - 2] := by
        have : m - 1 = (m - 2) + 1 := by omega
        rw [this, List.range_succ]
      rw [h2, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hlast_eq : (if (m - 2 + 1 = 0 ∨ m - 2 + 1 = m - 1) then 1 else 2) = 1 := by
        rw [if_pos (Or.inr (by omega))]
      have hmid : ∀ x ∈ List.range (m - 2),
          (if (x + 1 = 0 ∨ x + 1 = m - 1) then 1 else 2) = 2 := by
        intro x hx; rw [List.mem_range] at hx; rw [if_neg (by omega)]
      rw [Function.comp_def]
      dsimp only
      rw [hlast_eq]
      have hmid' : ((List.range (m - 2)).map (fun x => if x + 1 = 0 ∨ x + 1 = m - 1 then 1 else 2)) =
          List.replicate (m - 2) 2 := by
        rw [List.map_congr_left hmid]; simp [List.map_const']
      change 1 + (((List.range (m - 2)).map (fun x => if x + 1 = 0 ∨ x + 1 = m - 1 then 1 else 2)).sum + 1) = 2 * m - 2
      rw [hmid', List.sum_replicate, smul_eq_mul]
      omega
    have heq_m : 2 * 80 - 2 * b - 1 = 159 - 2 * b := by omega
    rw [← heq_m, hsum_aux (2 * 80 - 2 * b) (by omega)]
    omega
  rw [List.length_flatMap]
  simp only [Function.comp_def]
  rw [List.map_congr_left (fun b hb => hrow b (List.mem_range.mp hb))]
  decide

private lemma checkFixedDiag_bridge (f00 f01 f10 g00 g01 g10 : Int)
    (h : checkFixedDiag f00 f01 f10 g00 g01 g10 = true) :
    let P0 := 16000 * 10000 * (f00 - f01) - 10000000 * 361 * 1
    let P1 := 16000 * 10000 * (f01 - f10) - 10000000 * 361 * 1
    let gw := 16000 * 10000 * (g00 - g01) - 10000000 * 361 * 1
    let gz := 16000 * 10000 * (g01 - g10) - 10000000 * 361 * 1
    let P2 := 16000 * 10000 * ((g00 - g01) + (g01 - g10)) - 10000000 * 361 * 1
    let Dmax := max (77 * (g00 - f00) + 200 * (g01 - f01)) (77 * (g10 - f10) + 200 * (g01 - f01))
    0 < P0 ∧ 0 < P1 ∧ 0 ≤ gw ∧ 0 ≤ gz ∧ 0 < P2 ∧
    1 * 361 ^ 3 * 10000 ^ 2 * Dmax ^ 2 * (P0 + P1) < 160000 * 16000 * P0 * P1 * P2 := by
  unfold checkFixedDiag at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP0, hP1⟩, hgw⟩, hgz⟩, hP2⟩, hInt⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  dsimp only; rw [max_def]
  convert hInt using 1; all_goals ring

private lemma checkFixedS1_bridge (xmax_u f00 f01 f10 g00 g01 g10 : Int)
    (h : checkFixedS1 xmax_u f00 f01 f10 g00 g01 g10 = true) :
    let P0 := 16000 * 10000 * (f00 - f01) - 10000000 * 361 * 1
    let P1 := 16000 * 10000 * (f00 - f10) - 10000000 * 361 * 1
    let gw := 16000 * 10000 * (g00 - g01) - 10000000 * 361 * 1
    let gz := 16000 * 10000 * (g00 - g10) - 10000000 * 361 * 1
    let P2 := 16000 * 10000 * ((g00 - g01) + (g00 - g10)) - 10000000 * 361 * 1
    let Dmax := 200 * max (g00 - f00) (max (g01 - f01) (g10 - f10))
    0 < P0 ∧ 0 < P1 ∧ 0 ≤ gw ∧ 0 ≤ gz ∧ 0 < P2 ∧
    xmax_u * 361 ^ 3 * 10000 ^ 2 * Dmax ^ 2 * (P0 + P1) < 160000 * 16000 * P0 * P1 * P2 := by
  unfold checkFixedS1 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP0, hP1⟩, hgw⟩, hgz⟩, hP2⟩, hInt⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  dsimp only; rw [max_def, max_def]
  convert hInt using 1; all_goals ring

private lemma checkFixedS2_bridge (xmax_u f01 f10 f11 g01 g10 g11 : Int)
    (h : checkFixedS2 xmax_u f01 f10 f11 g01 g10 g11 = true) :
    let P0 := 16000 * 10000 * (f10 - f11) - 10000000 * 361 * 1
    let P1 := 16000 * 10000 * (f01 - f11) - 10000000 * 361 * 1
    let gw := 16000 * 10000 * (g10 - g11) - 10000000 * 361 * 1
    let gz := 16000 * 10000 * (g01 - g11) - 10000000 * 361 * 1
    let P2 := 16000 * 10000 * ((g10 - g11) + (g01 - g11)) - 10000000 * 361 * 1
    let Dmax := 200 * max (g01 - f01) (max (g10 - f10) (g11 - f11))
    0 < P0 ∧ 0 < P1 ∧ 0 ≤ gw ∧ 0 ≤ gz ∧ 0 < P2 ∧
    xmax_u * 361 ^ 3 * 10000 ^ 2 * Dmax ^ 2 * (P0 + P1) < 160000 * 16000 * P0 * P1 * P2 := by
  unfold checkFixedS2 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP0, hP1⟩, hgw⟩, hgz⟩, hP2⟩, hInt⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  dsimp only; rw [max_def, max_def]
  convert hInt using 1; all_goals ring

private lemma checkLVDiag_bridge (f00 f01 f10 g00 g01 g10 : Int)
    (h : checkLVDiag f00 f01 f10 g00 g01 g10 = true) :
    let P0 := 10000000 * 1 * 10000 + 2 * 25 * 10000 * (f01 - f00) - 2 * 10000000 * 1 * 1
    let P1 := 10000000 * 1 * 10000 + 2 * 25 * 10000 * (f10 - f01) - 2 * 10000000 * 1 * 1
    let gw := 10000000 * 1 * 10000 + 2 * 25 * 10000 * (g01 - g00) - 2 * 10000000 * 1 * 1
    let gz := 10000000 * 1 * 10000 + 2 * 25 * 10000 * (g10 - g01) - 2 * 10000000 * 1 * 1
    let P2 := 2 * 10000000 * 1 * 10000 + 2 * 25 * 10000 * ((g01 - g00) + (g10 - g01)) - 2 * 10000000 * 1 * 1
    let Dmax := max (77 * (f00 - g00) + 200 * (f01 - g01)) (77 * (f10 - g10) + 200 * (f01 - g01))
    0 < P0 ∧ 0 < P1 ∧ 0 ≤ gw ∧ 0 ≤ gz ∧ 0 < P2 ∧
    1 * 1 ^ 3 * 10000 ^ 2 * Dmax ^ 2 * (P0 + P1) < 40000 * 25 * P0 * P1 * P2 := by
  unfold checkLVDiag at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP0, hP1⟩, hgw⟩, hgz⟩, hP2⟩, hInt⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  dsimp only; rw [max_def]
  convert hInt using 1; all_goals ring

private lemma checkLVS1_bridge (xmax_u f00 f01 f10 g00 g01 g10 : Int)
    (h : checkLVS1 xmax_u f00 f01 f10 g00 g01 g10 = true) :
    let P0 := 10000000 * 1 * 10000 + 2 * 25 * 10000 * (f01 - f00) - 2 * 10000000 * 1 * 1
    let P1 := 10000000 * 1 * 10000 + 2 * 25 * 10000 * (f10 - f00) - 2 * 10000000 * 1 * 1
    let gw := 10000000 * 1 * 10000 + 2 * 25 * 10000 * (g01 - g00) - 2 * 10000000 * 1 * 1
    let gz := 10000000 * 1 * 10000 + 2 * 25 * 10000 * (g10 - g00) - 2 * 10000000 * 1 * 1
    let P2 := 2 * 10000000 * 1 * 10000 + 2 * 25 * 10000 * ((g01 - g00) + (g10 - g00)) - 2 * 10000000 * 1 * 1
    let Dmax := 200 * max (f00 - g00) (max (f01 - g01) (f10 - g10))
    0 < P0 ∧ 0 < P1 ∧ 0 ≤ gw ∧ 0 ≤ gz ∧ 0 < P2 ∧
    xmax_u * 1 ^ 3 * 10000 ^ 2 * Dmax ^ 2 * (P0 + P1) < 40000 * 25 * P0 * P1 * P2 := by
  unfold checkLVS1 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP0, hP1⟩, hgw⟩, hgz⟩, hP2⟩, hInt⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  dsimp only; rw [max_def, max_def]
  convert hInt using 1; all_goals ring

private lemma checkLVS2_bridge (xmax_u f01 f10 f11 g01 g10 g11 : Int)
    (h : checkLVS2 xmax_u f01 f10 f11 g01 g10 g11 = true) :
    let P0 := 10000000 * 1 * 10000 + 2 * 25 * 10000 * (f11 - f10) - 2 * 10000000 * 1 * 1
    let P1 := 10000000 * 1 * 10000 + 2 * 25 * 10000 * (f11 - f01) - 2 * 10000000 * 1 * 1
    let gw := 10000000 * 1 * 10000 + 2 * 25 * 10000 * (g11 - g10) - 2 * 10000000 * 1 * 1
    let gz := 10000000 * 1 * 10000 + 2 * 25 * 10000 * (g11 - g01) - 2 * 10000000 * 1 * 1
    let P2 := 2 * 10000000 * 1 * 10000 + 2 * 25 * 10000 * ((g11 - g10) + (g11 - g01)) - 2 * 10000000 * 1 * 1
    let Dmax := 200 * max (f01 - g01) (max (f10 - g10) (f11 - g11))
    0 < P0 ∧ 0 < P1 ∧ 0 ≤ gw ∧ 0 ≤ gz ∧ 0 < P2 ∧
    xmax_u * 1 ^ 3 * 10000 ^ 2 * Dmax ^ 2 * (P0 + P1) < 40000 * 25 * P0 * P1 * P2 := by
  unfold checkLVS2 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP0, hP1⟩, hgw⟩, hgz⟩, hP2⟩, hInt⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  dsimp only; rw [max_def, max_def]
  convert hInt using 1; all_goals ring

theorem fixed_time_1805_boundaries_verified :
    checkFixedBoundaries fixedF_arr fixedG_arr 80 10000000 = true := by
  unfold checkFixedBoundaries
  rw [fixedF_arr_size, fixedG_arr_size, fixedF_arr_zero]
  simp only [beq_self_eq_true, Bool.true_and, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  intro b hb d hd
  have hnb := fixed_node_bounds b d (by omega) (by omega)
  refine ⟨by omega, ?_⟩
  by_cases hterm : (b + d + b == 2 * 80) = true
  · rw [hterm]; simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hnb.1, hnb.2.2.1⟩
  · simp [hterm]

theorem fixed_time_1805_all_12800_simplices_verified :
    (gridSimplices 80).all (checkFixedSimplex fixedF_arr fixedG_arr 80 10000000 361 16000 1 10000) = true := by
  rw [List.all_eq_true]
  intro s hs
  rcases mem_gridSimplices_80_cases hs with ⟨b, hb, rfl | ⟨d, hd1, hd_lt, rfl⟩ | ⟨d, hd1, hd_lt, rfl⟩⟩
  · have hrow := checkFixedRow_sound _ _ _ _ (fixed_all_rows_ok b hb)
    have h00f : fixedF_arr[nodeIdx 80 b b]! = (fixedF_rows[b]!)[0]! := by
      simpa only [Nat.add_zero] using fixedF_nodeIdx b 0 (by omega) (by omega)
    have h01f : fixedF_arr[nodeIdx 80 (b + 1) b]! = (fixedF_rows[b]!)[1]! := fixedF_nodeIdx b 1 (by omega) (by omega)
    have h10f : fixedF_arr[nodeIdx 80 (b + 1) (b + 1)]! = (fixedF_rows[b + 1]!)[0]! := by
      simpa only [Nat.add_zero] using fixedF_nodeIdx (b + 1) 0 (by omega) (by omega)
    have h00g : fixedG_arr[nodeIdx 80 b b]! = (fixedG_rows[b]!)[0]! := by
      simpa only [Nat.add_zero] using fixedG_nodeIdx b 0 (by omega) (by omega)
    have h01g : fixedG_arr[nodeIdx 80 (b + 1) b]! = (fixedG_rows[b]!)[1]! := fixedG_nodeIdx b 1 (by omega) (by omega)
    have h10g : fixedG_arr[nodeIdx 80 (b + 1) (b + 1)]! = (fixedG_rows[b + 1]!)[0]! := by
      simpa only [Nat.add_zero] using fixedG_nodeIdx (b + 1) 0 (by omega) (by omega)
    unfold checkFixedSimplex fixedDmax
    simp only [h00f, h01f, h10f, h00g, h01g, h10g, ↓reduceIte, decide_eq_true_eq]
    exact checkFixedDiag_bridge _ _ _ _ _ _ hrow.1
  · have hrow := checkFixedRow_sound _ _ _ _ (fixed_all_rows_ok b hb)
    have hlen1 : (fixedF_rows[b + 1]!).length = 159 - 2 * b := by have := fixedF_row_len (b + 1) (by omega); omega
    have hs1 := (hrow.2 d hd1 (by omega)).1
    have h00f : fixedF_arr[nodeIdx 80 (b + d) b]! = (fixedF_rows[b]!)[d]! := fixedF_nodeIdx b d (by omega) (by omega)
    have h01f : fixedF_arr[nodeIdx 80 (b + d + 1) b]! = (fixedF_rows[b]!)[d + 1]! := by
      have : b + d + 1 = b + (d + 1) := by omega
      rw [this]; exact fixedF_nodeIdx b (d + 1) (by omega) (by omega)
    have h10f : fixedF_arr[nodeIdx 80 (b + d) (b + 1)]! = (fixedF_rows[b + 1]!)[d - 1]! := by
      have : b + d = (b + 1) + (d - 1) := by omega
      rw [this]; exact fixedF_nodeIdx (b + 1) (d - 1) (by omega) (by omega)
    have h00g : fixedG_arr[nodeIdx 80 (b + d) b]! = (fixedG_rows[b]!)[d]! := fixedG_nodeIdx b d (by omega) (by omega)
    have h01g : fixedG_arr[nodeIdx 80 (b + d + 1) b]! = (fixedG_rows[b]!)[d + 1]! := by
      have : b + d + 1 = b + (d + 1) := by omega
      rw [this]; exact fixedG_nodeIdx b (d + 1) (by omega) (by omega)
    have h10g : fixedG_arr[nodeIdx 80 (b + d) (b + 1)]! = (fixedG_rows[b + 1]!)[d - 1]! := by
      have : b + d = (b + 1) + (d - 1) := by omega
      rw [this]; exact fixedG_nodeIdx (b + 1) (d - 1) (by omega) (by omega)
    unfold checkFixedSimplex fixedDmax
    simp only [h00f, h01f, h10f, h00g, h01g, h10g, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    exact checkFixedS1_bridge _ _ _ _ _ _ _ hs1
  · have hrow := checkFixedRow_sound _ _ _ _ (fixed_all_rows_ok b hb)
    have hlen1 : (fixedF_rows[b + 1]!).length = 159 - 2 * b := by have := fixedF_row_len (b + 1) (by omega); omega
    have hs2 := (hrow.2 d hd1 (by omega)).2 (by omega)
    have h01f : fixedF_arr[nodeIdx 80 (b + d + 1) b]! = (fixedF_rows[b]!)[d + 1]! := by
      have : b + d + 1 = b + (d + 1) := by omega
      rw [this]; exact fixedF_nodeIdx b (d + 1) (by omega) (by omega)
    have h10f : fixedF_arr[nodeIdx 80 (b + d) (b + 1)]! = (fixedF_rows[b + 1]!)[d - 1]! := by
      have : b + d = (b + 1) + (d - 1) := by omega
      rw [this]; exact fixedF_nodeIdx (b + 1) (d - 1) (by omega) (by omega)
    have h11f : fixedF_arr[nodeIdx 80 (b + d + 1) (b + 1)]! = (fixedF_rows[b + 1]!)[d]! := by
      have : b + d + 1 = (b + 1) + d := by omega
      rw [this]; exact fixedF_nodeIdx (b + 1) d (by omega) (by omega)
    have h01g : fixedG_arr[nodeIdx 80 (b + d + 1) b]! = (fixedG_rows[b]!)[d + 1]! := by
      have : b + d + 1 = b + (d + 1) := by omega
      rw [this]; exact fixedG_nodeIdx b (d + 1) (by omega) (by omega)
    have h10g : fixedG_arr[nodeIdx 80 (b + d) (b + 1)]! = (fixedG_rows[b + 1]!)[d - 1]! := by
      have : b + d = (b + 1) + (d - 1) := by omega
      rw [this]; exact fixedG_nodeIdx (b + 1) (d - 1) (by omega) (by omega)
    have h11g : fixedG_arr[nodeIdx 80 (b + d + 1) (b + 1)]! = (fixedG_rows[b + 1]!)[d]! := by
      have : b + d + 1 = (b + 1) + d := by omega
      rw [this]; exact fixedG_nodeIdx (b + 1) d (by omega) (by omega)
    unfold checkFixedSimplex fixedDmax
    simp only [h01f, h10f, h11f, h01g, h10g, h11g, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    exact checkFixedS2_bridge _ _ _ _ _ _ _ hs2

/-- Quantified real-number PSD theorem over all 12,800 Fixed-Time simplices (`T = 361/200 -> 1.8000 M^{1/3}`),
    proved in pure standard axioms (`[propext, Classical.choice, Quot.sound]`, zero `Lean.ofReduceBool`). -/
theorem fixed_time_1805_every_simplex_real_psd :
    ∀ s ∈ gridSimplices 80,
      let h : ℝ := (361 : ℝ) / 16000
      let δ : ℝ := (1 : ℝ) / 10000
      let a0 : ℝ := ((fixedF_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / ((10000000 : ℝ) * h)
      let a1 : ℝ := ((fixedF_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / ((10000000 : ℝ) * h)
      let gw_r : ℝ := ((fixedG_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / ((10000000 : ℝ) * h)
      let gz_r : ℝ := ((fixedG_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / ((10000000 : ℝ) * h)
      let a2 : ℝ := gw_r + gz_r
      let w2 : ℝ := ((s.xmax_u : ℝ) * 361 * (fixedDmax fixedF_arr fixedG_arr 80 s : ℝ) ^ 2) / (160000 * (10000000 : ℝ) ^ 2 * 16000)
      (δ ≤ gw_r) ∧ (δ ≤ gz_r) ∧
        ∀ w : ℝ, w ^ 2 ≤ w2 →
          ∀ x0 x1 x2 : ℝ,
            δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) ≤
              a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 - 2 * w * x0 * x2 + 2 * w * x1 * x2 := by
  intro s hs
  have hchk := List.all_eq_true.mp fixed_time_1805_all_12800_simplices_verified s hs
  have hres := checkFixedSimplex_sound fixedF_arr fixedG_arr 80 10000000 361 16000 1 10000 s
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hchk
  simpa using hres

theorem las_vegas_1505_boundaries_verified :
    checkLVBoundaries lvF_arr lvG_arr 80 = true := by
  unfold checkLVBoundaries
  rw [lvF_arr_size, lvG_arr_size, lvF_arr_zero]
  simp only [beq_self_eq_true, Bool.true_and, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  intro b hb d hd
  have hnb := lv_node_bounds b d (by omega) (by omega)
  refine ⟨⟨hnb.1, hnb.2.1⟩, ?_⟩
  by_cases hterm : (b + d + b == 2 * 80) = true
  · rw [hterm]; simp only [↓reduceIte, decide_eq_true_eq]
    have hd_eq : d = 160 - 2 * b := by
      have : b + d + b = 2 * 80 := beq_iff_eq.mp hterm
      omega
    exact hnb.2.2.2.2.2 hd_eq
  · simp [hterm]

theorem las_vegas_1505_all_12800_simplices_verified :
    (gridSimplices 80).all (checkLVSimplex lvF_arr lvG_arr 80 10000000 1 25 1 10000) = true := by
  rw [List.all_eq_true]
  intro s hs
  rcases mem_gridSimplices_80_cases hs with ⟨b, hb, rfl | ⟨d, hd1, hd_lt, rfl⟩ | ⟨d, hd1, hd_lt, rfl⟩⟩
  · have hrow := checkLVRow_sound _ _ _ _ (lv_all_rows_ok b hb)
    have h00f : lvF_arr[nodeIdx 80 b b]! = (lvF_rows[b]!)[0]! := by
      simpa only [Nat.add_zero] using lvF_nodeIdx b 0 (by omega) (by omega)
    have h01f : lvF_arr[nodeIdx 80 (b + 1) b]! = (lvF_rows[b]!)[1]! := lvF_nodeIdx b 1 (by omega) (by omega)
    have h10f : lvF_arr[nodeIdx 80 (b + 1) (b + 1)]! = (lvF_rows[b + 1]!)[0]! := by
      simpa only [Nat.add_zero] using lvF_nodeIdx (b + 1) 0 (by omega) (by omega)
    have h00g : lvG_arr[nodeIdx 80 b b]! = (lvG_rows[b]!)[0]! := by
      simpa only [Nat.add_zero] using lvG_nodeIdx b 0 (by omega) (by omega)
    have h01g : lvG_arr[nodeIdx 80 (b + 1) b]! = (lvG_rows[b]!)[1]! := lvG_nodeIdx b 1 (by omega) (by omega)
    have h10g : lvG_arr[nodeIdx 80 (b + 1) (b + 1)]! = (lvG_rows[b + 1]!)[0]! := by
      simpa only [Nat.add_zero] using lvG_nodeIdx (b + 1) 0 (by omega) (by omega)
    unfold checkLVSimplex lvDmax
    simp only [h00f, h01f, h10f, h00g, h01g, h10g, ↓reduceIte, decide_eq_true_eq]
    exact checkLVDiag_bridge _ _ _ _ _ _ hrow.1
  · have hrow := checkLVRow_sound _ _ _ _ (lv_all_rows_ok b hb)
    have hlen1 : (lvF_rows[b + 1]!).length = 159 - 2 * b := by have := lvF_row_len (b + 1) (by omega); omega
    have hs1 := (hrow.2 d hd1 (by omega)).1
    have h00f : lvF_arr[nodeIdx 80 (b + d) b]! = (lvF_rows[b]!)[d]! := lvF_nodeIdx b d (by omega) (by omega)
    have h01f : lvF_arr[nodeIdx 80 (b + d + 1) b]! = (lvF_rows[b]!)[d + 1]! := by
      have : b + d + 1 = b + (d + 1) := by omega
      rw [this]; exact lvF_nodeIdx b (d + 1) (by omega) (by omega)
    have h10f : lvF_arr[nodeIdx 80 (b + d) (b + 1)]! = (lvF_rows[b + 1]!)[d - 1]! := by
      have : b + d = (b + 1) + (d - 1) := by omega
      rw [this]; exact lvF_nodeIdx (b + 1) (d - 1) (by omega) (by omega)
    have h00g : lvG_arr[nodeIdx 80 (b + d) b]! = (lvG_rows[b]!)[d]! := lvG_nodeIdx b d (by omega) (by omega)
    have h01g : lvG_arr[nodeIdx 80 (b + d + 1) b]! = (lvG_rows[b]!)[d + 1]! := by
      have : b + d + 1 = b + (d + 1) := by omega
      rw [this]; exact lvG_nodeIdx b (d + 1) (by omega) (by omega)
    have h10g : lvG_arr[nodeIdx 80 (b + d) (b + 1)]! = (lvG_rows[b + 1]!)[d - 1]! := by
      have : b + d = (b + 1) + (d - 1) := by omega
      rw [this]; exact lvG_nodeIdx (b + 1) (d - 1) (by omega) (by omega)
    unfold checkLVSimplex lvDmax
    simp only [h00f, h01f, h10f, h00g, h01g, h10g, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    exact checkLVS1_bridge _ _ _ _ _ _ _ hs1
  · have hrow := checkLVRow_sound _ _ _ _ (lv_all_rows_ok b hb)
    have hlen1 : (lvF_rows[b + 1]!).length = 159 - 2 * b := by have := lvF_row_len (b + 1) (by omega); omega
    have hs2 := (hrow.2 d hd1 (by omega)).2 (by omega)
    have h01f : lvF_arr[nodeIdx 80 (b + d + 1) b]! = (lvF_rows[b]!)[d + 1]! := by
      have : b + d + 1 = b + (d + 1) := by omega
      rw [this]; exact lvF_nodeIdx b (d + 1) (by omega) (by omega)
    have h10f : lvF_arr[nodeIdx 80 (b + d) (b + 1)]! = (lvF_rows[b + 1]!)[d - 1]! := by
      have : b + d = (b + 1) + (d - 1) := by omega
      rw [this]; exact lvF_nodeIdx (b + 1) (d - 1) (by omega) (by omega)
    have h11f : lvF_arr[nodeIdx 80 (b + d + 1) (b + 1)]! = (lvF_rows[b + 1]!)[d]! := by
      have : b + d + 1 = (b + 1) + d := by omega
      rw [this]; exact lvF_nodeIdx (b + 1) d (by omega) (by omega)
    have h01g : lvG_arr[nodeIdx 80 (b + d + 1) b]! = (lvG_rows[b]!)[d + 1]! := by
      have : b + d + 1 = b + (d + 1) := by omega
      rw [this]; exact lvG_nodeIdx b (d + 1) (by omega) (by omega)
    have h10g : lvG_arr[nodeIdx 80 (b + d) (b + 1)]! = (lvG_rows[b + 1]!)[d - 1]! := by
      have : b + d = (b + 1) + (d - 1) := by omega
      rw [this]; exact lvG_nodeIdx (b + 1) (d - 1) (by omega) (by omega)
    have h11g : lvG_arr[nodeIdx 80 (b + d + 1) (b + 1)]! = (lvG_rows[b + 1]!)[d]! := by
      have : b + d + 1 = (b + 1) + d := by omega
      rw [this]; exact lvG_nodeIdx (b + 1) d (by omega) (by omega)
    unfold checkLVSimplex lvDmax
    simp only [h01f, h10f, h11f, h01g, h10g, h11g, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    exact checkLVS2_bridge _ _ _ _ _ _ _ hs2

/-- Quantified real-number PSD theorem over all 12,800 Adaptive Las Vegas simplices (`E[τ] ≥ 1.5000 M^{1/3}`),
    proved in pure standard axioms (`[propext, Classical.choice, Quot.sound]`, zero `Lean.ofReduceBool`). -/
theorem las_vegas_1505_every_simplex_real_psd :
    ∀ s ∈ gridSimplices 80,
      let h : ℝ := (1 : ℝ) / 25
      let δ : ℝ := (1 : ℝ) / 10000
      let a0 : ℝ := 1 / 2 + ((lvF_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) - (lvF_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ)) / ((10000000 : ℝ) * h)
      let a1 : ℝ := 1 / 2 + ((lvF_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) - (lvF_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ)) / ((10000000 : ℝ) * h)
      let gw_r : ℝ := 1 / 2 + ((lvG_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) - (lvG_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ)) / ((10000000 : ℝ) * h)
      let gz_r : ℝ := 1 / 2 + ((lvG_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) - (lvG_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ)) / ((10000000 : ℝ) * h)
      let a2 : ℝ := gw_r + gz_r
      let w2 : ℝ := ((s.xmax_u : ℝ) * 1 * (lvDmax lvF_arr lvG_arr 80 s : ℝ) ^ 2) / (160000 * (10000000 : ℝ) ^ 2 * 25)
      (δ ≤ gw_r) ∧ (δ ≤ gz_r) ∧
        ∀ w : ℝ, w ^ 2 ≤ w2 →
          ∀ x0 x1 x2 : ℝ,
            δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) ≤
              a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 - 2 * w * x0 * x2 + 2 * w * x1 * x2 := by
  intro s hs
  have hchk := List.all_eq_true.mp las_vegas_1505_all_12800_simplices_verified s hs
  have hres := checkLVSimplex_sound lvF_arr lvG_arr 80 10000000 1 25 1 10000 s
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hchk
  simpa using hres

/-! ### Part 3: Round 8 3-Collision (`k = 3`, `M^{3/7}`) Exact 4×4 Sylvester & 3D Cone-Mollification Theorems -/

/-- Exact 4×4 Sylvester Criterion for our Round 8 3-Collision Coupled Multi-Field HJB LMI (`M4 ⪰ δ I_4`). -/
theorem sylvester4_3coll_margin_psd {a0 a1 a2 a3 δ w1 w2 W1 W2 : ℝ}
    (hp0 : 0 < a0 - δ) (hp1 : 0 < a1 - δ) (hp2 : 0 < a2 - δ) (hp3 : 0 < a3 - δ)
    (hw1 : w1 ^ 2 ≤ W1) (hw2 : w2 ^ 2 ≤ W2)
    (hdet : ((a0 - δ) + (a1 - δ)) * (W2 * (a3 - δ) + W1 * (a2 - δ)) <
      (a0 - δ) * (a1 - δ) * (a2 - δ) * (a3 - δ)) :
    ∀ x0 x1 x2 x3 : ℝ,
      δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ≤
        a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 + a3 * x3 ^ 2 -
        2 * w2 * x0 * x2 + 2 * w2 * x1 * x2 -
        2 * w1 * x0 * x3 + 2 * w1 * x1 * x3 := by
  intro x0 x1 x2 x3
  set p0 := a0 - δ
  set p1 := a1 - δ
  set p2 := a2 - δ
  set p3 := a3 - δ
  set C := w2 ^ 2 / p2 + w1 ^ 2 / p3
  have hC_nn : 0 ≤ C := by positivity
  have hC_le : C * (p0 + p1) ≤ p0 * p1 := by
    have hnum : w2 ^ 2 * p3 + w1 ^ 2 * p2 ≤ W2 * p3 + W1 * p2 := by
      nlinarith [hw1, hw2, hp2, hp3]
    have hmul : (p0 + p1) * (w2 ^ 2 * p3 + w1 ^ 2 * p2) ≤ p0 * p1 * p2 * p3 := by
      nlinarith [hnum, hdet, hp0, hp1]
    have hC_eq : C = (w2 ^ 2 * p3 + w1 ^ 2 * p2) / (p2 * p3) := by
      simp only [C]
      field_simp [ne_of_gt hp2, ne_of_gt hp3]
    rw [hC_eq, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hp2 hp3)]
    linarith
  have h2x2 : 0 ≤ (p0 - C) * x0 ^ 2 + (p1 - C) * x1 ^ 2 + 2 * C * x0 * x1 := by
    have hp0_gt : 0 < p0 - C := by nlinarith [hC_le, hC_nn, hp0, hp1]
    have hdisc : C ^ 2 ≤ (p0 - C) * (p1 - C) := by nlinarith [hC_le]
    have hsq1 : 0 ≤ (p0 - C) * (x0 + C / (p0 - C) * x1) ^ 2 :=
      mul_nonneg (le_of_lt hp0_gt) (sq_nonneg _)
    have hsq2 : 0 ≤ ((p1 - C) - C ^ 2 / (p0 - C)) * x1 ^ 2 := by
      apply mul_nonneg _ (sq_nonneg _)
      rw [sub_nonneg, div_le_iff₀ hp0_gt]
      linarith
    have hid2 :
        (p0 - C) * x0 ^ 2 + (p1 - C) * x1 ^ 2 + 2 * C * x0 * x1 =
        (p0 - C) * (x0 + C / (p0 - C) * x1) ^ 2 + ((p1 - C) - C ^ 2 / (p0 - C)) * x1 ^ 2 := by
      field_simp [ne_of_gt hp0_gt]
      ring
    rw [hid2]
    exact add_nonneg hsq1 hsq2
  have hsq2 : 0 ≤ p2 * (x2 - (w2 / p2) * (x0 - x1)) ^ 2 := mul_nonneg (le_of_lt hp2) (sq_nonneg _)
  have hsq3 : 0 ≤ p3 * (x3 - (w1 / p3) * (x0 - x1)) ^ 2 := mul_nonneg (le_of_lt hp3) (sq_nonneg _)
  have hid4 :
      (a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 + a3 * x3 ^ 2 -
        2 * w2 * x0 * x2 + 2 * w2 * x1 * x2 -
        2 * w1 * x0 * x3 + 2 * w1 * x1 * x3) -
      δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) =
      p2 * (x2 - (w2 / p2) * (x0 - x1)) ^ 2 +
      p3 * (x3 - (w1 / p3) * (x0 - x1)) ^ 2 +
      ((p0 - C) * x0 ^ 2 + (p1 - C) * x1 ^ 2 + 2 * C * x0 * x1) := by
    simp only [p0, p1, p2, p3, C]
    field_simp [ne_of_gt hp2, ne_of_gt hp3]
    ring
  rw [← sub_nonneg, hid4]
  exact add_nonneg (add_nonneg hsq2 hsq3) h2x2

/-- Exact 4-Corner Off-Diagonal Monotonicity for Round 8 3D Cone Mollification & 2-Face Convex Prisms
    (`k = 3`, handles ALL `0 ≤ W1, 0 ≤ W2` including `W1 = 0` or `W2 = 0`!). -/
theorem three_coll_m4_offdiag_monotone {a0 a1 a2 a3 δ W1 W2 w1 w2 : ℝ}
    (hW1 : 0 ≤ W1) (hW2 : 0 ≤ W2) (hw1 : |w1| ≤ W1) (hw2 : |w2| ≤ W2)
    (hM : ∀ y0 y1 y2 y3 : ℝ,
      δ * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) ≤
        a0 * y0 ^ 2 + a1 * y1 ^ 2 + a2 * y2 ^ 2 + a3 * y3 ^ 2 -
        2 * W2 * y0 * y2 + 2 * W2 * y1 * y2 -
        2 * W1 * y0 * y3 + 2 * W1 * y1 * y3) :
    ∀ x0 x1 x2 x3 : ℝ,
      δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ≤
        a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 + a3 * x3 ^ 2 -
        2 * w2 * x0 * x2 + 2 * w2 * x1 * x2 -
        2 * w1 * x0 * x3 + 2 * w1 * x1 * x3 := by
  intro x0 x1 x2 x3
  rcases eq_or_lt_of_le hW1 with rfl | hW1p
  · have hw1z : w1 = 0 := abs_nonpos_iff.mp hw1
    subst hw1z
    rcases eq_or_lt_of_le hW2 with rfl | hW2p
    · have hw2z : w2 = 0 := abs_nonpos_iff.mp hw2
      subst hw2z
      exact hM x0 x1 x2 x3
    · set l2p := (1 + w2 / W2) / 2
      set l2m := (1 - w2 / W2) / 2
      have hb2 := abs_le.mp hw2
      have hl2p : 0 ≤ l2p := by
        have : -1 ≤ w2 / W2 := by rw [le_div_iff₀ hW2p]; linarith [hb2.1]
        simp only [l2p]; linarith
      have hl2m : 0 ≤ l2m := by
        have : w2 / W2 ≤ 1 := by rw [div_le_iff₀ hW2p]; linarith [hb2.2]
        simp only [l2m]; linarith
      have hp := mul_le_mul_of_nonneg_left (hM x0 x1 x2 x3) hl2p
      have hm := mul_le_mul_of_nonneg_left (hM x0 x1 (-x2) x3) hl2m
      have hlhs : l2p * (δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2)) +
          l2m * (δ * (x0 ^ 2 + x1 ^ 2 + (-x2) ^ 2 + x3 ^ 2)) =
          δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by simp only [l2p, l2m]; ring
      have hrhs : l2p * (a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 + a3 * x3 ^ 2 -
          2 * W2 * x0 * x2 + 2 * W2 * x1 * x2 - 2 * 0 * x0 * x3 + 2 * 0 * x1 * x3) +
          l2m * (a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * (-x2) ^ 2 + a3 * x3 ^ 2 -
          2 * W2 * x0 * (-x2) + 2 * W2 * x1 * (-x2) - 2 * 0 * x0 * x3 + 2 * 0 * x1 * x3) =
          a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 + a3 * x3 ^ 2 -
          2 * w2 * x0 * x2 + 2 * w2 * x1 * x2 - 2 * 0 * x0 * x3 + 2 * 0 * x1 * x3 := by
        simp only [l2p, l2m]; field_simp [ne_of_gt hW2p]; ring
      linarith
  · rcases eq_or_lt_of_le hW2 with rfl | hW2p
    · have hw2z : w2 = 0 := abs_nonpos_iff.mp hw2
      subst hw2z
      set l1p := (1 + w1 / W1) / 2
      set l1m := (1 - w1 / W1) / 2
      have hb1 := abs_le.mp hw1
      have hl1p : 0 ≤ l1p := by
        have : -1 ≤ w1 / W1 := by rw [le_div_iff₀ hW1p]; linarith [hb1.1]
        simp only [l1p]; linarith
      have hl1m : 0 ≤ l1m := by
        have : w1 / W1 ≤ 1 := by rw [div_le_iff₀ hW1p]; linarith [hb1.2]
        simp only [l1m]; linarith
      have hp := mul_le_mul_of_nonneg_left (hM x0 x1 x2 x3) hl1p
      have hm := mul_le_mul_of_nonneg_left (hM x0 x1 x2 (-x3)) hl1m
      have hlhs : l1p * (δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2)) +
          l1m * (δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + (-x3) ^ 2)) =
          δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by simp only [l1p, l1m]; ring
      have hrhs : l1p * (a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 + a3 * x3 ^ 2 -
          2 * 0 * x0 * x2 + 2 * 0 * x1 * x2 - 2 * W1 * x0 * x3 + 2 * W1 * x1 * x3) +
          l1m * (a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 + a3 * (-x3) ^ 2 -
          2 * 0 * x0 * x2 + 2 * 0 * x1 * x2 - 2 * W1 * x0 * (-x3) + 2 * W1 * x1 * (-x3)) =
          a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 + a3 * x3 ^ 2 -
          2 * 0 * x0 * x2 + 2 * 0 * x1 * x2 - 2 * w1 * x0 * x3 + 2 * w1 * x1 * x3 := by
        simp only [l1p, l1m]; field_simp [ne_of_gt hW1p]; ring
      linarith
    · set l1p := (1 + w1 / W1) / 2
      set l1m := (1 - w1 / W1) / 2
      set l2p := (1 + w2 / W2) / 2
      set l2m := (1 - w2 / W2) / 2
      have hb1 := abs_le.mp hw1
      have hb2 := abs_le.mp hw2
      have hl1p : 0 ≤ l1p := by
        have : -1 ≤ w1 / W1 := by rw [le_div_iff₀ hW1p]; linarith [hb1.1]
        simp only [l1p]; linarith
      have hl1m : 0 ≤ l1m := by
        have : w1 / W1 ≤ 1 := by rw [div_le_iff₀ hW1p]; linarith [hb1.2]
        simp only [l1m]; linarith
      have hl2p : 0 ≤ l2p := by
        have : -1 ≤ w2 / W2 := by rw [le_div_iff₀ hW2p]; linarith [hb2.1]
        simp only [l2p]; linarith
      have hl2m : 0 ≤ l2m := by
        have : w2 / W2 ≤ 1 := by rw [div_le_iff₀ hW2p]; linarith [hb2.2]
        simp only [l2m]; linarith
      have hpp := mul_le_mul_of_nonneg_left (hM x0 x1 x2 x3) (mul_nonneg hl2p hl1p)
      have hpm := mul_le_mul_of_nonneg_left (hM x0 x1 x2 (-x3)) (mul_nonneg hl2p hl1m)
      have hmp := mul_le_mul_of_nonneg_left (hM x0 x1 (-x2) x3) (mul_nonneg hl2m hl1p)
      have hmm := mul_le_mul_of_nonneg_left (hM x0 x1 (-x2) (-x3)) (mul_nonneg hl2m hl1m)
      have hlhs :
          (l2p * l1p) * (δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2)) +
          (l2p * l1m) * (δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + (-x3) ^ 2)) +
          (l2m * l1p) * (δ * (x0 ^ 2 + x1 ^ 2 + (-x2) ^ 2 + x3 ^ 2)) +
          (l2m * l1m) * (δ * (x0 ^ 2 + x1 ^ 2 + (-x2) ^ 2 + (-x3) ^ 2)) =
          δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
        simp only [l1p, l1m, l2p, l2m]; ring
      have hrhs :
          (l2p * l1p) * (a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 + a3 * x3 ^ 2 -
            2 * W2 * x0 * x2 + 2 * W2 * x1 * x2 - 2 * W1 * x0 * x3 + 2 * W1 * x1 * x3) +
          (l2p * l1m) * (a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 + a3 * (-x3) ^ 2 -
            2 * W2 * x0 * x2 + 2 * W2 * x1 * x2 - 2 * W1 * x0 * (-x3) + 2 * W1 * x1 * (-x3)) +
          (l2m * l1p) * (a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * (-x2) ^ 2 + a3 * x3 ^ 2 -
            2 * W2 * x0 * (-x2) + 2 * W2 * x1 * (-x2) - 2 * W1 * x0 * x3 + 2 * W1 * x1 * x3) +
          (l2m * l1m) * (a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * (-x2) ^ 2 + a3 * (-x3) ^ 2 -
            2 * W2 * x0 * (-x2) + 2 * W2 * x1 * (-x2) - 2 * W1 * x0 * (-x3) + 2 * W1 * x1 * (-x3)) =
          a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 + a3 * x3 ^ 2 -
            2 * w2 * x0 * x2 + 2 * w2 * x1 * x2 - 2 * w1 * x0 * x3 + 2 * w1 * x1 * x3 := by
        simp only [l1p, l1m, l2p, l2m]
        field_simp [ne_of_gt hW1p, ne_of_gt hW2p]
        ring
      linarith

end QROMExactConstants.VerifiedP1Certificates
