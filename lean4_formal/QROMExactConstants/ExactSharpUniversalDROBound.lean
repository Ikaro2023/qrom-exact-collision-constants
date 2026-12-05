/-
ExactSharpUniversalDROBound.lean
Round 18 (Module 30) — Unconditional `(6893 / 20000) * T^3 / 2^n` (`0.344650`) Universal
Upper Bound for the Standard Bitstring XOR-QROM (Strictly Below Round 15's `7/20 = 0.3500`,
Within `0.00022` of the Exact `0.344429` Quadratic-Field Continuum Optimum, ZERO `+O(T^2)` Term!).

Proved exclusively in pure standard axioms (`[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `Lean.ofReduceBool`, zero `native_decide`, zero `maxHeartbeats`).

Synthesized in the Round 18 3-way DDRA/DRO sprint (ChatGPT `gpt-6.2-sol` exact degree-6
Bernstein simplex certificate + Antigravity SymPy/Lean 4 homogeneous slice formalization):
  1. **Closed-Form Degree-6 Homogeneous 2D Potential (`p6893`, `qPhi6893`, `qF6893`):**
     In characteristic coordinates `U = T - t + r`, `W = T - t - r`:
       `qPhi6893 U W = (U + W) / 4`        (for `W ≤ 0`),
       `qPhi6893 U W = U * p6893 (W / U)`  (for `W > 0`),
     where `p6893(z) = (25000 + 25233 z - 26975 z^2 + 18186 z^3 - 9292 z^4 + 2540 z^5 - 227 z^6) / 100000`.
     At `(t, r) = (0, 0)`, `qPhi6893 T T = (6893 / 20000) * T = 0.34465 * T`.
  2. **Pure-Algebraic Homogeneous Simplex Positivity (`region1_R6893_nonneg`):**
     Setting `z = (W - 1)/U = a + b/4`, `h = 1/U = b/4`, `c = 1 - a - b` maps ALL discrete
     Region-1 lattice points (`W ≥ 2`, `U ≥ W + 2`) into the unit simplex `a, b, c ≥ 0, a + b + c = 1`.
     All 153 homogeneous degree-16 monomial coefficients of the cleared Schur residual `R` are
     strictly positive integers — certified via 17 slice-by-slice `ring` + `positivity` lemmas.
  3. **Headline Unconditional Standard-Model Theorem (`unconditional_std_bitstring_xor_qrom_6893_20000_curve`):**
     For EVERY `n, T : Nat`, EVERY finite `A, X`, EVERY unitary `(U_init, U)`, EVERY normalized `v₀`,
     and EVERY output map `out : A → X × X`:
       `stdCollisionFindProb out (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T)`
       `  ≤ (√((6893 / 20000) * T^3 / 2^n) + √(12 / 2^n))^2`.
  4. **Sharpened 256-Bit Cryptographic Corollary (`concrete_256bit_qrom_2pow64_security_6893_20000`):**
     At `n = 256, T ≤ 2^64`, proves `stdCollisionFindProb ≤ (346 / 1000) / 2^64`
     (improving Round 15's `(352 / 1000) / 2^64`, Round 13's `(380 / 1000) / 2^64`, and
     Round 12's `(500 / 1000) / 2^64`).
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import QROMExactConstants.ExactSevenTwentiethsCurveBound

namespace QROMExactConstants.ExactSharpUniversalDROBound

open Matrix BigOperators Real Complex
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.ConcreteMultiSlotQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.ExactPhysical4x4Block
  QROMExactConstants.HypothesisFreeCollisionBound
  QROMExactConstants.StandardOracleCollisionFinding
  QROMExactConstants.ExactSmallEpsCurveBound
  QROMExactConstants.ExactThreeEighthsCurveBound
  QROMExactConstants.ExactSevenTwentiethsCurveBound

/-! ### Part 1: Degree-6 Homogeneous 2D Non-Collision Potential (`6893 / 20000 = 0.34465`) -/

/-- Degree-6 Bernstein-certified rational profile `p6893(z)` on `[0, 1]` with `p6893(0) = 1/4`
    and `p6893(1) = 6893 / 20000 = 0.34465`. -/
noncomputable def p6893 (z : ℝ) : ℝ :=
  (25000 + 25233 * z - 26975 * z ^ 2 + 18186 * z ^ 3 - 9292 * z ^ 4 + 2540 * z ^ 5 - 227 * z ^ 6) / 100000

/-- Homogeneous 2D non-collision potential in characteristic coordinates `(U, W)`. -/
noncomputable def qPhi6893 (U W : ℝ) : ℝ :=
  if W ≤ 0 then (U + W) / 4 else U * p6893 (W / U)

/-- Scaled 2D non-collision potential `qF6893 T M ε t r`. -/
noncomputable def qF6893 (T : Nat) (M ε : ℝ) (t r : Nat) : ℝ :=
  (1 + ε) * ((T : ℝ) ^ 2 / M) * qPhi6893 ((T : ℝ) - (t : ℝ) + (r : ℝ)) ((T : ℝ) - (t : ℝ) - (r : ℝ))

/-- Full compressed-database potential `qW6893 T M ε t D` achieving exact `(6893 / 20000) * T^3 / M`. -/
noncomputable def qW6893 {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
    (T : Nat) (M ε : ℝ) (t : Nat) (D : X → Option Y) : ℝ :=
  letI : DecidablePred (has2Coll (X := X) (Y := Y)) := Classical.decPred _
  if has2Coll D then
    if dbSize D ≤ t + 1 then qG T ε t (dbSize D - 1) else 1
  else
    qF6893 T M ε t (dbSize D)

private lemma qPhi6893_zero_eq (U : ℝ) : qPhi6893 U 0 = U / 4 := by
  unfold qPhi6893; rw [if_pos (le_refl 0)]; ring

private lemma qPhi6893_eq_formula_of_nonneg {U W : ℝ} (hW : 0 ≤ W) :
    qPhi6893 U W = U * p6893 (W / U) := by
  unfold qPhi6893
  split_ifs with hle
  · have hW0 : W = 0 := le_antisymm hle hW
    subst hW0; unfold p6893; ring
  · rfl

private lemma qPhi6893_init {T : ℝ} (hT : 0 < T) : qPhi6893 T T = (6893 / 20000 : ℝ) * T := by
  unfold qPhi6893 p6893
  rw [if_neg (not_le_of_gt hT), div_self (ne_of_gt hT)]
  ring

private noncomputable def poly6 (u w : ℝ) : ℝ :=
  25000 * u ^ 6 + 25233 * u ^ 5 * w - 26975 * u ^ 4 * w ^ 2 +
  18186 * u ^ 3 * w ^ 3 - 9292 * u ^ 2 * w ^ 4 + 2540 * u * w ^ 5 - 227 * w ^ 6

private lemma poly6_scale (b u w : ℝ) : poly6 (b * u) (b * w) = b ^ 6 * poly6 u w := by
  unfold poly6; ring

private lemma p6893_mul_eq {u w : ℝ} (hu : u ≠ 0) :
    u * p6893 (w / u) = poly6 u w / (100000 * u ^ 5) := by
  unfold p6893 poly6; field_simp [hu]; ring

private lemma frac_sub_pow5 {A B u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    A / (100000 * u ^ 5) - B / (100000 * v ^ 5) =
      (v ^ 5 * A - u ^ 5 * B) / (100000 * u ^ 5 * v ^ 5) := by
  field_simp [hu, hv]; ring

/-- Uniform bounds `0 ≤ qPhi6893 U W ≤ (253 / 1000) * (U + W)` for all `W ≤ U` and `0 ≤ U + W`. -/
private lemma qPhi6893_bounds {U W : ℝ} (hUW : W ≤ U) (hsum : 0 ≤ U + W) :
    0 ≤ qPhi6893 U W ∧ qPhi6893 U W ≤ (253 / 1000 : ℝ) * (U + W) := by
  unfold qPhi6893
  split_ifs with hW
  · constructor <;> linarith
  · push_neg at hW
    have hU_pos : 0 < U := lt_of_lt_of_le hW hUW
    set x : ℝ := W / U
    set y : ℝ := 1 - x
    have hx : 0 ≤ x := div_nonneg (le_of_lt hW) (le_of_lt hU_pos)
    have hy : 0 ≤ y := by simp only [y, x]; rw [sub_nonneg, div_le_one hU_pos]; exact hUW
    have hxy : x + y = 1 := by simp only [y]; ring
    constructor
    · apply mul_nonneg (le_of_lt hU_pos)
      unfold p6893
      have hrew : 25000 + 25233 * x - 26975 * x ^ 2 + 18186 * x ^ 3 - 9292 * x ^ 4 + 2540 * x ^ 5 - 227 * x ^ 6 =
          25000 * (x + y) ^ 6 + 25233 * x * (x + y) ^ 5 - 26975 * x ^ 2 * (x + y) ^ 4 +
          18186 * x ^ 3 * (x + y) ^ 3 - 9292 * x ^ 4 * (x + y) ^ 2 + 2540 * x ^ 5 * (x + y) - 227 * x ^ 6 := by
        rw [hxy]; ring
      have hid : 25000 * (x + y) ^ 6 + 25233 * x * (x + y) ^ 5 - 26975 * x ^ 2 * (x + y) ^ 4 +
          18186 * x ^ 3 * (x + y) ^ 3 - 9292 * x ^ 4 * (x + y) ^ 2 + 2540 * x ^ 5 * (x + y) - 227 * x ^ 6 =
          34465 * x ^ 6 + 206779 * x ^ 5 * y + 510746 * x ^ 4 * y ^ 2 + 662616 * x ^ 3 * y ^ 3 + 474190 * x ^ 2 * y ^ 4 + 175233 * x * y ^ 5 + 25000 * y ^ 6 := by ring
      rw [hrew, hid]; positivity
    · have hUW_eq : (253 / 1000 : ℝ) * (U + W) - U * p6893 (W / U) =
          U * ((253 / 1000 : ℝ) * (1 + x) - p6893 x) := by
        simp only [x]; field_simp [ne_of_gt hU_pos]; ring
      rw [← sub_nonneg, hUW_eq]
      apply mul_nonneg (le_of_lt hU_pos)
      unfold p6893
      have hrew : (253 / 1000 : ℝ) * (1 + x) - (25000 + 25233 * x - 26975 * x ^ 2 + 18186 * x ^ 3 - 9292 * x ^ 4 + 2540 * x ^ 5 - 227 * x ^ 6) / 100000 =
          (300 * (x + y) ^ 6 + 67 * x * (x + y) ^ 5 + 26975 * x ^ 2 * (x + y) ^ 4 -
           18186 * x ^ 3 * (x + y) ^ 3 + 9292 * x ^ 4 * (x + y) ^ 2 - 2540 * x ^ 5 * (x + y) + 227 * x ^ 6) / 100000 := by
        rw [hxy]; ring
      have hid : 300 * (x + y) ^ 6 + 67 * x * (x + y) ^ 5 + 26975 * x ^ 2 * (x + y) ^ 4 -
          18186 * x ^ 3 * (x + y) ^ 3 + 9292 * x ^ 4 * (x + y) ^ 2 - 2540 * x ^ 5 * (x + y) + 227 * x ^ 6 =
          16135 * x ^ 6 + 71521 * x ^ 5 * y + 121754 * x ^ 4 * y ^ 2 + 96384 * x ^ 3 * y ^ 3 + 31810 * x ^ 2 * y ^ 4 + 1867 * x * y ^ 5 + 300 * y ^ 6 := by ring
      rw [hrew, hid]; positivity

/-! ### Part 2: Exact Monotonicity & Positive-Drop Certificates (`vert_mono`, `dp_pos`, `dm_pos`) -/

private lemma mul_sub_mul_deg5_6 (a A0 A1 A2 A3 A4 A5 B0 B1 B2 B3 B4 B5 B6
    C0 C1 C2 C3 C4 C5 D0 D1 D2 D3 D4 D5 D6 : ℝ) :
    (A5 * a ^ 5 + A4 * a ^ 4 + A3 * a ^ 3 + A2 * a ^ 2 + A1 * a ^ 1 + A0) *
      (B6 * a ^ 6 + B5 * a ^ 5 + B4 * a ^ 4 + B3 * a ^ 3 + B2 * a ^ 2 + B1 * a ^ 1 + B0) -
    (C5 * a ^ 5 + C4 * a ^ 4 + C3 * a ^ 3 + C2 * a ^ 2 + C1 * a ^ 1 + C0) *
      (D6 * a ^ 6 + D5 * a ^ 5 + D4 * a ^ 4 + D3 * a ^ 3 + D2 * a ^ 2 + D1 * a ^ 1 + D0) =
    ((A5 * B6) - (C5 * D6)) * a ^ 11 + ((A4 * B6 + A5 * B5) - (C4 * D6 + C5 * D5)) * a ^ 10 + ((A3 * B6 + A4 * B5 + A5 * B4) - (C3 * D6 + C4 * D5 + C5 * D4)) * a ^ 9 + ((A2 * B6 + A3 * B5 + A4 * B4 + A5 * B3) - (C2 * D6 + C3 * D5 + C4 * D4 + C5 * D3)) * a ^ 8 + ((A1 * B6 + A2 * B5 + A3 * B4 + A4 * B3 + A5 * B2) - (C1 * D6 + C2 * D5 + C3 * D4 + C4 * D3 + C5 * D2)) * a ^ 7 + ((A0 * B6 + A1 * B5 + A2 * B4 + A3 * B3 + A4 * B2 + A5 * B1) - (C0 * D6 + C1 * D5 + C2 * D4 + C3 * D3 + C4 * D2 + C5 * D1)) * a ^ 6 + ((A0 * B5 + A1 * B4 + A2 * B3 + A3 * B2 + A4 * B1 + A5 * B0) - (C0 * D5 + C1 * D4 + C2 * D3 + C3 * D2 + C4 * D1 + C5 * D0)) * a ^ 5 + ((A0 * B4 + A1 * B3 + A2 * B2 + A3 * B1 + A4 * B0) - (C0 * D4 + C1 * D3 + C2 * D2 + C3 * D1 + C4 * D0)) * a ^ 4 + ((A0 * B3 + A1 * B2 + A2 * B1 + A3 * B0) - (C0 * D3 + C1 * D2 + C2 * D1 + C3 * D0)) * a ^ 3 + ((A0 * B2 + A1 * B1 + A2 * B0) - (C0 * D2 + C1 * D1 + C2 * D0)) * a ^ 2 + ((A0 * B1 + A1 * B0) - (C0 * D1 + C1 * D0)) * a ^ 1 + ((A0 * B0) - (C0 * D0)) := by ring

private lemma mul_deg5_5 (a U0 U1 U2 U3 U4 U5 V0 V1 V2 V3 V4 V5 : ℝ) :
    (U5 * a ^ 5 + U4 * a ^ 4 + U3 * a ^ 3 + U2 * a ^ 2 + U1 * a ^ 1 + U0) *
      (V5 * a ^ 5 + V4 * a ^ 4 + V3 * a ^ 3 + V2 * a ^ 2 + V1 * a ^ 1 + V0) =
    (U5 * V5) * a ^ 10 + (U4 * V5 + U5 * V4) * a ^ 9 + (U3 * V5 + U4 * V4 + U5 * V3) * a ^ 8 + (U2 * V5 + U3 * V4 + U4 * V3 + U5 * V2) * a ^ 7 + (U1 * V5 + U2 * V4 + U3 * V3 + U4 * V2 + U5 * V1) * a ^ 6 + (U0 * V5 + U1 * V4 + U2 * V3 + U3 * V2 + U4 * V1 + U5 * V0) * a ^ 5 + (U0 * V4 + U1 * V3 + U2 * V2 + U3 * V1 + U4 * V0) * a ^ 4 + (U0 * V3 + U1 * V2 + U2 * V1 + U3 * V0) * a ^ 3 + (U0 * V2 + U1 * V1 + U2 * V0) * a ^ 2 + (U0 * V1 + U1 * V0) * a ^ 1 + (U0 * V0) := by ring

private lemma poly10_nonneg {a x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℝ}
    (ha : 0 ≤ a) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4)
    (h5 : 0 ≤ x5) (h6 : 0 ≤ x6) (h7 : 0 ≤ x7) (h8 : 0 ≤ x8) (h9 : 0 ≤ x9) (h10 : 0 ≤ x10) :
    0 ≤ 0 * a ^ 11 + x10 * a ^ 10 + x9 * a ^ 9 + x8 * a ^ 8 + x7 * a ^ 7 + x6 * a ^ 6 +
        x5 * a ^ 5 + x4 * a ^ 4 + x3 * a ^ 3 + x2 * a ^ 2 + x1 * a ^ 1 + x0 := by positivity

private lemma poly10_pos {a x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℝ}
    (ha : 0 ≤ a) (h0 : 0 < x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4)
    (h5 : 0 ≤ x5) (h6 : 0 ≤ x6) (h7 : 0 ≤ x7) (h8 : 0 ≤ x8) (h9 : 0 ≤ x9) (h10 : 0 ≤ x10) :
    0 < 0 * a ^ 11 + x10 * a ^ 10 + x9 * a ^ 9 + x8 * a ^ 8 + x7 * a ^ 7 + x6 * a ^ 6 +
        x5 * a ^ 5 + x4 * a ^ 4 + x3 * a ^ 3 + x2 * a ^ 2 + x1 * a ^ 1 + x0 := by positivity

private noncomputable def vA0 (b : ℝ) : ℝ := 1 * b ^ 5 + 5 * b ^ 4 + 10 * b ^ 3 + 10 * b ^ 2 + 5 * b + 1
private noncomputable def vA1 (b : ℝ) : ℝ := 5 * b ^ 4 + 20 * b ^ 3 + 30 * b ^ 2 + 20 * b + 5
private noncomputable def vA2 (b : ℝ) : ℝ := 10 * b ^ 3 + 30 * b ^ 2 + 30 * b + 10
private noncomputable def vA3 (b : ℝ) : ℝ := 10 * b ^ 2 + 20 * b + 10
private noncomputable def vA4 (b : ℝ) : ℝ := 5 * b + 5
private noncomputable def vA5 (_b : ℝ) : ℝ := 1
private noncomputable def vB0 (b : ℝ) : ℝ := 34465 * b ^ 6 + 413580 * b ^ 5 + 2067900 * b ^ 4 + 5514400 * b ^ 3 + 8271600 * b ^ 2 + 6617280 * b + 2205760
private noncomputable def vB1 (b : ℝ) : ℝ := 206779 * b ^ 5 + 2067790 * b ^ 4 + 8271160 * b ^ 3 + 16542320 * b ^ 2 + 16542320 * b + 6616928
private noncomputable def vB2 (b : ℝ) : ℝ := 510746 * b ^ 4 + 4085968 * b ^ 3 + 12257904 * b ^ 2 + 16343872 * b + 8171936
private noncomputable def vB3 (b : ℝ) : ℝ := 662616 * b ^ 3 + 3975696 * b ^ 2 + 7951392 * b + 5300928
private noncomputable def vB4 (b : ℝ) : ℝ := 474190 * b ^ 2 + 1896760 * b + 1896760
private noncomputable def vB5 (b : ℝ) : ℝ := 175233 * b + 350466
private noncomputable def vB6 (_b : ℝ) : ℝ := 25000
private noncomputable def vC0 (b : ℝ) : ℝ := 1 * b ^ 5 + 10 * b ^ 4 + 40 * b ^ 3 + 80 * b ^ 2 + 80 * b + 32
private noncomputable def vC1 (b : ℝ) : ℝ := 5 * b ^ 4 + 40 * b ^ 3 + 120 * b ^ 2 + 160 * b + 80
private noncomputable def vC2 (b : ℝ) : ℝ := 10 * b ^ 3 + 60 * b ^ 2 + 120 * b + 80
private noncomputable def vC3 (b : ℝ) : ℝ := 10 * b ^ 2 + 40 * b + 40
private noncomputable def vC4 (b : ℝ) : ℝ := 5 * b + 10
private noncomputable def vC5 (_b : ℝ) : ℝ := 1
private noncomputable def vD0 (b : ℝ) : ℝ := 34465 * b ^ 6 + 206790 * b ^ 5 + 516975 * b ^ 4 + 689300 * b ^ 3 + 516975 * b ^ 2 + 206790 * b + 34465
private noncomputable def vD1 (b : ℝ) : ℝ := 206779 * b ^ 5 + 1033895 * b ^ 4 + 2067790 * b ^ 3 + 2067790 * b ^ 2 + 1033895 * b + 206779
private noncomputable def vD2 (b : ℝ) : ℝ := 510746 * b ^ 4 + 2042984 * b ^ 3 + 3064476 * b ^ 2 + 2042984 * b + 510746
private noncomputable def vD3 (b : ℝ) : ℝ := 662616 * b ^ 3 + 1987848 * b ^ 2 + 1987848 * b + 662616
private noncomputable def vD4 (b : ℝ) : ℝ := 474190 * b ^ 2 + 948380 * b + 474190
private noncomputable def vD5 (b : ℝ) : ℝ := 175233 * b + 175233
private noncomputable def vD6 (_b : ℝ) : ℝ := 25000

/-- Degree-10 numerator for vertical monotonicity on `W ≥ 2, U ≥ W` (`U = a + b + 2, W = b + 2`). -/
private lemma vert_mono_poly_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let U : ℝ := a + b + 2
    let W : ℝ := b + 2
    0 ≤ (U - 1) ^ 5 * poly6 U W - U ^ 5 * poly6 (U - 1) (W - 1) := by
  dsimp only
  have hA : (a + b + 2 - 1) ^ 5 = vA5 b * a ^ 5 + vA4 b * a ^ 4 + vA3 b * a ^ 3 + vA2 b * a ^ 2 + vA1 b * a ^ 1 + vA0 b := by
    unfold vA0 vA1 vA2 vA3 vA4 vA5; ring
  have hB : poly6 (a + b + 2) (b + 2) = vB6 b * a ^ 6 + vB5 b * a ^ 5 + vB4 b * a ^ 4 + vB3 b * a ^ 3 + vB2 b * a ^ 2 + vB1 b * a ^ 1 + vB0 b := by
    unfold poly6 vB0 vB1 vB2 vB3 vB4 vB5 vB6; ring
  have hC : (a + b + 2) ^ 5 = vC5 b * a ^ 5 + vC4 b * a ^ 4 + vC3 b * a ^ 3 + vC2 b * a ^ 2 + vC1 b * a ^ 1 + vC0 b := by
    unfold vC0 vC1 vC2 vC3 vC4 vC5; ring
  have hD : poly6 (a + b + 2 - 1) (b + 2 - 1) = vD6 b * a ^ 6 + vD5 b * a ^ 5 + vD4 b * a ^ 4 + vD3 b * a ^ 3 + vD2 b * a ^ 2 + vD1 b * a ^ 1 + vD0 b := by
    unfold poly6 vD0 vD1 vD2 vD3 vD4 vD5 vD6; ring
  rw [hB, hD, hA, hC, mul_sub_mul_deg5_6]
  have hv11 : ((vA5 b * vB6 b) - (vC5 b * vD6 b)) = 0 := by unfold vA5 vB6 vC5 vD6; ring
  have hv10 : 0 ≤ ((vA4 b * vB6 b + vA5 b * vB5 b) - (vC4 b * vD6 b + vC5 b * vD5 b)) := by
    have heq : ((vA4 b * vB6 b + vA5 b * vB5 b) - (vC4 b * vD6 b + vC5 b * vD5 b)) = 50233 := by unfold vA4 vA5 vB5 vB6 vC4 vC5 vD5 vD6; ring
    rw [heq]; positivity
  have hv9 : 0 ≤ ((vA3 b * vB6 b + vA4 b * vB5 b + vA5 b * vB4 b) - (vC3 b * vD6 b + vC4 b * vD5 b + vC5 b * vD4 b)) := by
    have heq : ((vA3 b * vB6 b + vA4 b * vB5 b + vA5 b * vB4 b) - (vC3 b * vD6 b + vC4 b * vD5 b + vC5 b * vD4 b)) = 448380 * b + 672570 := by unfold vA3 vA4 vA5 vB4 vB5 vB6 vC3 vC4 vC5 vD4 vD5 vD6; ring
    rw [heq]; positivity
  have hv8 : 0 ≤ ((vA2 b * vB6 b + vA3 b * vB5 b + vA4 b * vB4 b + vA5 b * vB3 b) - (vC2 b * vD6 b + vC3 b * vD5 b + vC4 b * vD4 b + vC5 b * vD3 b)) := by
    have heq : ((vA2 b * vB6 b + vA3 b * vB5 b + vA4 b * vB4 b + vA5 b * vB3 b) - (vC2 b * vD6 b + vC3 b * vD5 b + vC4 b * vD4 b + vC5 b * vD3 b)) = 1856468 * b ^ 2 + 5569404 * b + 4125552 := by unfold vA2 vA3 vA4 vA5 vB3 vB4 vB5 vB6 vC2 vC3 vC4 vC5 vD3 vD4 vD5 vD6; ring
    rw [heq]; positivity
  have hv7 : 0 ≤ ((vA1 b * vB6 b + vA2 b * vB5 b + vA3 b * vB4 b + vA4 b * vB3 b + vA5 b * vB2 b) - (vC1 b * vD6 b + vC2 b * vD5 b + vC3 b * vD4 b + vC4 b * vD3 b + vC5 b * vD2 b)) := by
    have heq : ((vA1 b * vB6 b + vA2 b * vB5 b + vA3 b * vB4 b + vA4 b * vB3 b + vA5 b * vB2 b) - (vC1 b * vD6 b + vC2 b * vD5 b + vC3 b * vD4 b + vC4 b * vD3 b + vC5 b * vD2 b)) = 4664484 * b ^ 3 + 20990178 * b ^ 2 + 31090638 * b + 15150690 := by unfold vA1 vA2 vA3 vA4 vA5 vB2 vB3 vB4 vB5 vB6 vC1 vC2 vC3 vC4 vC5 vD2 vD3 vD4 vD5 vD6; ring
    rw [heq]; positivity
  have hv6 : 0 ≤ ((vA0 b * vB6 b + vA1 b * vB5 b + vA2 b * vB4 b + vA3 b * vB3 b + vA4 b * vB2 b + vA5 b * vB1 b) - (vC0 b * vD6 b + vC1 b * vD5 b + vC2 b * vD4 b + vC3 b * vD3 b + vC4 b * vD2 b + vC5 b * vD1 b)) := by
    have heq : ((vA0 b * vB6 b + vA1 b * vB5 b + vA2 b * vB4 b + vA3 b * vB3 b + vA4 b * vB2 b + vA5 b * vB1 b) - (vC0 b * vD6 b + vC1 b * vD5 b + vC2 b * vD4 b + vC3 b * vD3 b + vC4 b * vD2 b + vC5 b * vD1 b)) = 7825850 * b ^ 4 + 46955100 * b ^ 3 + 104322510 * b ^ 2 + 101669580 * b + 36658099 := by unfold vA0 vA1 vA2 vA3 vA4 vA5 vB1 vB2 vB3 vB4 vB5 vB6 vC0 vC1 vC2 vC3 vC4 vC5 vD1 vD2 vD3 vD4 vD5 vD6; ring
    rw [heq]; positivity
  have hv5 : 0 ≤ ((vA0 b * vB5 b + vA1 b * vB4 b + vA2 b * vB3 b + vA3 b * vB2 b + vA4 b * vB1 b + vA5 b * vB0 b) - (vC0 b * vD5 b + vC1 b * vD4 b + vC2 b * vD3 b + vC3 b * vD2 b + vC4 b * vD1 b + vC5 b * vD0 b)) := by
    have heq : ((vA0 b * vB5 b + vA1 b * vB4 b + vA2 b * vB3 b + vA3 b * vB2 b + vA4 b * vB1 b + vA5 b * vB0 b) - (vC0 b * vD5 b + vC1 b * vD4 b + vC2 b * vD3 b + vC3 b * vD2 b + vC4 b * vD1 b + vC5 b * vD0 b)) = 9114458 * b ^ 5 + 68358435 * b ^ 4 + 202511120 * b ^ 3 + 296074125 * b ^ 2 + 213541792 * b + 60769275 := by unfold vA0 vA1 vA2 vA3 vA4 vA5 vB0 vB1 vB2 vB3 vB4 vB5 vC0 vC1 vC2 vC3 vC4 vC5 vD0 vD1 vD2 vD3 vD4 vD5; ring
    rw [heq]; positivity
  have hv4 : 0 ≤ ((vA0 b * vB4 b + vA1 b * vB3 b + vA2 b * vB2 b + vA3 b * vB1 b + vA4 b * vB0 b) - (vC0 b * vD4 b + vC1 b * vD3 b + vC2 b * vD2 b + vC3 b * vD1 b + vC4 b * vD0 b)) := by
    have heq : ((vA0 b * vB4 b + vA1 b * vB3 b + vA2 b * vB2 b + vA3 b * vB1 b + vA4 b * vB0 b) - (vC0 b * vD4 b + vC1 b * vD3 b + vC2 b * vD2 b + vC3 b * vD1 b + vC4 b * vD0 b)) = 7436805 * b ^ 6 + 66931245 * b ^ 5 + 247869790 * b ^ 4 + 483250065 * b ^ 3 + 522919380 * b ^ 2 + 297704655 * b + 69659990 := by unfold vA0 vA1 vA2 vA3 vA4 vB0 vB1 vB2 vB3 vB4 vC0 vC1 vC2 vC3 vC4 vD0 vD1 vD2 vD3 vD4; ring
    rw [heq]; positivity
  have hv3 : 0 ≤ ((vA0 b * vB3 b + vA1 b * vB2 b + vA2 b * vB1 b + vA3 b * vB0 b) - (vC0 b * vD3 b + vC1 b * vD2 b + vC2 b * vD1 b + vC3 b * vD0 b)) := by
    have heq : ((vA0 b * vB3 b + vA1 b * vB2 b + vA2 b * vB1 b + vA3 b * vB0 b) - (vC0 b * vD3 b + vC1 b * vD2 b + vC2 b * vD1 b + vC3 b * vD0 b)) = 4188948 * b ^ 7 + 43983954 * b ^ 6 + 195475382 * b ^ 5 + 476426400 * b ^ 4 + 687490754 * b ^ 3 + 587220930 * b ^ 2 + 274879376 * b + 54403176 := by unfold vA0 vA1 vA2 vA3 vB0 vB1 vB2 vB3 vC0 vC1 vC2 vC3 vD0 vD1 vD2 vD3; ring
    rw [heq]; positivity
  have hv2 : 0 ≤ ((vA0 b * vB2 b + vA1 b * vB1 b + vA2 b * vB0 b) - (vC0 b * vD2 b + vC1 b * vD1 b + vC2 b * vD0 b)) := by
    have heq : ((vA0 b * vB2 b + vA1 b * vB1 b + vA2 b * vB0 b) - (vC0 b * vD2 b + vC1 b * vD1 b + vC2 b * vD0 b)) = 1557099 * b ^ 8 + 18685188 * b ^ 7 + 96884788 * b ^ 6 + 283379670 * b ^ 5 + 511202229 * b ^ 4 + 582268590 * b ^ 3 + 408907452 * b ^ 2 + 161888904 * b + 27670784 := by unfold vA0 vA1 vA2 vB0 vB1 vB2 vC0 vC1 vC2 vD0 vD1 vD2; ring
    rw [heq]; positivity
  have hv1 : 0 ≤ ((vA0 b * vB1 b + vA1 b * vB0 b) - (vC0 b * vD1 b + vC1 b * vD0 b)) := by
    have heq : ((vA0 b * vB1 b + vA1 b * vB0 b) - (vC0 b * vD1 b + vC1 b * vD0 b)) = 344650 * b ^ 9 + 4652775 * b ^ 8 + 27572000 * b ^ 7 + 94089450 * b ^ 6 + 203688150 * b ^ 5 + 290022975 * b ^ 4 + 271584200 * b ^ 3 + 161296200 * b ^ 2 + 55144000 * b + 8271600 := by unfold vA0 vA1 vB0 vB1 vC0 vC1 vD0 vD1; ring
    rw [heq]; positivity
  have hv0 : 0 ≤ ((vA0 b * vB0 b) - (vC0 b * vD0 b)) := by
    have heq : ((vA0 b * vB0 b) - (vC0 b * vD0 b)) = 34465 * b ^ 10 + 516975 * b ^ 9 + 3446500 * b ^ 8 + 13441350 * b ^ 7 + 33948025 * b ^ 6 + 58004595 * b ^ 5 + 67896050 * b ^ 4 + 53765400 * b ^ 3 + 27572000 * b ^ 2 + 8271600 * b + 1102880 := by unfold vA0 vB0 vC0 vD0; ring
    rw [heq]; positivity
  rw [hv11]
  exact poly10_nonneg ha hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9 hv10

private lemma qPhi6893_vert_mono {Uz Wz : ℤ} (hUW : Wz ≤ Uz) :
    qPhi6893 ((Uz : ℝ) - 1) ((Wz : ℝ) - 1) ≤ qPhi6893 (Uz : ℝ) (Wz : ℝ) := by
  by_cases hW0 : Wz ≤ 0
  · have hWr : (Wz : ℝ) ≤ 0 := by exact_mod_cast hW0
    unfold qPhi6893; rw [if_pos (by linarith), if_pos hWr]; linarith
  · by_cases hW1 : Wz = 1
    · subst hW1
      have hU1 : (1 : ℝ) ≤ (Uz : ℝ) := by exact_mod_cast hUW
      set a : ℝ := (Uz : ℝ) - 1
      have ha : 0 ≤ a := by simp only [a]; linarith
      have hU_eq : (Uz : ℝ) = a + 1 := by simp only [a]; ring
      have hU_pos : (0 : ℝ) < (Uz : ℝ) := by linarith
      rw [show qPhi6893 ((Uz : ℝ) - 1) (((1 : ℤ) : ℝ) - 1) = ((Uz : ℝ) - 1) / 4 by simp [qPhi6893]]
      rw [qPhi6893_eq_formula_of_nonneg (by norm_num : (0 : ℝ) ≤ ((1 : ℤ) : ℝ)), ← sub_nonneg]
      unfold p6893
      have hid : (Uz : ℝ) * ((25000 + 25233 * (((1 : ℤ) : ℝ) / (Uz : ℝ)) - 26975 * (((1 : ℤ) : ℝ) / (Uz : ℝ)) ^ 2 +
          18186 * (((1 : ℤ) : ℝ) / (Uz : ℝ)) ^ 3 - 9292 * (((1 : ℤ) : ℝ) / (Uz : ℝ)) ^ 4 +
          2540 * (((1 : ℤ) : ℝ) / (Uz : ℝ)) ^ 5 - 227 * (((1 : ℤ) : ℝ) / (Uz : ℝ)) ^ 6) / 100000) - ((Uz : ℝ) - 1) / 4 =
          (50233 * a ^ 5 + 224190 * a ^ 4 + 412616 * a ^ 3 + 385746 * a ^ 2 + 181779 * a + 34465) / (100000 * (Uz : ℝ) ^ 5) := by
        field_simp [ne_of_gt hU_pos]; rw [hU_eq]; ring
      rw [hid]; positivity
    · have hW2 : (2 : ℝ) ≤ (Wz : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ Wz)
      have hUW_r : (Wz : ℝ) ≤ (Uz : ℝ) := by exact_mod_cast hUW
      set a : ℝ := (Uz : ℝ) - (Wz : ℝ)
      set b : ℝ := (Wz : ℝ) - 2
      have ha : 0 ≤ a := by simp only [a]; linarith
      have hb : 0 ≤ b := by simp only [b]; linarith
      have hU_eq : (Uz : ℝ) = a + b + 2 := by simp only [a, b]; ring
      have hW_eq : (Wz : ℝ) = b + 2 := by simp only [b]; ring
      have hU_pos : (0 : ℝ) < (Uz : ℝ) := by linarith
      have hUm1_pos : (0 : ℝ) < (Uz : ℝ) - 1 := by linarith
      rw [qPhi6893_eq_formula_of_nonneg (by linarith), qPhi6893_eq_formula_of_nonneg (by linarith), ← sub_nonneg]
      rw [p6893_mul_eq (ne_of_gt hU_pos), p6893_mul_eq (ne_of_gt hUm1_pos),
          frac_sub_pow5 (ne_of_gt hU_pos) (ne_of_gt hUm1_pos)]
      apply div_nonneg _ (by positivity)
      have hcore := vert_mono_poly_nonneg ha hb
      dsimp only at hcore
      simpa only [← hU_eq, ← hW_eq] using hcore

/-- Strict positivity of forward drop `dp = qPhi6893 U W - qPhi6893 U (W - 2) > 0` for all `Wz ≤ Uz`. -/
private lemma qPhi6893_dp_pos {Uz Wz : ℤ} (hUW : Wz ≤ Uz) :
    0 < qPhi6893 (Uz : ℝ) (Wz : ℝ) - qPhi6893 (Uz : ℝ) ((Wz : ℝ) - 2) := by
  by_cases hW0 : Wz ≤ 0
  · have hWr : (Wz : ℝ) ≤ 0 := by exact_mod_cast hW0
    unfold qPhi6893; rw [if_pos hWr, if_pos (by linarith)]; linarith
  · by_cases hW1 : Wz = 1
    · subst hW1
      have hU1 : (1 : ℝ) ≤ (Uz : ℝ) := by exact_mod_cast hUW
      set a : ℝ := (Uz : ℝ) - 1
      have ha : 0 ≤ a := by simp only [a]; linarith
      have hU_eq : (Uz : ℝ) = a + 1 := by simp only [a]; ring
      have hU_pos : (0 : ℝ) < (Uz : ℝ) := by linarith
      rw [qPhi6893_eq_formula_of_nonneg (by norm_num : (0 : ℝ) ≤ ((1 : ℤ) : ℝ)),
          show qPhi6893 (Uz : ℝ) (((1 : ℤ) : ℝ) - 2) = ((Uz : ℝ) + (((1 : ℤ) : ℝ) - 2)) / 4 by
            unfold qPhi6893; rw [if_pos (by norm_num)]]
      unfold p6893
      have hid : (Uz : ℝ) * ((25000 + 25233 * (((1 : ℤ) : ℝ) / (Uz : ℝ)) - 26975 * (((1 : ℤ) : ℝ) / (Uz : ℝ)) ^ 2 +
          18186 * (((1 : ℤ) : ℝ) / (Uz : ℝ)) ^ 3 - 9292 * (((1 : ℤ) : ℝ) / (Uz : ℝ)) ^ 4 +
          2540 * (((1 : ℤ) : ℝ) / (Uz : ℝ)) ^ 5 - 227 * (((1 : ℤ) : ℝ) / (Uz : ℝ)) ^ 6) / 100000) -
        ((Uz : ℝ) + (((1 : ℤ) : ℝ) - 2)) / 4 =
        (50233 * a ^ 5 + 224190 * a ^ 4 + 412616 * a ^ 3 + 385746 * a ^ 2 + 181779 * a + 34465) / (100000 * (Uz : ℝ) ^ 5) := by
        field_simp [ne_of_gt hU_pos]; rw [hU_eq]; ring
      rw [hid]; positivity
    · have hW2 : (2 : ℝ) ≤ (Wz : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ Wz)
      have hUW_r : (Wz : ℝ) ≤ (Uz : ℝ) := by exact_mod_cast hUW
      set a : ℝ := (Uz : ℝ) - (Wz : ℝ)
      set b : ℝ := (Wz : ℝ) - 2
      have ha : 0 ≤ a := by simp only [a]; linarith
      have hb : 0 ≤ b := by simp only [b]; linarith
      have hU_eq : (Uz : ℝ) = a + b + 2 := by simp only [a, b]; ring
      have hW_eq : (Wz : ℝ) = b + 2 := by simp only [b]; ring
      have hU_pos : (0 : ℝ) < (Uz : ℝ) := by linarith
      rw [qPhi6893_eq_formula_of_nonneg (by linarith), qPhi6893_eq_formula_of_nonneg (by linarith)]
      unfold p6893
      have hid : (Uz : ℝ) * ((25000 + 25233 * ((Wz : ℝ) / (Uz : ℝ)) - 26975 * ((Wz : ℝ) / (Uz : ℝ)) ^ 2 +
          18186 * ((Wz : ℝ) / (Uz : ℝ)) ^ 3 - 9292 * ((Wz : ℝ) / (Uz : ℝ)) ^ 4 +
          2540 * ((Wz : ℝ) / (Uz : ℝ)) ^ 5 - 227 * ((Wz : ℝ) / (Uz : ℝ)) ^ 6) / 100000) -
        (Uz : ℝ) * ((25000 + 25233 * (((Wz : ℝ) - 2) / (Uz : ℝ)) - 26975 * (((Wz : ℝ) - 2) / (Uz : ℝ)) ^ 2 +
          18186 * (((Wz : ℝ) - 2) / (Uz : ℝ)) ^ 3 - 9292 * (((Wz : ℝ) - 2) / (Uz : ℝ)) ^ 4 +
          2540 * (((Wz : ℝ) - 2) / (Uz : ℝ)) ^ 5 - 227 * (((Wz : ℝ) - 2) / (Uz : ℝ)) ^ 6) / 100000) =
        ((50466) * a ^ 5 + (144430 * b + 396760) * a ^ 4 + (182176 * b ^ 2 + 942072 * b + 1300928) * a ^ 3 + (110272 * b ^ 3 + 877344 * b ^ 2 + 2325232 * b + 2171936) * a ^ 2 + (24806 * b ^ 4 + 319768 * b ^ 3 + 1368240 * b ^ 2 + 2523680 * b + 1816928) * a ^ 1 + (22 * b ^ 5 + 24916 * b ^ 4 + 213472 * b ^ 3 + 684560 * b ^ 2 + 1009824 * b + 605760)) / (100000 * (Uz : ℝ) ^ 5) := by
        field_simp [ne_of_gt hU_pos]; rw [hU_eq, hW_eq]; ring
      rw [hid]; positivity

private noncomputable def mA0 (b : ℝ) : ℝ := 1 * b ^ 5 + 5 * b ^ 4 + 10 * b ^ 3 + 10 * b ^ 2 + 5 * b + 1
private noncomputable def mA1 (b : ℝ) : ℝ := 5 * b ^ 4 + 20 * b ^ 3 + 30 * b ^ 2 + 20 * b + 5
private noncomputable def mA2 (b : ℝ) : ℝ := 10 * b ^ 3 + 30 * b ^ 2 + 30 * b + 10
private noncomputable def mA3 (b : ℝ) : ℝ := 10 * b ^ 2 + 20 * b + 10
private noncomputable def mA4 (b : ℝ) : ℝ := 5 * b + 5
private noncomputable def mA5 (_b : ℝ) : ℝ := 1
private noncomputable def mB0 (b : ℝ) : ℝ := 34465 * b ^ 6 + 620348 * b ^ 5 + 4627749 * b ^ 4 + 18297744 * b ^ 3 + 40400283 * b ^ 2 + 47130836 * b + 22586431
private noncomputable def mB1 (b : ℝ) : ℝ := 206779 * b ^ 5 + 3076879 * b ^ 4 + 18191118 * b ^ 3 + 53353950 * b ^ 2 + 77426807 * b + 44193875
private noncomputable def mB2 (b : ℝ) : ℝ := 510746 * b ^ 4 + 6018680 * b ^ 3 + 26372124 * b ^ 2 + 50749832 * b + 35885642
private noncomputable def mB3 (b : ℝ) : ℝ := 662616 * b ^ 3 + 5781368 * b ^ 2 + 16584208 * b + 15465456
private noncomputable def mB4 (b : ℝ) : ℝ := 474190 * b ^ 2 + 2700710 * b + 3726520
private noncomputable def mB5 (b : ℝ) : ℝ := 175233 * b + 475233
private noncomputable def mB6 (_b : ℝ) : ℝ := 25000
private noncomputable def mC0 (b : ℝ) : ℝ := 1 * b ^ 5 + 15 * b ^ 4 + 90 * b ^ 3 + 270 * b ^ 2 + 405 * b + 243
private noncomputable def mC1 (b : ℝ) : ℝ := 5 * b ^ 4 + 60 * b ^ 3 + 270 * b ^ 2 + 540 * b + 405
private noncomputable def mC2 (b : ℝ) : ℝ := 10 * b ^ 3 + 90 * b ^ 2 + 270 * b + 270
private noncomputable def mC3 (b : ℝ) : ℝ := 10 * b ^ 2 + 60 * b + 90
private noncomputable def mC4 (b : ℝ) : ℝ := 5 * b + 15
private noncomputable def mC5 (_b : ℝ) : ℝ := 1
private noncomputable def mD0 (b : ℝ) : ℝ := 34465 * b ^ 6 + 206790 * b ^ 5 + 516975 * b ^ 4 + 689300 * b ^ 3 + 516975 * b ^ 2 + 206790 * b + 34465
private noncomputable def mD1 (b : ℝ) : ℝ := 206779 * b ^ 5 + 1033895 * b ^ 4 + 2067790 * b ^ 3 + 2067790 * b ^ 2 + 1033895 * b + 206779
private noncomputable def mD2 (b : ℝ) : ℝ := 510746 * b ^ 4 + 2042984 * b ^ 3 + 3064476 * b ^ 2 + 2042984 * b + 510746
private noncomputable def mD3 (b : ℝ) : ℝ := 662616 * b ^ 3 + 1987848 * b ^ 2 + 1987848 * b + 662616
private noncomputable def mD4 (b : ℝ) : ℝ := 474190 * b ^ 2 + 948380 * b + 474190
private noncomputable def mD5 (b : ℝ) : ℝ := 175233 * b + 175233
private noncomputable def mD6 (_b : ℝ) : ℝ := 25000

private lemma dm_poly_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let U : ℝ := a + b + 2
    let W : ℝ := b + 2
    0 < (U - 1) ^ 5 * poly6 (U + 1) (W - 1) - (U + 1) ^ 5 * poly6 (U - 1) (W - 1) := by
  dsimp only
  have hA : (a + b + 2 - 1) ^ 5 = mA5 b * a ^ 5 + mA4 b * a ^ 4 + mA3 b * a ^ 3 + mA2 b * a ^ 2 + mA1 b * a ^ 1 + mA0 b := by
    unfold mA0 mA1 mA2 mA3 mA4 mA5; ring
  have hB : poly6 (a + b + 2 + 1) (b + 2 - 1) = mB6 b * a ^ 6 + mB5 b * a ^ 5 + mB4 b * a ^ 4 + mB3 b * a ^ 3 + mB2 b * a ^ 2 + mB1 b * a ^ 1 + mB0 b := by
    unfold poly6 mB0 mB1 mB2 mB3 mB4 mB5 mB6; ring
  have hC : (a + b + 2 + 1) ^ 5 = mC5 b * a ^ 5 + mC4 b * a ^ 4 + mC3 b * a ^ 3 + mC2 b * a ^ 2 + mC1 b * a ^ 1 + mC0 b := by
    unfold mC0 mC1 mC2 mC3 mC4 mC5; ring
  have hD : poly6 (a + b + 2 - 1) (b + 2 - 1) = mD6 b * a ^ 6 + mD5 b * a ^ 5 + mD4 b * a ^ 4 + mD3 b * a ^ 3 + mD2 b * a ^ 2 + mD1 b * a ^ 1 + mD0 b := by
    unfold poly6 mD0 mD1 mD2 mD3 mD4 mD5 mD6; ring
  rw [hB, hD, hA, hC, mul_sub_mul_deg5_6]
  have hm11 : ((mA5 b * mB6 b) - (mC5 b * mD6 b)) = 0 := by unfold mA5 mB6 mC5 mD6; ring
  have hm10 : 0 ≤ ((mA4 b * mB6 b + mA5 b * mB5 b) - (mC4 b * mD6 b + mC5 b * mD5 b)) := by
    have heq : ((mA4 b * mB6 b + mA5 b * mB5 b) - (mC4 b * mD6 b + mC5 b * mD5 b)) = 50000 := by unfold mA4 mA5 mB5 mB6 mC4 mC5 mD5 mD6; ring
    rw [heq]; positivity
  have hm9 : 0 ≤ ((mA3 b * mB6 b + mA4 b * mB5 b + mA5 b * mB4 b) - (mC3 b * mD6 b + mC4 b * mD5 b + mC5 b * mD4 b)) := by
    have heq : ((mA3 b * mB6 b + mA4 b * mB5 b + mA5 b * mB4 b) - (mC3 b * mD6 b + mC4 b * mD5 b + mC5 b * mD4 b)) = 500000 * b + 1000000 := by unfold mA3 mA4 mA5 mB4 mB5 mB6 mC3 mC4 mC5 mD4 mD5 mD6; ring
    rw [heq]; positivity
  have hm8 : 0 ≤ ((mA2 b * mB6 b + mA3 b * mB5 b + mA4 b * mB4 b + mA5 b * mB3 b) - (mC2 b * mD6 b + mC3 b * mD5 b + mC4 b * mD4 b + mC5 b * mD3 b)) := by
    have heq : ((mA2 b * mB6 b + mA3 b * mB5 b + mA4 b * mB4 b + mA5 b * mB3 b) - (mC2 b * mD6 b + mC3 b * mD5 b + mC4 b * mD4 b + mC5 b * mD3 b)) = 2303950 * b ^ 2 + 9107900 * b + 8803950 := by unfold mA2 mA3 mA4 mA5 mB3 mB4 mB5 mB6 mC2 mC3 mC4 mC5 mD3 mD4 mD5 mD6; ring
    rw [heq]; positivity
  have hm7 : 0 ≤ ((mA1 b * mB6 b + mA2 b * mB5 b + mA3 b * mB4 b + mA4 b * mB3 b + mA5 b * mB2 b) - (mC1 b * mD6 b + mC2 b * mD5 b + mC3 b * mD4 b + mC4 b * mD3 b + mC5 b * mD2 b)) := by
    have heq : ((mA1 b * mB6 b + mA2 b * mB5 b + mA3 b * mB4 b + mA4 b * mB3 b + mA5 b * mB2 b) - (mC1 b * mD6 b + mC2 b * mD5 b + mC3 b * mD4 b + mC4 b * mD3 b + mC5 b * mD2 b)) = 6358856 * b ^ 3 + 37508168 * b ^ 2 + 71939768 * b + 44790456 := by unfold mA1 mA2 mA3 mA4 mA5 mB2 mB3 mB4 mB5 mB6 mC1 mC2 mC3 mC4 mC5 mD2 mD3 mD4 mD5 mD6; ring
    rw [heq]; positivity
  have hm6 : 0 ≤ ((mA0 b * mB6 b + mA1 b * mB5 b + mA2 b * mB4 b + mA3 b * mB3 b + mA4 b * mB2 b + mA5 b * mB1 b) - (mC0 b * mD6 b + mC1 b * mD5 b + mC2 b * mD4 b + mC3 b * mD3 b + mC4 b * mD2 b + mC5 b * mD1 b)) := by
    have heq : ((mA0 b * mB6 b + mA1 b * mB5 b + mA2 b * mB4 b + mA3 b * mB3 b + mA4 b * mB2 b + mA5 b * mB1 b) - (mC0 b * mD6 b + mC1 b * mD5 b + mC2 b * mD4 b + mC3 b * mD3 b + mC4 b * mD2 b + mC5 b * mD1 b)) = 11557144 * b ^ 4 + 90740568 * b ^ 3 + 260173640 * b ^ 2 + 322354152 * b + 145363936 := by unfold mA0 mA1 mA2 mA3 mA4 mA5 mB1 mB2 mB3 mB4 mB5 mB6 mC0 mC1 mC2 mC3 mC4 mC5 mD1 mD2 mD3 mD4 mD5 mD6; ring
    rw [heq]; positivity
  have hm5 : 0 ≤ ((mA0 b * mB5 b + mA1 b * mB4 b + mA2 b * mB3 b + mA3 b * mB2 b + mA4 b * mB1 b + mA5 b * mB0 b) - (mC0 b * mD5 b + mC1 b * mD4 b + mC2 b * mD3 b + mC3 b * mD2 b + mC4 b * mD1 b + mC5 b * mD0 b)) := by
    have heq : ((mA0 b * mB5 b + mA1 b * mB4 b + mA2 b * mB3 b + mA3 b * mB2 b + mA4 b * mB1 b + mA5 b * mB0 b) - (mC0 b * mD5 b + mC1 b * mD4 b + mC2 b * mD3 b + mC3 b * mD2 b + mC4 b * mD1 b + mC5 b * mD0 b)) = 14407768 * b ^ 5 + 141381704 * b ^ 4 + 539908544 * b ^ 3 + 1001239488 * b ^ 2 + 900241320 * b + 313536440 := by unfold mA0 mA1 mA2 mA3 mA4 mA5 mB0 mB1 mB2 mB3 mB4 mB5 mC0 mC1 mC2 mC3 mC4 mC5 mD0 mD1 mD2 mD3 mD4 mD5; ring
    rw [heq]; positivity
  have hm4 : 0 ≤ ((mA0 b * mB4 b + mA1 b * mB3 b + mA2 b * mB2 b + mA3 b * mB1 b + mA4 b * mB0 b) - (mC0 b * mD4 b + mC1 b * mD3 b + mC2 b * mD2 b + mC3 b * mD1 b + mC4 b * mD0 b)) := by
    have heq : ((mA0 b * mB4 b + mA1 b * mB3 b + mA2 b * mB2 b + mA3 b * mB1 b + mA4 b * mB0 b) - (mC0 b * mD4 b + mC1 b * mD3 b + mC2 b * mD2 b + mC3 b * mD1 b + mC4 b * mD0 b)) = 12467410 * b ^ 6 + 146843300 * b ^ 5 + 700823750 * b ^ 4 + 1731387320 * b ^ 3 + 2331504510 * b ^ 2 + 1620730020 * b + 454164970 := by unfold mA0 mA1 mA2 mA3 mA4 mB0 mB1 mB2 mB3 mB4 mC0 mC1 mC2 mC3 mC4 mD0 mD1 mD2 mD3 mD4; ring
    rw [heq]; positivity
  have hm3 : 0 ≤ ((mA0 b * mB3 b + mA1 b * mB2 b + mA2 b * mB1 b + mA3 b * mB0 b) - (mC0 b * mD3 b + mC1 b * mD2 b + mC2 b * mD1 b + mC3 b * mD0 b)) := by
    have heq : ((mA0 b * mB3 b + mA1 b * mB2 b + mA2 b * mB1 b + mA3 b * mB0 b) - (mC0 b * mD3 b + mC1 b * mD2 b + mC2 b * mD1 b + mC3 b * mD0 b)) = 7396080 * b ^ 7 + 101642200 * b ^ 6 + 582107840 * b ^ 5 + 1796956840 * b ^ 4 + 3223601008 * b ^ 3 + 3356825064 * b ^ 2 + 1878215904 * b + 435896728 := by unfold mA0 mA1 mA2 mA3 mB0 mB1 mB2 mB3 mC0 mC1 mC2 mC3 mD0 mD1 mD2 mD3; ring
    rw [heq]; positivity
  have hm2 : 0 ≤ ((mA0 b * mB2 b + mA1 b * mB1 b + mA2 b * mB0 b) - (mC0 b * mD2 b + mC1 b * mD1 b + mC2 b * mD0 b)) := by
    have heq : ((mA0 b * mB2 b + mA1 b * mB1 b + mA2 b * mB0 b) - (mC0 b * mD2 b + mC1 b * mD1 b + mC2 b * mD0 b)) = 2879676 * b ^ 8 + 45225648 * b ^ 7 + 302145408 * b ^ 6 + 1118957296 * b ^ 5 + 2507656408 * b ^ 4 + 3478325008 * b ^ 3 + 2915536096 * b ^ 2 + 1351266640 * b + 265557004 := by unfold mA0 mA1 mA2 mB0 mB1 mB2 mC0 mC1 mC2 mD0 mD1 mD2; ring
    rw [heq]; positivity
  have hm1 : 0 ≤ ((mA0 b * mB1 b + mA1 b * mB0 b) - (mC0 b * mD1 b + mC1 b * mD0 b)) := by
    have heq : ((mA0 b * mB1 b + mA1 b * mB0 b) - (mC0 b * mD1 b + mC1 b * mD0 b)) = 664384 * b ^ 9 + 11738808 * b ^ 8 + 89614640 * b ^ 7 + 387078432 * b ^ 6 + 1040444368 * b ^ 5 + 1802553584 * b ^ 4 + 2012391888 * b ^ 3 + 1397260000 * b ^ 2 + 548435952 * b + 92920408 := by unfold mA0 mA1 mB0 mB1 mC0 mC1 mD0 mD1; ring
    rw [heq]; positivity
  have hm0 : 0 < ((mA0 b * mB0 b) - (mC0 b * mD0 b)) := by
    have heq : ((mA0 b * mB0 b) - (mC0 b * mD0 b)) = 68908 * b ^ 10 + 1353464 * b ^ 9 + 11624044 * b ^ 8 + 57366448 * b ^ 7 + 179816776 * b ^ 6 + 373580064 * b ^ 5 + 520857064 * b ^ 4 + 481661904 * b ^ 3 + 283238348 * b ^ 2 + 95854696 * b + 14211436 := by unfold mA0 mB0 mC0 mD0; ring
    rw [heq]; positivity
  rw [hm11]
  exact poly10_pos ha hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10

/-- Strict positivity of backward drop `dm = qPhi6893 (U + 1) (W - 1) - qPhi6893 (U - 1) (W - 1) > 0`
    for all `Wz ≤ Uz`. -/
private lemma qPhi6893_dm_pos {Uz Wz : ℤ} (hUW : Wz ≤ Uz) :
    0 < qPhi6893 ((Uz : ℝ) + 1) ((Wz : ℝ) - 1) - qPhi6893 ((Uz : ℝ) - 1) ((Wz : ℝ) - 1) := by
  by_cases hW1 : Wz ≤ 1
  · have hWr : (Wz : ℝ) ≤ 1 := by exact_mod_cast hW1
    unfold qPhi6893; rw [if_pos (by linarith), if_pos (by linarith)]; linarith
  · have hW2 : (2 : ℝ) ≤ (Wz : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ Wz)
    have hUW_r : (Wz : ℝ) ≤ (Uz : ℝ) := by exact_mod_cast hUW
    set a : ℝ := (Uz : ℝ) - (Wz : ℝ)
    set b : ℝ := (Wz : ℝ) - 2
    have ha : 0 ≤ a := by simp only [a]; linarith
    have hb : 0 ≤ b := by simp only [b]; linarith
    have hU_eq : (Uz : ℝ) = a + b + 2 := by simp only [a, b]; ring
    have hW_eq : (Wz : ℝ) = b + 2 := by simp only [b]; ring
    have hUp1_pos : (0 : ℝ) < (Uz : ℝ) + 1 := by linarith
    have hUm1_pos : (0 : ℝ) < (Uz : ℝ) - 1 := by linarith
    rw [qPhi6893_eq_formula_of_nonneg (by linarith), qPhi6893_eq_formula_of_nonneg (by linarith)]
    rw [p6893_mul_eq (ne_of_gt hUp1_pos), p6893_mul_eq (ne_of_gt hUm1_pos),
        frac_sub_pow5 (ne_of_gt hUp1_pos) (ne_of_gt hUm1_pos)]
    apply div_pos _ (by positivity)
    have hcore := dm_poly_pos ha hb
    dsimp only at hcore
    simpa only [← hU_eq, ← hW_eq] using hcore

/-! ### Part 3: Pure-Algebraic Degree-16 Homogeneous Simplex Positivity for Region 1 -/

private noncomputable def P6893 (a b c : ℝ) : ℝ :=
  (352) * a ^ 5 +
  (298112 * b + 396896 * c) * a ^ 4 +
  (1294096 * b ^ 2 + 3043424 * b * c + 1764352 * c ^ 2) * a ^ 3 +
  (2096956 * b ^ 3 + 7063728 * b ^ 2 * c + 7881600 * b * c ^ 2 + 2914816 * c ^ 3) * a ^ 2 +
  (1575348 * b ^ 4 + 6937808 * b ^ 3 * c + 11443984 * b ^ 2 * c ^ 2 + 8390048 * b * c ^ 3 + 2310880 * c ^ 4) * a ^ 1 +
  (489029 * b ^ 5 + 2678088 * b ^ 4 * c + 5884256 * b ^ 3 * c ^ 2 + 6493648 * b ^ 2 * c ^ 3 + 3605680 * b * c ^ 4 + 807456 * c ^ 5)

private noncomputable def H6893 (a b c : ℝ) : ℝ :=
  ((4 * (a + b + c)) ^ 2 - b ^ 2) ^ 5

private noncomputable def Q6893 (a b c : ℝ) : ℝ :=
  (18063818752) * a ^ 10 +
  (175782756352 * b + 174164279296 * c) * a ^ 9 +
  (763828043776 * b ^ 2 + 1524204306432 * b * c + 754889785344 * c ^ 2) * a ^ 8 +
  (1952427868160 * b ^ 3 + 5886282825728 * b ^ 2 * c + 5872165060608 * b * c ^ 2 + 1938837995520 * c ^ 3) * a ^ 7 +
  (3251375546368 * b ^ 4 + 13165869400064 * b ^ 3 * c + 19844570284032 * b ^ 2 * c ^ 2 + 13197736673280 * b * c ^ 3 + 3268256727040 * c ^ 4) * a ^ 6 +
  (3685811732480 * b ^ 5 + 18793650864128 * b ^ 4 * c + 38045552541696 * b ^ 3 * c ^ 2 + 38226574704640 * b ^ 2 * c ^ 3 + 19065797345280 * b * c ^ 4 + 3776909934592 * c ^ 5) * a ^ 5 +
  (2880594964992 * b ^ 6 + 17754247491584 * b ^ 5 * c + 45254060367872 * b ^ 4 * c ^ 2 + 61062996131840 * b ^ 3 * c ^ 3 + 46007409541120 * b ^ 2 * c ^ 4 + 18354499223552 * b * c ^ 5 + 3029635956736 * c ^ 6) * a ^ 4 +
  (1532946467584 * b ^ 7 + 11102524052480 * b ^ 6 * c + 34205900238848 * b ^ 5 * c ^ 2 + 58112503365632 * b ^ 4 * c ^ 3 + 58799663185920 * b ^ 3 * c ^ 4 + 35437596901376 * b ^ 2 * c ^ 5 + 11781049679872 * b * c ^ 6 + 1666935947264 * c ^ 7) * a ^ 3 +
  (531920834736 * b ^ 8 + 4434637623296 * b ^ 7 * c + 16056806057984 * b ^ 6 * c ^ 2 + 32977785739264 * b ^ 5 * c ^ 3 + 42021917521920 * b ^ 4 * c ^ 4 + 34022108692480 * b ^ 3 * c ^ 5 + 17093925142528 * b ^ 2 * c ^ 6 + 4874001973248 * b * c ^ 7 + 603966668800 * c ^ 8) * a ^ 2 +
  (108789501384 * b ^ 9 + 1027897049792 * b ^ 8 * c + 4285940248320 * b ^ 7 * c ^ 2 + 10350464004096 * b ^ 6 * c ^ 3 + 15955040097280 * b ^ 5 * c ^ 4 + 16281365356544 * b ^ 4 * c ^ 5 + 11000200003584 * b ^ 3 * c ^ 6 + 4745890496512 * b ^ 2 * c ^ 7 + 1186719334400 * b * c ^ 8 + 131072000000 * c ^ 9) * a ^ 1 +
  (9975685291 * b ^ 10 + 105553348200 * b ^ 9 * c + 499244085296 * b ^ 8 * c ^ 2 + 1389955801728 * b ^ 7 * c ^ 3 + 2522695501440 * b ^ 6 * c ^ 4 + 3119019923456 * b ^ 5 * c ^ 5 + 2660836065280 * b ^ 4 * c ^ 6 + 1546869374976 * b ^ 3 * c ^ 7 + 586611916800 * b ^ 2 * c ^ 8 + 131072000000 * b * c ^ 9 + 13107200000 * c ^ 10)

private noncomputable def Ps0 (b c : ℝ) : ℝ := 489029 * b ^ 5 + 2678088 * b ^ 4 * c + 5884256 * b ^ 3 * c ^ 2 + 6493648 * b ^ 2 * c ^ 3 + 3605680 * b * c ^ 4 + 807456 * c ^ 5
private noncomputable def Ps1 (b c : ℝ) : ℝ := 1575348 * b ^ 4 + 6937808 * b ^ 3 * c + 11443984 * b ^ 2 * c ^ 2 + 8390048 * b * c ^ 3 + 2310880 * c ^ 4
private noncomputable def Ps2 (b c : ℝ) : ℝ := 2096956 * b ^ 3 + 7063728 * b ^ 2 * c + 7881600 * b * c ^ 2 + 2914816 * c ^ 3
private noncomputable def Ps3 (b c : ℝ) : ℝ := 1294096 * b ^ 2 + 3043424 * b * c + 1764352 * c ^ 2
private noncomputable def Ps4 (b c : ℝ) : ℝ := 298112 * b + 396896 * c
private noncomputable def Ps5 (_b _c : ℝ) : ℝ := 352
private noncomputable def Ss0 (b c : ℝ) : ℝ := 1 * b ^ 5 + 5 * b ^ 4 * c + 10 * b ^ 3 * c ^ 2 + 10 * b ^ 2 * c ^ 3 + 5 * b * c ^ 4 + 1 * c ^ 5
private noncomputable def Ss1 (b c : ℝ) : ℝ := 5 * b ^ 4 + 20 * b ^ 3 * c + 30 * b ^ 2 * c ^ 2 + 20 * b * c ^ 3 + 5 * c ^ 4
private noncomputable def Ss2 (b c : ℝ) : ℝ := 10 * b ^ 3 + 30 * b ^ 2 * c + 30 * b * c ^ 2 + 10 * c ^ 3
private noncomputable def Ss3 (b c : ℝ) : ℝ := 10 * b ^ 2 + 20 * b * c + 10 * c ^ 2
private noncomputable def Ss4 (b c : ℝ) : ℝ := 5 * b + 5 * c
private noncomputable def Ss5 (_b _c : ℝ) : ℝ := 1
private noncomputable def Hs0 (b c : ℝ) : ℝ := 759375 * b ^ 10 + 8100000 * b ^ 9 * c + 38610000 * b ^ 8 * c ^ 2 + 108288000 * b ^ 7 * c ^ 3 + 197875200 * b ^ 6 * c ^ 4 + 246136832 * b ^ 5 * c ^ 5 + 211066880 * b ^ 4 * c ^ 6 + 123207680 * b ^ 3 * c ^ 7 + 46858240 * b ^ 2 * c ^ 8 + 10485760 * b * c ^ 9 + 1048576 * c ^ 10
private noncomputable def Hs1 (b c : ℝ) : ℝ := 8100000 * b ^ 9 + 77220000 * b ^ 8 * c + 324864000 * b ^ 7 * c ^ 2 + 791500800 * b ^ 6 * c ^ 3 + 1230684160 * b ^ 5 * c ^ 4 + 1266401280 * b ^ 4 * c ^ 5 + 862453760 * b ^ 3 * c ^ 6 + 374865920 * b ^ 2 * c ^ 7 + 94371840 * b * c ^ 8 + 10485760 * c ^ 9
private noncomputable def Hs2 (b c : ℝ) : ℝ := 38610000 * b ^ 8 + 324864000 * b ^ 7 * c + 1187251200 * b ^ 6 * c ^ 2 + 2461368320 * b ^ 5 * c ^ 3 + 3166003200 * b ^ 4 * c ^ 4 + 2587361280 * b ^ 3 * c ^ 5 + 1312030720 * b ^ 2 * c ^ 6 + 377487360 * b * c ^ 7 + 47185920 * c ^ 8
private noncomputable def Hs3 (b c : ℝ) : ℝ := 108288000 * b ^ 7 + 791500800 * b ^ 6 * c + 2461368320 * b ^ 5 * c ^ 2 + 4221337600 * b ^ 4 * c ^ 3 + 4312268800 * b ^ 3 * c ^ 4 + 2624061440 * b ^ 2 * c ^ 5 + 880803840 * b * c ^ 6 + 125829120 * c ^ 7
private noncomputable def Hs4 (b c : ℝ) : ℝ := 197875200 * b ^ 6 + 1230684160 * b ^ 5 * c + 3166003200 * b ^ 4 * c ^ 2 + 4312268800 * b ^ 3 * c ^ 3 + 3280076800 * b ^ 2 * c ^ 4 + 1321205760 * b * c ^ 5 + 220200960 * c ^ 6
private noncomputable def Hs5 (b c : ℝ) : ℝ := 246136832 * b ^ 5 + 1266401280 * b ^ 4 * c + 2587361280 * b ^ 3 * c ^ 2 + 2624061440 * b ^ 2 * c ^ 3 + 1321205760 * b * c ^ 4 + 264241152 * c ^ 5
private noncomputable def Hs6 (b c : ℝ) : ℝ := 211066880 * b ^ 4 + 862453760 * b ^ 3 * c + 1312030720 * b ^ 2 * c ^ 2 + 880803840 * b * c ^ 3 + 220200960 * c ^ 4
private noncomputable def Hs7 (b c : ℝ) : ℝ := 123207680 * b ^ 3 + 374865920 * b ^ 2 * c + 377487360 * b * c ^ 2 + 125829120 * c ^ 3
private noncomputable def Hs8 (b c : ℝ) : ℝ := 46858240 * b ^ 2 + 94371840 * b * c + 47185920 * c ^ 2
private noncomputable def Hs9 (b c : ℝ) : ℝ := 10485760 * b + 10485760 * c
private noncomputable def Hs10 (_b _c : ℝ) : ℝ := 1048576
private noncomputable def Qs0 (b c : ℝ) : ℝ := 9975685291 * b ^ 10 + 105553348200 * b ^ 9 * c + 499244085296 * b ^ 8 * c ^ 2 + 1389955801728 * b ^ 7 * c ^ 3 + 2522695501440 * b ^ 6 * c ^ 4 + 3119019923456 * b ^ 5 * c ^ 5 + 2660836065280 * b ^ 4 * c ^ 6 + 1546869374976 * b ^ 3 * c ^ 7 + 586611916800 * b ^ 2 * c ^ 8 + 131072000000 * b * c ^ 9 + 13107200000 * c ^ 10
private noncomputable def Qs1 (b c : ℝ) : ℝ := 108789501384 * b ^ 9 + 1027897049792 * b ^ 8 * c + 4285940248320 * b ^ 7 * c ^ 2 + 10350464004096 * b ^ 6 * c ^ 3 + 15955040097280 * b ^ 5 * c ^ 4 + 16281365356544 * b ^ 4 * c ^ 5 + 11000200003584 * b ^ 3 * c ^ 6 + 4745890496512 * b ^ 2 * c ^ 7 + 1186719334400 * b * c ^ 8 + 131072000000 * c ^ 9
private noncomputable def Qs2 (b c : ℝ) : ℝ := 531920834736 * b ^ 8 + 4434637623296 * b ^ 7 * c + 16056806057984 * b ^ 6 * c ^ 2 + 32977785739264 * b ^ 5 * c ^ 3 + 42021917521920 * b ^ 4 * c ^ 4 + 34022108692480 * b ^ 3 * c ^ 5 + 17093925142528 * b ^ 2 * c ^ 6 + 4874001973248 * b * c ^ 7 + 603966668800 * c ^ 8
private noncomputable def Qs3 (b c : ℝ) : ℝ := 1532946467584 * b ^ 7 + 11102524052480 * b ^ 6 * c + 34205900238848 * b ^ 5 * c ^ 2 + 58112503365632 * b ^ 4 * c ^ 3 + 58799663185920 * b ^ 3 * c ^ 4 + 35437596901376 * b ^ 2 * c ^ 5 + 11781049679872 * b * c ^ 6 + 1666935947264 * c ^ 7
private noncomputable def Qs4 (b c : ℝ) : ℝ := 2880594964992 * b ^ 6 + 17754247491584 * b ^ 5 * c + 45254060367872 * b ^ 4 * c ^ 2 + 61062996131840 * b ^ 3 * c ^ 3 + 46007409541120 * b ^ 2 * c ^ 4 + 18354499223552 * b * c ^ 5 + 3029635956736 * c ^ 6
private noncomputable def Qs5 (b c : ℝ) : ℝ := 3685811732480 * b ^ 5 + 18793650864128 * b ^ 4 * c + 38045552541696 * b ^ 3 * c ^ 2 + 38226574704640 * b ^ 2 * c ^ 3 + 19065797345280 * b * c ^ 4 + 3776909934592 * c ^ 5
private noncomputable def Qs6 (b c : ℝ) : ℝ := 3251375546368 * b ^ 4 + 13165869400064 * b ^ 3 * c + 19844570284032 * b ^ 2 * c ^ 2 + 13197736673280 * b * c ^ 3 + 3268256727040 * c ^ 4
private noncomputable def Qs7 (b c : ℝ) : ℝ := 1952427868160 * b ^ 3 + 5886282825728 * b ^ 2 * c + 5872165060608 * b * c ^ 2 + 1938837995520 * c ^ 3
private noncomputable def Qs8 (b c : ℝ) : ℝ := 763828043776 * b ^ 2 + 1524204306432 * b * c + 754889785344 * c ^ 2
private noncomputable def Qs9 (b c : ℝ) : ℝ := 175782756352 * b + 174164279296 * c
private noncomputable def Qs10 (_b _c : ℝ) : ℝ := 18063818752

private lemma P6893_slices (a b c : ℝ) :
    P6893 a b c = Ps5 b c * a ^ 5 + Ps4 b c * a ^ 4 + Ps3 b c * a ^ 3 + Ps2 b c * a ^ 2 + Ps1 b c * a ^ 1 + Ps0 b c := by
  unfold P6893 Ps0 Ps1 Ps2 Ps3 Ps4 Ps5; ring

private lemma S5_slices (a b c : ℝ) :
    (a + b + c) ^ 5 = Ss5 b c * a ^ 5 + Ss4 b c * a ^ 4 + Ss3 b c * a ^ 3 + Ss2 b c * a ^ 2 + Ss1 b c * a ^ 1 + Ss0 b c := by
  unfold Ss0 Ss1 Ss2 Ss3 Ss4 Ss5; ring

private noncomputable def hU0 (b c : ℝ) : ℝ := 243 * b ^ 5 + 1620 * b ^ 4 * c + 4320 * b ^ 3 * c ^ 2 + 5760 * b ^ 2 * c ^ 3 + 3840 * b * c ^ 4 + 1024 * c ^ 5
private noncomputable def hU1 (b c : ℝ) : ℝ := 1620 * b ^ 4 + 8640 * b ^ 3 * c + 17280 * b ^ 2 * c ^ 2 + 15360 * b * c ^ 3 + 5120 * c ^ 4
private noncomputable def hU2 (b c : ℝ) : ℝ := 4320 * b ^ 3 + 17280 * b ^ 2 * c + 23040 * b * c ^ 2 + 10240 * c ^ 3
private noncomputable def hU3 (b c : ℝ) : ℝ := 5760 * b ^ 2 + 15360 * b * c + 10240 * c ^ 2
private noncomputable def hU4 (b c : ℝ) : ℝ := 3840 * b + 5120 * c
private noncomputable def hU5 (_b _c : ℝ) : ℝ := 1024
private noncomputable def hV0 (b c : ℝ) : ℝ := 3125 * b ^ 5 + 12500 * b ^ 4 * c + 20000 * b ^ 3 * c ^ 2 + 16000 * b ^ 2 * c ^ 3 + 6400 * b * c ^ 4 + 1024 * c ^ 5
private noncomputable def hV1 (b c : ℝ) : ℝ := 12500 * b ^ 4 + 40000 * b ^ 3 * c + 48000 * b ^ 2 * c ^ 2 + 25600 * b * c ^ 3 + 5120 * c ^ 4
private noncomputable def hV2 (b c : ℝ) : ℝ := 20000 * b ^ 3 + 48000 * b ^ 2 * c + 38400 * b * c ^ 2 + 10240 * c ^ 3
private noncomputable def hV3 (b c : ℝ) : ℝ := 16000 * b ^ 2 + 25600 * b * c + 10240 * c ^ 2
private noncomputable def hV4 (b c : ℝ) : ℝ := 6400 * b + 5120 * c
private noncomputable def hV5 (_b _c : ℝ) : ℝ := 1024

private lemma hU_pow5 (a b c : ℝ) :
    (4 * a + 3 * b + 4 * c) ^ 5 = hU5 b c * a ^ 5 + hU4 b c * a ^ 4 + hU3 b c * a ^ 3 + hU2 b c * a ^ 2 + hU1 b c * a ^ 1 + hU0 b c := by
  unfold hU0 hU1 hU2 hU3 hU4 hU5; ring

private lemma hV_pow5 (a b c : ℝ) :
    (4 * a + 5 * b + 4 * c) ^ 5 = hV5 b c * a ^ 5 + hV4 b c * a ^ 4 + hV3 b c * a ^ 3 + hV2 b c * a ^ 2 + hV1 b c * a ^ 1 + hV0 b c := by
  unfold hV0 hV1 hV2 hV3 hV4 hV5; ring

private lemma H6893_slices (a b c : ℝ) :
    H6893 a b c = Hs10 b c * a ^ 10 + Hs9 b c * a ^ 9 + Hs8 b c * a ^ 8 + Hs7 b c * a ^ 7 + Hs6 b c * a ^ 6 + Hs5 b c * a ^ 5 + Hs4 b c * a ^ 4 + Hs3 b c * a ^ 3 + Hs2 b c * a ^ 2 + Hs1 b c * a ^ 1 + Hs0 b c := by
  unfold H6893
  have hfac : ((4 * (a + b + c)) ^ 2 - b ^ 2) ^ 5 = (4 * a + 3 * b + 4 * c) ^ 5 * (4 * a + 5 * b + 4 * c) ^ 5 := by ring
  rw [hfac, hU_pow5, hV_pow5, mul_deg5_5]
  have hh10 : (hU5 b c * hV5 b c) = Hs10 b c := by unfold hU5 hV5 Hs10; ring
  have hh9 : (hU4 b c * hV5 b c + hU5 b c * hV4 b c) = Hs9 b c := by unfold hU4 hU5 hV4 hV5 Hs9; ring
  have hh8 : (hU3 b c * hV5 b c + hU4 b c * hV4 b c + hU5 b c * hV3 b c) = Hs8 b c := by unfold hU3 hU4 hU5 hV3 hV4 hV5 Hs8; ring
  have hh7 : (hU2 b c * hV5 b c + hU3 b c * hV4 b c + hU4 b c * hV3 b c + hU5 b c * hV2 b c) = Hs7 b c := by unfold hU2 hU3 hU4 hU5 hV2 hV3 hV4 hV5 Hs7; ring
  have hh6 : (hU1 b c * hV5 b c + hU2 b c * hV4 b c + hU3 b c * hV3 b c + hU4 b c * hV2 b c + hU5 b c * hV1 b c) = Hs6 b c := by unfold hU1 hU2 hU3 hU4 hU5 hV1 hV2 hV3 hV4 hV5 Hs6; ring
  have hh5 : (hU0 b c * hV5 b c + hU1 b c * hV4 b c + hU2 b c * hV3 b c + hU3 b c * hV2 b c + hU4 b c * hV1 b c + hU5 b c * hV0 b c) = Hs5 b c := by unfold hU0 hU1 hU2 hU3 hU4 hU5 hV0 hV1 hV2 hV3 hV4 hV5 Hs5; ring
  have hh4 : (hU0 b c * hV4 b c + hU1 b c * hV3 b c + hU2 b c * hV2 b c + hU3 b c * hV1 b c + hU4 b c * hV0 b c) = Hs4 b c := by unfold hU0 hU1 hU2 hU3 hU4 hV0 hV1 hV2 hV3 hV4 Hs4; ring
  have hh3 : (hU0 b c * hV3 b c + hU1 b c * hV2 b c + hU2 b c * hV1 b c + hU3 b c * hV0 b c) = Hs3 b c := by unfold hU0 hU1 hU2 hU3 hV0 hV1 hV2 hV3 Hs3; ring
  have hh2 : (hU0 b c * hV2 b c + hU1 b c * hV1 b c + hU2 b c * hV0 b c) = Hs2 b c := by unfold hU0 hU1 hU2 hV0 hV1 hV2 Hs2; ring
  have hh1 : (hU0 b c * hV1 b c + hU1 b c * hV0 b c) = Hs1 b c := by unfold hU0 hU1 hV0 hV1 Hs1; ring
  have hh0 : (hU0 b c * hV0 b c) = Hs0 b c := by unfold hU0 hV0 Hs0; ring
  rw [hh10, hh9, hh8, hh7, hh6, hh5, hh4, hh3, hh2, hh1, hh0]

private lemma Q6893_slices (a b c : ℝ) :
    Q6893 a b c = Qs10 b c * a ^ 10 + Qs9 b c * a ^ 9 + Qs8 b c * a ^ 8 + Qs7 b c * a ^ 7 + Qs6 b c * a ^ 6 + Qs5 b c * a ^ 5 + Qs4 b c * a ^ 4 + Qs3 b c * a ^ 3 + Qs2 b c * a ^ 2 + Qs1 b c * a ^ 1 + Qs0 b c := by
  unfold Q6893 Qs0 Qs1 Qs2 Qs3 Qs4 Qs5 Qs6 Qs7 Qs8 Qs9 Qs10; ring

/-- Exact algebraic bridge: `1600000 * (U * p6893 (W / U) - U * p6893 ((W - 2) / U)) = P6893 a b c`
    under `a = (W - 2) / U`, `b = 4 / U`, `c = (U - W - 2) / U` (so `a + b + c = 1`). -/
private lemma dp_eq_P6893 {U W : ℝ} (hU : U ≠ 0) :
    let a : ℝ := (W - 2) / U
    let b : ℝ := 4 / U
    let c : ℝ := (U - W - 2) / U
    U * p6893 (W / U) - U * p6893 ((W - 2) / U) = P6893 a b c / 1600000 := by
  dsimp only; unfold p6893 P6893; field_simp [hU]; ring

/-- Exact homogeneous degree-11 polynomial identity:
    `(4a+3b+4c)^5 * poly6(4a+5b+4c, 4a+b) - (4a+5b+4c)^5 * poly6(4a+3b+4c, 4a+b) = 4 * b * Q6893 a b c`. -/
private noncomputable def qX0 (b c : ℝ) : ℝ := 454672173 * b ^ 6 + 2141556780 * b ^ 5 * c + 4194135968 * b ^ 4 * c ^ 2 + 4370363904 * b ^ 3 * c ^ 3 + 2554585600 * b ^ 2 * c ^ 4 + 793838592 * b * c ^ 5 + 102400000 * c ^ 6
private noncomputable def qX1 (b c : ℝ) : ℝ := 2345905032 * b ^ 5 + 9278047856 * b ^ 4 * c + 14661808640 * b ^ 3 * c ^ 2 + 11570997248 * b ^ 2 * c ^ 3 + 4559912960 * b * c ^ 4 + 717754368 * c ^ 5
private noncomputable def qX2 (b c : ℝ) : ℝ := 4902954608 * b ^ 4 + 15577148288 * b ^ 3 * c + 18544868352 * b ^ 2 * c ^ 2 + 9804685312 * b * c ^ 3 + 1942282240 * c ^ 4
private noncomputable def qX3 (b c : ℝ) : ℝ := 5379560192 * b ^ 3 + 12855610880 * b ^ 2 * c + 10234241024 * b * c ^ 2 + 2714075136 * c ^ 3
private noncomputable def qX4 (b c : ℝ) : ℝ := 3283069696 * b ^ 2 + 5242739712 * b * c + 2092015616 * c ^ 2
private noncomputable def qX5 (b c : ℝ) : ℝ := 1058719744 * b + 846966784 * c
private noncomputable def qX6 (_b _c : ℝ) : ℝ := 141168640
private noncomputable def qY0 (b c : ℝ) : ℝ := 22586431 * b ^ 6 + 176775500 * b ^ 5 * c + 574170272 * b ^ 4 * c ^ 2 + 989789184 * b ^ 3 * c ^ 3 + 953989120 * b ^ 2 * c ^ 4 + 486638592 * b * c ^ 5 + 102400000 * c ^ 6
private noncomputable def qY1 (b c : ℝ) : ℝ := 188523344 * b ^ 5 + 1238828912 * b ^ 4 * c + 3247989248 * b ^ 3 * c ^ 2 + 4245557248 * b ^ 2 * c ^ 3 + 2765527040 * b * c ^ 4 + 717754368 * c ^ 5
private noncomputable def qY2 (b c : ℝ) : ℝ := 646404528 * b ^ 4 + 3414652800 * b ^ 3 * c + 6751263744 * b ^ 2 * c ^ 2 + 5920120832 * b * c ^ 3 + 1942282240 * c ^ 4
private noncomputable def qY3 (b c : ℝ) : ℝ := 1171055616 * b ^ 3 + 4656926208 * b ^ 2 * c + 6163128320 * b * c ^ 2 + 2714075136 * c ^ 3
private noncomputable def qY4 (b c : ℝ) : ℝ := 1184703744 * b ^ 2 + 3150724096 * b * c + 2092015616 * c ^ 2
private noncomputable def qY5 (b c : ℝ) : ℝ := 635236352 * b + 846966784 * c
private noncomputable def qY6 (_b _c : ℝ) : ℝ := 141168640

private lemma dm_hom_identity (a b c : ℝ) :
    (4 * a + 3 * b + 4 * c) ^ 5 * poly6 (4 * a + 5 * b + 4 * c) (4 * a + b) -
      (4 * a + 5 * b + 4 * c) ^ 5 * poly6 (4 * a + 3 * b + 4 * c) (4 * a + b) =
      4 * b * Q6893 a b c := by
  have hX : poly6 (4 * a + 5 * b + 4 * c) (4 * a + b) = qX6 b c * a ^ 6 + qX5 b c * a ^ 5 + qX4 b c * a ^ 4 + qX3 b c * a ^ 3 + qX2 b c * a ^ 2 + qX1 b c * a ^ 1 + qX0 b c := by
    unfold poly6 qX0 qX1 qX2 qX3 qX4 qX5 qX6; ring
  have hY : poly6 (4 * a + 3 * b + 4 * c) (4 * a + b) = qY6 b c * a ^ 6 + qY5 b c * a ^ 5 + qY4 b c * a ^ 4 + qY3 b c * a ^ 3 + qY2 b c * a ^ 2 + qY1 b c * a ^ 1 + qY0 b c := by
    unfold poly6 qY0 qY1 qY2 qY3 qY4 qY5 qY6; ring
  rw [hX, hY, hU_pow5, hV_pow5, mul_sub_mul_deg5_6, Q6893_slices]
  have hq11 : ((hU5 b c * qX6 b c) - (hV5 b c * qY6 b c)) = 0 := by unfold hU5 hV5 qX6 qY6; ring
  have hq10 : ((hU4 b c * qX6 b c + hU5 b c * qX5 b c) - (hV4 b c * qY6 b c + hV5 b c * qY5 b c)) = 4 * b * Qs10 b c := by unfold hU4 hU5 hV4 hV5 qX5 qX6 qY5 qY6 Qs10; ring
  have hq9 : ((hU3 b c * qX6 b c + hU4 b c * qX5 b c + hU5 b c * qX4 b c) - (hV3 b c * qY6 b c + hV4 b c * qY5 b c + hV5 b c * qY4 b c)) = 4 * b * Qs9 b c := by unfold hU3 hU4 hU5 hV3 hV4 hV5 qX4 qX5 qX6 qY4 qY5 qY6 Qs9; ring
  have hq8 : ((hU2 b c * qX6 b c + hU3 b c * qX5 b c + hU4 b c * qX4 b c + hU5 b c * qX3 b c) - (hV2 b c * qY6 b c + hV3 b c * qY5 b c + hV4 b c * qY4 b c + hV5 b c * qY3 b c)) = 4 * b * Qs8 b c := by unfold hU2 hU3 hU4 hU5 hV2 hV3 hV4 hV5 qX3 qX4 qX5 qX6 qY3 qY4 qY5 qY6 Qs8; ring
  have hq7 : ((hU1 b c * qX6 b c + hU2 b c * qX5 b c + hU3 b c * qX4 b c + hU4 b c * qX3 b c + hU5 b c * qX2 b c) - (hV1 b c * qY6 b c + hV2 b c * qY5 b c + hV3 b c * qY4 b c + hV4 b c * qY3 b c + hV5 b c * qY2 b c)) = 4 * b * Qs7 b c := by unfold hU1 hU2 hU3 hU4 hU5 hV1 hV2 hV3 hV4 hV5 qX2 qX3 qX4 qX5 qX6 qY2 qY3 qY4 qY5 qY6 Qs7; ring
  have hq6 : ((hU0 b c * qX6 b c + hU1 b c * qX5 b c + hU2 b c * qX4 b c + hU3 b c * qX3 b c + hU4 b c * qX2 b c + hU5 b c * qX1 b c) - (hV0 b c * qY6 b c + hV1 b c * qY5 b c + hV2 b c * qY4 b c + hV3 b c * qY3 b c + hV4 b c * qY2 b c + hV5 b c * qY1 b c)) = 4 * b * Qs6 b c := by unfold hU0 hU1 hU2 hU3 hU4 hU5 hV0 hV1 hV2 hV3 hV4 hV5 qX1 qX2 qX3 qX4 qX5 qX6 qY1 qY2 qY3 qY4 qY5 qY6 Qs6; ring
  have hq5 : ((hU0 b c * qX5 b c + hU1 b c * qX4 b c + hU2 b c * qX3 b c + hU3 b c * qX2 b c + hU4 b c * qX1 b c + hU5 b c * qX0 b c) - (hV0 b c * qY5 b c + hV1 b c * qY4 b c + hV2 b c * qY3 b c + hV3 b c * qY2 b c + hV4 b c * qY1 b c + hV5 b c * qY0 b c)) = 4 * b * Qs5 b c := by unfold hU0 hU1 hU2 hU3 hU4 hU5 hV0 hV1 hV2 hV3 hV4 hV5 qX0 qX1 qX2 qX3 qX4 qX5 qY0 qY1 qY2 qY3 qY4 qY5 Qs5; ring
  have hq4 : ((hU0 b c * qX4 b c + hU1 b c * qX3 b c + hU2 b c * qX2 b c + hU3 b c * qX1 b c + hU4 b c * qX0 b c) - (hV0 b c * qY4 b c + hV1 b c * qY3 b c + hV2 b c * qY2 b c + hV3 b c * qY1 b c + hV4 b c * qY0 b c)) = 4 * b * Qs4 b c := by unfold hU0 hU1 hU2 hU3 hU4 hV0 hV1 hV2 hV3 hV4 qX0 qX1 qX2 qX3 qX4 qY0 qY1 qY2 qY3 qY4 Qs4; ring
  have hq3 : ((hU0 b c * qX3 b c + hU1 b c * qX2 b c + hU2 b c * qX1 b c + hU3 b c * qX0 b c) - (hV0 b c * qY3 b c + hV1 b c * qY2 b c + hV2 b c * qY1 b c + hV3 b c * qY0 b c)) = 4 * b * Qs3 b c := by unfold hU0 hU1 hU2 hU3 hV0 hV1 hV2 hV3 qX0 qX1 qX2 qX3 qY0 qY1 qY2 qY3 Qs3; ring
  have hq2 : ((hU0 b c * qX2 b c + hU1 b c * qX1 b c + hU2 b c * qX0 b c) - (hV0 b c * qY2 b c + hV1 b c * qY1 b c + hV2 b c * qY0 b c)) = 4 * b * Qs2 b c := by unfold hU0 hU1 hU2 hV0 hV1 hV2 qX0 qX1 qX2 qY0 qY1 qY2 Qs2; ring
  have hq1 : ((hU0 b c * qX1 b c + hU1 b c * qX0 b c) - (hV0 b c * qY1 b c + hV1 b c * qY0 b c)) = 4 * b * Qs1 b c := by unfold hU0 hU1 hV0 hV1 qX0 qX1 qY0 qY1 Qs1; ring
  have hq0 : ((hU0 b c * qX0 b c) - (hV0 b c * qY0 b c)) = 4 * b * Qs0 b c := by unfold hU0 hV0 qX0 qY0 Qs0; ring
  rw [hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4, hq3, hq2, hq1, hq0]; ring

/-- Exact algebraic bridge for `dm`: `((U + 1) * p6893 ((W - 1) / (U + 1)) - (U - 1) * p6893 ((W - 1) / (U - 1))) *
    (H6893 a b c / 1048576) = Q6893 a b c / 26214400000`. -/
private lemma dm_eq_Q6893_div_H6893 {U W : ℝ} (hU : U ≠ 0) (hUp : U + 1 ≠ 0) (hUm : U - 1 ≠ 0) :
    let a : ℝ := (W - 2) / U
    let b : ℝ := 4 / U
    let c : ℝ := (U - W - 2) / U
    ((U + 1) * p6893 ((W - 1) / (U + 1)) - (U - 1) * p6893 ((W - 1) / (U - 1))) * (H6893 a b c / 1048576) =
      Q6893 a b c / 26214400000 := by
  dsimp only
  set a : ℝ := (W - 2) / U
  set b : ℝ := 4 / U
  set c : ℝ := (U - W - 2) / U
  have habc : a + b + c = 1 := by simp only [a, b, c]; field_simp [hU]; ring
  have hb_ne : b ≠ 0 := by simp only [b]; exact div_ne_zero (by norm_num) hU
  have hH_val : H6893 a b c / 1048576 = ((U + 1) * (U - 1) / U ^ 2) ^ 5 := by
    unfold H6893; rw [habc]; simp only [b]; field_simp [hU]; ring
  rw [hH_val, p6893_mul_eq hUp, p6893_mul_eq hUm, frac_sub_pow5 hUp hUm]
  have hup : 4 * a + 5 * b + 4 * c = b * (U + 1) := by simp only [a, b, c]; field_simp [hU]; ring
  have hum : 4 * a + 3 * b + 4 * c = b * (U - 1) := by simp only [a, b, c]; field_simp [hU]; ring
  have hw1 : 4 * a + b = b * (W - 1) := by simp only [a, b]; field_simp [hU]; ring
  have hhom := dm_hom_identity a b c
  rw [hup, hum, hw1, poly6_scale, poly6_scale] at hhom
  have hnum_eq : (U - 1) ^ 5 * poly6 (U + 1) (W - 1) - (U + 1) ^ 5 * poly6 (U - 1) (W - 1) =
      4 * Q6893 a b c / b ^ 10 := by
    have hb10 : b ^ 10 ≠ 0 := pow_ne_zero 10 hb_ne
    have hfac : b * (b ^ 10 * ((U - 1) ^ 5 * poly6 (U + 1) (W - 1) - (U + 1) ^ 5 * poly6 (U - 1) (W - 1))) =
        b * (4 * Q6893 a b c) := by linarith [hhom, show (b * (U - 1)) ^ 5 * (b ^ 6 * poly6 (U + 1) (W - 1)) -
      (b * (U + 1)) ^ 5 * (b ^ 6 * poly6 (U - 1) (W - 1)) =
      b * (b ^ 10 * ((U - 1) ^ 5 * poly6 (U + 1) (W - 1) - (U + 1) ^ 5 * poly6 (U - 1) (W - 1))) by ring]
    have hmul := mul_left_cancel₀ hb_ne hfac
    exact eq_div_of_mul_eq hb10 (by linarith only [hmul])
  rw [hnum_eq]
  have hb10_U : b ^ 10 = 1048576 / U ^ 10 := by simp only [b]; field_simp [hU]; norm_num
  rw [hb10_U]; field_simp [hU, hUp, hUm]; ring

/-- Slice-by-slice degree-16 positivity of the cleared Region-1 Schur residual on the unit simplex
    `a, b, c ≥ 0`: EVERY ONE of the 153 homogeneous monomial coefficients is strictly positive! -/
private lemma R6893_slice_16 {b c : ℝ} (_hb : 0 ≤ b) (_hc : 0 ≤ c) :
    0 ≤ 8 * (Ps5 b c * Qs10 b c) := by
  have hid : 8 * (Ps5 b c * Qs10 b c) =
      50867713605632 := by
    unfold Ps5 Qs10; ring
  rw [hid]; positivity

private lemma R6893_slice_15 {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ 8 * (Ps4 b c * Qs10 b c + Ps5 b c * Qs9 b c) + (7 * b + 8 * c) * (Ps5 b c * Qs10 b c) - (2 * c + b) * (25000 * (Ps5 b c * Hs10 b c) + 1600000 * (Ss5 b c * Qs10 b c)) := by
  have hid : 8 * (Ps4 b c * Qs10 b c + Ps5 b c * Qs9 b c) + (7 * b + 8 * c) * (Ps5 b c * Qs10 b c) - (2 * c + b) * (25000 * (Ps5 b c * Hs10 b c) + 1600000 * (Ss5 b c * Qs10 b c)) =
      14708505105661952 * b + 74298639253504 * c := by
    unfold Hs10 Ps4 Ps5 Qs10 Qs9 Ss5; ring
  rw [hid]; positivity

private lemma R6893_slice_14 {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ 8 * (Ps3 b c * Qs10 b c + Ps4 b c * Qs9 b c + Ps5 b c * Qs8 b c) + (7 * b + 8 * c) * (Ps4 b c * Qs10 b c + Ps5 b c * Qs9 b c) - (2 * c + b) * (25000 * (Ps4 b c * Hs10 b c + Ps5 b c * Hs9 b c) + 1600000 * (Ss4 b c * Qs10 b c + Ss5 b c * Qs9 b c)) := by
  have hid : 8 * (Ps3 b c * Qs10 b c + Ps4 b c * Qs9 b c + Ps5 b c * Qs8 b c) + (7 * b + 8 * c) * (Ps4 b c * Qs10 b c + Ps5 b c * Qs9 b c) - (2 * c + b) * (25000 * (Ps4 b c * Hs10 b c + Ps5 b c * Hs9 b c) + 1600000 * (Ss4 b c * Qs10 b c + Ss5 b c * Qs9 b c)) =
      212843411579863040 * b ^ 2 + 210783001179586560 * b * c + 600075650727936 * c ^ 2 := by
    unfold Hs10 Hs9 Ps3 Ps4 Ps5 Qs10 Qs8 Qs9 Ss4 Ss5; ring
  rw [hid]; positivity

private lemma R6893_slice_13 {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ 8 * (Ps2 b c * Qs10 b c + Ps3 b c * Qs9 b c + Ps4 b c * Qs8 b c + Ps5 b c * Qs7 b c) + (7 * b + 8 * c) * (Ps3 b c * Qs10 b c + Ps4 b c * Qs9 b c + Ps5 b c * Qs8 b c) - (2 * c + b) * (25000 * (Ps3 b c * Hs10 b c + Ps4 b c * Hs9 b c + Ps5 b c * Hs8 b c) + 1600000 * (Ss3 b c * Qs10 b c + Ss4 b c * Qs9 b c + Ss5 b c * Qs8 b c)) := by
  have hid : 8 * (Ps2 b c * Qs10 b c + Ps3 b c * Qs9 b c + Ps4 b c * Qs8 b c + Ps5 b c * Qs7 b c) + (7 * b + 8 * c) * (Ps3 b c * Qs10 b c + Ps4 b c * Qs9 b c + Ps5 b c * Qs8 b c) - (2 * c + b) * (25000 * (Ps3 b c * Hs10 b c + Ps4 b c * Hs9 b c + Ps5 b c * Hs8 b c) + 1600000 * (Ss3 b c * Qs10 b c + Ss4 b c * Qs9 b c + Ss5 b c * Qs8 b c)) =
      1452463172159012864 * b ^ 3 + 2890496663862902784 * b ^ 2 * c + 1444302143405162496 * b * c ^ 2 + 10235048800288768 * c ^ 3 := by
    unfold Hs10 Hs8 Hs9 Ps2 Ps3 Ps4 Ps5 Qs10 Qs7 Qs8 Qs9 Ss3 Ss4 Ss5; ring
  rw [hid]; positivity

private lemma R6893_slice_12 {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ 8 * (Ps1 b c * Qs10 b c + Ps2 b c * Qs9 b c + Ps3 b c * Qs8 b c + Ps4 b c * Qs7 b c + Ps5 b c * Qs6 b c) + (7 * b + 8 * c) * (Ps2 b c * Qs10 b c + Ps3 b c * Qs9 b c + Ps4 b c * Qs8 b c + Ps5 b c * Qs7 b c) - (2 * c + b) * (25000 * (Ps2 b c * Hs10 b c + Ps3 b c * Hs9 b c + Ps4 b c * Hs8 b c + Ps5 b c * Hs7 b c) + 1600000 * (Ss2 b c * Qs10 b c + Ss3 b c * Qs9 b c + Ss4 b c * Qs8 b c + Ss5 b c * Qs7 b c)) := by
  have hid : 8 * (Ps1 b c * Qs10 b c + Ps2 b c * Qs9 b c + Ps3 b c * Qs8 b c + Ps4 b c * Qs7 b c + Ps5 b c * Qs6 b c) + (7 * b + 8 * c) * (Ps2 b c * Qs10 b c + Ps3 b c * Qs9 b c + Ps4 b c * Qs8 b c + Ps5 b c * Qs7 b c) - (2 * c + b) * (25000 * (Ps2 b c * Hs10 b c + Ps3 b c * Hs9 b c + Ps4 b c * Hs8 b c + Ps5 b c * Hs7 b c) + 1600000 * (Ss2 b c * Qs10 b c + Ss3 b c * Qs9 b c + Ss4 b c * Qs8 b c + Ss5 b c * Qs7 b c)) =
      6125444949535096832 * b ^ 4 + 18336324706604417024 * b ^ 3 * c + 18290527324812083200 * b ^ 2 * c ^ 2 + 6127424435164020736 * b * c ^ 3 + 47275519326027776 * c ^ 4 := by
    unfold Hs10 Hs7 Hs8 Hs9 Ps1 Ps2 Ps3 Ps4 Ps5 Qs10 Qs6 Qs7 Qs8 Qs9 Ss2 Ss3 Ss4 Ss5; ring
  rw [hid]; positivity

private lemma R6893_slice_11 {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ 8 * (Ps0 b c * Qs10 b c + Ps1 b c * Qs9 b c + Ps2 b c * Qs8 b c + Ps3 b c * Qs7 b c + Ps4 b c * Qs6 b c + Ps5 b c * Qs5 b c) + (7 * b + 8 * c) * (Ps1 b c * Qs10 b c + Ps2 b c * Qs9 b c + Ps3 b c * Qs8 b c + Ps4 b c * Qs7 b c + Ps5 b c * Qs6 b c) - (2 * c + b) * (25000 * (Ps1 b c * Hs10 b c + Ps2 b c * Hs9 b c + Ps3 b c * Hs8 b c + Ps4 b c * Hs7 b c + Ps5 b c * Hs6 b c) + 1600000 * (Ss1 b c * Qs10 b c + Ss2 b c * Qs9 b c + Ss3 b c * Qs8 b c + Ss4 b c * Qs7 b c + Ss5 b c * Qs6 b c)) := by
  have hid : 8 * (Ps0 b c * Qs10 b c + Ps1 b c * Qs9 b c + Ps2 b c * Qs8 b c + Ps3 b c * Qs7 b c + Ps4 b c * Qs6 b c + Ps5 b c * Qs5 b c) + (7 * b + 8 * c) * (Ps1 b c * Qs10 b c + Ps2 b c * Qs9 b c + Ps3 b c * Qs8 b c + Ps4 b c * Qs7 b c + Ps5 b c * Qs6 b c) - (2 * c + b) * (25000 * (Ps1 b c * Hs10 b c + Ps2 b c * Hs9 b c + Ps3 b c * Hs8 b c + Ps4 b c * Hs7 b c + Ps5 b c * Hs6 b c) + 1600000 * (Ss1 b c * Qs10 b c + Ss2 b c * Qs9 b c + Ss3 b c * Qs8 b c + Ss4 b c * Qs7 b c + Ss5 b c * Qs6 b c)) =
      17831385256290418688 * b ^ 5 + 71332008421811552256 * b ^ 4 * c + 106780490127831465984 * b ^ 3 * c ^ 2 + 70991219019395104768 * b ^ 2 * c ^ 3 + 17809496546438283264 * b * c ^ 4 + 97801161200893952 * c ^ 5 := by
    unfold Hs10 Hs6 Hs7 Hs8 Hs9 Ps0 Ps1 Ps2 Ps3 Ps4 Ps5 Qs10 Qs5 Qs6 Qs7 Qs8 Qs9 Ss1 Ss2 Ss3 Ss4 Ss5; ring
  rw [hid]; positivity

private lemma R6893_slice_10 {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ 8 * (Ps0 b c * Qs9 b c + Ps1 b c * Qs8 b c + Ps2 b c * Qs7 b c + Ps3 b c * Qs6 b c + Ps4 b c * Qs5 b c + Ps5 b c * Qs4 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs10 b c + Ps1 b c * Qs9 b c + Ps2 b c * Qs8 b c + Ps3 b c * Qs7 b c + Ps4 b c * Qs6 b c + Ps5 b c * Qs5 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs10 b c + Ps1 b c * Hs9 b c + Ps2 b c * Hs8 b c + Ps3 b c * Hs7 b c + Ps4 b c * Hs6 b c + Ps5 b c * Hs5 b c) + 1600000 * (Ss0 b c * Qs10 b c + Ss1 b c * Qs9 b c + Ss2 b c * Qs8 b c + Ss3 b c * Qs7 b c + Ss4 b c * Qs6 b c + Ss5 b c * Qs5 b c)) := by
  have hid : 8 * (Ps0 b c * Qs9 b c + Ps1 b c * Qs8 b c + Ps2 b c * Qs7 b c + Ps3 b c * Qs6 b c + Ps4 b c * Qs5 b c + Ps5 b c * Qs4 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs10 b c + Ps1 b c * Qs9 b c + Ps2 b c * Qs8 b c + Ps3 b c * Qs7 b c + Ps4 b c * Qs6 b c + Ps5 b c * Qs5 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs10 b c + Ps1 b c * Hs9 b c + Ps2 b c * Hs8 b c + Ps3 b c * Hs7 b c + Ps4 b c * Hs6 b c + Ps5 b c * Hs5 b c) + 1600000 * (Ss0 b c * Qs10 b c + Ss1 b c * Qs9 b c + Ss2 b c * Qs8 b c + Ss3 b c * Qs7 b c + Ss4 b c * Qs6 b c + Ss5 b c * Qs5 b c)) =
      37971990735189835776 * b ^ 6 + 190320030520162648064 * b ^ 5 * c + 380445122277452808192 * b ^ 4 * c ^ 2 + 379225748399057797120 * b ^ 3 * c ^ 3 + 188630303174746439680 * b ^ 2 * c ^ 4 + 37590988950043885568 * b * c ^ 5 + 89297998504263680 * c ^ 6 := by
    unfold Hs10 Hs5 Hs6 Hs7 Hs8 Hs9 Ps0 Ps1 Ps2 Ps3 Ps4 Ps5 Qs10 Qs4 Qs5 Qs6 Qs7 Qs8 Qs9 Ss0 Ss1 Ss2 Ss3 Ss4 Ss5; ring
  rw [hid]; positivity

private lemma R6893_slice_9 {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ 8 * (Ps0 b c * Qs8 b c + Ps1 b c * Qs7 b c + Ps2 b c * Qs6 b c + Ps3 b c * Qs5 b c + Ps4 b c * Qs4 b c + Ps5 b c * Qs3 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs9 b c + Ps1 b c * Qs8 b c + Ps2 b c * Qs7 b c + Ps3 b c * Qs6 b c + Ps4 b c * Qs5 b c + Ps5 b c * Qs4 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs9 b c + Ps1 b c * Hs8 b c + Ps2 b c * Hs7 b c + Ps3 b c * Hs6 b c + Ps4 b c * Hs5 b c + Ps5 b c * Hs4 b c) + 1600000 * (Ss0 b c * Qs9 b c + Ss1 b c * Qs8 b c + Ss2 b c * Qs7 b c + Ss3 b c * Qs6 b c + Ss4 b c * Qs5 b c + Ss5 b c * Qs4 b c)) := by
  have hid : 8 * (Ps0 b c * Qs8 b c + Ps1 b c * Qs7 b c + Ps2 b c * Qs6 b c + Ps3 b c * Qs5 b c + Ps4 b c * Qs4 b c + Ps5 b c * Qs3 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs9 b c + Ps1 b c * Qs8 b c + Ps2 b c * Qs7 b c + Ps3 b c * Qs6 b c + Ps4 b c * Qs5 b c + Ps5 b c * Qs4 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs9 b c + Ps1 b c * Hs8 b c + Ps2 b c * Hs7 b c + Ps3 b c * Hs6 b c + Ps4 b c * Hs5 b c + Ps5 b c * Hs4 b c) + 1600000 * (Ss0 b c * Qs9 b c + Ss1 b c * Qs8 b c + Ss2 b c * Qs7 b c + Ss3 b c * Qs6 b c + Ss4 b c * Qs5 b c + Ss5 b c * Qs4 b c)) =
      61160927266386362368 * b ^ 7 + 368814750418597707776 * b ^ 6 * c + 923665561770652860416 * b ^ 5 * c ^ 2 + 1229709150908597665792 * b ^ 4 * c ^ 3 + 917908279462684786688 * b ^ 3 * c ^ 4 + 364257301523649789952 * b ^ 2 * c ^ 5 + 60059887453469671424 * b * c ^ 6 + 13480921478987776 * c ^ 7 := by
    unfold Hs4 Hs5 Hs6 Hs7 Hs8 Hs9 Ps0 Ps1 Ps2 Ps3 Ps4 Ps5 Qs3 Qs4 Qs5 Qs6 Qs7 Qs8 Qs9 Ss0 Ss1 Ss2 Ss3 Ss4 Ss5; ring
  rw [hid]; positivity

private lemma R6893_slice_8 {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ 8 * (Ps0 b c * Qs7 b c + Ps1 b c * Qs6 b c + Ps2 b c * Qs5 b c + Ps3 b c * Qs4 b c + Ps4 b c * Qs3 b c + Ps5 b c * Qs2 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs8 b c + Ps1 b c * Qs7 b c + Ps2 b c * Qs6 b c + Ps3 b c * Qs5 b c + Ps4 b c * Qs4 b c + Ps5 b c * Qs3 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs8 b c + Ps1 b c * Hs7 b c + Ps2 b c * Hs6 b c + Ps3 b c * Hs5 b c + Ps4 b c * Hs4 b c + Ps5 b c * Hs3 b c) + 1600000 * (Ss0 b c * Qs8 b c + Ss1 b c * Qs7 b c + Ss2 b c * Qs6 b c + Ss3 b c * Qs5 b c + Ss4 b c * Qs4 b c + Ss5 b c * Qs3 b c)) := by
  have hid : 8 * (Ps0 b c * Qs7 b c + Ps1 b c * Qs6 b c + Ps2 b c * Qs5 b c + Ps3 b c * Qs4 b c + Ps4 b c * Qs3 b c + Ps5 b c * Qs2 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs8 b c + Ps1 b c * Qs7 b c + Ps2 b c * Qs6 b c + Ps3 b c * Qs5 b c + Ps4 b c * Qs4 b c + Ps5 b c * Qs3 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs8 b c + Ps1 b c * Hs7 b c + Ps2 b c * Hs6 b c + Ps3 b c * Hs5 b c + Ps4 b c * Hs4 b c + Ps5 b c * Hs3 b c) + 1600000 * (Ss0 b c * Qs8 b c + Ss1 b c * Qs7 b c + Ss2 b c * Qs6 b c + Ss3 b c * Qs5 b c + Ss4 b c * Qs4 b c + Ss5 b c * Qs3 b c)) =
      75937618025953816576 * b ^ 8 + 535812171036617588736 * b ^ 7 * c + 1614873879652304027648 * b ^ 6 * c ^ 2 + 2694867573354457202688 * b ^ 5 * c ^ 3 + 2689276914768295755776 * b ^ 4 * c ^ 4 + 1604904508657071292416 * b ^ 3 * c ^ 5 + 530418080529267032064 * b ^ 2 * c ^ 6 + 74951760745976561664 * b * c ^ 7 + 29531058303139840 * c ^ 8 := by
    unfold Hs3 Hs4 Hs5 Hs6 Hs7 Hs8 Ps0 Ps1 Ps2 Ps3 Ps4 Ps5 Qs2 Qs3 Qs4 Qs5 Qs6 Qs7 Qs8 Ss0 Ss1 Ss2 Ss3 Ss4 Ss5; ring
  rw [hid]; positivity

private lemma R6893_slice_7 {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ 8 * (Ps0 b c * Qs6 b c + Ps1 b c * Qs5 b c + Ps2 b c * Qs4 b c + Ps3 b c * Qs3 b c + Ps4 b c * Qs2 b c + Ps5 b c * Qs1 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs7 b c + Ps1 b c * Qs6 b c + Ps2 b c * Qs5 b c + Ps3 b c * Qs4 b c + Ps4 b c * Qs3 b c + Ps5 b c * Qs2 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs7 b c + Ps1 b c * Hs6 b c + Ps2 b c * Hs5 b c + Ps3 b c * Hs4 b c + Ps4 b c * Hs3 b c + Ps5 b c * Hs2 b c) + 1600000 * (Ss0 b c * Qs7 b c + Ss1 b c * Qs6 b c + Ss2 b c * Qs5 b c + Ss3 b c * Qs4 b c + Ss4 b c * Qs3 b c + Ss5 b c * Qs2 b c)) := by
  have hid : 8 * (Ps0 b c * Qs6 b c + Ps1 b c * Qs5 b c + Ps2 b c * Qs4 b c + Ps3 b c * Qs3 b c + Ps4 b c * Qs2 b c + Ps5 b c * Qs1 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs7 b c + Ps1 b c * Qs6 b c + Ps2 b c * Qs5 b c + Ps3 b c * Qs4 b c + Ps4 b c * Qs3 b c + Ps5 b c * Qs2 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs7 b c + Ps1 b c * Hs6 b c + Ps2 b c * Hs5 b c + Ps3 b c * Hs4 b c + Ps4 b c * Hs3 b c + Ps5 b c * Hs2 b c) + 1600000 * (Ss0 b c * Qs7 b c + Ss1 b c * Qs6 b c + Ss2 b c * Qs5 b c + Ss3 b c * Qs4 b c + Ss4 b c * Qs3 b c + Ss5 b c * Qs2 b c)) =
      73326466796577424896 * b ^ 9 + 593213260585742098432 * b ^ 8 * c + 2092669142522752892928 * b ^ 7 * c ^ 2 + 4204680959208452587520 * b ^ 6 * c ^ 3 + 5263402953371651604480 * b ^ 5 * c ^ 4 + 4204249586685755523072 * b ^ 4 * c ^ 5 + 2093675424071989329920 * b ^ 3 * c ^ 6 + 595178813353032155136 * b ^ 2 * c ^ 7 + 74484656800656261120 * b * c ^ 8 + 236022140707536896 * c ^ 9 := by
    unfold Hs2 Hs3 Hs4 Hs5 Hs6 Hs7 Ps0 Ps1 Ps2 Ps3 Ps4 Ps5 Qs1 Qs2 Qs3 Qs4 Qs5 Qs6 Qs7 Ss0 Ss1 Ss2 Ss3 Ss4 Ss5; ring
  rw [hid]; positivity

private lemma R6893_slice_6 {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ 8 * (Ps0 b c * Qs5 b c + Ps1 b c * Qs4 b c + Ps2 b c * Qs3 b c + Ps3 b c * Qs2 b c + Ps4 b c * Qs1 b c + Ps5 b c * Qs0 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs6 b c + Ps1 b c * Qs5 b c + Ps2 b c * Qs4 b c + Ps3 b c * Qs3 b c + Ps4 b c * Qs2 b c + Ps5 b c * Qs1 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs6 b c + Ps1 b c * Hs5 b c + Ps2 b c * Hs4 b c + Ps3 b c * Hs3 b c + Ps4 b c * Hs2 b c + Ps5 b c * Hs1 b c) + 1600000 * (Ss0 b c * Qs6 b c + Ss1 b c * Qs5 b c + Ss2 b c * Qs4 b c + Ss3 b c * Qs3 b c + Ss4 b c * Qs2 b c + Ss5 b c * Qs1 b c)) := by
  have hid : 8 * (Ps0 b c * Qs5 b c + Ps1 b c * Qs4 b c + Ps2 b c * Qs3 b c + Ps3 b c * Qs2 b c + Ps4 b c * Qs1 b c + Ps5 b c * Qs0 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs6 b c + Ps1 b c * Qs5 b c + Ps2 b c * Qs4 b c + Ps3 b c * Qs3 b c + Ps4 b c * Qs2 b c + Ps5 b c * Qs1 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs6 b c + Ps1 b c * Hs5 b c + Ps2 b c * Hs4 b c + Ps3 b c * Hs3 b c + Ps4 b c * Hs2 b c + Ps5 b c * Hs1 b c) + 1600000 * (Ss0 b c * Qs6 b c + Ss1 b c * Qs5 b c + Ss2 b c * Qs4 b c + Ss3 b c * Qs3 b c + Ss4 b c * Qs2 b c + Ss5 b c * Qs1 b c)) =
      55087436193176528384 * b ^ 10 + 503093908636118650368 * b ^ 9 * c + 2035421911185940160512 * b ^ 8 * c ^ 2 + 4788560263992127422464 * b ^ 7 * c ^ 3 + 7220445663927015899136 * b ^ 6 * c ^ 4 + 7238488698114829647872 * b ^ 5 * c ^ 5 + 4827280897887029428224 * b ^ 4 * c ^ 6 + 2067775303568576217088 * b ^ 3 * c ^ 7 + 518240949262482407424 * b ^ 2 * c ^ 8 + 58992686573409009664 * b * c ^ 9 + 434001950309089280 * c ^ 10 := by
    unfold Hs1 Hs2 Hs3 Hs4 Hs5 Hs6 Ps0 Ps1 Ps2 Ps3 Ps4 Ps5 Qs0 Qs1 Qs2 Qs3 Qs4 Qs5 Qs6 Ss0 Ss1 Ss2 Ss3 Ss4 Ss5; ring
  rw [hid]; positivity

private lemma R6893_slice_5 {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ 8 * (Ps0 b c * Qs4 b c + Ps1 b c * Qs3 b c + Ps2 b c * Qs2 b c + Ps3 b c * Qs1 b c + Ps4 b c * Qs0 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs5 b c + Ps1 b c * Qs4 b c + Ps2 b c * Qs3 b c + Ps3 b c * Qs2 b c + Ps4 b c * Qs1 b c + Ps5 b c * Qs0 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs5 b c + Ps1 b c * Hs4 b c + Ps2 b c * Hs3 b c + Ps3 b c * Hs2 b c + Ps4 b c * Hs1 b c + Ps5 b c * Hs0 b c) + 1600000 * (Ss0 b c * Qs5 b c + Ss1 b c * Qs4 b c + Ss2 b c * Qs3 b c + Ss3 b c * Qs2 b c + Ss4 b c * Qs1 b c + Ss5 b c * Qs0 b c)) := by
  have hid : 8 * (Ps0 b c * Qs4 b c + Ps1 b c * Qs3 b c + Ps2 b c * Qs2 b c + Ps3 b c * Qs1 b c + Ps4 b c * Qs0 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs5 b c + Ps1 b c * Qs4 b c + Ps2 b c * Qs3 b c + Ps3 b c * Qs2 b c + Ps4 b c * Qs1 b c + Ps5 b c * Qs0 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs5 b c + Ps1 b c * Hs4 b c + Ps2 b c * Hs3 b c + Ps3 b c * Hs2 b c + Ps4 b c * Hs1 b c + Ps5 b c * Hs0 b c) + 1600000 * (Ss0 b c * Qs5 b c + Ss1 b c * Qs4 b c + Ss2 b c * Qs3 b c + Ss3 b c * Qs2 b c + Ss4 b c * Qs1 b c + Ss5 b c * Qs0 b c)) =
      31937526754079311328 * b ^ 11 + 325231317603784976384 * b ^ 10 * c + 1485627336981517413888 * b ^ 9 * c ^ 2 + 4009043832526314811392 * b ^ 8 * c ^ 3 + 7078948430750596485120 * b ^ 7 * c ^ 4 + 8548429201295909158912 * b ^ 6 * c ^ 5 + 7153191198798307393536 * b ^ 5 * c ^ 6 + 4099502085151832145920 * b ^ 4 * c ^ 7 + 1543310415364702076928 * b ^ 3 * c ^ 8 + 346821211972981227520 * b ^ 2 * c ^ 9 + 36404722831129051136 * b * c ^ 10 + 391982849391067136 * c ^ 11 := by
    unfold Hs0 Hs1 Hs2 Hs3 Hs4 Hs5 Ps0 Ps1 Ps2 Ps3 Ps4 Ps5 Qs0 Qs1 Qs2 Qs3 Qs4 Qs5 Ss0 Ss1 Ss2 Ss3 Ss4 Ss5; ring
  rw [hid]; positivity

private lemma R6893_slice_4 {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ 8 * (Ps0 b c * Qs3 b c + Ps1 b c * Qs2 b c + Ps2 b c * Qs1 b c + Ps3 b c * Qs0 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs4 b c + Ps1 b c * Qs3 b c + Ps2 b c * Qs2 b c + Ps3 b c * Qs1 b c + Ps4 b c * Qs0 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs4 b c + Ps1 b c * Hs3 b c + Ps2 b c * Hs2 b c + Ps3 b c * Hs1 b c + Ps4 b c * Hs0 b c) + 1600000 * (Ss0 b c * Qs4 b c + Ss1 b c * Qs3 b c + Ss2 b c * Qs2 b c + Ss3 b c * Qs1 b c + Ss4 b c * Qs0 b c)) := by
  have hid : 8 * (Ps0 b c * Qs3 b c + Ps1 b c * Qs2 b c + Ps2 b c * Qs1 b c + Ps3 b c * Qs0 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs4 b c + Ps1 b c * Qs3 b c + Ps2 b c * Qs2 b c + Ps3 b c * Qs1 b c + Ps4 b c * Qs0 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs4 b c + Ps1 b c * Hs3 b c + Ps2 b c * Hs2 b c + Ps3 b c * Hs1 b c + Ps4 b c * Hs0 b c) + 1600000 * (Ss0 b c * Qs4 b c + Ss1 b c * Qs3 b c + Ss2 b c * Qs2 b c + Ss3 b c * Qs1 b c + Ss4 b c * Qs0 b c)) =
      14029308828453910336 * b ^ 12 + 157706883579325423328 * b ^ 11 * c + 803264054353101202432 * b ^ 10 * c ^ 2 + 2447207641490099570176 * b ^ 9 * c ^ 3 + 4955678014334929006592 * b ^ 8 * c ^ 4 + 7005418264116391530496 * b ^ 7 * c ^ 5 + 7056404525376731381760 * b ^ 6 * c ^ 6 + 5067629510631757709312 * b ^ 5 * c ^ 7 + 2545733804601241501696 * b ^ 4 * c ^ 8 + 854116897816133500928 * b ^ 3 * c ^ 9 + 173511089441338294272 * b ^ 2 * c ^ 10 + 16730325209080397824 * b * c ^ 11 + 188725955877928960 * c ^ 12 := by
    unfold Hs0 Hs1 Hs2 Hs3 Hs4 Ps0 Ps1 Ps2 Ps3 Ps4 Qs0 Qs1 Qs2 Qs3 Qs4 Ss0 Ss1 Ss2 Ss3 Ss4; ring
  rw [hid]; positivity

private lemma R6893_slice_3 {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ 8 * (Ps0 b c * Qs2 b c + Ps1 b c * Qs1 b c + Ps2 b c * Qs0 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs3 b c + Ps1 b c * Qs2 b c + Ps2 b c * Qs1 b c + Ps3 b c * Qs0 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs3 b c + Ps1 b c * Hs2 b c + Ps2 b c * Hs1 b c + Ps3 b c * Hs0 b c) + 1600000 * (Ss0 b c * Qs3 b c + Ss1 b c * Qs2 b c + Ss2 b c * Qs1 b c + Ss3 b c * Qs0 b c)) := by
  have hid : 8 * (Ps0 b c * Qs2 b c + Ps1 b c * Qs1 b c + Ps2 b c * Qs0 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs3 b c + Ps1 b c * Qs2 b c + Ps2 b c * Qs1 b c + Ps3 b c * Qs0 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs3 b c + Ps1 b c * Hs2 b c + Ps2 b c * Hs1 b c + Ps3 b c * Hs0 b c) + 1600000 * (Ss0 b c * Qs3 b c + Ss1 b c * Qs2 b c + Ss2 b c * Qs1 b c + Ss3 b c * Qs0 b c)) =
      4517931664625809104 * b ^ 13 + 55593948543984746208 * b ^ 12 * c + 312529324652902609920 * b ^ 11 * c ^ 2 + 1061419823140575465472 * b ^ 10 * c ^ 3 + 2425706131222779051520 * b ^ 9 * c ^ 4 + 3930306160440669523968 * b ^ 8 * c ^ 5 + 4630350152535398383616 * b ^ 7 * c ^ 6 + 3997544870562840838144 * b ^ 6 * c ^ 7 + 2511165717077792063488 * b ^ 5 * c ^ 8 + 1120282977766633111552 * b ^ 4 * c ^ 9 + 337527194626190999552 * b ^ 3 * c ^ 10 + 61988144785160929280 * b ^ 2 * c ^ 11 + 5380220824928124928 * b * c ^ 12 + 40747364591337472 * c ^ 13 := by
    unfold Hs0 Hs1 Hs2 Hs3 Ps0 Ps1 Ps2 Ps3 Qs0 Qs1 Qs2 Qs3 Ss0 Ss1 Ss2 Ss3; ring
  rw [hid]; positivity

private lemma R6893_slice_2 {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ 8 * (Ps0 b c * Qs1 b c + Ps1 b c * Qs0 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs2 b c + Ps1 b c * Qs1 b c + Ps2 b c * Qs0 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs2 b c + Ps1 b c * Hs1 b c + Ps2 b c * Hs0 b c) + 1600000 * (Ss0 b c * Qs2 b c + Ss1 b c * Qs1 b c + Ss2 b c * Qs0 b c)) := by
  have hid : 8 * (Ps0 b c * Qs1 b c + Ps1 b c * Qs0 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs2 b c + Ps1 b c * Qs1 b c + Ps2 b c * Qs0 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs2 b c + Ps1 b c * Hs1 b c + Ps2 b c * Hs0 b c) + 1600000 * (Ss0 b c * Qs2 b c + Ss1 b c * Qs1 b c + Ss2 b c * Qs0 b c)) =
      1006450526025149436 * b ^ 14 + 13460719029465725296 * b ^ 13 * c + 82814659881644795456 * b ^ 12 * c ^ 2 + 310333015524994143232 * b ^ 11 * c ^ 3 + 790292903299425252096 * b ^ 10 * c ^ 4 + 1444320016750254422528 * b ^ 9 * c ^ 5 + 1948958783264943456256 * b ^ 8 * c ^ 6 + 1966159476399817326592 * b ^ 7 * c ^ 7 + 1482972773231064678400 * b ^ 6 * c ^ 8 + 825994982188821053440 * b ^ 5 * c ^ 9 + 330258177142779543552 * b ^ 4 * c ^ 10 + 89775490519705583616 * b ^ 3 * c ^ 11 + 14876048038702350336 * b ^ 2 * c ^ 12 + 1136582877463445504 * b * c ^ 13 + 487904929382400 * c ^ 14 := by
    unfold Hs0 Hs1 Hs2 Ps0 Ps1 Ps2 Qs0 Qs1 Qs2 Ss0 Ss1 Ss2; ring
  rw [hid]; positivity

private lemma R6893_slice_1 {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ 8 * (Ps0 b c * Qs0 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs1 b c + Ps1 b c * Qs0 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs1 b c + Ps1 b c * Hs0 b c) + 1600000 * (Ss0 b c * Qs1 b c + Ss1 b c * Qs0 b c)) := by
  have hid : 8 * (Ps0 b c * Qs0 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs1 b c + Ps1 b c * Qs0 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs1 b c + Ps1 b c * Hs0 b c) + 1600000 * (Ss0 b c * Qs1 b c + Ss1 b c * Qs0 b c)) =
      138637919596336340 * b ^ 15 + 2003280917483320912 * b ^ 14 * c + 13393942322002813968 * b ^ 13 * c ^ 2 + 54921184380613499936 * b ^ 12 * c ^ 3 + 154297804707748001888 * b ^ 11 * c ^ 4 + 314188365819052710912 * b ^ 10 * c ^ 5 + 478180547481713694208 * b ^ 9 * c ^ 6 + 552586503488655605760 * b ^ 8 * c ^ 7 + 487218836303426244608 * b ^ 7 * c ^ 8 + 326165527852220317696 * b ^ 6 * c ^ 9 + 163188210401625505792 * b ^ 5 * c ^ 10 + 59168928810010673152 * b ^ 4 * c ^ 11 + 14696286427418722304 * b ^ 3 * c ^ 12 + 2238193811090046976 * b ^ 2 * c ^ 13 + 157737970512691200 * b * c ^ 14 + 18454937600000 * c ^ 15 := by
    unfold Hs0 Hs1 Ps0 Ps1 Qs0 Qs1 Ss0 Ss1; ring
  rw [hid]; positivity

private lemma R6893_slice_0 {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ (7 * b + 8 * c) * (Ps0 b c * Qs0 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs0 b c) + 1600000 * (Ss0 b c * Qs0 b c)) := by
  have hid : (7 * b + 8 * c) * (Ps0 b c * Qs0 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs0 b c) + 1600000 * (Ss0 b c * Qs0 b c)) =
      8903789427732073 * b ^ 16 + 138317023324939368 * b ^ 15 * c + 999346280897375024 * b ^ 14 * c ^ 2 + 4454731939212449936 * b ^ 13 * c ^ 3 + 13702008306681023984 * b ^ 12 * c ^ 4 + 30806027516593768352 * b ^ 11 * c ^ 5 + 52305826964346093312 * b ^ 10 * c ^ 6 + 68309180161718532608 * b ^ 9 * c ^ 7 + 69202242543176042496 * b ^ 8 * c ^ 8 + 54413920019928674304 * b ^ 7 * c ^ 9 + 32969438921090236416 * b ^ 6 * c ^ 10 + 15144436249360596992 * b ^ 5 * c ^ 11 + 5124376118306537472 * b ^ 4 * c ^ 12 + 1216279585827586048 * b ^ 3 * c ^ 13 + 185539946243686400 * b ^ 2 * c ^ 14 + 15181283328000000 * b * c ^ 15 + 390909132800000 * c ^ 16 := by
    unfold Hs0 Ps0 Qs0 Ss0; ring
  rw [hid]; positivity

private lemma region1_R6893_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ (8 * a + 7 * b + 8 * c) * P6893 a b c * Q6893 a b c -
        (2 * c + b) * (25000 * P6893 a b c * H6893 a b c + 1600000 * (a + b + c) ^ 5 * Q6893 a b c) := by
  rw [P6893_slices, S5_slices, H6893_slices, Q6893_slices]
  have hcol : (8 * a + 7 * b + 8 * c) *
      (Ps5 b c * a ^ 5 + Ps4 b c * a ^ 4 + Ps3 b c * a ^ 3 + Ps2 b c * a ^ 2 + Ps1 b c * a ^ 1 + Ps0 b c) *
      (Qs10 b c * a ^ 10 + Qs9 b c * a ^ 9 + Qs8 b c * a ^ 8 + Qs7 b c * a ^ 7 + Qs6 b c * a ^ 6 + Qs5 b c * a ^ 5 + Qs4 b c * a ^ 4 + Qs3 b c * a ^ 3 + Qs2 b c * a ^ 2 + Qs1 b c * a ^ 1 + Qs0 b c) -
      (2 * c + b) * (25000 *
        (Ps5 b c * a ^ 5 + Ps4 b c * a ^ 4 + Ps3 b c * a ^ 3 + Ps2 b c * a ^ 2 + Ps1 b c * a ^ 1 + Ps0 b c) *
        (Hs10 b c * a ^ 10 + Hs9 b c * a ^ 9 + Hs8 b c * a ^ 8 + Hs7 b c * a ^ 7 + Hs6 b c * a ^ 6 + Hs5 b c * a ^ 5 + Hs4 b c * a ^ 4 + Hs3 b c * a ^ 3 + Hs2 b c * a ^ 2 + Hs1 b c * a ^ 1 + Hs0 b c) +
        1600000 * (Ss5 b c * a ^ 5 + Ss4 b c * a ^ 4 + Ss3 b c * a ^ 3 + Ss2 b c * a ^ 2 + Ss1 b c * a ^ 1 + Ss0 b c) *
        (Qs10 b c * a ^ 10 + Qs9 b c * a ^ 9 + Qs8 b c * a ^ 8 + Qs7 b c * a ^ 7 + Qs6 b c * a ^ 6 + Qs5 b c * a ^ 5 + Qs4 b c * a ^ 4 + Qs3 b c * a ^ 3 + Qs2 b c * a ^ 2 + Qs1 b c * a ^ 1 + Qs0 b c)) =
      (8 * (Ps5 b c * Qs10 b c)) * a ^ 16 +
      (8 * (Ps4 b c * Qs10 b c + Ps5 b c * Qs9 b c) + (7 * b + 8 * c) * (Ps5 b c * Qs10 b c) - (2 * c + b) * (25000 * (Ps5 b c * Hs10 b c) + 1600000 * (Ss5 b c * Qs10 b c))) * a ^ 15 +
      (8 * (Ps3 b c * Qs10 b c + Ps4 b c * Qs9 b c + Ps5 b c * Qs8 b c) + (7 * b + 8 * c) * (Ps4 b c * Qs10 b c + Ps5 b c * Qs9 b c) - (2 * c + b) * (25000 * (Ps4 b c * Hs10 b c + Ps5 b c * Hs9 b c) + 1600000 * (Ss4 b c * Qs10 b c + Ss5 b c * Qs9 b c))) * a ^ 14 +
      (8 * (Ps2 b c * Qs10 b c + Ps3 b c * Qs9 b c + Ps4 b c * Qs8 b c + Ps5 b c * Qs7 b c) + (7 * b + 8 * c) * (Ps3 b c * Qs10 b c + Ps4 b c * Qs9 b c + Ps5 b c * Qs8 b c) - (2 * c + b) * (25000 * (Ps3 b c * Hs10 b c + Ps4 b c * Hs9 b c + Ps5 b c * Hs8 b c) + 1600000 * (Ss3 b c * Qs10 b c + Ss4 b c * Qs9 b c + Ss5 b c * Qs8 b c))) * a ^ 13 +
      (8 * (Ps1 b c * Qs10 b c + Ps2 b c * Qs9 b c + Ps3 b c * Qs8 b c + Ps4 b c * Qs7 b c + Ps5 b c * Qs6 b c) + (7 * b + 8 * c) * (Ps2 b c * Qs10 b c + Ps3 b c * Qs9 b c + Ps4 b c * Qs8 b c + Ps5 b c * Qs7 b c) - (2 * c + b) * (25000 * (Ps2 b c * Hs10 b c + Ps3 b c * Hs9 b c + Ps4 b c * Hs8 b c + Ps5 b c * Hs7 b c) + 1600000 * (Ss2 b c * Qs10 b c + Ss3 b c * Qs9 b c + Ss4 b c * Qs8 b c + Ss5 b c * Qs7 b c))) * a ^ 12 +
      (8 * (Ps0 b c * Qs10 b c + Ps1 b c * Qs9 b c + Ps2 b c * Qs8 b c + Ps3 b c * Qs7 b c + Ps4 b c * Qs6 b c + Ps5 b c * Qs5 b c) + (7 * b + 8 * c) * (Ps1 b c * Qs10 b c + Ps2 b c * Qs9 b c + Ps3 b c * Qs8 b c + Ps4 b c * Qs7 b c + Ps5 b c * Qs6 b c) - (2 * c + b) * (25000 * (Ps1 b c * Hs10 b c + Ps2 b c * Hs9 b c + Ps3 b c * Hs8 b c + Ps4 b c * Hs7 b c + Ps5 b c * Hs6 b c) + 1600000 * (Ss1 b c * Qs10 b c + Ss2 b c * Qs9 b c + Ss3 b c * Qs8 b c + Ss4 b c * Qs7 b c + Ss5 b c * Qs6 b c))) * a ^ 11 +
      (8 * (Ps0 b c * Qs9 b c + Ps1 b c * Qs8 b c + Ps2 b c * Qs7 b c + Ps3 b c * Qs6 b c + Ps4 b c * Qs5 b c + Ps5 b c * Qs4 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs10 b c + Ps1 b c * Qs9 b c + Ps2 b c * Qs8 b c + Ps3 b c * Qs7 b c + Ps4 b c * Qs6 b c + Ps5 b c * Qs5 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs10 b c + Ps1 b c * Hs9 b c + Ps2 b c * Hs8 b c + Ps3 b c * Hs7 b c + Ps4 b c * Hs6 b c + Ps5 b c * Hs5 b c) + 1600000 * (Ss0 b c * Qs10 b c + Ss1 b c * Qs9 b c + Ss2 b c * Qs8 b c + Ss3 b c * Qs7 b c + Ss4 b c * Qs6 b c + Ss5 b c * Qs5 b c))) * a ^ 10 +
      (8 * (Ps0 b c * Qs8 b c + Ps1 b c * Qs7 b c + Ps2 b c * Qs6 b c + Ps3 b c * Qs5 b c + Ps4 b c * Qs4 b c + Ps5 b c * Qs3 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs9 b c + Ps1 b c * Qs8 b c + Ps2 b c * Qs7 b c + Ps3 b c * Qs6 b c + Ps4 b c * Qs5 b c + Ps5 b c * Qs4 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs9 b c + Ps1 b c * Hs8 b c + Ps2 b c * Hs7 b c + Ps3 b c * Hs6 b c + Ps4 b c * Hs5 b c + Ps5 b c * Hs4 b c) + 1600000 * (Ss0 b c * Qs9 b c + Ss1 b c * Qs8 b c + Ss2 b c * Qs7 b c + Ss3 b c * Qs6 b c + Ss4 b c * Qs5 b c + Ss5 b c * Qs4 b c))) * a ^ 9 +
      (8 * (Ps0 b c * Qs7 b c + Ps1 b c * Qs6 b c + Ps2 b c * Qs5 b c + Ps3 b c * Qs4 b c + Ps4 b c * Qs3 b c + Ps5 b c * Qs2 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs8 b c + Ps1 b c * Qs7 b c + Ps2 b c * Qs6 b c + Ps3 b c * Qs5 b c + Ps4 b c * Qs4 b c + Ps5 b c * Qs3 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs8 b c + Ps1 b c * Hs7 b c + Ps2 b c * Hs6 b c + Ps3 b c * Hs5 b c + Ps4 b c * Hs4 b c + Ps5 b c * Hs3 b c) + 1600000 * (Ss0 b c * Qs8 b c + Ss1 b c * Qs7 b c + Ss2 b c * Qs6 b c + Ss3 b c * Qs5 b c + Ss4 b c * Qs4 b c + Ss5 b c * Qs3 b c))) * a ^ 8 +
      (8 * (Ps0 b c * Qs6 b c + Ps1 b c * Qs5 b c + Ps2 b c * Qs4 b c + Ps3 b c * Qs3 b c + Ps4 b c * Qs2 b c + Ps5 b c * Qs1 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs7 b c + Ps1 b c * Qs6 b c + Ps2 b c * Qs5 b c + Ps3 b c * Qs4 b c + Ps4 b c * Qs3 b c + Ps5 b c * Qs2 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs7 b c + Ps1 b c * Hs6 b c + Ps2 b c * Hs5 b c + Ps3 b c * Hs4 b c + Ps4 b c * Hs3 b c + Ps5 b c * Hs2 b c) + 1600000 * (Ss0 b c * Qs7 b c + Ss1 b c * Qs6 b c + Ss2 b c * Qs5 b c + Ss3 b c * Qs4 b c + Ss4 b c * Qs3 b c + Ss5 b c * Qs2 b c))) * a ^ 7 +
      (8 * (Ps0 b c * Qs5 b c + Ps1 b c * Qs4 b c + Ps2 b c * Qs3 b c + Ps3 b c * Qs2 b c + Ps4 b c * Qs1 b c + Ps5 b c * Qs0 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs6 b c + Ps1 b c * Qs5 b c + Ps2 b c * Qs4 b c + Ps3 b c * Qs3 b c + Ps4 b c * Qs2 b c + Ps5 b c * Qs1 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs6 b c + Ps1 b c * Hs5 b c + Ps2 b c * Hs4 b c + Ps3 b c * Hs3 b c + Ps4 b c * Hs2 b c + Ps5 b c * Hs1 b c) + 1600000 * (Ss0 b c * Qs6 b c + Ss1 b c * Qs5 b c + Ss2 b c * Qs4 b c + Ss3 b c * Qs3 b c + Ss4 b c * Qs2 b c + Ss5 b c * Qs1 b c))) * a ^ 6 +
      (8 * (Ps0 b c * Qs4 b c + Ps1 b c * Qs3 b c + Ps2 b c * Qs2 b c + Ps3 b c * Qs1 b c + Ps4 b c * Qs0 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs5 b c + Ps1 b c * Qs4 b c + Ps2 b c * Qs3 b c + Ps3 b c * Qs2 b c + Ps4 b c * Qs1 b c + Ps5 b c * Qs0 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs5 b c + Ps1 b c * Hs4 b c + Ps2 b c * Hs3 b c + Ps3 b c * Hs2 b c + Ps4 b c * Hs1 b c + Ps5 b c * Hs0 b c) + 1600000 * (Ss0 b c * Qs5 b c + Ss1 b c * Qs4 b c + Ss2 b c * Qs3 b c + Ss3 b c * Qs2 b c + Ss4 b c * Qs1 b c + Ss5 b c * Qs0 b c))) * a ^ 5 +
      (8 * (Ps0 b c * Qs3 b c + Ps1 b c * Qs2 b c + Ps2 b c * Qs1 b c + Ps3 b c * Qs0 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs4 b c + Ps1 b c * Qs3 b c + Ps2 b c * Qs2 b c + Ps3 b c * Qs1 b c + Ps4 b c * Qs0 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs4 b c + Ps1 b c * Hs3 b c + Ps2 b c * Hs2 b c + Ps3 b c * Hs1 b c + Ps4 b c * Hs0 b c) + 1600000 * (Ss0 b c * Qs4 b c + Ss1 b c * Qs3 b c + Ss2 b c * Qs2 b c + Ss3 b c * Qs1 b c + Ss4 b c * Qs0 b c))) * a ^ 4 +
      (8 * (Ps0 b c * Qs2 b c + Ps1 b c * Qs1 b c + Ps2 b c * Qs0 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs3 b c + Ps1 b c * Qs2 b c + Ps2 b c * Qs1 b c + Ps3 b c * Qs0 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs3 b c + Ps1 b c * Hs2 b c + Ps2 b c * Hs1 b c + Ps3 b c * Hs0 b c) + 1600000 * (Ss0 b c * Qs3 b c + Ss1 b c * Qs2 b c + Ss2 b c * Qs1 b c + Ss3 b c * Qs0 b c))) * a ^ 3 +
      (8 * (Ps0 b c * Qs1 b c + Ps1 b c * Qs0 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs2 b c + Ps1 b c * Qs1 b c + Ps2 b c * Qs0 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs2 b c + Ps1 b c * Hs1 b c + Ps2 b c * Hs0 b c) + 1600000 * (Ss0 b c * Qs2 b c + Ss1 b c * Qs1 b c + Ss2 b c * Qs0 b c))) * a ^ 2 +
      (8 * (Ps0 b c * Qs0 b c) + (7 * b + 8 * c) * (Ps0 b c * Qs1 b c + Ps1 b c * Qs0 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs1 b c + Ps1 b c * Hs0 b c) + 1600000 * (Ss0 b c * Qs1 b c + Ss1 b c * Qs0 b c))) * a ^ 1 +
      ((7 * b + 8 * c) * (Ps0 b c * Qs0 b c) - (2 * c + b) * (25000 * (Ps0 b c * Hs0 b c) + 1600000 * (Ss0 b c * Qs0 b c))) := by ring
  rw [hcol]
  have h16 := R6893_slice_16 hb hc
  have h15 := R6893_slice_15 hb hc
  have h14 := R6893_slice_14 hb hc
  have h13 := R6893_slice_13 hb hc
  have h12 := R6893_slice_12 hb hc
  have h11 := R6893_slice_11 hb hc
  have h10 := R6893_slice_10 hb hc
  have h9 := R6893_slice_9 hb hc
  have h8 := R6893_slice_8 hb hc
  have h7 := R6893_slice_7 hb hc
  have h6 := R6893_slice_6 hb hc
  have h5 := R6893_slice_5 hb hc
  have h4 := R6893_slice_4 hb hc
  have h3 := R6893_slice_3 hb hc
  have h2 := R6893_slice_2 hb hc
  have h1 := R6893_slice_1 hb hc
  have h0 := R6893_slice_0 hb hc
  have hsum : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : ℝ),
      0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → 0 ≤ x4 → 0 ≤ x5 → 0 ≤ x6 → 0 ≤ x7 → 0 ≤ x8 →
      0 ≤ x9 → 0 ≤ x10 → 0 ≤ x11 → 0 ≤ x12 → 0 ≤ x13 → 0 ≤ x14 → 0 ≤ x15 → 0 ≤ x16 →
      0 ≤ x16 * a ^ 16 + x15 * a ^ 15 + x14 * a ^ 14 + x13 * a ^ 13 + x12 * a ^ 12 +
          x11 * a ^ 11 + x10 * a ^ 10 + x9 * a ^ 9 + x8 * a ^ 8 + x7 * a ^ 7 +
          x6 * a ^ 6 + x5 * a ^ 5 + x4 * a ^ 4 + x3 * a ^ 3 + x2 * a ^ 2 + x1 * a ^ 1 + x0 := by
    intros; positivity
  exact hsum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16

/-- Region 1 (`Wz ≥ 2`, `Uz ≥ Wz + 2`) exact discrete Schur rate inequality:
    `((U - W) / 2) * (1 / dp + 1 / dm) ≤ 2 * U - 1`! -/
private lemma qPhi6893_region1_schur {Uz Wz : ℤ} (hW2 : 2 ≤ Wz) (hgap : Wz + 2 ≤ Uz) :
    let U : ℝ := (Uz : ℝ)
    let W : ℝ := (Wz : ℝ)
    let dp : ℝ := qPhi6893 U W - qPhi6893 U (W - 2)
    let dm : ℝ := qPhi6893 (U + 1) (W - 1) - qPhi6893 (U - 1) (W - 1)
    ((U - W) / 2) * (1 / dp + 1 / dm) ≤ 2 * U - 1 := by
  dsimp only
  set U : ℝ := (Uz : ℝ)
  set W : ℝ := (Wz : ℝ)
  set dp : ℝ := qPhi6893 U W - qPhi6893 U (W - 2)
  set dm : ℝ := qPhi6893 (U + 1) (W - 1) - qPhi6893 (U - 1) (W - 1)
  have hdp_pos : 0 < dp := qPhi6893_dp_pos (by omega : Wz ≤ Uz)
  have hdm_pos : 0 < dm := qPhi6893_dm_pos (by omega : Wz ≤ Uz)
  have hW_ge2 : 2 ≤ W := by simp only [W]; exact_mod_cast hW2
  have hU_ge : W + 2 ≤ U := by simp only [U, W]; exact_mod_cast hgap
  have hU_pos : 0 < U := by linarith
  have hUp_pos : 0 < U + 1 := by linarith
  have hUm_pos : 0 < U - 1 := by linarith
  have hiff : ((U - W) / 2) * (1 / dp + 1 / dm) ≤ 2 * U - 1 ↔
      0 ≤ (2 * U - 1) * dp * dm - ((U - W) / 2) * (dp + dm) := by
    have hmul : ((U - W) / 2) * (1 / dp + 1 / dm) * (dp * dm) = ((U - W) / 2) * (dp + dm) := by
      field_simp [ne_of_gt hdp_pos, ne_of_gt hdm_pos]; ring
    constructor
    · intro h; have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (mul_pos hdp_pos hdm_pos)); rw [hmul] at h1; linarith
    · intro h; have h1 : ((U - W) / 2) * (1 / dp + 1 / dm) * (dp * dm) ≤ (2 * U - 1) * (dp * dm) := by rw [hmul]; linarith
      exact le_of_mul_le_mul_right h1 (mul_pos hdp_pos hdm_pos)
  rw [hiff]
  set a : ℝ := (W - 2) / U
  set b : ℝ := 4 / U
  set c : ℝ := (U - W - 2) / U
  have ha : 0 ≤ a := div_nonneg (by linarith) (le_of_lt hU_pos)
  have hb : 0 ≤ b := div_nonneg (by norm_num) (le_of_lt hU_pos)
  have hc : 0 ≤ c := div_nonneg (by linarith) (le_of_lt hU_pos)
  have habc : a + b + c = 1 := by simp only [a, b, c]; field_simp [ne_of_gt hU_pos]; ring
  have hH_pos : 0 < H6893 a b c := by
    unfold H6893; rw [habc]
    have hb_lt : b < 4 := by simp only [b]; rw [div_lt_iff₀ hU_pos]; linarith
    have hsq : 0 < (4 * 1) ^ 2 - b ^ 2 := by nlinarith
    positivity
  have hdp_eq : dp = P6893 a b c / 1600000 := by
    simp only [dp, qPhi6893_eq_formula_of_nonneg (by linarith : 0 ≤ W),
      qPhi6893_eq_formula_of_nonneg (by linarith : 0 ≤ W - 2)]
    exact dp_eq_P6893 (ne_of_gt hU_pos)
  have hdm_eq : dm = (Q6893 a b c / 26214400000) / (H6893 a b c / 1048576) := by
    have hmul := dm_eq_Q6893_div_H6893 (W := W) (ne_of_gt hU_pos) (ne_of_gt hUp_pos) (ne_of_gt hUm_pos)
    dsimp only at hmul
    have hdm_rw : dm = (U + 1) * p6893 ((W - 1) / (U + 1)) - (U - 1) * p6893 ((W - 1) / (U - 1)) := by
      simp only [dm, qPhi6893_eq_formula_of_nonneg (by linarith : 0 ≤ W - 1)]
    rw [hdm_rw]; exact eq_div_of_mul_eq (by positivity) hmul
  have h2U_eq : 2 * U - 1 = U * (8 * a + 7 * b + 8 * c) / 4 := by
    simp only [a, b, c]; field_simp [ne_of_gt hU_pos]; ring
  have hUW_eq : (U - W) / 2 = U * (2 * c + b) / 4 := by
    simp only [b, c]; field_simp [ne_of_gt hU_pos]; ring
  rw [hdp_eq, hdm_eq, h2U_eq, hUW_eq]
  have hcomb :
      U * (8 * a + 7 * b + 8 * c) / 4 * (P6893 a b c / 1600000) * ((Q6893 a b c / 26214400000) / (H6893 a b c / 1048576)) -
      U * (2 * c + b) / 4 * (P6893 a b c / 1600000 + (Q6893 a b c / 26214400000) / (H6893 a b c / 1048576)) =
      U * ((8 * a + 7 * b + 8 * c) * P6893 a b c * Q6893 a b c -
           (2 * c + b) * (25000 * P6893 a b c * H6893 a b c + 1600000 * (a + b + c) ^ 5 * Q6893 a b c)) /
      (160000000000 * H6893 a b c) := by
    rw [habc]; field_simp [ne_of_gt hH_pos]; ring
  rw [hcomb]
  exact div_nonneg (mul_nonneg (le_of_lt hU_pos) (region1_R6893_nonneg ha hb hc)) (by positivity)

/-- Seam `W = 1` (`Uz ≥ 3`) exact discrete Schur rate inequality! -/
private lemma qPhi6893_seam1_schur {Uz : ℤ} (hU3 : 3 ≤ Uz) :
    let U : ℝ := (Uz : ℝ)
    let dp : ℝ := qPhi6893 U 1 - qPhi6893 U (-1)
    let dm : ℝ := qPhi6893 (U + 1) 0 - qPhi6893 (U - 1) 0
    ((U - 1) / 2) * (1 / dp + 1 / dm) ≤ 2 * U - 1 := by
  dsimp only
  set U : ℝ := (Uz : ℝ)
  set dp : ℝ := qPhi6893 U 1 - qPhi6893 U (-1)
  set dm : ℝ := qPhi6893 (U + 1) 0 - qPhi6893 (U - 1) 0
  have hU_ge3 : 3 ≤ U := by simp only [U]; exact_mod_cast hU3
  set a : ℝ := U - 3
  have ha : 0 ≤ a := by simp only [a]; linarith
  have hU_eq : U = a + 3 := by simp only [a]; ring
  have hU_pos : 0 < U := by linarith
  have hdp_pos : 0 < dp := by
    have h := qPhi6893_dp_pos (Uz := Uz) (Wz := 1) (by omega)
    have hrew : qPhi6893 U 1 - qPhi6893 U (-1) = qPhi6893 (Uz : ℝ) ((1 : ℤ) : ℝ) - qPhi6893 (Uz : ℝ) (((1 : ℤ) : ℝ) - 2) := by
      simp only [U, Int.cast_one]; norm_num
    rw [show dp = qPhi6893 U 1 - qPhi6893 U (-1) from rfl, hrew]; exact h
  have hdm_eq : dm = 1 / 2 := by simp only [dm, qPhi6893_zero_eq]; ring
  have hdm_pos : 0 < dm := by rw [hdm_eq]; norm_num
  have hiff : ((U - 1) / 2) * (1 / dp + 1 / dm) ≤ 2 * U - 1 ↔
      0 ≤ (2 * U - 1) * dp * dm - ((U - 1) / 2) * (dp + dm) := by
    have hmul : ((U - 1) / 2) * (1 / dp + 1 / dm) * (dp * dm) = ((U - 1) / 2) * (dp + dm) := by
      field_simp [ne_of_gt hdp_pos, ne_of_gt hdm_pos]; ring
    constructor
    · intro h; have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (mul_pos hdp_pos hdm_pos)); rw [hmul] at h1; linarith
    · intro h; have h1 : ((U - 1) / 2) * (1 / dp + 1 / dm) * (dp * dm) ≤ (2 * U - 1) * (dp * dm) := by rw [hmul]; linarith
      exact le_of_mul_le_mul_right h1 (mul_pos hdp_pos hdm_pos)
  rw [hiff, hdm_eq]
  have hdp_eq : dp = U * p6893 (1 / U) - (U - 1) / 4 := by
    simp only [dp, qPhi6893_eq_formula_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    have hm1 : qPhi6893 U (-1) = (U + (-1)) / 4 := by unfold qPhi6893; rw [if_pos (by norm_num)]
    rw [hm1]; ring
  rw [hdp_eq]; unfold p6893
  have hid : (2 * U - 1) * (U * ((25000 + 25233 * (1 / U) - 26975 * (1 / U) ^ 2 + 18186 * (1 / U) ^ 3 -
      9292 * (1 / U) ^ 4 + 2540 * (1 / U) ^ 5 - 227 * (1 / U) ^ 6) / 100000) - (U - 1) / 4) * (1 / 2) -
      ((U - 1) / 2) * ((U * ((25000 + 25233 * (1 / U) - 26975 * (1 / U) ^ 2 + 18186 * (1 / U) ^ 3 -
      9292 * (1 / U) ^ 4 + 2540 * (1 / U) ^ 5 - 227 * (1 / U) ^ 6) / 100000) - (U - 1) / 4) + 1 / 2) =
      (233 * a ^ 6 + 27219 * a ^ 5 + 395016 * a ^ 4 + 2407010 * a ^ 3 + 7400801 * a ^ 2 + 11393056 * a + 7009293) / (200000 * U ^ 5) := by
    field_simp [ne_of_gt hU_pos]; rw [hU_eq]; ring
  rw [hid]; positivity

/-- Unified asymmetric Riccati-Schur rate condition for `qF6893` and `qV` across ALL 3 regions
    (`W ≥ 2`, `W = 1`, and `W ≤ 0`), for EVERY `1 ≤ r ≤ t < T`, `M > 0`, `ε > 0`! -/
private lemma qF6893_riccati_rate {T t r : Nat} {M ε : ℝ}
    (hT : 1 ≤ T) (_ht : t < T) (hr1 : 1 ≤ r) (_hr : r ≤ t) (hM_pos : 0 < M) (hε_pos : 0 < ε) :
    ((r : ℝ) / M) / (qF6893 T M ε t r - qF6893 T M ε (t + 1) (r + 1)) +
    ((r : ℝ) / M) / (qF6893 T M ε t (r + 1) - qF6893 T M ε (t + 1) r) ≤
      (qV T t r - qV T (t + 1) r) / (1 + ε) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT2_pos : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
  have h1e_pos : (0 : ℝ) < 1 + ε := by linarith
  set Uz : ℤ := (T : ℤ) - (t : ℤ) + (r : ℤ)
  set Wz : ℤ := (T : ℤ) - (t : ℤ) - (r : ℤ)
  set U : ℝ := (Uz : ℝ)
  set W : ℝ := (Wz : ℝ)
  have hU_cast : (T : ℝ) - (t : ℝ) + (r : ℝ) = U := by simp only [U, Uz]; push_cast; ring
  have hW_cast : (T : ℝ) - (t : ℝ) - (r : ℝ) = W := by simp only [W, Wz]; push_cast; ring
  have hr_eq : (r : ℝ) = (U - W) / 2 := by rw [← hU_cast, ← hW_cast]; ring
  set dp : ℝ := qPhi6893 U W - qPhi6893 U (W - 2)
  set dm : ℝ := qPhi6893 (U + 1) (W - 1) - qPhi6893 (U - 1) (W - 1)
  have hdp_pos : 0 < dp := qPhi6893_dp_pos (by omega : Wz ≤ Uz)
  have hdm_pos : 0 < dm := qPhi6893_dm_pos (by omega : Wz ≤ Uz)
  have hdp_F : qF6893 T M ε t r - qF6893 T M ε (t + 1) (r + 1) = (1 + ε) * ((T : ℝ) ^ 2 / M) * dp := by
    unfold qF6893
    have h1 : (T : ℝ) - ((t + 1 : Nat) : ℝ) + ((r + 1 : Nat) : ℝ) = U := by rw [← hU_cast]; push_cast; ring
    have h2 : (T : ℝ) - ((t + 1 : Nat) : ℝ) - ((r + 1 : Nat) : ℝ) = W - 2 := by rw [← hW_cast]; push_cast; ring
    rw [hU_cast, hW_cast, h1, h2]; simp only [dp]; ring
  have hdm_F : qF6893 T M ε t (r + 1) - qF6893 T M ε (t + 1) r = (1 + ε) * ((T : ℝ) ^ 2 / M) * dm := by
    unfold qF6893
    have h1 : (T : ℝ) - (t : ℝ) + ((r + 1 : Nat) : ℝ) = U + 1 := by rw [← hU_cast]; push_cast; ring
    have h2 : (T : ℝ) - (t : ℝ) - ((r + 1 : Nat) : ℝ) = W - 1 := by rw [← hW_cast]; push_cast; ring
    have h3 : (T : ℝ) - ((t + 1 : Nat) : ℝ) + (r : ℝ) = U - 1 := by rw [← hU_cast]; push_cast; ring
    have h4 : (T : ℝ) - ((t + 1 : Nat) : ℝ) - (r : ℝ) = W - 1 := by rw [← hW_cast]; push_cast; ring
    rw [h1, h2, h3, h4]; simp only [dm]; ring
  rw [hdp_F, hdm_F]
  have hlhs_simp :
      ((r : ℝ) / M) / ((1 + ε) * ((T : ℝ) ^ 2 / M) * dp) +
      ((r : ℝ) / M) / ((1 + ε) * ((T : ℝ) ^ 2 / M) * dm) =
      (((r : ℝ) * (1 / dp + 1 / dm)) / (T : ℝ) ^ 2) / (1 + ε) := by
    field_simp [ne_of_gt hM_pos, ne_of_gt h1e_pos, ne_of_gt hT2_pos, ne_of_gt hdp_pos, ne_of_gt hdm_pos]; ring
  rw [hlhs_simp, div_le_div_iff_of_pos_right h1e_pos]
  by_cases hW0 : Wz ≤ 0
  · have hWr : W ≤ 0 := by simp only [W]; exact_mod_cast hW0
    have hdp_half : dp = 1 / 2 := by simp only [dp]; unfold qPhi6893; rw [if_pos hWr, if_pos (by linarith)]; ring
    have hdm_half : dm = 1 / 2 := by simp only [dm]; unfold qPhi6893; rw [if_pos (by linarith), if_pos (by linarith)]; ring
    have hdv_eq : qV T t r - qV T (t + 1) r = 4 * (r : ℝ) / (T : ℝ) ^ 2 := by
      unfold qV
      by_cases hteq : t + r = T
      · rw [if_pos (by omega), if_neg (by omega)]
        have hTtr : (T : ℝ) = (t : ℝ) + (r : ℝ) := by exact_mod_cast hteq.symm
        rw [← sub_div, hTtr]; push_cast; ring
      · rw [if_neg (by omega), if_neg (by omega), ← sub_div]; push_cast; ring
    rw [hdp_half, hdm_half, hdv_eq]; apply le_of_eq; ring
  · have hbr1 : t + r ≤ T := by omega
    have hbr2 : t + 1 + r ≤ T := by omega
    have hdv_eq : qV T t r - qV T (t + 1) r = (2 * U - 1) / (T : ℝ) ^ 2 := by
      unfold qV; rw [if_pos hbr1, if_pos hbr2, ← sub_div, ← hU_cast]; push_cast; ring
    rw [hdv_eq, div_le_div_iff_of_pos_right hT2_pos, hr_eq]
    by_cases hW1 : Wz = 1
    · have hWr : W = 1 := by simp only [W]; exact_mod_cast hW1
      have hU3 : 3 ≤ Uz := by omega
      have hseam := qPhi6893_seam1_schur hU3
      have hdp_s : dp = qPhi6893 U 1 - qPhi6893 U (-1) := by simp only [dp, hWr]; norm_num
      have hdm_s : dm = qPhi6893 (U + 1) 0 - qPhi6893 (U - 1) 0 := by simp only [dm, hWr]; norm_num
      rw [hWr, hdp_s, hdm_s]; exact hseam
    · exact qPhi6893_region1_schur (by omega) (by omega)

/-! ### Part 4: Local Helpers (`qV` Bounds, `f ≤ g` Uniform Bound, & Constant-Slot Contraction) -/

private lemma qV_bounds_6893 {T t r : Nat} (hT : 1 ≤ T) (ht : t ≤ T) (hr : r ≤ t) :
    0 ≤ qV T t r ∧ qV T t r ≤ 1 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT2_pos : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
  have htr : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr
  have htT : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  unfold qV; split_ifs with hbr
  · constructor
    · positivity
    · rw [div_le_one hT2_pos]; nlinarith
  · constructor
    · exact div_nonneg (by nlinarith) (le_of_lt hT2_pos)
    · rw [div_le_one hT2_pos]
      have hsq : 0 ≤ ((T : ℝ) - (t : ℝ) - (r : ℝ)) ^ 2 := sq_nonneg _
      have hsum : (T : ℝ) - (t : ℝ) + (r : ℝ) ≤ (T : ℝ) := by linarith
      nlinarith

private lemma qV_terminal_6893 {T r : Nat} : qV T T r = 0 := by
  unfold qV; split_ifs with h
  · have hr0 : r = 0 := by omega
    subst hr0; simp
  · simp

private lemma qV_lightcone_6893 {T t r : Nat} (hT : 1 ≤ T) (ht : t < T) (hr1 : 1 ≤ r) (hr : r ≤ t) :
    qV T (t + 1) r ≤ qV T t (r - 1) ∧ qV T (t + 1) (r - 1) ≤ qV T t r ∧
    qV T (t + 1) (r - 1) ≤ qV T t (r - 1) ∧ qV T (t + 1) r ≤ qV T t r := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT2_pos : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
  have hbranch_le : ∀ a b : Nat, 4 * (b : ℝ) * ((T : ℝ) - (a : ℝ)) / (T : ℝ) ^ 2 ≤
      ((T : ℝ) - (a : ℝ) + (b : ℝ)) ^ 2 / (T : ℝ) ^ 2 := fun a b => by
    rw [div_le_div_iff_of_pos_right hT2_pos]; nlinarith [sq_nonneg ((T : ℝ) - (a : ℝ) - (b : ℝ))]
  have hvert : ∀ s : Nat, s ≤ t → qV T (t + 1) s ≤ qV T t s := by
    intro s hs; unfold qV
    have ht1T : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    by_cases h1 : t + s ≤ T
    · by_cases h2 : t + 1 + s ≤ T
      · rw [if_pos h2, if_pos h1, div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
      · rw [if_neg h2, if_pos h1]; refine le_trans (hbranch_le (t + 1) s) ?_
        rw [div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
    · rw [if_neg (by omega), if_neg h1, div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
  have hmon_r : ∀ t' s : Nat, t' ≤ T → s < t' → qV T t' s ≤ qV T t' (s + 1) := by
    intro t' s ht' hs; unfold qV
    have ht'T : (t' : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht'
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    by_cases h1 : t' + (s + 1) ≤ T
    · rw [if_pos (by omega), if_pos h1, div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
    · by_cases h2 : t' + s ≤ T
      · have heq : t' + s = T := by omega
        have hT_eq : (T : ℝ) = (t' : ℝ) + (s : ℝ) := by exact_mod_cast heq.symm
        rw [if_pos h2, if_neg h1, div_le_div_iff_of_pos_right hT2_pos, hT_eq]; push_cast; nlinarith
      · rw [if_neg h2, if_neg h1, div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
  have h3 := hvert (r - 1) (by omega)
  have h4 := hvert r hr
  have h2 : qV T (t + 1) (r - 1) ≤ qV T t r := by
    have hm := hmon_r t (r - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel hr1] at hm; exact le_trans h3 hm
  have h1 : qV T (t + 1) r ≤ qV T t (r - 1) := by
    unfold qV
    have hrm1 : ((r - 1 : Nat) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
    by_cases hbr : t + r ≤ T
    · have hbr_lt : t + (r - 1) ≤ T := by omega
      rw [if_pos hbr_lt]
      by_cases hbr2 : t + 1 + r ≤ T
      · rw [if_pos hbr2, hrm1, div_le_div_iff_of_pos_right hT2_pos]; push_cast; ring_nf; exact le_refl _
      · rw [if_neg hbr2]; refine le_trans (hbranch_le (t + 1) r) ?_
        rw [hrm1, div_le_div_iff_of_pos_right hT2_pos]; push_cast; ring_nf; exact le_refl _
    · have htr_gt : (T : ℝ) < (t : ℝ) + (r : ℝ) := by exact_mod_cast (by omega : T < t + r)
      have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have hr_le_t : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr
      have ht1_le_T : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
      rw [if_neg (by omega)]
      by_cases hbr_prev : t + (r - 1) ≤ T
      · rw [if_pos hbr_prev]; refine le_trans (hbranch_le (t + 1) r) ?_
        rw [hrm1, div_le_div_iff_of_pos_right hT2_pos]; push_cast; ring_nf; exact le_refl _
      · rw [if_neg hbr_prev, hrm1, div_le_div_iff_of_pos_right hT2_pos]; push_cast
        nlinarith only [htr_gt, hr_ge1, hr_le_t, ht1_le_T]
  exact ⟨h1, h2, h3, h4⟩

/-- Uniform bound `qF6893 T M ε t (r + 1) ≤ qG T ε t r` whenever `(1 + ε) * (6893 / 20000) * T^3 / M ≤ 1`
    and `0 < ε ≤ 1 / 10` (for ALL `0 ≤ r ≤ t ≤ T`)! -/
private lemma qF6893_le_qG {T t r : Nat} {M ε : ℝ}
    (hT : 1 ≤ T) (ht : t ≤ T) (hr : r ≤ t) (hM_pos : 0 < M)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10)
    (hB_le : (1 + ε) * ((6893 / 20000 : ℝ) * (T : ℝ) ^ 3 / M) ≤ 1) :
    qF6893 T M ε t (r + 1) ≤ qG T ε t r := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have htT : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
  have h1e_pos : (0 : ℝ) < 1 + ε := by linarith
  have hvb := qV_bounds_6893 hT ht hr
  have hden_pos : 0 < 1 - qV T t r / (1 + ε) := by
    have : qV T t r / (1 + ε) < 1 := (div_lt_one h1e_pos).mpr (by linarith)
    linarith
  set s : ℝ := ((T : ℝ) - (t : ℝ)) / (T : ℝ)
  have hs_nn : 0 ≤ s := div_nonneg (by linarith only [htT]) (le_of_lt hT_pos)
  have hs_le1 : s ≤ 1 := by simp only [s]; rw [div_le_one hT_pos]; linarith [Nat.cast_nonneg (α := ℝ) t]
  have hF_le : qF6893 T M ε t (r + 1) ≤ (3 / 2 : ℝ) * s := by
    unfold qF6893
    have hphi_le : qPhi6893 ((T : ℝ) - (t : ℝ) + ((r + 1 : Nat) : ℝ))
        ((T : ℝ) - (t : ℝ) - ((r + 1 : Nat) : ℝ)) ≤ (253 / 500 : ℝ) * ((T : ℝ) - (t : ℝ)) := by
      have hb := qPhi6893_bounds
        (U := (T : ℝ) - (t : ℝ) + ((r + 1 : Nat) : ℝ))
        (W := (T : ℝ) - (t : ℝ) - ((r + 1 : Nat) : ℝ))
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r])
        (by linarith only [htT])
      linarith [hb.2]
    have hcoeff_nn : 0 ≤ (1 + ε) * ((T : ℝ) ^ 2 / M) := by positivity
    calc (1 + ε) * ((T : ℝ) ^ 2 / M) *
          qPhi6893 ((T : ℝ) - (t : ℝ) + ((r + 1 : Nat) : ℝ)) ((T : ℝ) - (t : ℝ) - ((r + 1 : Nat) : ℝ))
        ≤ (1 + ε) * ((T : ℝ) ^ 2 / M) * ((253 / 500 : ℝ) * ((T : ℝ) - (t : ℝ))) :=
          mul_le_mul_of_nonneg_left hphi_le hcoeff_nn
      _ = ((1 + ε) * ((6893 / 20000 : ℝ) * (T : ℝ) ^ 3 / M)) * ((10120 / 6893 : ℝ) * s) := by
          simp only [s]; field_simp [ne_of_gt hT_pos, ne_of_gt hM_pos]; ring
      _ ≤ 1 * ((10120 / 6893 : ℝ) * s) := mul_le_mul_of_nonneg_right hB_le (by positivity)
      _ ≤ (3 / 2 : ℝ) * s := by nlinarith
  refine le_trans hF_le ?_
  unfold qG; rw [le_div_iff₀ hden_pos]
  by_cases hbr : t + r ≤ T
  · have hqV_ge : s ^ 2 ≤ qV T t r := by
      unfold qV; rw [if_pos hbr]; simp only [s]; rw [div_pow, div_le_div_iff_of_pos_right (sq_pos_of_pos hT_pos)]
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      nlinarith
    have hqV_div : (10 / 11 : ℝ) * s ^ 2 ≤ qV T t r / (1 + ε) := by
      rw [le_div_iff₀ h1e_pos]
      have h1 : (10 / 11 : ℝ) * s ^ 2 * (1 + ε) ≤ s ^ 2 := by nlinarith [sq_nonneg s]
      linarith
    have hcubic : (3 / 2 : ℝ) * s * (1 - (10 / 11 : ℝ) * s ^ 2) ≤ 1 := by
      have hid : 22 - 33 * s + 30 * s ^ 3 =
          30 * s * (s - 3 / 5) ^ 2 + 36 * (s - 3 / 5) ^ 2 + (3 / 5 : ℝ) * (1 - s) + 211 / 25 := by ring
      have hpos : 0 ≤ 22 - 33 * s + 30 * s ^ 3 := by
        rw [hid]
        have h1 : 0 ≤ 30 * s * (s - 3 / 5) ^ 2 := by positivity
        have h2 : 0 ≤ 36 * (s - 3 / 5) ^ 2 := by positivity
        have h3 : 0 ≤ (3 / 5 : ℝ) * (1 - s) := by linarith
        linarith
      linarith
    nlinarith only [hs_nn, hqV_div, hcubic]
  · have h2t : (T : ℝ) < 2 * (t : ℝ) := by exact_mod_cast (by omega : T < 2 * t)
    have hs_half : s ≤ 1 / 2 := by simp only [s]; rw [div_le_iff₀ hT_pos]; linarith
    have hden_le1 : 1 - qV T t r / (1 + ε) ≤ 1 := by
      have : 0 ≤ qV T t r / (1 + ε) := div_nonneg hvb.1 (le_of_lt h1e_pos); linarith
    nlinarith only [hs_nn, hs_half, hden_pos, hden_le1]

private lemma two_le_ctxSize_of_has2CollCtx_6893 {X Y : Type*} [Fintype X] [DecidableEq X]
    {x : X} {d : CompCtx X Y x} (hc : has2CollCtx d) : 2 ≤ ctxSize d := by
  rcases hc with ⟨x₁, x₂, hne, y, h1, h2⟩
  unfold ctxSize
  have hsub : ({x₁, x₂} : Finset {z : X // z ≠ x}) ⊆
      Finset.univ.filter (fun z : {z : X // z ≠ x} => (d z).isSome) := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hz with rfl | rfl
    · simp [h1]
    · simp [h2]
  have hcard := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hcard; exact hcard

private lemma const_slot_contraction_6893 {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (c : Y → ℝ) (hc_sq : ∀ y, c y ^ 2 = 1) (hc_bal : (∀ y, c y = 1) ∨ ∑ y : Y, c y = 0)
    {b f b' f' : ℝ} (hbf' : f' ≤ b) (hfb' : b' ≤ f) (hbb' : b' ≤ b) (hff' : f' ≤ f)
    (u : Y → ℝ) :
    singleSlotPotReal (fun _ => f') b' (fun y => c y * u y) ≤ singleSlotPotReal (fun _ => f) b u := by
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hconst_eq : ∀ b0 f0 (v : Y → ℝ),
      singleSlotPotReal (fun _ => f0) b0 v =
        b0 * ((∑ y : Y, v y) ^ 2 / M) + f0 * ((∑ y : Y, v y ^ 2) - (∑ y : Y, v y) ^ 2 / M) := by
    intro b0 f0 v; unfold singleSlotPotReal; dsimp only
    have h1 : ∑ y : Y, f0 * (v y - (1 / M) * ∑ z : Y, v z) ^ 2 =
        f0 * ∑ y : Y, (v y - (1 / M) * ∑ z : Y, v z) ^ 2 := by rw [← Finset.mul_sum]
    have h2 : ∑ y : Y, (v y - (1 / M) * ∑ z : Y, v z) ^ 2 =
        (∑ y : Y, v y ^ 2) - (∑ y : Y, v y) ^ 2 / M := by
      have hexp : ∀ y : Y, (v y - (1 / M) * ∑ z : Y, v z) ^ 2 =
          v y ^ 2 - 2 * ((1 / M) * ∑ z : Y, v z) * v y + ((1 / M) * ∑ z : Y, v z) ^ 2 := fun y => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (∑ y : Y, v y ^ 2) - 2 * ((1 / M) * ∑ z : Y, v z) * (∑ y : Y, v y) +
          M * ((1 / M) * ∑ z : Y, v z) ^ 2 = _
      field_simp [ne_of_gt hM_pos]; ring
    have h3 : b0 * (M * ((1 / M) * ∑ z : Y, v z) ^ 2) = b0 * ((∑ y : Y, v y) ^ 2 / M) := by
      field_simp [ne_of_gt hM_pos]; ring
    change (∑ y : Y, f0 * (v y - (1 / M) * ∑ z : Y, v z) ^ 2) + b0 * (M * ((1 / M) * ∑ z : Y, v z) ^ 2) = _
    rw [h1, h2, h3]; ring
  rw [hconst_eq, hconst_eq]
  have hnorm_cu : ∑ y : Y, (c y * u y) ^ 2 = ∑ y : Y, u y ^ 2 := by
    apply Finset.sum_congr rfl; intro y _; rw [mul_pow, hc_sq y, one_mul]
  rw [hnorm_cu]
  set S0 : ℝ := (∑ y : Y, u y) ^ 2 / M
  set S1 : ℝ := (∑ y : Y, c y * u y) ^ 2 / M
  set N2 : ℝ := ∑ y : Y, u y ^ 2
  have hS0_nn : 0 ≤ S0 := div_nonneg (sq_nonneg _) (le_of_lt hM_pos)
  have hS1_nn : 0 ≤ S1 := div_nonneg (sq_nonneg _) (le_of_lt hM_pos)
  rcases hc_bal with htriv | hbal
  · have hS1_eq : S1 = S0 := by
      simp only [S1, S0]; congr 2; apply Finset.sum_congr rfl; intro y _; rw [htriv y, one_mul]
    rw [hS1_eq]
    have hperp_nn : 0 ≤ N2 - S0 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y) (fun _ => (1 : ℝ)) u
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
      have : S0 ≤ N2 := (div_le_iff₀ hM_pos).mpr (by linarith)
      linarith
    nlinarith only [hbb', hff', hS0_nn, hperp_nn]
  · have horth : S0 + S1 ≤ N2 := by
      let μ0 : ℝ := (∑ y : Y, u y) / M
      let μ1 : ℝ := (∑ y : Y, c y * u y) / M
      have hres : 0 ≤ ∑ y : Y, (u y - μ0 - μ1 * c y) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hexp : ∑ y : Y, (u y - μ0 - μ1 * c y) ^ 2 = N2 - S0 - S1 := by
        have hpt : ∀ y : Y, (u y - μ0 - μ1 * c y) ^ 2 =
            u y ^ 2 - 2 * μ0 * u y - 2 * μ1 * (c y * u y) +
            μ0 ^ 2 + 2 * μ0 * μ1 * c y + μ1 ^ 2 * c y ^ 2 := fun y => by ring
        rw [Finset.sum_congr rfl (fun y _ => hpt y)]
        simp only [hc_sq, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hbal, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change N2 - 2 * μ0 * (∑ y : Y, u y) - 2 * μ1 * (∑ y : Y, c y * u y) + M * μ0 ^ 2 + M * μ1 ^ 2 = _
        simp only [μ0, μ1, S0, S1]; field_simp [ne_of_gt hM_pos]; ring
      linarith
    nlinarith only [hbf', hfb', hff', hS0_nn, hS1_nn, horth]

/-! ### Part 5: Headline Unconditional `(6893 / 20000) * T^3 / 2^n` Universal Upper Bounds -/

/-- **Unconditional `(6893 / 20000) * T^3 / |Y|` Compressed-Database Collision Probability Bound:**
    For EVERY finite alphabet `Y` (`[Nonempty Y]`), EVERY `T ≥ 1`, and EVERY balanced `±1` character
    family `χ` (with ZERO `+O(T^2)` term!). Pure standard axioms. -/
theorem unconditional_comp_6893_20000_curve
    {A X Y : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (χ : Y → Y → ℝ)
    (hχ_sq : ∀ c y : Y, χ c y ^ 2 = 1)
    (hχ_bal : ∀ c : Y, (∀ y : Y, χ c y = 1) ∨ (∑ y : Y, χ c y = 0))
    (U_init : Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X Y → ℂ) (hv₀ : ∑ p : AlgIdx A X Y, ‖v₀ p‖ ^ 2 = 1)
    (T : Nat) (hT : 1 ≤ T) :
    compCollisionProb (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      (6893 / 20000 : ℝ) * (T : ℝ) ^ 3 / (Fintype.card Y : ℝ) := by
  classical
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  set B : ℝ := (6893 / 20000 : ℝ) * (T : ℝ) ^ 3 / M
  have hB_pos : 0 < B := by positivity
  by_cases hB1 : 1 ≤ B
  · have hle1 : compCollisionProb (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤ 1 := by
      have h1 : compCollisionProb (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
          globalExp (globalCompPot (fun _ : X → Option Y => (1 : ℝ)))
            (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) := by
        unfold compCollisionProb globalExp globalCompPot
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro x _
        apply Finset.sum_le_sum; intro c _
        apply Finset.sum_le_sum; intro D _
        dsimp only
        split_ifs <;> nlinarith [sq_nonneg ‖allSlotsComp (fun H => execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T ⟨a, x, c, H⟩) D‖]
      have hconst_step : ∀ t < T, ∀ (x : X) (c : Y) (d : CompCtx X Y x), ctxSize d ≤ t →
          ∀ u : Y → ℝ,
            singleSlotPotReal (fun _ => (1 : ℝ)) 1 (fun y => χ c y * u y) ≤
            singleSlotPotReal (fun _ => (1 : ℝ)) 1 u := by
        intro _ _ _ c _ _ u
        exact const_slot_contraction_6893 (χ c) (hχ_sq c) (hχ_bal c) (le_refl 1) (le_refl 1) (le_refl 1) (le_refl 1) u
      exact le_trans h1 (end_to_end_fixed_time_T_query_bound_supported χ U_init hU_init U hU v₀ hv₀
        (fun _ _ => (1 : ℝ)) T hconst_step)
    exact le_trans hle1 hB1
  · push_neg at hB1
    have h2Tm1_lt : 2 * (T - 1) < Fintype.card Y := by
      have hreal : ((2 * (T - 1) : Nat) : ℝ) < M := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hT, Nat.cast_one]
        have hBM : (6893 / 20000 : ℝ) * (T : ℝ) ^ 3 < M := (div_lt_one hM_pos).mp hB1
        by_cases hT1 : T = 1
        · subst hT1; simp; exact hM_pos
        · by_cases hT2 : T = 2
          · subst hT2; norm_num at hBM ⊢; linarith
          · have hT3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 3 ≤ T)
            have hT2_ge : 9 ≤ (T : ℝ) ^ 2 := by nlinarith
            nlinarith
      simp only [M] at hreal; exact_mod_cast hreal
    apply le_of_forall_pos_le_add
    intro δ hδ_pos
    set ε : ℝ := min (1 / 10 : ℝ) (min (δ / B) ((1 - B) / (2 * B)))
    have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (div_pos hδ_pos hB_pos) (div_pos (by linarith) (by positivity)))
    have hε_le10 : ε ≤ 1 / 10 := min_le_left _ _
    have h1e_pos : 0 < 1 + ε := by linarith
    have hB_le1 : (1 + ε) * B ≤ 1 := by
      have hε_b : ε ≤ (1 - B) / (2 * B) := le_trans (min_le_right _ _) (min_le_right _ _)
      have hmul : ε * (2 * B) ≤ 1 - B := (le_div_iff₀ (by positivity)).mp hε_b; linarith
    have hinit_le_Bd : (1 + ε) * B ≤ B + δ := by
      have hε_d : ε ≤ δ / B := le_trans (min_le_right _ _) (min_le_left _ _)
      have hmul : ε * B ≤ δ := (le_div_iff₀ hB_pos).mp hε_d; linarith
    have hterm : ∀ D : X → Option Y,
        (letI : DecidablePred (has2Coll (X := X) (Y := Y)) := Classical.decPred _
         if has2Coll D then (1 : ℝ) else 0) ≤ qW6893 T M ε T D := by
      intro D; unfold qW6893
      split_ifs with hcoll hsz
      · unfold qG; rw [qV_terminal_6893]; norm_num
      · exact le_refl 1
      · unfold qF6893 qPhi6893
        have hw_le : (T : ℝ) - (T : ℝ) - (dbSize D : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (dbSize D)]
        rw [if_pos hw_le]; ring_nf; exact le_refl 0
    have hmono_term : compCollisionProb (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
        globalExp (globalCompPot (qW6893 T M ε T))
          (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) := by
      unfold compCollisionProb globalExp globalCompPot
      apply Finset.sum_le_sum; intro a _
      apply Finset.sum_le_sum; intro x _
      apply Finset.sum_le_sum; intro c _
      apply Finset.sum_le_sum; intro D _
      exact mul_le_mul_of_nonneg_right (hterm D) (sq_nonneg _)
    have hstep_all : ∀ t < T, ∀ (x : X) (c : Y) (d : CompCtx X Y x), ctxSize d ≤ t →
        ∀ u : Y → ℝ,
          singleSlotPotReal (fun y => qW6893 T M ε (t + 1) (patchOpt x (some y) d))
            (qW6893 T M ε (t + 1) (patchOpt x none d)) (fun y => χ c y * u y) ≤
          singleSlotPotReal (fun y => qW6893 T M ε t (patchOpt x (some y) d))
            (qW6893 T M ε t (patchOpt x none d)) u := by
      intro t ht x c d hctx u
      set r : Nat := ctxSize d
      have hdb_none : dbSize (patchOpt x none d) = r := dbSize_patchOpt_none x d
      have hdb_some : ∀ y : Y, dbSize (patchOpt x (some y) d) = r + 1 := fun y => dbSize_patchOpt_some x y d
      have hG_mono : ∀ {t1 r1 t2 r2 : Nat}, t1 ≤ T → r1 ≤ t1 → t2 ≤ T → r2 ≤ t2 →
          qV T t2 r2 ≤ qV T t1 r1 → qG T ε t2 r2 ≤ qG T ε t1 r1 := by
        intro t1 r1 t2 r2 ht1 hr1 ht2 hr2 hle; unfold qG
        have hb1 := qV_bounds_6893 hT ht1 hr1
        have hden1 : 0 < 1 - qV T t1 r1 / (1 + ε) := by
          have : qV T t1 r1 / (1 + ε) < 1 := (div_lt_one h1e_pos).mpr (by linarith); linarith
        exact one_div_le_one_div_of_le hden1 (by
          have : qV T t2 r2 / (1 + ε) ≤ qV T t1 r1 / (1 + ε) := div_le_div_of_nonneg_right hle (le_of_lt h1e_pos); linarith)
      by_cases hcoll_ctx : has2CollCtx d
      · have hr2 : 2 ≤ r := two_le_ctxSize_of_has2CollCtx_6893 hcoll_ctx
        have hb_eq : qW6893 T M ε t (patchOpt x none d) = qG T ε t (r - 1) := by
          unfold qW6893; rw [if_pos ((has2Coll_patchOpt_none x d).mpr hcoll_ctx), hdb_none, if_pos (by omega)]
        have hb'_eq : qW6893 T M ε (t + 1) (patchOpt x none d) = qG T ε (t + 1) (r - 1) := by
          unfold qW6893; rw [if_pos ((has2Coll_patchOpt_none x d).mpr hcoll_ctx), hdb_none, if_pos (by omega)]
        have hd_eq : (fun y => qW6893 T M ε t (patchOpt x (some y) d)) = fun _ => qG T ε t r := by
          funext y; unfold qW6893
          rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inl hcoll_ctx)), hdb_some y, if_pos (by omega), Nat.add_sub_cancel]
        have hd'_eq : (fun y => qW6893 T M ε (t + 1) (patchOpt x (some y) d)) = fun _ => qG T ε (t + 1) r := by
          funext y; unfold qW6893
          rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inl hcoll_ctx)), hdb_some y, if_pos (by omega), Nat.add_sub_cancel]
        rw [hb_eq, hb'_eq, hd_eq, hd'_eq]
        have hlc := qV_lightcone_6893 hT ht (by omega : 1 ≤ r) hctx
        exact const_slot_contraction_6893 (χ c) (hχ_sq c) (hχ_bal c)
          (hG_mono (by omega) (by omega) (by omega) (by omega) hlc.1)
          (hG_mono (by omega) (by omega) (by omega) (by omega) hlc.2.1)
          (hG_mono (by omega) (by omega) (by omega) (by omega) hlc.2.2.1)
          (hG_mono (by omega) (by omega) (by omega) (by omega) hlc.2.2.2) u
      · let Aset : Finset Y := ctxValues d
        have hA_le_r : Aset.card ≤ r := ctxValues_card_le d
        have hb_eq : qW6893 T M ε t (patchOpt x none d) = qF6893 T M ε t r := by
          unfold qW6893; rw [if_neg (mt (has2Coll_patchOpt_none x d).mp hcoll_ctx), hdb_none]
        have hb'_eq : qW6893 T M ε (t + 1) (patchOpt x none d) = qF6893 T M ε (t + 1) r := by
          unfold qW6893; rw [if_neg (mt (has2Coll_patchOpt_none x d).mp hcoll_ctx), hdb_none]
        have hd_eq : (fun y => qW6893 T M ε t (patchOpt x (some y) d)) =
            fun y => if y ∈ Aset then qG T ε t r else qF6893 T M ε t (r + 1) := by
          funext y; unfold qW6893
          by_cases hy : y ∈ Aset
          · rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inr hy)), hdb_some y, if_pos (by omega), if_pos hy, Nat.add_sub_cancel]
          · have hnot : ¬ has2Coll (patchOpt x (some y) d) := by rw [has2Coll_patchOpt_some]; tauto
            rw [if_neg hnot, if_neg hy, hdb_some y]
        have hd'_eq : (fun y => qW6893 T M ε (t + 1) (patchOpt x (some y) d)) =
            fun y => if y ∈ Aset then qG T ε (t + 1) r else qF6893 T M ε (t + 1) (r + 1) := by
          funext y; unfold qW6893
          by_cases hy : y ∈ Aset
          · rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inr hy)), hdb_some y, if_pos (by omega), if_pos hy, Nat.add_sub_cancel]
          · have hnot : ¬ has2Coll (patchOpt x (some y) d) := by rw [has2Coll_patchOpt_some]; tauto
            rw [if_neg hnot, if_neg hy, hdb_some y]
        rw [hb_eq, hb'_eq, hd_eq, hd'_eq]
        have hcoeff_pos : 0 < (1 + ε) * ((T : ℝ) ^ 2 / M) := by positivity
        have hvb_mono : qF6893 T M ε (t + 1) r ≤ qF6893 T M ε t r := by
          unfold qF6893; apply mul_le_mul_of_nonneg_left _ (le_of_lt hcoeff_pos)
          have h := qPhi6893_vert_mono (Uz := (T : ℤ) - t + r) (Wz := (T : ℤ) - t - r) (by omega)
          convert h using 2 <;> (push_cast; ring)
        have hvf_mono : qF6893 T M ε (t + 1) (r + 1) ≤ qF6893 T M ε t (r + 1) := by
          unfold qF6893; apply mul_le_mul_of_nonneg_left _ (le_of_lt hcoeff_pos)
          have h := qPhi6893_vert_mono (Uz := (T : ℤ) - t + (r + 1)) (Wz := (T : ℤ) - t - (r + 1)) (by omega)
          convert h using 2 <;> (push_cast; ring)
        have hf_nn : 0 ≤ qF6893 T M ε t (r + 1) := by
          unfold qF6893; have htT : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : t ≤ T)
          apply mul_nonneg (le_of_lt hcoeff_pos)
          exact (qPhi6893_bounds (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]) (by linarith only [htT])).1
        have hf'_nn : 0 ≤ qF6893 T M ε (t + 1) (r + 1) := by
          unfold qF6893; have ht1T : ((t + 1 : Nat) : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
          apply mul_nonneg (le_of_lt hcoeff_pos)
          exact (qPhi6893_bounds (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]) (by linarith only [ht1T])).1
        have hdp_pos : 0 < qF6893 T M ε t r - qF6893 T M ε (t + 1) (r + 1) := by
          unfold qF6893; rw [← mul_sub]; apply mul_pos hcoeff_pos
          have h := qPhi6893_dp_pos (Uz := (T : ℤ) - t + r) (Wz := (T : ℤ) - t - r) (by omega)
          convert h using 3 <;> (push_cast; ring)
        have hdm_pos : 0 < qF6893 T M ε t (r + 1) - qF6893 T M ε (t + 1) r := by
          unfold qF6893; rw [← mul_sub]; apply mul_pos hcoeff_pos
          have h := qPhi6893_dm_pos (Uz := (T : ℤ) - t + r) (Wz := (T : ℤ) - t - r) (by omega)
          convert h using 3 <;> (push_cast; ring)
        have hvb := qV_bounds_6893 hT (by omega : t ≤ T) hctx
        have hv1b := qV_bounds_6893 hT (by omega : t + 1 ≤ T) (by omega : r ≤ t + 1)
        have hv1_nn : 0 ≤ qV T (t + 1) r / (1 + ε) := div_nonneg hv1b.1 (le_of_lt h1e_pos)
        have hv_lt1 : qV T t r / (1 + ε) < 1 := (div_lt_one h1e_pos).mpr (by linarith [hvb.2])
        have hv_mono : qV T (t + 1) r ≤ qV T t r := by
          by_cases hr0 : r = 0
          · rw [hr0]; unfold qV; rw [if_pos (by omega), if_pos (by omega)]
            rw [div_le_div_iff_of_pos_right (sq_pos_of_pos hT_pos)]
            have ht1_le : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
            push_cast; nlinarith only [ht1_le]
          · exact (qV_lightcone_6893 hT ht (by omega) hctx).2.2.2
        have hv_div_mono : qV T (t + 1) r / (1 + ε) ≤ qV T t r / (1 + ε) :=
          div_le_div_of_nonneg_right hv_mono (le_of_lt h1e_pos)
        have hf_le_g : qF6893 T M ε t (r + 1) ≤ qG T ε t r :=
          qF6893_le_qG hT (by omega) hctx hM_pos hε_pos hε_le10 hB_le1
        have hf'_le_g' : qF6893 T M ε (t + 1) (r + 1) ≤ qG T ε (t + 1) r :=
          qF6893_le_qG hT (by omega) (by omega) hM_pos hε_pos hε_le10 hB_le1
        have hrate :
            ((Aset.card : ℝ) / M) / (qF6893 T M ε t r - qF6893 T M ε (t + 1) (r + 1)) +
            ((Aset.card : ℝ) / M) / (qF6893 T M ε t (r + 1) - qF6893 T M ε (t + 1) r) ≤
            qV T t r / (1 + ε) - qV T (t + 1) r / (1 + ε) := by
          rw [← sub_div]
          by_cases hr0 : r = 0
          · have hA0 : Aset.card = 0 := by omega
            rw [hA0]; simp; exact div_nonneg (by linarith) (le_of_lt h1e_pos)
          · have hA_le_R : (Aset.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hA_le_r
            have hA_M : (Aset.card : ℝ) / M ≤ (r : ℝ) / M := div_le_div_of_nonneg_right hA_le_R (le_of_lt hM_pos)
            have hmono_A := add_le_add
              (div_le_div_of_nonneg_right hA_M (le_of_lt hdp_pos))
              (div_le_div_of_nonneg_right hA_M (le_of_lt hdm_pos))
            exact le_trans hmono_A (qF6893_riccati_rate hT ht (by omega) hctx hM_pos hε_pos)
        have hric := riccati_schur_step_asym hM_pos (Nat.cast_nonneg Aset.card) hf_nn hf'_nn
          hdp_pos hdm_pos hv1_nn hv_div_mono hv_lt1 hf_le_g hf'_le_g' hrate
        rcases hχ_bal c with htriv | hbal
        · have hcu : (fun y => χ c y * u y) = (fun y => 1 * u y) := by funext y; rw [htriv y]
          rw [hcu]
          exact singleSlotPotReal_c0_fixed Aset
            (qF6893 T M ε t r) (qF6893 T M ε t (r + 1)) (qG T ε t r)
            (qF6893 T M ε (t + 1) r) (qF6893 T M ε (t + 1) (r + 1)) (qG T ε (t + 1) r)
            hvb_mono hvf_mono hric.1 u
        · have h2A_lt : 2 * Aset.card < Fintype.card Y := by omega
          exact physical_one_query_fixed_of_rational_schur Aset (χ c) (hχ_sq c) hbal h2A_lt
            hvf_mono hric.1 hric.2.1 hric.2.2.1 hric.2.2.2 u
    have hind := end_to_end_fixed_time_T_query_bound_supported χ U_init hU_init U hU v₀ hv₀ (qW6893 T M ε) T hstep_all
    have hinit_eq : qW6893 T M ε 0 (fun _ : X => (none : Option Y)) = (1 + ε) * B := by
      have hno_coll : ¬ has2Coll (fun _ : X => (none : Option Y)) := by rintro ⟨_, _, _, _, h1, _⟩; simp at h1
      have hsz0 : dbSize (fun _ : X => (none : Option Y)) = 0 := by unfold dbSize; simp
      unfold qW6893; rw [if_neg hno_coll, hsz0]; unfold qF6893; simp only [Nat.cast_zero, sub_zero, add_zero]
      rw [qPhi6893_init hT_pos]; simp only [B]; ring
    rw [hinit_eq] at hind
    exact le_trans hmono_term (le_trans hind hinit_le_Bd)

/-- **HEADLINE UNCONDITIONAL `(6893 / 20000) * T^3 / 2^n` (`0.34465`) STANDARD BITSTRING XOR-QROM THEOREM:**
    For EVERY output bit length `n : Nat`, EVERY query count `T : Nat`, EVERY finite ancilla `A`,
    EVERY finite domain `X`, EVERY unitary algorithm `(U_init, U)`, EVERY normalized `v₀`, and
    EVERY deterministic output map `out : A → X × X`:
      `stdCollisionFindProb out (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T)`
      `  ≤ (√((6893 / 20000) * T^3 / 2^n) + √(12 / 2^n))^2`.
    Strictly beats Round 15's `7/20 = 0.3500` (`6893/20000 = 0.34465`, within `0.00022` of the exact
    `0.344429` quadratic-field continuum optimum) with ZERO `+O(T^2)` term! Pure standard axioms. -/
theorem unconditional_std_bitstring_xor_qrom_6893_20000_curve
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (n : Nat)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1)
    (T : Nat) (out : A → X × X) :
    stdCollisionFindProb out
        (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      (Real.sqrt ((6893 / 20000 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ)) +
        Real.sqrt (12 / ((2 ^ n : Nat) : ℝ))) ^ 2 := by
  let ψ_std := execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T
  have hnorm_std : ∑ a : A, ∑ x : X, ∑ y : Fin n → Bool, ∑ H : X → (Fin n → Bool),
      ‖ψ_std ⟨a, x, y, H⟩‖ ^ 2 = 1 :=
    execStdBitstringXorQROM_norm_sq n U_init hU_init U hU v₀ hv₀ T
  have hprob_nn : 0 ≤ stdCollisionFindProb out ψ_std := by
    unfold stdCollisionFindProb
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> simp [sq_nonneg]))))
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = ((2 ^ n : Nat) : ℝ) := by simp
  by_cases hT0 : T = 0
  · subst hT0
    have hcomp0 : compCollisionProb ψ_std = 0 := by
      classical
      unfold compCollisionProb ψ_std execStdBitstringXorQROM
      rw [globalExp_algUnitary_inv U_init hU_init, globalCompPot_uniform_init _ v₀ hv₀]
      have hno_coll : ¬ has2Coll (fun _ : X => (none : Option (Fin n → Bool))) := by
        rintro ⟨_, _, _, _, h1, _⟩; simp at h1
      simp [hno_coll]
    have hread := stdCollisionFindProb_sqrt_le out ψ_std hnorm_std
    rw [hcomp0, Real.sqrt_zero, zero_add, hcard] at hread
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hread 2
    rw [Real.sq_sqrt hprob_nn] at hsq; simpa using hsq
  · have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT0
    let Hmat := hadamardAlg (A := A) (X := X) n
    let ψ_ph := applyAlgUnitary Hmat ψ_std
    have hH_unit : Hmatᴴ * Hmat = 1 := hadamardAlg_unitary n
    have hU_init' : (Hmat * U_init)ᴴ * (Hmat * U_init) = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hmatᴴ, hH_unit, Matrix.one_mul, hU_init]
    have hU' : ∀ t, (Hmat * U t * Hmat)ᴴ * (Hmat * U t * Hmat) = 1 := by
      intro t
      calc (Hmat * U t * Hmat)ᴴ * (Hmat * U t * Hmat)
          = Hmatᴴ * ((U t)ᴴ * ((Hmatᴴ * Hmat) * (U t * Hmat))) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = Hmatᴴ * (((U t)ᴴ * U t) * Hmat) := by rw [hH_unit, Matrix.one_mul, Matrix.mul_assoc (U t)ᴴ]
        _ = 1 := by rw [hU t, Matrix.one_mul, hH_unit]
    have hψ_eq : ψ_ph = execFixedQROM (bitstringXorChar n) (fun t => Hmat * U t * Hmat)
        (applyAlgUnitary (Hmat * U_init) (uniformInitState v₀)) T :=
      hadamardAlg_conj_execStdBitstringXorQROM n U_init U v₀ T
    have hcomp_le : compCollisionProb ψ_ph ≤ (6893 / 20000 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) := by
      rw [hψ_eq, ← hcard]
      exact unconditional_comp_6893_20000_curve (bitstringXorChar n)
        (bitstringXorChar_sq n) (bitstringXorChar_balanced n)
        (Hmat * U_init) hU_init' (fun t => Hmat * U t * Hmat) hU' v₀ hv₀ T hT1
    have hnorm_ph : ∑ a : A, ∑ x : X, ∑ c : Fin n → Bool, ∑ H : X → (Fin n → Bool),
        ‖ψ_ph ⟨a, x, c, H⟩‖ ^ 2 = 1 := by
      have hnested : ∀ φ : GlobalState A X (Fin n → Bool),
          ∑ a : A, ∑ x : X, ∑ c : Fin n → Bool, ∑ H : X → (Fin n → Bool), ‖φ ⟨a, x, c, H⟩‖ ^ 2 =
            ∑ s : A × X × (Fin n → Bool) × (X → Fin n → Bool), ‖φ s‖ ^ 2 := fun φ => by
        rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro a _
        rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro x _
        rw [Fintype.sum_prod_type]
      rw [hnested, applyAlgUnitary_norm_sq Hmat hH_unit, ← hnested]; exact hnorm_std
    have hread := stdCollisionFindProb_sqrt_le out ψ_ph hnorm_ph
    rw [hcard] at hread
    have hprob_eq : stdCollisionFindProb out ψ_std = stdCollisionFindProb out ψ_ph :=
      (stdCollisionFindProb_hadamardAlg_inv n out ψ_std).symm
    have hsqrt_le : Real.sqrt (stdCollisionFindProb out ψ_std) ≤
        Real.sqrt ((6893 / 20000 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ)) +
          Real.sqrt (12 / ((2 ^ n : Nat) : ℝ)) := by
      rw [hprob_eq]; exact le_trans hread (add_le_add_right (Real.sqrt_le_sqrt hcomp_le) _)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt hprob_nn] at hsq

/-- **Sharpened Concrete 256-Bit Cryptographic-Security Corollary (`n = 256`, `T ≤ 2^64`):**
    Every `2^64`-query quantum algorithm in the 256-bit bitstring XOR-QROM finds a collision with
    probability at most `(346 / 1000) / 2^64` (strictly improving Round 15's `(352 / 1000) / 2^64`,
    Round 13's `(380 / 1000) / 2^64`, and Round 12's `(500 / 1000) / 2^64`). Pure standard axioms. -/
theorem concrete_256bit_qrom_2pow64_security_6893_20000
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (U_init : Matrix (AlgIdx A X (Fin 256 → Bool)) (AlgIdx A X (Fin 256 → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin 256 → Bool)) (AlgIdx A X (Fin 256 → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin 256 → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin 256 → Bool), ‖v₀ p‖ ^ 2 = 1)
    (T : Nat) (hT : T ≤ 2 ^ 64) (out : A → X × X) :
    stdCollisionFindProb out
        (execStdBitstringXorQROM 256 U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      (346 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := by
  have hmain := unconditional_std_bitstring_xor_qrom_6893_20000_curve 256 U_init hU_init U hU v₀ hv₀ T out
  have hTr : (T : ℝ) ≤ ((2 ^ 64 : Nat) : ℝ) := by exact_mod_cast hT
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have h256_pos : (0 : ℝ) < ((2 ^ 256 : Nat) : ℝ) := by positivity
  have hT3 : (T : ℝ) ^ 3 ≤ ((2 ^ 64 : Nat) : ℝ) ^ 3 := pow_le_pow_left₀ hT_nn hTr 3
  have hnum_le : (6893 / 20000 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ) ≤
      (6893 / 20000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := by
    rw [div_le_div_iff₀ h256_pos (by positivity)]
    have h1 : (6893 / 20000 : ℝ) * (T : ℝ) ^ 3 ≤ (6893 / 20000 : ℝ) * ((2 ^ 64 : Nat) : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hT3 (by norm_num)
    have h2 : (6893 / 20000 : ℝ) * ((2 ^ 64 : Nat) : ℝ) ^ 3 * ((2 ^ 64 : Nat) : ℝ) ≤
        (6893 / 20000 : ℝ) * ((2 ^ 256 : Nat) : ℝ) := by norm_num
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ((2 ^ 64 : Nat) : ℝ))
    linarith only [h3, h2]
  have hsq_a := Real.sqrt_le_sqrt hnum_le
  have hsq_b : Real.sqrt (12 / ((2 ^ 256 : Nat) : ℝ)) ≤ Real.sqrt ((1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) := by
    apply Real.sqrt_le_sqrt; rw [div_le_div_iff₀ h256_pos (by positivity)]; norm_num
  have hsum_sq : (Real.sqrt ((6893 / 20000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) +
      Real.sqrt ((1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ))) ^ 2 ≤ (346 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := by
    have h1 : Real.sqrt ((6893 / 20000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) ^ 2 = (6893 / 20000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) :=
      Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt ((1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) ^ 2 = (1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) :=
      Real.sq_sqrt (by positivity)
    have h12 : Real.sqrt ((6893 / 20000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) *
        Real.sqrt ((1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) ≤ (6 / 10000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      calc Real.sqrt (((6893 / 20000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) * ((1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)))
          ≤ Real.sqrt (((6 / 10000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) ^ 2) := by
            apply Real.sqrt_le_sqrt; ring_nf; norm_num
        _ = (6 / 10000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := Real.sqrt_sq (by positivity)
    nlinarith
  have hsq_le : (Real.sqrt ((6893 / 20000 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ)) +
        Real.sqrt (12 / ((2 ^ 256 : Nat) : ℝ))) ^ 2 ≤
      (Real.sqrt ((6893 / 20000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) +
        Real.sqrt ((1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (add_le_add hsq_a hsq_b) 2
  exact le_trans hmain (le_trans hsq_le hsum_sq)

end QROMExactConstants.ExactSharpUniversalDROBound
