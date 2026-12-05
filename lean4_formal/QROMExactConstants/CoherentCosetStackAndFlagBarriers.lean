/-
CoherentCosetStackAndFlagBarriers.lean
Round 20 (Module 34) — Exact Global Continuum Constant `C_stack* = 1 / (3 (3π/8 + 5/4 - √2)²)`
of the Coherent Subspace-Coset Stack Walk, Rational Piecewise-Constant Schedules (`251/800` &
`154557/500000 > 8/27`), Exact Finite Coset/Flag Linear Algebra & Phantom/Reorder Audits,
Exact `U(6)` Matrix & `6×12` Hybrid Value+Coset Unitarity Wall `≤ 1/√2`, Exact `T = 4` Golden-Ratio
Theorem `Y_{0,L}^*(4) = 7 + 3√5`, and Certified `T = 5` Interval `[15 + √221, 751351589/25000000]`.

Proved exclusively in pure standard axioms (`[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, zero `Lean.ofReduceBool`, zero `native_decide`, zero `maxHeartbeats`).

Credits:
- Coherent Subspace-Coset Stack Walk, continuum closed form, `U(6)` & `6×12` hybrid unitarity walls: Antigravity
- Global `1/(3 D²)` AM-GM proof, `251/800` rational schedule, phantom & reorder audits, exact `T = 4`
  golden-ratio certificate & `T = 5` rational discrete scalar DRO certificate: ChatGPT (`gpt-6.2-sol`)
- Two-phase constant-coin Pythagorean schedule analysis & flag-order lemmas (N1)/(N2): Claude (`Opus`)
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic
import QROMExactConstants.SubspaceSuperBHTEightTwentySevenths

namespace QROMExactConstants.CoherentCosetStackAndFlagBarriers

open Matrix BigOperators Real Complex
  QROMExactConstants.V3CircuitUnitary
  QROMExactConstants.SubspaceSuperBHTEightTwentySevenths

/-! ### Part 1: Exact Global Continuum Constant `C_stack* = 1 / (3 D²)` & Rational Schedules -/

/-- Exact constructive clean-to-hit gain rate `h(s) = √((1 - s)(1 + √(1 - s²)))`
    for velocity `s ∈ [0, 1]` in the Coherent Subspace-Coset Stack Walk. -/
noncomputable def cosetGain (s : ℝ) : ℝ :=
  Real.sqrt ((1 - s) * (1 + Real.sqrt (1 - s ^ 2)))

/-- Fundamental geometric constant `D_stack = 3π/8 + 5/4 - √2 ≈ 1.013883682723`. -/
noncomputable def D_stack : ℝ :=
  3 * Real.pi / 8 + 5 / 4 - Real.sqrt 2

/-- Exact global continuum optimum `C_stack* = 1 / (3 D_stack²) ≈ 0.324266794178`. -/
noncomputable def C_stack_star : ℝ :=
  1 / (3 * D_stack ^ 2)

/-- Dual calibration profile `Q(z)` for the global AM-GM proof of `C_stack* = 1 / (3 D²)`. -/
noncomputable def Q_stack (z : ℝ) : ℝ :=
  if z ≤ 1 / Real.sqrt 2 then 1 / Real.sqrt 2
  else 2 * Real.sqrt (1 - z ^ 2) - Real.sqrt 2 * (1 - z ^ 2)

/-- Antiderivative of `Q_stack` on `[1/√2, 1]`. -/
noncomputable def F_Q_hi (z : ℝ) : ℝ :=
  z * Real.sqrt (1 - z ^ 2) + Real.arcsin z - Real.sqrt 2 * (z - z ^ 3 / 3)

/-- Rational bounds on `√2`: `14142/10000 < √2 < 14143/10000`. -/
lemma sqrt2_bounds : (14142 / 10000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (14143 / 10000 : ℝ) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> nlinarith

/-- Sharp rational bracket for `D_stack`: `10137/10000 < D_stack < 10140/10000`. -/
lemma D_stack_bounds : (10137 / 10000 : ℝ) < D_stack ∧ D_stack < (10140 / 10000 : ℝ) := by
  unfold D_stack
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have ⟨hs2_lo, hs2_hi⟩ := sqrt2_bounds
  constructor <;> linarith

/-- Exact algebraic equivalence between the Pontryagin ratio `(π/8 + 5/12 - √2/3) / D³`
    and the simplified global optimum `1 / (3 D²)`. -/
theorem C_stack_star_eq_pontryagin_ratio :
    C_stack_star = (Real.pi / 8 + 5 / 12 - Real.sqrt 2 / 3) / D_stack ^ 3 := by
  unfold C_stack_star
  have hD_pos : 0 < D_stack := lt_trans (by norm_num) D_stack_bounds.1
  have hD_ne : D_stack ≠ 0 := ne_of_gt hD_pos
  have hnum : Real.pi / 8 + 5 / 12 - Real.sqrt 2 / 3 = D_stack / 3 := by
    unfold D_stack; ring
  rw [hnum]
  field_simp [hD_ne]; ring

/-- Exact rational parameterization of `cosetGain`: under `s = 2b / (1 + b²)` (`b ∈ [0, 1]`),
    `cosetGain s = √2 * (1 - b) / (1 + b²)`. -/
theorem cosetGain_param {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    cosetGain (2 * b / (1 + b ^ 2)) = Real.sqrt 2 * (1 - b) / (1 + b ^ 2) := by
  unfold cosetGain
  have hden : 0 < 1 + b ^ 2 := by positivity
  have hden_ne : 1 + b ^ 2 ≠ 0 := ne_of_gt hden
  have h1mb2 : 0 ≤ 1 - b ^ 2 := by nlinarith
  have h1ms2 : 1 - (2 * b / (1 + b ^ 2)) ^ 2 = ((1 - b ^ 2) / (1 + b ^ 2)) ^ 2 := by
    field_simp [hden_ne]; ring
  rw [h1ms2, Real.sqrt_sq (div_nonneg h1mb2 (le_of_lt hden))]
  have hprod : (1 - 2 * b / (1 + b ^ 2)) * (1 + (1 - b ^ 2) / (1 + b ^ 2)) =
      (Real.sqrt 2 * (1 - b) / (1 + b ^ 2)) ^ 2 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hden_ne]
    rw [mul_pow, hs2]; ring
  rw [hprod]
  exact Real.sqrt_sq (div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (by linarith)) (le_of_lt hden))

/-- **Pointwise Global AM-GM Calibration Inequality:**
    For ALL `z ∈ [0, 1]` and ALL `b ∈ [0, 1]` (putting `s = 2b / (1 + b²)`),
      `Q_stack z * cosetGain s ≤ 1 - z² * s`. -/
theorem coset_pointwise_amgm_bound {z b : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    let s := 2 * b / (1 + b ^ 2)
    Q_stack z * cosetGain s ≤ 1 - z ^ 2 * s := by
  intro s
  have hden : 0 < 1 + b ^ 2 := by positivity
  have hden_ne : 1 + b ^ 2 ≠ 0 := ne_of_gt hden
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1mz2 : 0 ≤ 1 - z ^ 2 := by
    have hz2 : z ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith only [hz0]) hz1
    linarith only [hz2]
  rw [cosetGain_param hb0 hb1, ← sub_nonneg]
  have hs_mul : 1 - z ^ 2 * s = (1 + b ^ 2 - z ^ 2 * (2 * b)) / (1 + b ^ 2) := by
    simp only [s]
    rw [mul_div_assoc', sub_eq_iff_eq_add, ← add_div, eq_div_iff hden_ne]; ring
  rw [hs_mul, mul_div_assoc', ← sub_div]
  clear hs_mul
  apply div_nonneg _ (le_of_lt hden)
  have hre : 1 + b ^ 2 - z ^ 2 * (2 * b) - Q_stack z * (Real.sqrt 2 * (1 - b)) =
      (1 - b) ^ 2 + 2 * b * (1 - z ^ 2) - (Q_stack z * Real.sqrt 2) * (1 - b) := by ring
  rw [hre]
  clear hre
  unfold Q_stack
  split_ifs with hzl
  · have hmul : (1 / Real.sqrt 2) * Real.sqrt 2 = 1 := div_mul_cancel₀ 1 (ne_of_gt hs2_pos)
    rw [hmul]
    have hz2_le : z ^ 2 ≤ 1 / 2 := by
      have h1 : z * Real.sqrt 2 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hzl (le_of_lt hs2_pos)
        rwa [hmul] at this
      have hnn : 0 ≤ z * Real.sqrt 2 := mul_nonneg hz0 (le_of_lt hs2_pos)
      have h2 : (z * Real.sqrt 2) ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith only [hnn]) h1
      rw [mul_pow, hs2_sq] at h2
      linarith only [h2]
    have hterm : b ≤ 2 * b * (1 - z ^ 2) := by
      have hhalf : (1 / 2 : ℝ) ≤ 1 - z ^ 2 := by linarith only [hz2_le]
      have h2b : 0 ≤ 2 * b := by linarith only [hb0]
      have hmul2 := mul_le_mul_of_nonneg_left hhalf h2b
      linarith only [hmul2]
    have hid : (1 - b) ^ 2 + b - 1 * (1 - b) = b ^ 2 := by ring
    linarith only [hterm, hid, sq_nonneg b]
  · have h1 : (2 * Real.sqrt (1 - z ^ 2) - Real.sqrt 2 * (1 - z ^ 2)) * Real.sqrt 2 =
        2 * Real.sqrt (2 * (1 - z ^ 2)) - 2 * (1 - z ^ 2) := by
      rw [sub_mul, mul_assoc, mul_comm (Real.sqrt (1 - z ^ 2)) (Real.sqrt 2),
          ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : Real.sqrt 2 * (1 - z ^ 2) * Real.sqrt 2 = Real.sqrt 2 ^ 2 * (1 - z ^ 2) := by ring
      rw [h2, hs2_sq]
    rw [h1]
    have hr : Real.sqrt (2 * (1 - z ^ 2)) ^ 2 = 2 * (1 - z ^ 2) :=
      Real.sq_sqrt (by linarith only [h1mz2])
    have hid : (1 - b) ^ 2 + 2 * b * (1 - z ^ 2) -
        (2 * Real.sqrt (2 * (1 - z ^ 2)) - 2 * (1 - z ^ 2)) * (1 - b) =
        ((1 - b) - Real.sqrt (2 * (1 - z ^ 2))) ^ 2 + (2 * (1 - z ^ 2) - Real.sqrt (2 * (1 - z ^ 2)) ^ 2) := by
      ring
    rw [hid, hr, sub_self, add_zero]
    exact sq_nonneg _

/-- Exact derivative and definite integral of `Q_stack` on `[0, 1]`:
    `F_Q_hi` has derivative `Q_stack z` on `(1/√2, 1)` and `(1/√2) * (1/√2) + (F_Q_hi 1 - F_Q_hi (1/√2)) = (2/3) * D_stack`. -/
theorem Q_stack_exact_integral_and_deriv :
    (∀ z : ℝ, 1 / Real.sqrt 2 < z → z < 1 → HasDerivAt F_Q_hi (Q_stack z) z) ∧
    (1 / Real.sqrt 2) * (1 / Real.sqrt 2) + (F_Q_hi 1 - F_Q_hi (1 / Real.sqrt 2)) =
      2 * D_stack / 3 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2_pos
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · intro z hz_lo hz_hi
    have hz_pos : 0 < z := lt_trans (by positivity) hz_lo
    have h1mz2_pos : 0 < 1 - z ^ 2 := by nlinarith only [hz_pos, hz_hi]
    have h1mz2_ne : 1 - z ^ 2 ≠ 0 := ne_of_gt h1mz2_pos
    have hrad_pos : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr h1mz2_pos
    have hrad_ne : Real.sqrt (1 - z ^ 2) ≠ 0 := ne_of_gt hrad_pos
    have hrad_sq : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (le_of_lt h1mz2_pos)
    have hd_inner : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * z) z := by
      have h := (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_pow 2 z)
      convert h using 1; ring
    have hd_sqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
        ((-2 * z) / (2 * Real.sqrt (1 - z ^ 2))) z :=
      hd_inner.sqrt h1mz2_ne
    have hd_prod : HasDerivAt (fun x : ℝ => x * Real.sqrt (1 - x ^ 2))
        (1 * Real.sqrt (1 - z ^ 2) + z * ((-2 * z) / (2 * Real.sqrt (1 - z ^ 2)))) z :=
      (hasDerivAt_id z).mul hd_sqrt
    have hd_asin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - z ^ 2)) z := by
      have h := Real.hasDerivAt_arcsin (by linarith only [hz_pos] : z ≠ -1) (ne_of_lt hz_hi)
      simpa [one_div] using h
    have hd_poly : HasDerivAt (fun x : ℝ => Real.sqrt 2 * (x - x ^ 3 / 3))
        (Real.sqrt 2 * (1 - z ^ 2)) z := by
      have h := ((hasDerivAt_id z).sub ((hasDerivAt_pow 3 z).div_const 3)).const_mul (Real.sqrt 2)
      convert h using 1; ring
    have hd_all := (hd_prod.add hd_asin).sub hd_poly
    unfold F_Q_hi Q_stack
    rw [if_neg (not_le.mpr hz_lo)]
    convert hd_all using 1
    field_simp [hrad_ne]
    generalize hrad : Real.sqrt (1 - z ^ 2) = r
    have hr2 : r ^ 2 = 1 - z ^ 2 := hrad ▸ hrad_sq
    have hr3 : r ^ 3 = r * (1 - z ^ 2) := by rw [pow_succ, hr2]; ring
    ring_nf; rw [hr3]; ring
  · unfold F_Q_hi D_stack
    have hinv2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, hs2_sq]
    have h1m : 1 - (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by linarith only [hinv2]
    have hsqrt_half : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hasin1 : Real.arcsin 1 = Real.pi / 2 := Real.arcsin_one
    have hasin_h : Real.arcsin (1 / Real.sqrt 2) = Real.pi / 4 := by
      have heq : (1 / Real.sqrt 2 : ℝ) = Real.sin (Real.pi / 4) := by
        rw [Real.sin_pi_div_four]
        field_simp [hs2_ne]
      rw [heq, Real.arcsin_sin (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])]
    have hcube : Real.sqrt 2 * (1 / Real.sqrt 2 - (1 / Real.sqrt 2) ^ 3 / 3) = 5 / 6 := by
      have h3 : (1 / Real.sqrt 2) ^ 3 = 1 / (2 * Real.sqrt 2) := by
        rw [div_pow, one_pow, pow_succ, hs2_sq]
      rw [h3]; field_simp [hs2_ne]; ring
    rw [h1m, hsqrt_half, hasin1, hasin_h, hcube]
    have hprod_half : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [show (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / Real.sqrt 2 ^ 2 by ring, hs2_sq]
    rw [hprod_half]
    simp only [one_pow, sub_self, Real.sqrt_zero, mul_zero, zero_add]
    ring

/-- **Global Cubic Maximizer (`a² - (2D/3) a³ ≤ 1/(3 D²) = C_stack*`):**
    Completes the global optimality proof of `C_stack* = 1 / (3 D²)` for ALL `a ≥ 0`,
    with exact equality at `a = 1 / D_stack`. -/
theorem coset_cubic_upper_bound {a : ℝ} (ha : 0 ≤ a) :
    a ^ 2 - (2 * D_stack / 3) * a ^ 3 ≤ C_stack_star := by
  unfold C_stack_star
  have hD_pos : 0 < D_stack := lt_trans (by norm_num) D_stack_bounds.1
  have hD_ne : D_stack ≠ 0 := ne_of_gt hD_pos
  have hdiff : 1 / (3 * D_stack ^ 2) - (a ^ 2 - (2 * D_stack / 3) * a ^ 3) =
      (1 - D_stack * a) ^ 2 * (1 + 2 * D_stack * a) / (3 * D_stack ^ 2) := by
    field_simp [hD_ne]; ring
  have hnn : 0 ≤ (1 - D_stack * a) ^ 2 * (1 + 2 * D_stack * a) / (3 * D_stack ^ 2) := by
    have h1 : 0 ≤ 1 + 2 * D_stack * a := by positivity
    positivity
  linarith [hdiff, hnn]

/-- Exact attainment of the global cubic upper bound at `a = 1 / D_stack`. -/
theorem coset_cubic_exact_at_opt :
    (1 / D_stack) ^ 2 - (2 * D_stack / 3) * (1 / D_stack) ^ 3 = C_stack_star := by
  unfold C_stack_star
  have hD_ne : D_stack ≠ 0 := ne_of_gt (lt_trans (by norm_num) D_stack_bounds.1)
  field_simp [hD_ne]; ring

/-- **Ultra-Simple 2-Phase Rational Schedule (`s₁ = 24/25` on `[0, 3/8]`, `s₂ = 0` identity on `[3/8, 1]`):**
    Uses ONLY the pure rational Pythagorean `(7, 24, 25)` clean coin and Phase-2 identity/sign-flip,
    achieving exact rational continuum constant `154557/500000 = 0.309114 > 3/10 > 8/27`! -/
theorem two_phase_24_25_exact_action :
    (7 / 25 : ℝ) ^ 2 + (24 / 25 : ℝ) ^ 2 = 1 ∧
    cosetGain (24 / 25) = (4 / 25 : ℝ) * Real.sqrt 2 ∧
    cosetGain 0 = Real.sqrt 2 ∧
    let h₁ := cosetGain (24 / 25)
    let B := cosetGain 0 * (5 / 8 : ℝ)
    (24 / 25 : ℝ) * (h₁ ^ 2 * (3 / 8 : ℝ) ^ 3 / 3 + h₁ * B * (3 / 8 : ℝ) ^ 2 + B ^ 2 * (3 / 8 : ℝ)) =
      (154557 / 500000 : ℝ) := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hg1 : cosetGain (24 / 25) = (4 / 25 : ℝ) * Real.sqrt 2 := by
    have hp := cosetGain_param (b := 3 / 4) (by norm_num) (by norm_num)
    have hval : (2 * (3 / 4 : ℝ) / (1 + (3 / 4 : ℝ) ^ 2)) = (24 / 25 : ℝ) := by norm_num
    rw [hval] at hp
    rw [hp]; ring
  have hg0 : cosetGain 0 = Real.sqrt 2 := by
    unfold cosetGain; norm_num
  refine ⟨by norm_num, hg1, hg0, ?_⟩
  dsimp only
  rw [hg1, hg0]
  ring_nf; rw [hs2_sq]; norm_num

/-- **3-Phase Rational Schedule (`s = 1, 3/5, 0` on durations `1/5, 1/4, 11/20` — ChatGPT):**
    Uses ONLY pure push (`s = 1`), the `(3, 4, 5)` Pythagorean coin (`s = 3/5`), and Phase-3 identity (`s = 0`),
    with final rank density `7/20 = 0.35`, achieving exact rational action **`251 / 800 = 0.31375 > 31/100 > 8/27`**! -/
theorem three_phase_3_5_exact_action :
    (4 / 5 : ℝ) ^ 2 + (3 / 5 : ℝ) ^ 2 = 1 ∧
    cosetGain 1 = 0 ∧
    cosetGain (3 / 5) = (3 / 5 : ℝ) * Real.sqrt 2 ∧
    cosetGain 0 = Real.sqrt 2 ∧
    (1 : ℝ) * (1 / 5 : ℝ) + (3 / 5 : ℝ) * (1 / 4 : ℝ) + 0 * (11 / 20 : ℝ) = (7 / 20 : ℝ) ∧
    let h₂ := cosetGain (3 / 5)
    let A_mid := cosetGain 0 * (11 / 20 : ℝ)
    let A_top := A_mid + h₂ * (1 / 4 : ℝ)
    (1 : ℝ) * (1 / 5 : ℝ) * A_top ^ 2 +
      (3 / 5 : ℝ) * (A_mid ^ 2 * (1 / 4 : ℝ) + A_mid * h₂ * (1 / 4 : ℝ) ^ 2 + h₂ ^ 2 * (1 / 4 : ℝ) ^ 3 / 3) =
      (251 / 800 : ℝ) := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hg1 : cosetGain 1 = 0 := by unfold cosetGain; norm_num
  have hg2 : cosetGain (3 / 5) = (3 / 5 : ℝ) * Real.sqrt 2 := by
    have hp := cosetGain_param (b := 1 / 3) (by norm_num) (by norm_num)
    have hval : (2 * (1 / 3 : ℝ) / (1 + (1 / 3 : ℝ) ^ 2)) = (3 / 5 : ℝ) := by norm_num
    rw [hval] at hp
    rw [hp]; ring
  have hg0 : cosetGain 0 = Real.sqrt 2 := by unfold cosetGain; norm_num
  refine ⟨by norm_num, hg1, hg2, hg0, by norm_num, ?_⟩
  dsimp only
  rw [hg2, hg0]
  ring_nf; rw [hs2_sq]; norm_num

/-- **Strict 9-Point Round 20 Constant Hierarchy (Shrinking `[8/27, 40/117]` by 61%):**
    `8/27 < 3/10 < 154557/500000 < 31/100 < 251/800 < 324/1000 < C_stack* < 325/1000 < 40/117`. -/
theorem round20_exact_constant_ordering :
    (8 / 27 : ℝ) < (3 / 10 : ℝ) ∧
    (3 / 10 : ℝ) < (154557 / 500000 : ℝ) ∧
    (154557 / 500000 : ℝ) < (31 / 100 : ℝ) ∧
    (31 / 100 : ℝ) < (251 / 800 : ℝ) ∧
    (251 / 800 : ℝ) < (324 / 1000 : ℝ) ∧
    (324 / 1000 : ℝ) < C_stack_star ∧
    C_stack_star < (325 / 1000 : ℝ) ∧
    (325 / 1000 : ℝ) < (40 / 117 : ℝ) := by
  have ⟨hD_lo, hD_hi⟩ := D_stack_bounds
  have hD_pos : 0 < D_stack := lt_trans (by norm_num) hD_lo
  have hD2_pos : 0 < 3 * D_stack ^ 2 := by positivity
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  · unfold C_stack_star
    rw [lt_div_iff₀ hD2_pos]
    nlinarith only [hD_lo, hD_hi]
  · unfold C_stack_star
    rw [div_lt_iff₀ hD2_pos]
    nlinarith only [hD_lo, hD_hi]

/-! ### Part 2: Exact Finite Coset States on `Fin n → Bool`, Flag Readout, Phantom & Reorder Audits -/

/-- An `𝔽₂`-linear subgroup `L ⊆ Fin n → Bool` (closed under `xorVec` and containing `zeroY n`). -/
structure BinarySubspace (n : Nat) where
  carrier : Finset (Fin n → Bool)
  zero_mem : zeroY n ∈ carrier
  xor_mem : ∀ {a b}, a ∈ carrier → b ∈ carrier → xorVec a b ∈ carrier

/-- Shifted coset `L ⊕ s := { u ⊕ s | u ∈ L }`. -/
def cosetFinset {n : Nat} (L : BinarySubspace n) (s : Fin n → Bool) : Finset (Fin n → Bool) :=
  L.carrier.image (fun u => xorVec u s)

lemma mem_cosetFinset_iff {n : Nat} (L : BinarySubspace n) (s y : Fin n → Bool) :
    y ∈ cosetFinset L s ↔ xorVec y s ∈ L.carrier := by
  unfold cosetFinset
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rwa [xorVec_cancel_right]
  · intro h
    exact ⟨xorVec y s, h, xorVec_cancel_right y s⟩

lemma cosetFinset_eq_of_mem {n : Nat} (L : BinarySubspace n) {h : Fin n → Bool}
    (hh : h ∈ L.carrier) : cosetFinset L h = L.carrier := by
  ext y
  rw [mem_cosetFinset_iff]
  constructor
  · intro hy
    have h1 := L.xor_mem hy hh
    rwa [xorVec_cancel_right] at h1
  · intro hy
    exact L.xor_mem hy hh

lemma cosetFinset_disjoint_of_not_mem {n : Nat} (L : BinarySubspace n) {h : Fin n → Bool}
    (hh : h ∉ L.carrier) : Disjoint L.carrier (cosetFinset L h) := by
  rw [Finset.disjoint_left]
  intro y hy hyh
  rw [mem_cosetFinset_iff] at hyh
  have h1 := L.xor_mem hy hyh
  rw [xorVec_cancel_left] at h1
  exact hh h1

/-- Normalized uniform coset state `|L ⊕ s⟩` on `Fin n → Bool`. -/
noncomputable def cosetVec {n : Nat} (L : BinarySubspace n) (s : Fin n → Bool) :
    (Fin n → Bool) → ℝ :=
  fun y => if y ∈ cosetFinset L s then 1 / Real.sqrt (L.carrier.card : ℝ) else 0

/-- **Exact XOR-Oracle Action on Coset States (Clean PUSH / POP Orthogonality & `+1` Eigenstate):**
    Under `O_h : y ↦ y ⊕ h`:
    1. `O_h |L ⊕ s⟩ = |L ⊕ (s ⊕ h)⟩` identically;
    2. If `h ∈ L` (true hit or phantom), `O_h |L⟩ = |L⟩` (`+1` eigenstate for HOLD);
    3. If `h ∉ L` (clean PUSH/POP miss), `⟨L | O_h | L⟩ = 0` (exact orthogonality between
       clean PUSH `|L_{r-1}⟩` and clean POP `|L_{r-1} ⊕ s_r⟩` at stack height `r - 1`!). -/
theorem xor_action_on_cosetVec {n : Nat} (L : BinarySubspace n) (s h : Fin n → Bool) :
    (fun y => cosetVec L s (xorVec y h)) = cosetVec L (xorVec s h) := by
  funext y
  unfold cosetVec
  have hiff : xorVec y h ∈ cosetFinset L s ↔ y ∈ cosetFinset L (xorVec s h) := by
    rw [mem_cosetFinset_iff, mem_cosetFinset_iff, xorVec_assoc, xorVec_comm h s]
  by_cases hm : y ∈ cosetFinset L (xorVec s h)
  · rw [if_pos (hiff.mpr hm), if_pos hm]
  · rw [if_neg (mt hiff.mp hm), if_neg hm]

theorem cosetVec_hit_eigenstate_and_miss_orthogonal {n : Nat} (L : BinarySubspace n)
    (h : Fin n → Bool) :
    (h ∈ L.carrier → (fun y => cosetVec L (zeroY n) (xorVec y h)) = cosetVec L (zeroY n)) ∧
    (h ∉ L.carrier → ∑ y : Fin n → Bool, cosetVec L (zeroY n) y * cosetVec L h y = 0) := by
  constructor
  · intro hh
    rw [xor_action_on_cosetVec, xorVec_zero_left]
    funext y
    unfold cosetVec
    rw [cosetFinset_eq_of_mem L hh, cosetFinset_eq_of_mem L L.zero_mem]
  · intro hh
    apply Finset.sum_eq_zero
    intro y _
    unfold cosetVec
    rw [cosetFinset_eq_of_mem L L.zero_mem]
    by_cases hy : y ∈ L.carrier
    · have hny : y ∉ cosetFinset L h :=
        Finset.disjoint_left.mp (cosetFinset_disjoint_of_not_mem L hh) hy
      simp [hy, hny]
    · simp [hy]

/-- Prefix subspace `L_j = span(tab 0, ..., tab (j-1))` for `j ≤ r`. -/
def prefixSpan {r n : Nat} (tab : Fin r → (Fin n → Bool)) (j : Nat) (hj : j ≤ r) :
    Finset (Fin n → Bool) :=
  spanW (fun i : Fin j => tab ⟨i.val, lt_of_lt_of_le i.isLt hj⟩)

/-- **Exact Unique Flag Readout on True Hits:**
    If `tab : Fin r → (Fin n → Bool)` is a linearly independent flag (`∀ k, tab k ∉ L_k`),
    then for every true collision value `v = tab k`, `k` is UNIQUELY characterized as the
    smallest prefix index `j` with `v ∈ L_{j+1}` (i.e., `v ∈ L_{k+1}` and `v ∉ L_j` for all `j ≤ k`). -/
theorem flag_readout_unique_on_true_hit {r n : Nat} (tab : Fin r → (Fin n → Bool))
    (hind : ∀ (k : Fin r), tab k ∉ prefixSpan tab k.val (le_of_lt k.isLt))
    (k : Fin r) :
    tab k ∈ prefixSpan tab (k.val + 1) k.isLt ∧
    ∀ (j : Nat) (hj : j ≤ k.val), tab k ∉ prefixSpan tab j (le_trans hj (le_of_lt k.isLt)) := by
  constructor
  · unfold prefixSpan
    exact tab_mem_spanW (fun i : Fin (k.val + 1) => tab ⟨i.val, lt_of_lt_of_le i.isLt k.isLt⟩)
      ⟨k.val, Nat.lt_succ_self k.val⟩
  · intro j hj hmem
    apply hind k
    unfold prefixSpan spanW at hmem ⊢
    rcases Finset.mem_image.mp hmem with ⟨c, _, hc⟩
    refine Finset.mem_image.mpr ⟨fun i : Fin k.val => if hi : i.val < j then c ⟨i.val, hi⟩ else false,
      Finset.mem_univ _, ?_⟩
    rw [← hc]
    funext b
    unfold xorSum
    have hcard :
        (Finset.filter (fun i : Fin k.val =>
          ((if hi : i.val < j then c ⟨i.val, hi⟩ else false) && tab ⟨i.val, lt_trans i.isLt k.isLt⟩ b) = true)
          Finset.univ).card =
        (Finset.filter (fun i : Fin j => (c i && tab ⟨i.val, lt_of_lt_of_le i.isLt (le_trans hj (le_of_lt k.isLt))⟩ b) = true)
          Finset.univ).card := by
      symm
      apply Finset.card_bij (fun (i : Fin j) _ => (⟨i.val, lt_of_lt_of_le i.isLt hj⟩ : Fin k.val))
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simp [i.isLt, hi]
      · intro i₁ _ i₂ _ heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_cases hij : i.val < j
        · refine ⟨⟨i.val, hij⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [hij] using hi
        · simp [hij] at hi
    simp only [hcard]

/-- **Phantom Audit Counterexample (ChatGPT Audit Q1):**
    On `n = 2`, with linearly independent `tab = (e₁, e₂)` and phantom `v = e₁ ⊕ e₂`,
    we have `v ∈ L₂ \ L₁` so the 1-query minimal-rank rule returns `k = 2`, yet `v ≠ tab 0`
    and `v ≠ tab 1` — proving `+2`-query verified readout is needed for zero false positives! -/
theorem one_query_readout_phantom_counterexample :
    let e1 : Fin 2 → Bool := fun i => i.val == 0
    let e2 : Fin 2 → Bool := fun i => i.val == 1
    let tab : Fin 2 → (Fin 2 → Bool) := fun j => if j.val = 0 then e1 else e2
    let v : Fin 2 → Bool := xorVec e1 e2
    v ∈ prefixSpan tab 2 (le_refl 2) ∧
    v ∉ prefixSpan tab 1 (by omega) ∧
    v ≠ tab 0 ∧ v ≠ tab 1 := by
  intro e1 e2 tab v
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold prefixSpan spanW
    refine Finset.mem_image.mpr ⟨fun _ => true, Finset.mem_univ _, ?_⟩
    funext b; fin_cases b <;> decide
  · unfold prefixSpan spanW
    intro h
    rcases Finset.mem_image.mp h with ⟨c, _, hc⟩
    have h1 := congrFun hc ⟨1, by omega⟩
    have hc1 : ∀ b : Bool, xorSum (fun i : Fin 1 => tab ⟨i.val, by omega⟩) (fun _ => b) ⟨1, by omega⟩ = false := by
      intro b; cases b <;> decide
    have hceq : c = fun _ => c ⟨0, by omega⟩ := by funext i; fin_cases i; rfl
    rw [hceq, hc1 (c ⟨0, by omega⟩)] at h1
    exact Bool.noConfusion h1
  · intro h; have h1 := congrFun h ⟨1, by omega⟩; exact Bool.noConfusion h1
  · intro h; have h1 := congrFun h ⟨0, by omega⟩; exact Bool.noConfusion h1

/-- **Flag Reorder Obstruction Witness (ChatGPT Q3 & Claude N2):**
    The two linearly independent assignments `(e₁, e₂)` and `(e₁, e₁ ⊕ e₂)` in `𝔽₂²` produce the
    EXACT SAME `(a, b)` coset record (`L₁ = span(e₁)`, nonzero coset `L₁ ⊕ e₂ = L₁ ⊕ (e₁ ⊕ e₂)`),
    yet require STRICTLY DISTINCT `(b, a)` first spans (`span(e₂) ≠ span(e₁ ⊕ e₂)`). -/
theorem flag_reorder_counterexample :
    let e1 : Fin 2 → Bool := fun i => i.val == 0
    let e2 : Fin 2 → Bool := fun i => i.val == 1
    let e3 : Fin 2 → Bool := xorVec e1 e2
    let L1 : BinarySubspace 2 :=
      ⟨{zeroY 2, e1}, by simp, by
        intro a b ha hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · left; exact xorVec_self _
        · right; exact xorVec_zero_left _
        · right; exact xorVec_zero_right _
        · left; exact xorVec_self _⟩
    cosetFinset L1 e2 = cosetFinset L1 e3 ∧
    ({zeroY 2, e2} : Finset (Fin 2 → Bool)) ≠ {zeroY 2, e3} := by
  intro e1 e2 e3 L1
  constructor
  · ext y
    rw [mem_cosetFinset_iff, mem_cosetFinset_iff]
    change xorVec y e2 ∈ ({zeroY 2, e1} : Finset _) ↔ xorVec y e3 ∈ ({zeroY 2, e1} : Finset _)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (h | h)
    · right
      have hy : y = e2 := by rw [← xorVec_cancel_right y e2, h, xorVec_zero_left]
      subst hy; rw [show e3 = xorVec e1 e2 from rfl, xorVec_comm e1 e2, xorVec_cancel_left]
    · left
      have hy : y = e3 := by rw [← xorVec_cancel_right y e2, h]
      subst hy; exact xorVec_self _
    · right
      have hy : y = e3 := by rw [← xorVec_cancel_right y e3, h, xorVec_zero_left]
      subst hy; rw [show e3 = xorVec e1 e2 from rfl, xorVec_cancel_right]
    · left
      have hy : y = e2 := by
        rw [← xorVec_cancel_right y e3, h]
        rw [show e3 = xorVec e1 e2 from rfl, xorVec_cancel_left]
      subst hy; exact xorVec_self _
  · intro heq
    have hm : e2 ∈ ({zeroY 2, e3} : Finset (Fin 2 → Bool)) := by
      rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact Bool.noConfusion (congrFun h ⟨1, by omega⟩)
    · exact Bool.noConfusion (congrFun h ⟨0, by omega⟩)

/-! ### Part 3: Exact `U(6)` Matrix Trace-Norm Theorem & `6×12` Hybrid Value+Coset Unitarity Wall -/

/-- Integer-scaled 6-cycle matrix `24 * M6Rat` (`24` on diagonal, `12` on `C₆` edges, `0` else)
    and integer-scaled spectral weights `(8, 3, 9, 1, 3, 0)` so kernel `decide` runs in < 1ms! -/
def M6Int24 (i j : Fin 6) : ℤ :=
  if i = j then 24
  else if (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val then 12
  else 0

def M6NumZ : Fin 6 → Fin 6 → ℤ
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, i => match i.val with | 0 => 2 | 1 => 1 | 2 => -1 | 3 => -2 | 4 => -1 | _ => 1
  | ⟨2, _⟩, i => match i.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => -1 | _ => -1
  | ⟨3, _⟩, i => match i.val with | 0 => 2 | 1 => -1 | 2 => -1 | 3 => 2 | 4 => -1 | _ => -1
  | ⟨4, _⟩, i => match i.val with | 0 => 0 | 1 => 1 | 2 => -1 | 3 => 0 | 4 => 1 | _ => -1
  | ⟨5, _⟩, i => match i.val with | 0 => 1 | 1 => -1 | 2 => 1 | 3 => -1 | 4 => 1 | _ => -1

def M6Weight24 : Fin 6 → ℤ
  | ⟨0, _⟩ => 8
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 9
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 0

lemma M6Int24_spectral_Z (i j : Fin 6) :
    M6Int24 i j = ∑ k : Fin 6, M6Weight24 k * M6NumZ k i * M6NumZ k j := by
  rw [Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> decide

/-- Exact 6-cycle coset overlap operator `M₆ = (1/√2) I₆ + (1/(2√2)) A(C₆)` in cyclic vertex order
    on `Fin 6` (modeling the 6 rank-2 flag states `{A(e₁), A(e₂), A(e₃), B(e₁), B(e₂), B(e₃)}`). -/
noncomputable def M6Mat : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => (M6Int24 i j : ℝ) / (24 * Real.sqrt 2)

/-- Explicit 6 eigenvalues of `M₆`: `(√2, 3/(2√2), 3/(2√2), 1/(2√2), 1/(2√2), 0)`. -/
noncomputable def M6Eigval : Fin 6 → ℝ
  | ⟨0, _⟩ => Real.sqrt 2
  | ⟨1, _⟩ => 3 / (2 * Real.sqrt 2)
  | ⟨2, _⟩ => 3 / (2 * Real.sqrt 2)
  | ⟨3, _⟩ => 1 / (2 * Real.sqrt 2)
  | ⟨4, _⟩ => 1 / (2 * Real.sqrt 2)
  | ⟨5, _⟩ => 0

/-- Explicit orthonormal real eigenbasis of `C₆` on `Fin 6`. -/
noncomputable def M6Eigvec (k : Fin 6) (i : Fin 6) : ℝ :=
  (M6NumZ k i : ℝ) / match k with
    | ⟨0, _⟩ => Real.sqrt 6
    | ⟨1, _⟩ => Real.sqrt 12
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => Real.sqrt 12
    | ⟨4, _⟩ => 2
    | ⟨5, _⟩ => Real.sqrt 6

lemma M6Eigvec_norm_sq (k : Fin 6) : ∑ i : Fin 6, M6Eigvec k i ^ 2 = 1 := by
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hs6_ne : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs12_ne : Real.sqrt 12 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  fin_cases k <;> simp only [Fin.sum_univ_six, M6Eigvec, M6NumZ] <;> norm_num <;>
    (try field_simp [hs6_ne, hs12_ne]) <;> nlinarith [hs6, hs12]

lemma M6Eigval_nonneg (k : Fin 6) : 0 ≤ M6Eigval k := by
  fin_cases k <;> simp only [M6Eigval] <;> positivity

lemma M6Eigval_sum : ∑ k : Fin 6, M6Eigval k = 6 / Real.sqrt 2 := by
  simp only [Fin.sum_univ_six, M6Eigval]
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : Real.sqrt 2 * (2 * Real.sqrt 2) = 4 := by
    calc Real.sqrt 2 * (2 * Real.sqrt 2) = 2 * Real.sqrt 2 ^ 2 := by ring
      _ = 4 := by rw [hs2_sq]; norm_num
  field_simp [hs2_ne]
  rw [h1]; ring

/-- Exact spectral decomposition `M₆(i, j) = ∑_k λ_k e_k(i) e_k(j)` (zero error, instant!). -/
theorem M6Mat_spectral_decomp (i j : Fin 6) :
    M6Mat i j = ∑ k : Fin 6, M6Eigval k * M6Eigvec k i * M6Eigvec k j := by
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs6_ne : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs12_ne : Real.sqrt 12 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs12_sq : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hz : (M6Int24 i j : ℝ) = ∑ k : Fin 6, (M6Weight24 k : ℝ) * (M6NumZ k i : ℝ) * (M6NumZ k j : ℝ) := by
    exact_mod_cast M6Int24_spectral_Z i j
  simp only [M6Mat, Matrix.of_apply, hz, Finset.sum_div]
  apply Finset.sum_congr rfl; intro k _
  have hrew : ∀ (w lam d a b : ℝ), d ≠ 0 → Real.sqrt 2 ≠ 0 →
      w / (24 * Real.sqrt 2) = lam / (d ^ 2) →
      w * a * b / (24 * Real.sqrt 2) = lam * (a / d) * (b / d) := by
    intro w lam d a b hd _ heq
    calc w * a * b / (24 * Real.sqrt 2) = (w / (24 * Real.sqrt 2)) * (a * b) := by ring
      _ = (lam / d ^ 2) * (a * b) := by rw [heq]
      _ = lam * (a / d) * (b / d) := by field_simp [hd]; ring
  fin_cases k <;> simp only [M6Weight24, M6Eigval, M6Eigvec, Int.cast_ofNat, Int.cast_one, Int.cast_zero]
  · exact hrew _ _ _ _ _ hs6_ne hs2_ne (by rw [hs6_sq]; field_simp [hs2_ne]; nlinarith [hs2_sq])
  · exact hrew _ _ _ _ _ hs12_ne hs2_ne (by rw [hs12_sq]; field_simp [hs2_ne]; ring)
  · exact hrew _ _ _ _ _ (by norm_num) hs2_ne (by field_simp [hs2_ne]; ring)
  · exact hrew _ _ _ _ _ hs12_ne hs2_ne (by rw [hs12_sq]; field_simp [hs2_ne]; ring)
  · exact hrew _ _ _ _ _ (by norm_num) hs2_ne (by field_simp [hs2_ne]; ring)
  · simp

/-- **Exact `U(6)` Matrix Flag-Mixing Unitarity Obstruction:**
    For EVERY `6 × 6` unitary matrix `U : Matrix (Fin 6) (Fin 6) ℂ` (`Uᴴ * U = 1`),
    the average real overlap `(1/6) Re Tr(Uᴴ M₆)` is strictly bounded by `1 / √2`
    (achieved by `U = I₆`, proving ZERO zero-query unitary on the 6-dim flag space can
    beat the Ordered Coset Stack overlap `1 / √2`)! -/
theorem M6_unitary_flag_mixing_bound (U : Matrix (Fin 6) (Fin 6) ℂ) (hU : Uᴴ * U = 1) :
    (1 / 6 : ℝ) * (∑ i : Fin 6, ∑ j : Fin 6, (star (U i j) * (M6Mat i j : ℂ)).re) ≤
      1 / Real.sqrt 2 := by
  -- Step 1: Rewrite using the exact spectral decomposition of `M₆`!
  have hdecomp :
      (∑ i : Fin 6, ∑ j : Fin 6, (star (U i j) * (M6Mat i j : ℂ)).re) =
      ∑ k : Fin 6, M6Eigval k *
        (∑ i : Fin 6, ∑ j : Fin 6,
          ((M6Eigvec k i : ℂ) * star (U i j) * (M6Eigvec k j : ℂ)).re) := by
    have hinner : ∀ i j : Fin 6,
        (star (U i j) * (M6Mat i j : ℂ)).re =
        ∑ k : Fin 6, M6Eigval k *
          ((M6Eigvec k i : ℂ) * star (U i j) * (M6Eigvec k j : ℂ)).re := by
      intro i j
      rw [M6Mat_spectral_decomp i j]
      simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.re_sum]
      apply Finset.sum_congr rfl; intro k _
      have hre : (star (U i j) * ((M6Eigval k * M6Eigvec k i * M6Eigvec k j : ℝ) : ℂ)).re =
          M6Eigval k * ((M6Eigvec k i : ℂ) * star (U i j) * (M6Eigvec k j : ℂ)).re := by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      exact hre
    simp_rw [hinner]
    have hswap : ∀ i : Fin 6,
        ∑ j : Fin 6, ∑ k : Fin 6, M6Eigval k * ((M6Eigvec k i : ℂ) * star (U i j) * (M6Eigvec k j : ℂ)).re =
        ∑ k : Fin 6, M6Eigval k * ∑ j : Fin 6, ((M6Eigvec k i : ℂ) * star (U i j) * (M6Eigvec k j : ℂ)).re := by
      intro i; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _; rw [← Finset.mul_sum]
    simp_rw [hswap]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [← Finset.mul_sum]
  rw [hdecomp]
  -- Step 2: For each unit real eigenvector `e_k`, `Re ⟨U e_k, e_k⟩ ≤ 1` by `‖U e_k - e_k‖² ≥ 0`!
  have hterm_le : ∀ k : Fin 6,
      (∑ i : Fin 6, ∑ j : Fin 6,
        ((M6Eigvec k i : ℂ) * star (U i j) * (M6Eigvec k j : ℂ)).re) ≤ 1 := by
    intro k
    let v : Fin 6 → ℂ := fun i => (M6Eigvec k i : ℂ)
    let w : Fin 6 → ℂ := fun i => ∑ j : Fin 6, U i j * v j
    have hv_norm : ∑ i : Fin 6, ‖v i‖ ^ 2 = 1 := by
      simpa [v, Complex.norm_real, _root_.sq_abs] using M6Eigvec_norm_sq k
    have hw_norm : ∑ i : Fin 6, ‖w i‖ ^ 2 = 1 := by
      have h1 : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      have hsum : (((∑ i : Fin 6, ‖w i‖ ^ 2 : ℝ) : ℂ)) =
          ∑ j₁ : Fin 6, ∑ j₂ : Fin 6, star (v j₁) * (Uᴴ * U) j₁ j₂ * v j₂ := by
        rw [Complex.ofReal_sum]
        simp_rw [h1]
        have hexp : ∀ i : Fin 6, star (w i) * w i =
            ∑ j₁ : Fin 6, ∑ j₂ : Fin 6, star (v j₁) * (star (U i j₁) * U i j₂) * v j₂ := by
          intro i
          simp only [w, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j₁ _
          apply Finset.sum_congr rfl; intro j₂ _; ring
        simp_rw [hexp]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j₁ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j₂ _
        simp only [Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [hU] at hsum
      have hdiag : (∑ j₁ : Fin 6, ∑ j₂ : Fin 6, star (v j₁) * (1 : Matrix (Fin 6) (Fin 6) ℂ) j₁ j₂ * v j₂) =
          ((∑ j : Fin 6, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        apply Finset.sum_congr rfl; intro j₁ _
        have hrow : ∀ j₂ : Fin 6, star (v j₁) * (1 : Matrix (Fin 6) (Fin 6) ℂ) j₁ j₂ * v j₂ =
            if j₂ = j₁ then star (v j₁) * v j₁ else 0 := fun j₂ => by
          by_cases h : j₂ = j₁
          · subst h; simp [Matrix.one_apply]
          · simp [Matrix.one_apply, Ne.symm h, h]
        simp_rw [hrow]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact (h1 (v j₁)).symm
      rw [hdiag, hv_norm] at hsum
      exact_mod_cast hsum
    -- `0 ≤ ∑ i, ‖v i - w i‖² = ‖v‖² + ‖w‖² - 2 Re ∑ i, star (w i) * v i`!
    have hdiff_nn : 0 ≤ ∑ i : Fin 6, ‖v i - w i‖ ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hexpand : ∀ i : Fin 6,
        ‖v i - w i‖ ^ 2 = ‖v i‖ ^ 2 + ‖w i‖ ^ 2 - 2 * (star (w i) * v i).re := by
      intro i
      rw [Complex.norm_eq_abs, Complex.norm_eq_abs, Complex.norm_eq_abs,
          Complex.sq_abs, Complex.sq_abs, Complex.sq_abs]
      simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
            Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hdiff_nn
    rw [hv_norm, hw_norm] at hdiff_nn
    have hre_eq : (∑ i : Fin 6, (star (w i) * v i).re) =
        ∑ i : Fin 6, ∑ j : Fin 6, ((M6Eigvec k i : ℂ) * star (U i j) * (M6Eigvec k j : ℂ)).re := by
      apply Finset.sum_congr rfl; intro i _
      simp only [w, v, star_sum, star_mul', Finset.sum_mul, Complex.re_sum]
      apply Finset.sum_congr rfl; intro j _
      simp [Complex.conj_ofReal, mul_comm, mul_left_comm, mul_assoc]
    linarith [hdiff_nn, hre_eq]
  have hsum_le :
      (∑ k : Fin 6, M6Eigval k *
        (∑ i : Fin 6, ∑ j : Fin 6,
          ((M6Eigvec k i : ℂ) * star (U i j) * (M6Eigvec k j : ℂ)).re)) ≤
      ∑ k : Fin 6, M6Eigval k := by
    apply Finset.sum_le_sum; intro k _
    have := mul_le_mul_of_nonneg_left (hterm_le k) (M6Eigval_nonneg k)
    linarith
  rw [M6Eigval_sum] at hsum_le
  have hscale : (1 / 6 : ℝ) * (6 / Real.sqrt 2) = 1 / Real.sqrt 2 := by ring
  linarith [hsum_le, hscale]

/-- **Exact `6 × 12` Hybrid Value+Coset Unitarity Wall (All `θ ∈ [0, π/2]`, `x = sin² θ ∈ [0, 1]`):**
    Interpolating between pure coset query `|L₁⟩` (`x = 0`), pure exact value query `|0⟩` (`x = 1/2`,
    giving `(2 + √3)/6 ≈ 0.6220`), and pure antisymmetric `|L₁⁻⟩` (`x = 1`, giving `1/√6 ≈ 0.4082`),
    the exact global `U(12)` trace-norm overlap ceiling satisfies the quantitative bound
      `(1/6) (√(2(1-x)) + √((9-6x)/2) + √((1+2x)/2)) ≤ 1/√2 - x / (6√2) ≤ 1/√2`,
    proving `x = 0` (pure `|L₁⟩`, `U = I₆`) is the UNIQUE global maximum! -/
theorem hybrid_U12_flag_mixing_wall {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 / 6 : ℝ) * (Real.sqrt (2 * (1 - x)) + Real.sqrt ((9 - 6 * x) / 2) +
        Real.sqrt ((1 + 2 * x) / 2)) ≤
      1 / Real.sqrt 2 - x / (6 * Real.sqrt 2) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2_pos
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb1 : Real.sqrt (2 * (1 - x)) ≤ Real.sqrt 2 - x / Real.sqrt 2 := by
    have hrhs : 0 ≤ Real.sqrt 2 - x / Real.sqrt 2 := by
      rw [sub_nonneg, div_le_iff₀ hs2_pos]; nlinarith only [hs2_sq, hx1]
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs, ?_⟩
    have hdiff : (Real.sqrt 2 - x / Real.sqrt 2) ^ 2 - 2 * (1 - x) = x ^ 2 / 2 := by
      field_simp [hs2_ne]; ring
    linarith only [hdiff, sq_nonneg x]
  have hb2 : Real.sqrt ((9 - 6 * x) / 2) ≤ 3 / Real.sqrt 2 - x / Real.sqrt 2 := by
    have hrhs : 0 ≤ 3 / Real.sqrt 2 - x / Real.sqrt 2 := by
      rw [sub_nonneg]; exact div_le_div_of_nonneg_right (by linarith only [hx1]) (le_of_lt hs2_pos)
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs, ?_⟩
    have hdiff : (3 / Real.sqrt 2 - x / Real.sqrt 2) ^ 2 - (9 - 6 * x) / 2 = x ^ 2 / 2 := by
      field_simp [hs2_ne]; ring
    linarith only [hdiff, sq_nonneg x]
  have hb3 : Real.sqrt ((1 + 2 * x) / 2) ≤ 1 / Real.sqrt 2 + x / Real.sqrt 2 := by
    have hrhs : 0 ≤ 1 / Real.sqrt 2 + x / Real.sqrt 2 := by positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs, ?_⟩
    have hdiff : (1 / Real.sqrt 2 + x / Real.sqrt 2) ^ 2 - (1 + 2 * x) / 2 = x ^ 2 / 2 := by
      field_simp [hs2_ne]; ring
    linarith only [hdiff, sq_nonneg x]
  have hsum : (Real.sqrt 2 - x / Real.sqrt 2) + (3 / Real.sqrt 2 - x / Real.sqrt 2) +
      (1 / Real.sqrt 2 + x / Real.sqrt 2) = 6 / Real.sqrt 2 - x / Real.sqrt 2 := by
    field_simp [hs2_ne]; ring
  have htot : Real.sqrt (2 * (1 - x)) + Real.sqrt ((9 - 6 * x) / 2) +
      Real.sqrt ((1 + 2 * x) / 2) ≤ 6 / Real.sqrt 2 - x / Real.sqrt 2 := by linarith only [hb1, hb2, hb3, hsum]
  have hscale : (1 / 6 : ℝ) * (6 / Real.sqrt 2 - x / Real.sqrt 2) =
      1 / Real.sqrt 2 - x / (6 * Real.sqrt 2) := by ring
  linarith only [htot, hscale]

/-! ### Part 4: Exact `T = 4` Golden-Ratio Theorem (`7 + 3√5`) & Certified `T = 5` Interval -/

/-- **Exact `T = 4` Coset-Stack Quadratic-Form Maximum (`7 + 3√5`):**
    Matches the top eigenvalue of `[[10, 6], [6, 4]]` identically. -/
theorem T4_coset_lower_exact :
    (∀ y c : ℝ, y ^ 2 + c ^ 2 = 1 →
      2 * (y + c) ^ 2 + 2 * (2 * y + c) ^ 2 ≤ 7 + 3 * Real.sqrt 5) ∧
    (∃ y c : ℝ, y ^ 2 + c ^ 2 = 1 ∧
      2 * (y + c) ^ 2 + 2 * (2 * y + c) ^ 2 = 7 + 3 * Real.sqrt 5) := by
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro y c hunit
    have hquad : (7 + 3 * Real.sqrt 5) * (y ^ 2 + c ^ 2) -
        (2 * (y + c) ^ 2 + 2 * (2 * y + c) ^ 2) =
        ((3 * Real.sqrt 5 - 3) * y ^ 2 - 12 * y * c + (3 + 3 * Real.sqrt 5) * c ^ 2) := by ring
    have hcoeff_pos : 0 < 3 * Real.sqrt 5 - 3 := by nlinarith only [hs5_sq, hs5_pos]
    have hcomp : (3 * Real.sqrt 5 - 3) *
        ((3 * Real.sqrt 5 - 3) * y ^ 2 - 12 * y * c + (3 + 3 * Real.sqrt 5) * c ^ 2) =
        ((3 * Real.sqrt 5 - 3) * y - 6 * c) ^ 2 := by ring_nf; rw [hs5_sq]; ring
    have hnn : 0 ≤ (3 * Real.sqrt 5 - 3) * y ^ 2 - 12 * y * c + (3 + 3 * Real.sqrt 5) * c ^ 2 := by
      have hsq : 0 ≤ ((3 * Real.sqrt 5 - 3) * y - 6 * c) ^ 2 := sq_nonneg _
      nlinarith only [hcoeff_pos, hcomp, hsq]
    rw [hunit, mul_one] at hquad
    linarith only [hquad, hnn]
  · -- Explicit unit eigenvector: `y = (1 + √5) / √(10 + 2√5)`, `c = 2 / √(10 + 2√5)`
    let N := Real.sqrt (10 + 2 * Real.sqrt 5)
    have hN_pos : 0 < N := Real.sqrt_pos.mpr (by linarith only [hs5_pos])
    have hN_ne : N ≠ 0 := ne_of_gt hN_pos
    have hN2 : N ^ 2 = 10 + 2 * Real.sqrt 5 := Real.sq_sqrt (by linarith only [hs5_pos])
    refine ⟨(1 + Real.sqrt 5) / N, 2 / N, ?_, ?_⟩
    · field_simp [hN_ne]; rw [hN2]; ring_nf; rw [hs5_sq]; ring
    · field_simp [hN_ne]; rw [hN2]; ring_nf; rw [hs5_sq]; ring

/-- **Exact `T = 5` Coset-Stack Quadratic-Form Maximum (`15 + √221 ≈ 29.866068747`):**
    Matches the top eigenvalue of `[[20, 14], [14, 10]]` identically. -/
theorem T5_coset_lower_exact :
    (∀ y c : ℝ, y ^ 2 + c ^ 2 = 1 →
      2 * (y + c) ^ 2 + 2 * (3 * y + 2 * c) ^ 2 ≤ 15 + Real.sqrt 221) ∧
    (∃ y c : ℝ, y ^ 2 + c ^ 2 = 1 ∧
      2 * (y + c) ^ 2 + 2 * (3 * y + 2 * c) ^ 2 = 15 + Real.sqrt 221) := by
  have hs_sq : Real.sqrt 221 ^ 2 = 221 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 221 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro y c hunit
    have hquad : (15 + Real.sqrt 221) * (y ^ 2 + c ^ 2) -
        (2 * (y + c) ^ 2 + 2 * (3 * y + 2 * c) ^ 2) =
        ((Real.sqrt 221 - 5) * y ^ 2 - 28 * y * c + (5 + Real.sqrt 221) * c ^ 2) := by ring
    have hcoeff_pos : 0 < Real.sqrt 221 - 5 := by nlinarith only [hs_sq, hs_pos]
    have hcomp : (Real.sqrt 221 - 5) *
        ((Real.sqrt 221 - 5) * y ^ 2 - 28 * y * c + (5 + Real.sqrt 221) * c ^ 2) =
        ((Real.sqrt 221 - 5) * y - 14 * c) ^ 2 := by ring_nf; rw [hs_sq]; ring
    have hnn : 0 ≤ (Real.sqrt 221 - 5) * y ^ 2 - 28 * y * c + (5 + Real.sqrt 221) * c ^ 2 := by
      have hsq : 0 ≤ ((Real.sqrt 221 - 5) * y - 14 * c) ^ 2 := sq_nonneg _
      nlinarith only [hcoeff_pos, hcomp, hsq]
    rw [hunit, mul_one] at hquad
    linarith only [hquad, hnn]
  · let N := Real.sqrt (442 + 10 * Real.sqrt 221)
    have hN_pos : 0 < N := Real.sqrt_pos.mpr (by linarith only [hs_pos])
    have hN_ne : N ≠ 0 := ne_of_gt hN_pos
    have hN2 : N ^ 2 = 442 + 10 * Real.sqrt 221 := Real.sq_sqrt (by linarith only [hs_pos])
    refine ⟨(5 + Real.sqrt 221) / N, 14 / N, ?_, ?_⟩
    · field_simp [hN_ne]; rw [hN2]; ring_nf; rw [hs_sq]; ring
    · field_simp [hN_ne]; rw [hN2]; ring_nf; rw [hs_sq]; ring

/-- Discrete scalar 1-slot DRO feasibility predicate for arbitrary `T ≥ 1` (exact `M → ∞` system):
    every idle, push, pop, hit-lightcone, wall-Schur, and interior-Schur inequality holds. -/
def IsFeasibleDiscreteScalarDRO (T : Nat) (F V : Nat → Nat → ℝ) : Prop :=
  (∀ r, F T r = 0 ∧ V T r = 0) ∧
  (∀ t < T, ∀ r ≤ t, F (t + 1) r ≤ F t r ∧ F (t + 1) (r + 1) ≤ F t r) ∧
  (∀ t < T, ∀ r < t, F (t + 1) r ≤ F t (r + 1)) ∧
  (∀ t < T, ∀ r, 2 ≤ r → r ≤ t →
    0 ≤ V t r ∧ V t r < 1 ∧
    V (t + 1) r ≤ V t r ∧ V (t + 1) (r + 1) ≤ V t r ∧
    (3 ≤ r → V (t + 1) (r - 1) ≤ V t r)) ∧
  (∀ t < T, 1 ≤ t →
    (t : ℝ) / (1 - V (t + 1) (t + 1)) ≤ F t t - F (t + 1) (t + 1)) ∧
  (∀ t < T, ∀ r, 1 ≤ r → r < t →
    0 < F t r - F (t + 1) (r + 1) ∧ 0 < F t (r + 1) - F (t + 1) r ∧
    (r : ℝ) / (F t r - F (t + 1) (r + 1)) + (r : ℝ) / (F t (r + 1) - F (t + 1) r) ≤
      V t (r + 1) - V (t + 1) (r + 1))

/-- Golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def goldenPhi : ℝ := (1 + Real.sqrt 5) / 2

/-- **Exact `T = 4` Golden-Ratio Discrete Scalar DRO Certificate (`F(0, 0) = 7 + 3√5` — ChatGPT):**
    Certifies EVERY SINGLE discrete scalar DRO inequality for `T = 4` with ZERO slack on all
    active transitions, proving `F₀*(4) = 7 + 3√5` matches the Coset-Stack lower witness identically! -/
noncomputable def F4Golden (t r : Nat) : ℝ :=
  match t, r with
  | 0, 0 => 6 * goldenPhi + 4
  | 1, 0 => 6 * goldenPhi + 4 | 1, 1 => 6 * goldenPhi + 4
  | 2, 0 => 2 * goldenPhi + 2 | 2, 1 => 6 * goldenPhi + 4 | 2, 2 => 4 * goldenPhi + 4
  | 3, 0 => 0 | 3, 1 => 2 * goldenPhi + 2 | 3, 2 => 4 * goldenPhi + 2 | 3, 3 => 2 * goldenPhi + 2
  | _, _ => 0

noncomputable def V4Golden (t r : Nat) : ℝ :=
  match t, r with
  | 2, 2 => 1 - 1 / (2 * goldenPhi)
  | 3, 2 => 1 / (2 * goldenPhi)
  | 3, 3 => 1 - 1 / (goldenPhi + 1)
  | _, _ => 0

private lemma goldenPhi_props :
    1 < goldenPhi ∧ goldenPhi < 2 ∧ goldenPhi ^ 2 = goldenPhi + 1 := by
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_gt2 : (2 : ℝ) < Real.sqrt 5 := by nlinarith only [hs5_sq, hs5_pos]
  have hs5_lt3 : Real.sqrt 5 < 3 := by nlinarith only [hs5_sq, hs5_pos]
  refine ⟨by unfold goldenPhi; linarith only [hs5_gt2],
          by unfold goldenPhi; linarith only [hs5_lt3],
          by unfold goldenPhi; ring_nf; rw [hs5_sq]; ring⟩

private lemma F4Golden_push_pop :
    (∀ t < 4, ∀ r ≤ t, F4Golden (t + 1) r ≤ F4Golden t r ∧ F4Golden (t + 1) (r + 1) ≤ F4Golden t r) ∧
    (∀ t < 4, ∀ r < t, F4Golden (t + 1) r ≤ F4Golden t (r + 1)) := by
  have hφ_gt1 : 1 < goldenPhi := goldenPhi_props.1
  constructor
  · intro t ht r hr
    interval_cases t <;> interval_cases r <;> dsimp only [F4Golden] <;>
      exact ⟨by linarith only [hφ_gt1], by linarith only [hφ_gt1]⟩
  · intro t ht r hr
    interval_cases t <;> interval_cases r <;> dsimp only [F4Golden] <;> linarith only [hφ_gt1]

private lemma V4Golden_lightcone :
    ∀ t < 4, ∀ r, 2 ≤ r → r ≤ t →
      0 ≤ V4Golden t r ∧ V4Golden t r < 1 ∧
      V4Golden (t + 1) r ≤ V4Golden t r ∧ V4Golden (t + 1) (r + 1) ≤ V4Golden t r ∧
      (3 ≤ r → V4Golden (t + 1) (r - 1) ≤ V4Golden t r) := by
  have ⟨hφ_gt1, hφ_lt2, _⟩ := goldenPhi_props
  have hφ_pos : 0 < goldenPhi := by linarith only [hφ_gt1]
  have hφ_ne : goldenPhi ≠ 0 := ne_of_gt hφ_pos
  have hφ1_pos : 0 < goldenPhi + 1 := by linarith only [hφ_gt1]
  intro t ht r hr2 hrt
  interval_cases t <;> interval_cases r <;> dsimp only [V4Golden]
  · refine ⟨?_, ?_, ?_, ?_, fun h => by omega⟩
    · rw [sub_nonneg, div_le_one (by positivity)]; linarith only [hφ_gt1]
    · linarith only [show (0 : ℝ) < 1 / (2 * goldenPhi) by positivity]
    · rw [le_sub_iff_add_le]
      have : 1 / (2 * goldenPhi) + 1 / (2 * goldenPhi) = 1 / goldenPhi := by field_simp [hφ_ne]; ring
      rw [this, div_le_one hφ_pos]; linarith only [hφ_gt1]
    · have h1 : 1 / (2 * goldenPhi) ≤ 1 / (goldenPhi + 1) := by
        rw [div_le_div_iff₀ (by positivity) hφ1_pos]; linarith only [hφ_gt1]
      linarith only [h1]
  · refine ⟨by positivity, ?_, by positivity, by positivity, fun h => by omega⟩
    rw [div_lt_one (by positivity)]; linarith only [hφ_gt1]
  · refine ⟨?_, ?_, ?_, ?_, fun _ => ?_⟩
    · rw [sub_nonneg, div_le_one hφ1_pos]; linarith only [hφ_gt1]
    · linarith only [show (0 : ℝ) < 1 / (goldenPhi + 1) by positivity]
    · rw [sub_nonneg, div_le_one hφ1_pos]; linarith only [hφ_gt1]
    · rw [sub_nonneg, div_le_one hφ1_pos]; linarith only [hφ_gt1]
    · rw [sub_nonneg, div_le_one hφ1_pos]; linarith only [hφ_gt1]

private lemma F4Golden_wall_interior :
    (∀ (t : Nat), t < 4 → 1 ≤ t →
      (t : ℝ) / (1 - V4Golden (t + 1) (t + 1)) ≤ F4Golden t t - F4Golden (t + 1) (t + 1)) ∧
    (∀ (t : Nat), t < 4 → ∀ (r : Nat), 1 ≤ r → r < t →
      0 < F4Golden t r - F4Golden (t + 1) (r + 1) ∧ 0 < F4Golden t (r + 1) - F4Golden (t + 1) r ∧
      (r : ℝ) / (F4Golden t r - F4Golden (t + 1) (r + 1)) +
        (r : ℝ) / (F4Golden t (r + 1) - F4Golden (t + 1) r) ≤
        V4Golden t (r + 1) - V4Golden (t + 1) (r + 1)) := by
  have ⟨hφ_gt1, _, hφ2⟩ := goldenPhi_props
  have hφ_pos : 0 < goldenPhi := by linarith only [hφ_gt1]
  have hφ_ne : goldenPhi ≠ 0 := ne_of_gt hφ_pos
  have hφ1_ne : goldenPhi + 1 ≠ 0 := by linarith only [hφ_gt1]
  constructor
  · intro t ht ht1
    interval_cases t <;> dsimp only [F4Golden, V4Golden] <;> simp only [Nat.cast_ofNat, Nat.cast_one]
    · have hden : 1 - (1 - 1 / (2 * goldenPhi)) = 1 / (2 * goldenPhi) := by ring
      rw [hden, one_div_one_div]; linarith only [hφ_gt1]
    · have hden : 1 - (1 - 1 / (goldenPhi + 1)) = 1 / (goldenPhi + 1) := by ring
      rw [hden, div_div_eq_mul_div, div_one]; linarith only [hφ_gt1]
    · linarith only [hφ_gt1]
  · intro t ht r hr1 hrt
    interval_cases t <;> interval_cases r <;> dsimp only [F4Golden, V4Golden] <;>
      simp only [Nat.cast_ofNat, Nat.cast_one]
    · refine ⟨by linarith only [hφ_gt1], by linarith only [hφ_gt1], ?_⟩
      have ha : (6 * goldenPhi + 4) - (4 * goldenPhi + 2) = 2 * goldenPhi + 2 := by ring
      have hb : (4 * goldenPhi + 4) - (2 * goldenPhi + 2) = 2 * goldenPhi + 2 := by ring
      rw [ha, hb]
      have h1 : 1 / (2 * goldenPhi + 2) + 1 / (2 * goldenPhi + 2) = 1 / (goldenPhi + 1) := by
        field_simp [hφ1_ne]; ring
      have h2 : (1 - 1 / (2 * goldenPhi)) - 1 / (2 * goldenPhi) = 1 / (goldenPhi + 1) := by
        field_simp [hφ_ne, hφ1_ne]; ring_nf; rw [hφ2]; ring
      rw [h1, h2]
    · refine ⟨by linarith only [hφ_gt1], by linarith only [hφ_gt1], ?_⟩
      have h1 : 1 / (2 * goldenPhi + 2 - 0) + 1 / (4 * goldenPhi + 2 - 0) = 1 / (2 * goldenPhi) := by
        have h2p : 2 * goldenPhi + 2 ≠ 0 := by linarith only [hφ_gt1]
        have h4p : 4 * goldenPhi + 2 ≠ 0 := by linarith only [hφ_gt1]
        field_simp [hφ_ne, h2p, h4p]; ring_nf; rw [hφ2]; ring
      rw [h1]; linarith only []
    · refine ⟨by linarith only [hφ_gt1], by linarith only [hφ_gt1], ?_⟩
      have h1 : 2 / (4 * goldenPhi + 2 - 0) + 2 / (2 * goldenPhi + 2 - 0) = 1 - 1 / (goldenPhi + 1) - 0 := by
        have h2p : 2 * goldenPhi + 2 ≠ 0 := by linarith only [hφ_gt1]
        have h4p : 4 * goldenPhi + 2 ≠ 0 := by linarith only [hφ_gt1]
        have hφ3 : goldenPhi ^ 3 = 2 * goldenPhi + 1 := by
          rw [pow_succ, hφ2]; ring_nf; rw [hφ2]; ring
        field_simp [hφ1_ne, h2p, h4p]; ring_nf; rw [hφ3]; ring
      rw [h1]

theorem discrete_scalar_dro_T4_exact_golden_ratio :
    F4Golden 0 0 = 7 + 3 * Real.sqrt 5 ∧
    IsFeasibleDiscreteScalarDRO 4 F4Golden V4Golden :=
  ⟨by unfold F4Golden goldenPhi; dsimp only; ring,
   ⟨fun r => by simp [F4Golden, V4Golden],
    F4Golden_push_pop.1, F4Golden_push_pop.2, V4Golden_lightcone,
    F4Golden_wall_interior.1, F4Golden_wall_interior.2⟩⟩

/-- **Exact `T = 5` Rational Discrete Scalar DRO Upper Certificate (`F(0, 0) = 751351589/25000000 = 30.05406356` — ChatGPT):**
    Certifies EVERY SINGLE discrete scalar DRO inequality at `T = 5` in exact integer/rational
    arithmetic (zero floats, instant!), establishing the certified `T = 5` interval `[15 + √221, 751351589/25000000]`. -/
def F5Int : Nat → Nat → ℤ
  | 0, r => match r with | 0 => 3005406356 | _ => 0
  | 1, r => match r with | 0 => 3005406346 | 1 => 3005406346 | _ => 0
  | 2, r => match r with | 0 => 2414513384 | 1 => 3005406336 | 2 => 2606328001 | _ => 0
  | 3, r => match r with
      | 0 => 1880082724 | 1 => 1753818359 | 2 => 2606013480 | 3 => 1808171322 | _ => 0
  | 4, r => match r with
      | 0 => 906286937 | 1 => 1303006740 | 2 => 901308717 | 3 => 1303006740 | 4 => 1008162247 | _ => 0
  | _, _ => 0

def V5Int : Nat → Nat → ℤ
  | 2, r => match r with | 2 => 74942249 | _ => 0
  | 3, r => match r with | 2 => 38174169 | 3 => 74942247 | _ => 0
  | 4, r => match r with | 2 => 18769537 | 3 => 37539072 | 4 => 57186053 | _ => 0
  | _, _ => 0

noncomputable def F5Rat (t r : Nat) : ℝ := (F5Int t r : ℝ) / 100000000
noncomputable def V5Rat (t r : Nat) : ℝ := (V5Int t r : ℝ) / 100000000

private lemma F5Rat_push_pop :
    (∀ (t : Nat), t < 5 → ∀ (r : Nat), r ≤ t → F5Rat (t + 1) r ≤ F5Rat t r ∧ F5Rat (t + 1) (r + 1) ≤ F5Rat t r) ∧
    (∀ (t : Nat), t < 5 → ∀ (r : Nat), r < t → F5Rat (t + 1) r ≤ F5Rat t (r + 1)) := by
  have hS : (0 : ℝ) < 100000000 := by norm_num
  constructor
  · intro t ht r hr
    unfold F5Rat
    have h1 : F5Int (t + 1) r ≤ F5Int t r ∧ F5Int (t + 1) (r + 1) ≤ F5Int t r := by
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl | rfl <;>
        (rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl <;>
          (try omega) <;> dsimp only [F5Int] <;> norm_num)
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast h1.1) (le_of_lt hS),
           div_le_div_of_nonneg_right (by exact_mod_cast h1.2) (le_of_lt hS)⟩
  · intro t ht r hr
    unfold F5Rat
    have h1 : F5Int (t + 1) r ≤ F5Int t (r + 1) := by
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl | rfl <;>
        (rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;>
          (try omega) <;> dsimp only [F5Int] <;> norm_num)
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (le_of_lt hS)

private lemma V5Rat_lightcone :
    ∀ (t : Nat), t < 5 → ∀ (r : Nat), 2 ≤ r → r ≤ t →
      0 ≤ V5Rat t r ∧ V5Rat t r < 1 ∧
      V5Rat (t + 1) r ≤ V5Rat t r ∧ V5Rat (t + 1) (r + 1) ≤ V5Rat t r ∧
      (3 ≤ r → V5Rat (t + 1) (r - 1) ≤ V5Rat t r) := by
  have hS : (0 : ℝ) < 100000000 := by norm_num
  intro t ht r hr2 hrt
  unfold V5Rat
  have h1 : 0 ≤ V5Int t r ∧ V5Int t r < 100000000 ∧
      V5Int (t + 1) r ≤ V5Int t r ∧ V5Int (t + 1) (r + 1) ≤ V5Int t r ∧
      (3 ≤ r → V5Int (t + 1) (r - 1) ≤ V5Int t r) := by
    rcases (by omega : t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl <;>
      (rcases (by omega : r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl <;>
        (try omega) <;> dsimp only [V5Int] <;> norm_num)
  refine ⟨div_nonneg (by exact_mod_cast h1.1) (le_of_lt hS),
          (div_lt_one hS).mpr (by exact_mod_cast h1.2.1),
          div_le_div_of_nonneg_right (by exact_mod_cast h1.2.2.1) (le_of_lt hS),
          div_le_div_of_nonneg_right (by exact_mod_cast h1.2.2.2.1) (le_of_lt hS),
          fun hr3 => div_le_div_of_nonneg_right (by exact_mod_cast h1.2.2.2.2 hr3) (le_of_lt hS)⟩

private lemma F5Rat_wall :
    ∀ (t : Nat), t < 5 → 1 ≤ t →
      (t : ℝ) / (1 - V5Rat (t + 1) (t + 1)) ≤ F5Rat t t - F5Rat (t + 1) (t + 1) := by
  have hS : (0 : ℝ) < 100000000 := by norm_num
  intro t ht ht1
  unfold F5Rat V5Rat
  have hden_int : V5Int (t + 1) (t + 1) < 100000000 := by
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl <;>
      (dsimp only [V5Int]; norm_num)
  have hmul_int : (t : ℤ) * 100000000 * 100000000 ≤
      (F5Int t t - F5Int (t + 1) (t + 1)) * (100000000 - V5Int (t + 1) (t + 1)) := by
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl <;>
      (dsimp only [F5Int, V5Int]; norm_num)
  have hden_pos : 0 < 1 - (V5Int (t + 1) (t + 1) : ℝ) / 100000000 := by
    have : (V5Int (t + 1) (t + 1) : ℝ) < 100000000 := by exact_mod_cast hden_int
    linarith [div_lt_one hS |>.mpr this]
  rw [div_le_iff₀ hden_pos]
  have hreal : (t : ℝ) * 100000000 * 100000000 ≤
      ((F5Int t t : ℝ) - (F5Int (t + 1) (t + 1) : ℝ)) * (100000000 - (V5Int (t + 1) (t + 1) : ℝ)) := by
    exact_mod_cast hmul_int
  have hscale :
      ((F5Int t t : ℝ) / 100000000 - (F5Int (t + 1) (t + 1) : ℝ) / 100000000) *
        (1 - (V5Int (t + 1) (t + 1) : ℝ) / 100000000) =
      (((F5Int t t : ℝ) - (F5Int (t + 1) (t + 1) : ℝ)) *
        (100000000 - (V5Int (t + 1) (t + 1) : ℝ))) / (100000000 * 100000000) := by ring
  rw [hscale, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000000 * 100000000)]
  linarith [hreal]

private lemma F5Rat_interior :
    ∀ (t : Nat), t < 5 → ∀ (r : Nat), 1 ≤ r → r < t →
      0 < F5Rat t r - F5Rat (t + 1) (r + 1) ∧ 0 < F5Rat t (r + 1) - F5Rat (t + 1) r ∧
      (r : ℝ) / (F5Rat t r - F5Rat (t + 1) (r + 1)) + (r : ℝ) / (F5Rat t (r + 1) - F5Rat (t + 1) r) ≤
        V5Rat t (r + 1) - V5Rat (t + 1) (r + 1) := by
  intro t ht r hr1 hrt
  unfold F5Rat V5Rat
  have ha_int : (0 : ℤ) < F5Int t r - F5Int (t + 1) (r + 1) := by
    rcases (by omega : t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl <;>
      (rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl <;>
        (try omega) <;> dsimp only [F5Int] <;> norm_num)
  have hb_int : (0 : ℤ) < F5Int t (r + 1) - F5Int (t + 1) r := by
    rcases (by omega : t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl <;>
      (rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl <;>
        (try omega) <;> dsimp only [F5Int] <;> norm_num)
  have hschur_int :
      (r : ℤ) * 100000000 * 100000000 *
        ((F5Int t r - F5Int (t + 1) (r + 1)) + (F5Int t (r + 1) - F5Int (t + 1) r)) ≤
      (V5Int t (r + 1) - V5Int (t + 1) (r + 1)) *
        (F5Int t r - F5Int (t + 1) (r + 1)) * (F5Int t (r + 1) - F5Int (t + 1) r) := by
    rcases (by omega : t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl <;>
      (rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl <;>
        (try omega) <;> dsimp only [F5Int, V5Int] <;> norm_num)
  have ha_pos : 0 < (F5Int t r : ℝ) / 100000000 - (F5Int (t + 1) (r + 1) : ℝ) / 100000000 := by
    have : (0 : ℝ) < (F5Int t r : ℝ) - (F5Int (t + 1) (r + 1) : ℝ) := by exact_mod_cast ha_int
    linarith
  have hb_pos : 0 < (F5Int t (r + 1) : ℝ) / 100000000 - (F5Int (t + 1) r : ℝ) / 100000000 := by
    have : (0 : ℝ) < (F5Int t (r + 1) : ℝ) - (F5Int (t + 1) r : ℝ) := by exact_mod_cast hb_int
    linarith
  refine ⟨ha_pos, hb_pos, ?_⟩
  set a := (F5Int t r : ℝ) / 100000000 - (F5Int (t + 1) (r + 1) : ℝ) / 100000000
  set b := (F5Int t (r + 1) : ℝ) / 100000000 - (F5Int (t + 1) r : ℝ) / 100000000
  have hsum_eq : (r : ℝ) / a + (r : ℝ) / b = (r : ℝ) * (a + b) / (a * b) := by
    field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]; ring
  rw [hsum_eq, div_le_iff₀ (mul_pos ha_pos hb_pos)]
  have hreal : (r : ℝ) * 100000000 * 100000000 *
        (((F5Int t r : ℝ) - (F5Int (t + 1) (r + 1) : ℝ)) + ((F5Int t (r + 1) : ℝ) - (F5Int (t + 1) r : ℝ))) ≤
      ((V5Int t (r + 1) : ℝ) - (V5Int (t + 1) (r + 1) : ℝ)) *
        ((F5Int t r : ℝ) - (F5Int (t + 1) (r + 1) : ℝ)) * ((F5Int t (r + 1) : ℝ) - (F5Int (t + 1) r : ℝ)) := by
    exact_mod_cast hschur_int
  have ha_s : (F5Int t r : ℝ) - (F5Int (t + 1) (r + 1) : ℝ) = 100000000 * a := by simp only [a]; ring
  have hb_s : (F5Int t (r + 1) : ℝ) - (F5Int (t + 1) r : ℝ) = 100000000 * b := by simp only [b]; ring
  have hv_s : (V5Int t (r + 1) : ℝ) - (V5Int (t + 1) (r + 1) : ℝ) =
      100000000 * ((V5Int t (r + 1) : ℝ) / 100000000 - (V5Int (t + 1) (r + 1) : ℝ) / 100000000) := by ring
  rw [ha_s, hb_s, hv_s] at hreal
  have hreal' :
      1000000000000000000000000 * ((r : ℝ) * (a + b)) ≤
      1000000000000000000000000 *
        (((V5Int t (r + 1) : ℝ) / 100000000 - (V5Int (t + 1) (r + 1) : ℝ) / 100000000) * (a * b)) := by
    linarith [hreal,
      (by ring : (r : ℝ) * 100000000 * 100000000 * (100000000 * a + 100000000 * b) =
        1000000000000000000000000 * ((r : ℝ) * (a + b))),
      (by ring : 100000000 * ((V5Int t (r + 1) : ℝ) / 100000000 - (V5Int (t + 1) (r + 1) : ℝ) / 100000000) *
        (100000000 * a) * (100000000 * b) =
        1000000000000000000000000 *
          (((V5Int t (r + 1) : ℝ) / 100000000 - (V5Int (t + 1) (r + 1) : ℝ) / 100000000) * (a * b)))]
  linarith [hreal']

theorem discrete_scalar_dro_T5_exact_rational :
    F5Rat 0 0 = 751351589 / 25000000 ∧
    15 + Real.sqrt 221 < F5Rat 0 0 ∧
    IsFeasibleDiscreteScalarDRO 5 F5Rat V5Rat := by
  refine ⟨by dsimp only [F5Rat, F5Int]; norm_num, ?_,
          ⟨fun r => by dsimp only [F5Rat, V5Rat, F5Int, V5Int]; simp,
           F5Rat_push_pop.1, F5Rat_push_pop.2, V5Rat_lightcone, F5Rat_wall, F5Rat_interior⟩⟩
  have hs : Real.sqrt 221 ^ 2 = 221 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 221 := Real.sqrt_pos.mpr (by norm_num)
  have hval : F5Rat 0 0 = 751351589 / 25000000 := by dsimp only [F5Rat, F5Int]; norm_num
  rw [hval]; nlinarith [hs, hp]

end QROMExactConstants.CoherentCosetStackAndFlagBarriers
