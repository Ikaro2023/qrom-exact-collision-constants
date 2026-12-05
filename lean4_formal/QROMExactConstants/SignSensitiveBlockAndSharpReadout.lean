/-
SignSensitiveBlockAndSharpReadout.lean
Round 22 (/boost, Module 38) — Exact Finite-`M` Sign-Sensitive 4×4 Physical Schur Theorem
AND Exact Sharp `√(2 / |Y|)` Zero-Query Standard-Oracle Readout Theorem!

Proved exclusively in pure standard axioms (`[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, zero `Lean.ofReduceBool`, zero `native_decide`, zero `maxHeartbeats`).

Two foundational upgrades directly bridging Round 21–22 analysis into literal `execStdBitstringXorQROM`:

  1. **Part 1 — Exact Finite-`M` Sign-Sensitive 4×4 Physical Schur Theorem
     (`physical_one_query_fixed_of_sign_sensitive_schur` & `riccati_sign_sensitive_step`):**
     Directly from Module 10's `singleSlotPotReal_exact_4x4_fixed`, we eliminate `(zp, zm)` while
     RETAINING the exact hyperplane sign cancellation `n_0 - n_1 = r_+ - r_-`:
     for EVERY finite `M = |Y|` (`2 * |A| < M`), EVERY balanced `χ_c : Y → {-1, +1}`, EVERY
     `0 ≤ f' ≤ f ≤ g' < g` with `g = 1/(1 - V)`, `g' = 1/(1 - V')`, `0 ≤ V' < V < 1`, `dV = V - V'`,
     and `r = r_+ + r_- = |A|`:
       If `r / (M * dV) < b - f'`, `r / (M * dV) < f - b'`, and
         `((r_+ - r_-) / (M * dV))^2 ≤ ((b - f') - r / (M * dV)) * ((f - b') - r / (M * dV))`,
       then `singleSlotPotReal d' b' (χ_c * u) ≤ singleSlotPotReal d b u` IDENTICALLY for every `u : Y → ℝ`!
     Notice:
       - At worst-case `|r_+ - r_-| = r`, this recovers Module 10's `(r/M)(1/dp + 1/dm) ≤ dV` (`40/117`).
       - At balanced `r_+ = r_-`, the cross-term vanishes identically, halving the requirement (`20/117`).
       - Under Module 29's Deep Regime 2 hyperplane cap `max(r_+, r_-) ≤ θ * t`, this is the EXACT
         finite-`M` physical inequality that turns sign-sensitive Schur slack into literal
         `execStdBitstringXorQROM` theorems strictly below `40/117`!

  2. **Part 2 — Exact Sharp `√(2 / |Y|)` Zero-Query Standard-Oracle Readout Theorem
     (`stdCollisionFindProb_sqrt_le_sqrt2`):**
     Upgrades Module 13's `√(12 / |Y|)` readout to the EXACT SHARP CONSTANT `√(2 / |Y|)` directly on
     `stdCollisionFindProb out ψ` for EVERY finite `A, X, Y` (`[Nonempty Y]`), EVERY `out : A → X × X`,
     and EVERY normalized global state `ψ`:
       `√(stdCollisionFindProb out ψ) ≤ √(compCollisionProb ψ) + √(2 / |Y|)`!
     Proof exploits the exact `1^⊥` zero-sum property of `allSlotsComp` on filled slots (`∑_z c(some z) = 0`),
     under which the both-filled diagonal evaluates identically to `c(some y, some y, d)` (100% inside
     `has2Coll`) while the at-least-one-blank diagonal splits orthogonally into `(1/M) c_{00}` and
     `(1/√M)(c_{01} + c_{10})` with total norm squared `≤ (2 / M) * ∑_{¬both} ‖c‖²`!
     Immediate corollary: sharpens Module 30's `6893/20000` curve from `+ √(12 / 2^n)` to `+ √(2 / 2^n)`
     (`unconditional_std_bitstring_xor_qrom_6893_20000_sharp_readout`).
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import QROMExactConstants.ExactSharpUniversalDROBound

namespace QROMExactConstants.SignSensitiveBlockAndSharpReadout

open Matrix BigOperators Real Complex
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.ConcreteMultiSlotQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.ExactPhysical4x4Block
  QROMExactConstants.HypothesisFreeCollisionBound
  QROMExactConstants.StandardOracleCollisionFinding
  QROMExactConstants.ExactSharpUniversalDROBound

/-! ### Part 1: Exact Finite-`M` Sign-Sensitive 4×4 Physical Schur Theorem -/

section SignSensitive4x4

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **Exact 2-Variable Sign-Sensitive Riccati Penalty Bounds (`g = 1/(1 - V), g' = 1/(1 - V')`):**
    When `0 ≤ f' ≤ f ≤ g' < g` and `0 ≤ V' < V < 1` with `g = 1/(1 - V)` and `g' = 1/(1 - V')`,
    all three eliminated Schur-complement coefficients obey the uniform exact ceiling `1 / (V - V')`! -/
private lemma riccati_penalty_le_inv_dV {f f' V V' : ℝ}
    (hf'_nn : 0 ≤ f') (hf_nn : 0 ≤ f) (_hV'_nn : 0 ≤ V') (hV_lt : V' < V) (hV1 : V < 1)
    (hf_le_gp : f ≤ 1 / (1 - V')) (hf'_le_gp : f' ≤ 1 / (1 - V')) :
    let g : ℝ := 1 / (1 - V)
    let g' : ℝ := 1 / (1 - V')
    0 < g - g' ∧
    (g - f') * (g' - f') / (g - g') ≤ 1 / (V - V') ∧
    (g - f) * (g' - f) / (g - g') ≤ 1 / (V - V') ∧
    (g - f) * (g' - f') / (g - g') ≤ 1 / (V - V') := by
  dsimp only
  set g : ℝ := 1 / (1 - V)
  set g' : ℝ := 1 / (1 - V')
  have h1mV : 0 < 1 - V := by linarith
  have h1mVp : 0 < 1 - V' := by linarith
  have hdV : 0 < V - V' := by linarith
  have hggp : g - g' = (V - V') / ((1 - V) * (1 - V')) := by
    simp only [g, g']; field_simp [ne_of_gt h1mV, ne_of_gt h1mVp]
  have hdg_pos : 0 < g - g' := by rw [hggp]; positivity
  have hggp_prod : g * g' / (g - g') = 1 / (V - V') := by
    rw [hggp]; simp only [g, g']; field_simp [ne_of_gt h1mV, ne_of_gt h1mVp, ne_of_gt hdV]
  have hgp_le_g : g' ≤ g := by linarith
  have hgp_pos : 0 < g' := by simp only [g']; positivity
  have hg_pos : 0 < g := by simp only [g]; positivity
  have h1 : (g - f') * (g' - f') ≤ g * g' := by
    have : g * g' - (g - f') * (g' - f') = f' * (g - f') + f' * g' := by ring
    nlinarith only [this, hf'_nn, hf'_le_gp, hgp_le_g, hgp_pos]
  have h2 : (g - f) * (g' - f) ≤ g * g' := by
    have : g * g' - (g - f) * (g' - f) = f * (g - f) + f * g' := by ring
    nlinarith only [this, hf_nn, hf_le_gp, hgp_le_g, hgp_pos]
  have h3 : (g - f) * (g' - f') ≤ g * g' := by
    have : g * g' - (g - f) * (g' - f') = f * (g' - f') + g * f' := by ring
    nlinarith only [this, hf_nn, hf'_nn, hf'_le_gp, hg_pos]
  refine ⟨hdg_pos, ?_, ?_, ?_⟩
  · rw [← hggp_prod]; exact div_le_div_of_nonneg_right h1 (le_of_lt hdg_pos)
  · rw [← hggp_prod]; exact div_le_div_of_nonneg_right h2 (le_of_lt hdg_pos)
  · rw [← hggp_prod]; exact div_le_div_of_nonneg_right h3 (le_of_lt hdg_pos)

/-- Pure real-algebra elimination of `(zp, zm)` from the exact 4×4 physical block (zero `Finset` terms!). -/
private lemma sign_sensitive_4x4_elim_algebra
    {M r_p r_m b f g b' f' g' x0 x1 zp zm sp sm : ℝ}
    (hM_ne : M ≠ 0) (hdg_ne : g - g' ≠ 0) :
    ((b - f') - ((r_p + r_m) / M) * (g' - f')) * x0 ^ 2 +
    ((f - b') + ((r_p + r_m) / M) * (g - f)) * x1 ^ 2 +
    ((g - g') - (2 * r_p / M) * ((g - g') - (f - f'))) * zp ^ 2 +
    ((g - g') - (2 * r_m / M) * ((g - g') - (f - f'))) * zm ^ 2 -
    2 * (g' - f') * sp * x0 * zp + 2 * (g - f) * sp * x1 * zp -
    2 * (g' - f') * sm * x0 * zm - 2 * (g - f) * sm * x1 * zm =
    ((g - g') * (1 - 2 * r_p / M) * zp ^ 2 - 2 * sp * ((g' - f') * x0 - (g - f) * x1) * zp +
      (r_p / (M * (g - g'))) * ((g' - f') * x0 - (g - f) * x1) ^ 2) +
    ((g - g') * (1 - 2 * r_m / M) * zm ^ 2 - 2 * sm * ((g' - f') * x0 + (g - f) * x1) * zm +
      (r_m / (M * (g - g'))) * ((g' - f') * x0 + (g - f) * x1) ^ 2) +
    (2 * r_p / M) * (f - f') * zp ^ 2 + (2 * r_m / M) * (f - f') * zm ^ 2 +
    (((b - f') - ((r_p + r_m) / M) * ((g - f') * (g' - f') / (g - g'))) * x0 ^ 2 +
     ((f - b') - ((r_p + r_m) / M) * ((g - f) * (g' - f) / (g - g'))) * x1 ^ 2 +
     2 * (((r_p - r_m) / M) * ((g - f) * (g' - f') / (g - g'))) * x0 * x1) := by
  field_simp [hM_ne, hdg_ne]; ring

/-- Pure real-algebra core of the exact finite-`M` sign-sensitive 4×4 Schur inequality:
    zero `Finset`, zero `Fintype`, zero `set`, compiling instantaneously under default heartbeats! -/
private lemma sign_sensitive_4x4_core
    {M r_p r_m b f g b' f' g' V V' x0 x1 zp zm : ℝ}
    (hM_pos : 0 < M) (hrp_nn : 0 ≤ r_p) (hrm_nn : 0 ≤ r_m) (hr_ltM : 2 * (r_p + r_m) < M)
    (hf_mono : f' ≤ f) (hdV_pos : 0 < V - V') (hdg_pos : 0 < g - g')
    (hf_le_gp : f ≤ g') (hf'_le_gp : f' ≤ g')
    (hpen0 : (g - f') * (g' - f') / (g - g') ≤ 1 / (V - V'))
    (hpen1 : (g - f) * (g' - f) / (g - g') ≤ 1 / (V - V'))
    (hpen01 : (g - f) * (g' - f') / (g - g') ≤ 1 / (V - V'))
    (hdp_ge : (r_p + r_m) / (M * (V - V')) ≤ b - f')
    (hdm_ge : (r_p + r_m) / (M * (V - V')) ≤ f - b')
    (hdet : ((r_p - r_m) / (M * (V - V'))) ^ 2 ≤
      ((b - f') - (r_p + r_m) / (M * (V - V'))) * ((f - b') - (r_p + r_m) / (M * (V - V')))) :
    0 ≤ ((b - f') - ((r_p + r_m) / M) * (g' - f')) * x0 ^ 2 +
        ((f - b') + ((r_p + r_m) / M) * (g - f)) * x1 ^ 2 +
        ((g - g') - (2 * r_p / M) * ((g - g') - (f - f'))) * zp ^ 2 +
        ((g - g') - (2 * r_m / M) * ((g - g') - (f - f'))) * zm ^ 2 -
        2 * (g' - f') * Real.sqrt ((r_p / M) * (1 - 2 * r_p / M)) * x0 * zp +
        2 * (g - f) * Real.sqrt ((r_p / M) * (1 - 2 * r_p / M)) * x1 * zp -
        2 * (g' - f') * Real.sqrt ((r_m / M) * (1 - 2 * r_m / M)) * x0 * zm -
        2 * (g - f) * Real.sqrt ((r_m / M) * (1 - 2 * r_m / M)) * x1 * zm := by
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have hdg_ne : g - g' ≠ 0 := ne_of_gt hdg_pos
  have hdV_ne : V - V' ≠ 0 := ne_of_gt hdV_pos
  have hMdV_pos : 0 < M * (V - V') := mul_pos hM_pos hdV_pos
  have h1m2p_pos : 0 < 1 - 2 * r_p / M := by
    rw [sub_pos, div_lt_one hM_pos]; linarith only [hr_ltM, hrm_nn]
  have h1m2m_pos : 0 < 1 - 2 * r_m / M := by
    rw [sub_pos, div_lt_one hM_pos]; linarith only [hr_ltM, hrp_nn]
  have hrpM_nn : 0 ≤ r_p / (M * (g - g')) := div_nonneg hrp_nn (le_of_lt (mul_pos hM_pos hdg_pos))
  have hrmM_nn : 0 ≤ r_m / (M * (g - g')) := div_nonneg hrm_nn (le_of_lt (mul_pos hM_pos hdg_pos))
  have h1p_nn : 0 ≤ (g - g') * (1 - 2 * r_p / M) := le_of_lt (mul_pos hdg_pos h1m2p_pos)
  have h1m_nn : 0 ≤ (g - g') * (1 - 2 * r_m / M) := le_of_lt (mul_pos hdg_pos h1m2m_pos)
  have hzp_extra : 0 ≤ (2 * r_p / M) * (f - f') * zp ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg (by linarith only [hrp_nn]) (le_of_lt hM_pos))
      (by linarith only [hf_mono])) (sq_nonneg zp)
  have hzm_extra : 0 ≤ (2 * r_m / M) * (f - f') * zm ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg (by linarith only [hrm_nn]) (le_of_lt hM_pos))
      (by linarith only [hf_mono])) (sq_nonneg zm)
  have hsq_p : 0 ≤ (Real.sqrt ((g - g') * (1 - 2 * r_p / M)) * zp -
      Real.sqrt (r_p / (M * (g - g'))) * ((g' - f') * x0 - (g - f) * x1)) ^ 2 := sq_nonneg _
  have hsq_m : 0 ≤ (Real.sqrt ((g - g') * (1 - 2 * r_m / M)) * zm -
      Real.sqrt (r_m / (M * (g - g'))) * ((g' - f') * x0 + (g - f) * x1)) ^ 2 := sq_nonneg _
  have hcross_p : Real.sqrt ((g - g') * (1 - 2 * r_p / M)) * Real.sqrt (r_p / (M * (g - g'))) =
      Real.sqrt ((r_p / M) * (1 - 2 * r_p / M)) := by
    rw [← Real.sqrt_mul h1p_nn]; congr 1; field_simp [hM_ne, hdg_ne]; ring
  have hcross_m : Real.sqrt ((g - g') * (1 - 2 * r_m / M)) * Real.sqrt (r_m / (M * (g - g'))) =
      Real.sqrt ((r_m / M) * (1 - 2 * r_m / M)) := by
    rw [← Real.sqrt_mul h1m_nn]; congr 1; field_simp [hM_ne, hdg_ne]; ring
  have hq_p : (g - g') * (1 - 2 * r_p / M) * zp ^ 2 -
      2 * Real.sqrt ((r_p / M) * (1 - 2 * r_p / M)) * ((g' - f') * x0 - (g - f) * x1) * zp +
      (r_p / (M * (g - g'))) * ((g' - f') * x0 - (g - f) * x1) ^ 2 =
      (Real.sqrt ((g - g') * (1 - 2 * r_p / M)) * zp -
        Real.sqrt (r_p / (M * (g - g'))) * ((g' - f') * x0 - (g - f) * x1)) ^ 2 := by
    have h1 := Real.sq_sqrt h1p_nn
    have h2 := Real.sq_sqrt hrpM_nn
    rw [← hcross_p]; nlinarith only [h1, h2]
  have hq_m : (g - g') * (1 - 2 * r_m / M) * zm ^ 2 -
      2 * Real.sqrt ((r_m / M) * (1 - 2 * r_m / M)) * ((g' - f') * x0 + (g - f) * x1) * zm +
      (r_m / (M * (g - g'))) * ((g' - f') * x0 + (g - f) * x1) ^ 2 =
      (Real.sqrt ((g - g') * (1 - 2 * r_m / M)) * zm -
        Real.sqrt (r_m / (M * (g - g'))) * ((g' - f') * x0 + (g - f) * x1)) ^ 2 := by
    have h1 := Real.sq_sqrt h1m_nn
    have h2 := Real.sq_sqrt hrmM_nn
    rw [← hcross_m]; nlinarith only [h1, h2]
  -- Now lower-bound the reduced 2×2 quadratic form on `(x0, x1)`!
  have hP01_nn : 0 ≤ (g - f) * (g' - f') / (g - g') :=
    div_nonneg (mul_nonneg (by linarith only [hdg_pos, hf_le_gp]) (by linarith only [hf'_le_gp]))
      (le_of_lt hdg_pos)
  have hsumM_nn : 0 ≤ (r_p + r_m) / M := div_nonneg (by linarith only [hrp_nn, hrm_nn]) (le_of_lt hM_pos)
  have hfrac_eq : (r_p + r_m) / M * (1 / (V - V')) = (r_p + r_m) / (M * (V - V')) := by
    field_simp [hM_ne, hdV_ne]
  have hA0_le : (b - f') - (r_p + r_m) / (M * (V - V')) ≤
      (b - f') - ((r_p + r_m) / M) * ((g - f') * (g' - f') / (g - g')) := by
    have h1 := mul_le_mul_of_nonneg_left hpen0 hsumM_nn
    linarith only [h1, hfrac_eq]
  have hA1_le : (f - b') - (r_p + r_m) / (M * (V - V')) ≤
      (f - b') - ((r_p + r_m) / M) * ((g - f) * (g' - f) / (g - g')) := by
    have h1 := mul_le_mul_of_nonneg_left hpen1 hsumM_nn
    linarith only [h1, hfrac_eq]
  have hcross_le : |((r_p - r_m) / M) * ((g - f) * (g' - f') / (g - g'))| ≤
      |r_p - r_m| / (M * (V - V')) := by
    rw [abs_mul, abs_div, _root_.abs_of_pos hM_pos, _root_.abs_of_nonneg hP01_nn]
    have h1 := mul_le_mul_of_nonneg_left hpen01 (div_nonneg (abs_nonneg (r_p - r_m)) (le_of_lt hM_pos))
    have h2 : |r_p - r_m| / M * (1 / (V - V')) = |r_p - r_m| / (M * (V - V')) := by
      field_simp [hM_ne, hdV_ne]
    linarith only [h1, h2]
  have hA0_nn : 0 ≤ (b - f') - (r_p + r_m) / (M * (V - V')) := by linarith only [hdp_ge]
  have hA1_nn : 0 ≤ (f - b') - (r_p + r_m) / (M * (V - V')) := by linarith only [hdm_ge]
  have hC_nn : 0 ≤ |r_p - r_m| / (M * (V - V')) := div_nonneg (abs_nonneg _) (le_of_lt hMdV_pos)
  have hC_sq : (|r_p - r_m| / (M * (V - V'))) ^ 2 ≤
      ((b - f') - (r_p + r_m) / (M * (V - V'))) * ((f - b') - (r_p + r_m) / (M * (V - V'))) := by
    rwa [div_pow, _root_.sq_abs, ← div_pow]
  have h2x2_red : 0 ≤ ((b - f') - (r_p + r_m) / (M * (V - V'))) * x0 ^ 2 +
      ((f - b') - (r_p + r_m) / (M * (V - V'))) * x1 ^ 2 -
      2 * (|r_p - r_m| / (M * (V - V'))) * |x0| * |x1| := by
    have hcs : |r_p - r_m| / (M * (V - V')) ≤
        Real.sqrt (((b - f') - (r_p + r_m) / (M * (V - V'))) *
          ((f - b') - (r_p + r_m) / (M * (V - V')))) := by
      rw [← Real.sqrt_sq hC_nn]; exact Real.sqrt_le_sqrt hC_sq
    have hsq : 0 ≤ (Real.sqrt ((b - f') - (r_p + r_m) / (M * (V - V'))) * |x0| -
        Real.sqrt ((f - b') - (r_p + r_m) / (M * (V - V'))) * |x1|) ^ 2 := sq_nonneg _
    have hmul := (Real.sqrt_mul hA0_nn ((f - b') - (r_p + r_m) / (M * (V - V')))).symm
    have hs0 := Real.sq_sqrt hA0_nn
    have hs1 := Real.sq_sqrt hA1_nn
    have hax0 : |x0| ^ 2 = x0 ^ 2 := _root_.sq_abs x0
    have hax1 : |x1| ^ 2 = x1 ^ 2 := _root_.sq_abs x1
    have hcm : (|r_p - r_m| / (M * (V - V'))) * (|x0| * |x1|) ≤
        Real.sqrt (((b - f') - (r_p + r_m) / (M * (V - V'))) *
          ((f - b') - (r_p + r_m) / (M * (V - V')))) * (|x0| * |x1|) :=
      mul_le_mul_of_nonneg_right hcs (mul_nonneg (abs_nonneg x0) (abs_nonneg x1))
    have hexp : (Real.sqrt ((b - f') - (r_p + r_m) / (M * (V - V'))) * |x0| -
        Real.sqrt ((f - b') - (r_p + r_m) / (M * (V - V'))) * |x1|) ^ 2 =
        Real.sqrt ((b - f') - (r_p + r_m) / (M * (V - V'))) ^ 2 * |x0| ^ 2 +
        Real.sqrt ((f - b') - (r_p + r_m) / (M * (V - V'))) ^ 2 * |x1| ^ 2 -
        2 * (Real.sqrt ((b - f') - (r_p + r_m) / (M * (V - V'))) *
          Real.sqrt ((f - b') - (r_p + r_m) / (M * (V - V')))) * (|x0| * |x1|) := by ring
    rw [hexp, hs0, hs1, hax0, hax1, hmul] at hsq
    have hassoc : 2 * (|r_p - r_m| / (M * (V - V'))) * |x0| * |x1| =
        2 * ((|r_p - r_m| / (M * (V - V'))) * (|x0| * |x1|)) := by ring
    have hassoc2 : 2 * Real.sqrt (((b - f') - (r_p + r_m) / (M * (V - V'))) *
        ((f - b') - (r_p + r_m) / (M * (V - V')))) * (|x0| * |x1|) =
        2 * (Real.sqrt (((b - f') - (r_p + r_m) / (M * (V - V'))) *
        ((f - b') - (r_p + r_m) / (M * (V - V')))) * (|x0| * |x1|)) := by ring
    linarith only [hsq, hcm, hassoc, hassoc2]
  have h2x2_nn : 0 ≤ ((b - f') - ((r_p + r_m) / M) * ((g - f') * (g' - f') / (g - g'))) * x0 ^ 2 +
      ((f - b') - ((r_p + r_m) / M) * ((g - f) * (g' - f) / (g - g'))) * x1 ^ 2 +
      2 * (((r_p - r_m) / M) * ((g - f) * (g' - f') / (g - g'))) * x0 * x1 := by
    have ht0 := mul_le_mul_of_nonneg_right hA0_le (sq_nonneg x0)
    have ht1 := mul_le_mul_of_nonneg_right hA1_le (sq_nonneg x1)
    have htc : -(|r_p - r_m| / (M * (V - V'))) * |x0| * |x1| ≤
        (((r_p - r_m) / M) * ((g - f) * (g' - f') / (g - g'))) * x0 * x1 := by
      have habs : |(((r_p - r_m) / M) * ((g - f) * (g' - f') / (g - g'))) * x0 * x1| ≤
          (|r_p - r_m| / (M * (V - V'))) * |x0| * |x1| := by
        rw [abs_mul, abs_mul, mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right hcross_le (mul_nonneg (abs_nonneg x0) (abs_nonneg x1))
      linarith only [(abs_le.mp habs).1]
    linarith only [h2x2_red, ht0, ht1, htc]
  rw [@sign_sensitive_4x4_elim_algebra M r_p r_m b f g b' f' g' x0 x1 zp zm
      (Real.sqrt ((r_p / M) * (1 - 2 * r_p / M))) (Real.sqrt ((r_m / M) * (1 - 2 * r_m / M))) hM_ne hdg_ne,
    hq_p, hq_m]
  linarith only [hsq_p, hsq_m, hzp_extra, hzm_extra, h2x2_nn]

/-- **HEADLINE EXACT FINITE-`M` SIGN-SENSITIVE 4×4 PHYSICAL SCHUR THEOREM:**
    For EVERY finite nonempty `Y`, EVERY collision set `A : Finset Y` with `2 * |A| < |Y|`,
    EVERY balanced `±1`-character `χ_c`, letting `r_+ = |A ∩ {χ_c = 1}|`, `r_- = |A ∩ {χ_c ≠ 1}|`,
    `r = r_+ + r_- = |A|`, and EVERY `(b, f, b', f', V, V')` with `g = 1/(1 - V)`, `g' = 1/(1 - V')`:
    If `0 ≤ f' ≤ f ≤ g'`, `0 ≤ V' < V < 1`, and the EXACT sign-sensitive 2×2 Schur inequality holds:
      `r / (M * (V - V')) ≤ b - f'`,
      `r / (M * (V - V')) ≤ f - b'`,
      `((r_+ - r_-) / (M * (V - V'))) ^ 2 ≤ ((b - f') - r / (M * (V - V'))) * ((f - b') - r / (M * (V - V')))`,
    then the FULL `M`-dimensional physical 1-query inequality holds identically for EVERY `u : Y → ℝ`:
      `singleSlotPotReal (fun y => if y ∈ A then g' else f') b' (fun y => χ_c y * u y) ≤`
      `  singleSlotPotReal (fun y => if y ∈ A then g else f) b u`! -/
theorem physical_one_query_fixed_of_sign_sensitive_schur [Nonempty Y]
    (A : Finset Y) (χ_c : Y → ℝ)
    (hχ : ∀ y, χ_c y ^ 2 = 1) (hbal : ∑ y : Y, χ_c y = 0)
    (hr : 2 * A.card < Fintype.card Y)
    {b f b' f' V V' : ℝ}
    (hf'_nn : 0 ≤ f') (hf_mono : f' ≤ f)
    (hV'_nn : 0 ≤ V') (hV_lt : V' < V) (hV1 : V < 1)
    (hf_le_gp : f ≤ 1 / (1 - V'))
    (hdp_ge :
      ((A.card : ℝ) / ((Fintype.card Y : ℝ) * (V - V'))) ≤ b - f')
    (hdm_ge :
      ((A.card : ℝ) / ((Fintype.card Y : ℝ) * (V - V'))) ≤ f - b')
    (hdet :
      letI : DecidablePred (fun y => χ_c y = 1) := Classical.decPred _
      let r_p : ℝ := ((A.filter (fun y => χ_c y = 1)).card : ℝ)
      let r_m : ℝ := ((A.filter (fun y => χ_c y ≠ 1)).card : ℝ)
      let M : ℝ := (Fintype.card Y : ℝ)
      let r : ℝ := (A.card : ℝ)
      ((r_p - r_m) / (M * (V - V'))) ^ 2 ≤
        ((b - f') - r / (M * (V - V'))) * ((f - b') - r / (M * (V - V'))))
    (u : Y → ℝ) :
    let g : ℝ := 1 / (1 - V)
    let g' : ℝ := 1 / (1 - V')
    singleSlotPotReal (fun y => if y ∈ A then g' else f') b' (fun y => χ_c y * u y) ≤
      singleSlotPotReal (fun y => if y ∈ A then g else f) b u := by
  classical
  dsimp only at hdet ⊢
  have hM_pos : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_nn : 0 ≤ f := le_trans hf'_nn hf_mono
  have hf'_le_gp : f' ≤ 1 / (1 - V') := le_trans hf_mono hf_le_gp
  rcases riccati_penalty_le_inv_dV hf'_nn hf_nn hV'_nn hV_lt hV1 hf_le_gp hf'_le_gp with
    ⟨hdg_pos, hpen0, hpen1, hpen01⟩
  have hdV_pos : 0 < V - V' := by linarith only [hV_lt]
  rcases singleSlotPotReal_exact_4x4_fixed A χ_c hχ hbal hr b f (1 / (1 - V)) b' f' (1 / (1 - V')) u with
    ⟨x0, x1, zp, zm, _, hid⟩
  have hr_sum : ((A.filter (fun y => χ_c y = 1)).card : ℝ) +
      ((A.filter (fun y => χ_c y ≠ 1)).card : ℝ) = (A.card : ℝ) := by
    have hcard := Finset.filter_card_add_filter_neg_card_eq_card (s := A) (fun y => χ_c y = 1)
    exact_mod_cast hcard
  have hr_ltM : 2 * (((A.filter (fun y => χ_c y = 1)).card : ℝ) +
      ((A.filter (fun y => χ_c y ≠ 1)).card : ℝ)) < (Fintype.card Y : ℝ) := by
    rw [hr_sum]; exact_mod_cast hr
  have hcore := sign_sensitive_4x4_core hM_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) hr_ltM
    hf_mono hdV_pos hdg_pos hf_le_gp hf'_le_gp hpen0 hpen1 hpen01
    (by rwa [hr_sum]) (by rwa [hr_sum]) (by rwa [hr_sum]) (x0 := x0) (x1 := x1) (zp := zp) (zm := zm)
  have hperp_nn : 0 ≤ (1 / (1 - V) - 1 / (1 - V')) * (∑ y ∈ A, perpProj4D A χ_c u y ^ 2) +
      (f - f') * (∑ y ∈ Aᶜ, perpProj4D A χ_c u y ^ 2) :=
    add_nonneg
      (mul_nonneg (le_of_lt hdg_pos) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      (mul_nonneg (by linarith only [hf_mono]) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hdiff_nn : 0 ≤ singleSlotPotReal (fun y => if y ∈ A then 1 / (1 - V) else f) b u -
      singleSlotPotReal (fun y => if y ∈ A then 1 / (1 - V') else f') b' (fun y => χ_c y * u y) := by
    rw [hid]; linarith only [hcore, hperp_nn]
  linarith only [hdiff_nn]

end SignSensitive4x4

/-! ### Part 2: Exact Sharp `√(2 / |Y|)` Zero-Query Standard-Oracle Readout Theorem -/

section SharpSqrt2Readout

variable {A X Y : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Exact zero-sum property of `stdDecompIsom Y (some z) y` over `z : Y`:
    `∑ z : Y, stdDecompIsom Y (some z) y = 0` for every `y : Y`! -/
lemma sum_stdDecompIsom_some_eq_zero [Nonempty Y] (y : Y) :
    ∑ z : Y, stdDecompIsom Y (some z) y = 0 := by
  have hM_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp_rw [StandardOracleCollisionFinding.stdDecompIsom_some]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Finset.mem_univ, ↓reduceIte]
  field_simp [ne_of_gt hM_pos]

/-- Exact `1^⊥` zero-sum property of `compMap X φ` on any single slot `x₀`:
    `∑ z : Y, compMap X φ (Function.update D x₀ (some z)) = 0`! -/
lemma sum_compMap_update_some_eq_zero [Nonempty Y] (φ : (X → Y) → ℂ)
    (x₀ : X) (D : X → Option Y) :
    ∑ z : Y, compMap X φ (Function.update D x₀ (some z)) = 0 := by
  unfold compMap
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero; intro H _
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  have hfac : ∀ z : Y,
      (∏ k : X, stdDecompIsom Y (Function.update D x₀ (some z) k) (H k)) =
      stdDecompIsom Y (some z) (H x₀) *
        ∏ k ∈ (Finset.univ : Finset X).erase x₀, stdDecompIsom Y (D k) (H k) := by
    intro z
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₀), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl; intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  simp_rw [hfac, ← Finset.sum_mul, sum_stdDecompIsom_some_eq_zero, zero_mul, Complex.ofReal_zero, zero_mul]

/-- Exact 2-slot diagonal decomposition for ANY zero-sum compressed amplitudes `c : Option Y → Option Y → ℂ`
    (`∑ z, c (some z) i₂ = 0` and `∑ z, c i₁ (some z) = 0`):
    1. Both-filled part evaluates identically to `c (some y) (some y)`!
    2. At-least-one-blank part has diagonal norm squared `≤ (2 / |Y|) * ∑_{¬both} ‖c‖²`! -/
lemma twoSlot_sharp_sqrt2_decomp [Nonempty Y] (c : Option Y → Option Y → ℂ)
    (hsum1 : ∀ i₂ : Option Y, ∑ z : Y, c (some z) i₂ = 0)
    (hsum2 : ∀ i₁ : Option Y, ∑ z : Y, c i₁ (some z) = 0) :
    (∀ y : Y,
      ∑ z₁ : Y, ∑ z₂ : Y,
        ((stdDecompIsom Y (some z₁) y * stdDecompIsom Y (some z₂) y : ℝ) : ℂ) * c (some z₁) (some z₂) =
      c (some y) (some y)) ∧
    (∑ y : Y,
      ‖((stdDecompIsom Y none y * stdDecompIsom Y none y : ℝ) : ℂ) * c none none +
       (∑ z₂ : Y, ((stdDecompIsom Y none y * stdDecompIsom Y (some z₂) y : ℝ) : ℂ) * c none (some z₂)) +
       (∑ z₁ : Y, ((stdDecompIsom Y (some z₁) y * stdDecompIsom Y none y : ℝ) : ℂ) * c (some z₁) none)‖ ^ 2 ≤
      (2 / (Fintype.card Y : ℝ)) *
        (‖c none none‖ ^ 2 + (∑ z : Y, ‖c none (some z)‖ ^ 2) + (∑ z : Y, ‖c (some z) none‖ ^ 2))) := by
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_def : (Fintype.card Y : ℝ) = M := rfl
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt (le_of_lt hM_pos)
  constructor
  · -- Part 1: both-filled diagonal evaluates identically to `c (some y) (some y)`!
    intro y
    have hinner : ∀ z₁ : Y,
        ∑ z₂ : Y, ((stdDecompIsom Y (some z₁) y * stdDecompIsom Y (some z₂) y : ℝ) : ℂ) * c (some z₁) (some z₂) =
        ((stdDecompIsom Y (some z₁) y : ℝ) : ℂ) * c (some z₁) (some y) := by
      intro z₁
      have hpt : ∀ z₂ : Y,
          ((stdDecompIsom Y (some z₁) y * stdDecompIsom Y (some z₂) y : ℝ) : ℂ) * c (some z₁) (some z₂) =
          ((stdDecompIsom Y (some z₁) y : ℝ) : ℂ) *
            ((if z₂ = y then c (some z₁) (some z₂) else 0) - ((1 / M : ℝ) : ℂ) * c (some z₁) (some z₂)) := by
        intro z₂
        rw [Complex.ofReal_mul, mul_assoc]
        congr 1
        rw [StandardOracleCollisionFinding.stdDecompIsom_some, hM_def]
        by_cases h2 : z₂ = y <;> simp only [h2, ↓reduceIte] <;> (push_cast; ring)
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum2 (some z₁), mul_zero, sub_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner]
    have hpt1 : ∀ z₁ : Y,
        ((stdDecompIsom Y (some z₁) y : ℝ) : ℂ) * c (some z₁) (some y) =
        (if z₁ = y then c (some z₁) (some y) else 0) - ((1 / M : ℝ) : ℂ) * c (some z₁) (some y) := by
      intro z₁; rw [StandardOracleCollisionFinding.stdDecompIsom_some, hM_def]
      by_cases h1 : z₁ = y <;> simp only [h1, ↓reduceIte] <;> (push_cast; ring)
    simp_rw [hpt1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1 (some y), mul_zero, sub_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · -- Part 2: at-least-one-blank diagonal equals `(1/M) c_{00} + (1/√M)(c_{01}(y) + c_{10}(y))` (orthogonal!)
    have hsimp : ∀ y : Y,
        ((stdDecompIsom Y none y * stdDecompIsom Y none y : ℝ) : ℂ) * c none none +
        (∑ z₂ : Y, ((stdDecompIsom Y none y * stdDecompIsom Y (some z₂) y : ℝ) : ℂ) * c none (some z₂)) +
        (∑ z₁ : Y, ((stdDecompIsom Y (some z₁) y * stdDecompIsom Y none y : ℝ) : ℂ) * c (some z₁) none) =
        ((1 / M : ℝ) : ℂ) * c none none + ((1 / Real.sqrt M : ℝ) : ℂ) * (c none (some y) + c (some y) none) := by
      intro y
      have h00 : stdDecompIsom Y none y * stdDecompIsom Y none y = 1 / M := by
        rw [StandardOracleCollisionFinding.stdDecompIsom_none, hM_def, div_mul_div_comm, one_mul, ← sq, hsqM]
      have h01 : ∑ z₂ : Y, ((stdDecompIsom Y none y * stdDecompIsom Y (some z₂) y : ℝ) : ℂ) * c none (some z₂) =
          ((1 / Real.sqrt M : ℝ) : ℂ) * c none (some y) := by
        have hpt : ∀ z₂ : Y,
            ((stdDecompIsom Y none y * stdDecompIsom Y (some z₂) y : ℝ) : ℂ) * c none (some z₂) =
            ((1 / Real.sqrt M : ℝ) : ℂ) *
              ((if z₂ = y then c none (some z₂) else 0) - ((1 / M : ℝ) : ℂ) * c none (some z₂)) := by
          intro z₂
          rw [StandardOracleCollisionFinding.stdDecompIsom_none, StandardOracleCollisionFinding.stdDecompIsom_some, hM_def]
          by_cases h2 : z₂ = y <;> simp only [h2, ↓reduceIte] <;> (push_cast; ring)
        simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum2 none, mul_zero, sub_zero]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h10 : ∑ z₁ : Y, ((stdDecompIsom Y (some z₁) y * stdDecompIsom Y none y : ℝ) : ℂ) * c (some z₁) none =
          ((1 / Real.sqrt M : ℝ) : ℂ) * c (some y) none := by
        have hpt : ∀ z₁ : Y,
            ((stdDecompIsom Y (some z₁) y * stdDecompIsom Y none y : ℝ) : ℂ) * c (some z₁) none =
            ((1 / Real.sqrt M : ℝ) : ℂ) *
              ((if z₁ = y then c (some z₁) none else 0) - ((1 / M : ℝ) : ℂ) * c (some z₁) none) := by
          intro z₁
          rw [StandardOracleCollisionFinding.stdDecompIsom_none, StandardOracleCollisionFinding.stdDecompIsom_some, hM_def]
          by_cases h1 : z₁ = y <;> simp only [h1, ↓reduceIte] <;> (push_cast; ring)
        simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1 none, mul_zero, sub_zero]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h00, h01, h10]; ring
    simp_rw [hsimp]
    -- Orthogonality: `∑_y (c none (some y) + c (some y) none) = 0` kills cross terms identically!
    let α : ℂ := ((1 / M : ℝ) : ℂ) * c none none
    let g : Y → ℂ := fun y => ((1 / Real.sqrt M : ℝ) : ℂ) * (c none (some y) + c (some y) none)
    have hsum_g : ∑ y : Y, g y = 0 := by
      simp only [g, ← Finset.mul_sum, Finset.sum_add_distrib, hsum2 none, hsum1 none, add_zero, mul_zero]
    have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (starRingEnd ℂ z * z).re := fun z => by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have horth : ∑ y : Y, ‖α + g y‖ ^ 2 = M * ‖α‖ ^ 2 + ∑ y : Y, ‖g y‖ ^ 2 := by
      have hpt : ∀ y : Y, ‖α + g y‖ ^ 2 = ‖α‖ ^ 2 + (starRingEnd ℂ α * g y).re +
          (starRingEnd ℂ (g y) * α).re + ‖g y‖ ^ 2 := fun y => by
        rw [hnorm_re (α + g y), hnorm_re α, hnorm_re (g y), map_add]
        have : (starRingEnd ℂ α + starRingEnd ℂ (g y)) * (α + g y) =
            starRingEnd ℂ α * α + starRingEnd ℂ α * g y + starRingEnd ℂ (g y) * α + starRingEnd ℂ (g y) * g y := by ring
        rw [this]; simp
      simp_rw [hpt]
      simp only [Finset.sum_add_distrib, ← Complex.re_sum, ← Finset.mul_sum, ← Finset.sum_mul,
        ← map_sum, hsum_g, map_zero, mul_zero, zero_mul, Complex.zero_re, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    change ∑ y : Y, ‖α + g y‖ ^ 2 ≤ _
    rw [horth]
    have hα_val : M * ‖α‖ ^ 2 = (1 / M) * ‖c none none‖ ^ 2 := by
      simp only [α, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / M), mul_pow]
      field_simp [hM_ne]; ring
    have hg_le : ∑ y : Y, ‖g y‖ ^ 2 ≤
        (2 / M) * ((∑ z : Y, ‖c none (some z)‖ ^ 2) + (∑ z : Y, ‖c (some z) none‖ ^ 2)) := by
      have hpt : ∀ y : Y, ‖g y‖ ^ 2 ≤ (2 / M) * (‖c none (some y)‖ ^ 2 + ‖c (some y) none‖ ^ 2) := fun y => by
        simp only [g, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt M), mul_pow, div_pow, one_pow, hsqM]
        have htri : ‖c none (some y) + c (some y) none‖ ^ 2 ≤
            2 * (‖c none (some y)‖ ^ 2 + ‖c (some y) none‖ ^ 2) := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (c none (some y)) (c (some y) none)) 2
          have h2 : 0 ≤ (‖c none (some y)‖ - ‖c (some y) none‖) ^ 2 := sq_nonneg _
          nlinarith only [h1, h2]
        have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 1 / M)
        linarith only [hmul, show (1 / M) * (2 * (‖c none (some y)‖ ^ 2 + ‖c (some y) none‖ ^ 2)) =
          (2 / M) * (‖c none (some y)‖ ^ 2 + ‖c (some y) none‖ ^ 2) by ring]
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Y)) (fun y _ => hpt y)
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
      exact hsum
    rw [hα_val]
    have h12 : (1 / M) * ‖c none none‖ ^ 2 ≤ (2 / M) * ‖c none none‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by apply div_le_div_of_nonneg_right (by norm_num) (le_of_lt hM_pos)) (sq_nonneg _)
    linarith only [h12, hg_le]

/-- Per-branch sharp `√(2 / |Y|)` decomposition for a fixed pair `x₁ ≠ x₂` and truth-table branch `φ`. -/
private lemma multiSlot_sharp_sqrt2_branch [Nonempty Y] {x₁ x₂ : X} (hne : x₁ ≠ x₂)
    (φ : (X → Y) → ℂ) :
    letI : DecidablePred (has2Coll (X := X) (Y := Y)) := Classical.decPred _
    let cBoth : (X → Option Y) → ℂ := fun D =>
      if (D x₁).isSome ∧ (D x₂).isSome then allSlotsComp φ D else 0
    let cBlank : (X → Option Y) → ℂ := fun D =>
      if ¬ ((D x₁).isSome ∧ (D x₂).isSome) then allSlotsComp φ D else 0
    (∑ H : X → Y, (if H x₁ = H x₂ then ‖decompMap X cBoth H‖ ^ 2 else 0) ≤
      ∑ D : X → Option Y, if has2Coll D then ‖allSlotsComp φ D‖ ^ 2 else 0) ∧
    (∑ H : X → Y, (if H x₁ = H x₂ then ‖decompMap X cBlank H‖ ^ 2 else 0) ≤
      (2 / (Fintype.card Y : ℝ)) * ∑ D : X → Option Y, ‖allSlotsComp φ D‖ ^ 2) := by
  classical
  dsimp only
  let c : (X → Option Y) → ℂ := allSlotsComp φ
  let cBoth : (X → Option Y) → ℂ := fun D => if (D x₁).isSome ∧ (D x₂).isSome then c D else 0
  let cBlank : (X → Option Y) → ℂ := fun D => if ¬ ((D x₁).isSome ∧ (D x₂).isSome) then c D else 0
  let eH : (Y × Y × (RestSlots X x₁ x₂ → Y)) ≃ (X → Y) :=
    { toFun := fun p => patch2Table x₁ x₂ p.1 p.2.1 p.2.2
      invFun := fun H => (H x₁, H x₂, fun k => H k.1)
      left_inv := fun ⟨y₁, y₂, g⟩ =>
        Prod.ext (by simp [patch2Table]) (Prod.ext (by simp [patch2Table, hne.symm]) (funext fun k => by
          simp [patch2Table, k.2.1, k.2.2]))
      right_inv := fun H => by
        funext k; by_cases h1 : k = x₁
        · subst h1; simp [patch2Table]
        · by_cases h2 : k = x₂
          · subst h2; simp [patch2Table, h1]
          · simp [patch2Table, h1, h2] }
  have hdiag_reindex : ∀ f : (X → Y) → ℂ,
      ∑ H : X → Y, (if H x₁ = H x₂ then ‖f H‖ ^ 2 else 0) =
      ∑ v : Y, ∑ g : RestSlots X x₁ x₂ → Y, ‖f (patch2Table x₁ x₂ v v g)‖ ^ 2 := fun f => by
    rw [← Fintype.sum_equiv eH _ _ (fun _ => rfl), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro y₁ _; rw [Fintype.sum_prod_type]
    have hpt : ∀ y₂ : Y,
        ∑ g : RestSlots X x₁ x₂ → Y,
          (if eH (y₁, y₂, g) x₁ = eH (y₁, y₂, g) x₂ then ‖f (eH (y₁, y₂, g))‖ ^ 2 else 0) =
        if y₂ = y₁ then ∑ g : RestSlots X x₁ x₂ → Y, ‖f (patch2Table x₁ x₂ y₁ y₁ g)‖ ^ 2 else 0 := by
      intro y₂
      have h1 : ∀ g, eH (y₁, y₂, g) x₁ = y₁ := fun _ => by simp [eH, patch2Table]
      have h2 : ∀ g, eH (y₁, y₂, g) x₂ = y₂ := fun _ => by simp [eH, patch2Table, hne.symm]
      simp_rw [h1, h2]
      by_cases hy : y₂ = y₁
      · subst hy; simp [eH]
      · simp [hy, Ne.symm hy]
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hfactor_gen : ∀ (c' : (X → Option Y) → ℂ) (v : Y) (g : RestSlots X x₁ x₂ → Y),
      decompMap X c' (patch2Table x₁ x₂ v v g) =
      decompMap (RestSlots X x₁ x₂) (fun d =>
        ∑ i₁ : Option Y, ∑ i₂ : Option Y,
          ((stdDecompIsom Y i₁ v * stdDecompIsom Y i₂ v : ℝ) : ℂ) * c' (patch2DB x₁ x₂ i₁ i₂ d)) g := by
    intro c' v g
    unfold decompMap
    rw [← Fintype.sum_equiv (split2DBEquiv hne) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hsw : ∀ i₁ : Option Y,
        ∑ i₂ : Option Y, ∑ d : RestSlots X x₁ x₂ → Option Y,
          ((∏ k : X, stdDecompIsom Y (split2DBEquiv hne (i₁, i₂, d) k) (patch2Table x₁ x₂ v v g k) : ℝ) : ℂ) *
            c' (split2DBEquiv hne (i₁, i₂, d)) =
        ∑ d : RestSlots X x₁ x₂ → Option Y, ∑ i₂ : Option Y,
          ((∏ k : X, stdDecompIsom Y (patch2DB x₁ x₂ i₁ i₂ d k) (patch2Table x₁ x₂ v v g k) : ℝ) : ℂ) *
            c' (patch2DB x₁ x₂ i₁ i₂ d) := fun _ => Finset.sum_comm
    simp_rw [hsw]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i₁ _; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i₂ _
    rw [prod_patch2_eq hne, Complex.ofReal_mul, Complex.ofReal_mul]; ring
  have hc_eq : c = compMap X φ := (compMap_eq_allSlotsComp φ).symm
  have hc_sum1 : ∀ (d : RestSlots X x₁ x₂ → Option Y) (i₂ : Option Y),
      ∑ z : Y, c (patch2DB x₁ x₂ (some z) i₂ d) = 0 := by
    intro d i₂; rw [hc_eq]
    have heq : ∀ z : Y, patch2DB x₁ x₂ (some z) i₂ d =
        Function.update (patch2DB x₁ x₂ none i₂ d) x₁ (some z) := by
      intro z; funext k; by_cases h1 : k = x₁
      · subst h1; simp [patch2DB]
      · rw [Function.update_of_ne h1]; simp [patch2DB, h1]
    simp_rw [heq]; exact sum_compMap_update_some_eq_zero φ x₁ _
  have hc_sum2 : ∀ (d : RestSlots X x₁ x₂ → Option Y) (i₁ : Option Y),
      ∑ z : Y, c (patch2DB x₁ x₂ i₁ (some z) d) = 0 := by
    intro d i₁; rw [hc_eq]
    have heq : ∀ z : Y, patch2DB x₁ x₂ i₁ (some z) d =
        Function.update (patch2DB x₁ x₂ i₁ none d) x₂ (some z) := by
      intro z; funext k; by_cases h2 : k = x₂
      · subst h2; simp [patch2DB, hne.symm]
      · rw [Function.update_of_ne h2]; simp [patch2DB, h2]
    simp_rw [heq]; exact sum_compMap_update_some_eq_zero φ x₂ _
  have hreidx_all : ∀ f : (X → Option Y) → ℝ,
      ∑ D : X → Option Y, f D =
      ∑ d : RestSlots X x₁ x₂ → Option Y, ∑ i₁ : Option Y, ∑ i₂ : Option Y, f (patch2DB x₁ x₂ i₁ i₂ d) := by
    intro f
    rw [← Fintype.sum_equiv (split2DBEquiv hne) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hsw : ∀ i₁ : Option Y,
        ∑ i₂ : Option Y, ∑ d : RestSlots X x₁ x₂ → Option Y, f (patch2DB x₁ x₂ i₁ i₂ d) =
        ∑ d : RestSlots X x₁ x₂ → Option Y, ∑ i₂ : Option Y, f (patch2DB x₁ x₂ i₁ i₂ d) :=
      fun _ => Finset.sum_comm
    change ∑ i₁, ∑ i₂, ∑ d, f (patch2DB x₁ x₂ i₁ i₂ d) = _
    simp_rw [hsw]; rw [Finset.sum_comm]
  constructor
  · rw [hdiag_reindex]
    let wU : Y → (RestSlots X x₁ x₂ → Option Y) → ℂ := fun v d =>
      ∑ i₁ : Option Y, ∑ i₂ : Option Y,
        ((stdDecompIsom Y i₁ v * stdDecompIsom Y i₂ v : ℝ) : ℂ) * cBoth (patch2DB x₁ x₂ i₁ i₂ d)
    have h1 : ∑ v : Y, ∑ g : RestSlots X x₁ x₂ → Y, ‖decompMap X cBoth (patch2Table x₁ x₂ v v g)‖ ^ 2 ≤
        ∑ v : Y, ∑ d : RestSlots X x₁ x₂ → Option Y, ‖wU v d‖ ^ 2 := by
      apply Finset.sum_le_sum; intro v _
      simp_rw [hfactor_gen cBoth v]
      exact decompMap_norm_sq_le (RestSlots X x₁ x₂) (wU v)
    have hwU_eq : ∀ v d, wU v d = c (patch2DB x₁ x₂ (some v) (some v) d) := by
      intro v d
      have hbn : ∀ i₂, cBoth (patch2DB x₁ x₂ none i₂ d) = 0 := fun i₂ => by simp [cBoth, patch2DB]
      have hbsn : ∀ z₁, cBoth (patch2DB x₁ x₂ (some z₁) none d) = 0 := fun z₁ => by simp [cBoth, patch2DB, hne.symm]
      have hbss : ∀ z₁ z₂, cBoth (patch2DB x₁ x₂ (some z₁) (some z₂) d) = c (patch2DB x₁ x₂ (some z₁) (some z₂) d) :=
        fun z₁ z₂ => by simp [cBoth, patch2DB, hne.symm]
      have hsel : wU v d = ∑ z₁ : Y, ∑ z₂ : Y,
          ((stdDecompIsom Y (some z₁) v * stdDecompIsom Y (some z₂) v : ℝ) : ℂ) *
            c (patch2DB x₁ x₂ (some z₁) (some z₂) d) := by
        simp only [wU, Fintype.sum_option, hbn, hbsn, hbss, mul_zero, Finset.sum_const_zero, zero_add]
      rw [hsel]
      exact (twoSlot_sharp_sqrt2_decomp (fun i₁ i₂ => c (patch2DB x₁ x₂ i₁ i₂ d))
        (hc_sum1 d) (hc_sum2 d)).1 v
    refine le_trans h1 ?_
    simp_rw [hwU_eq]
    rw [Finset.sum_comm, hreidx_all]
    apply Finset.sum_le_sum; intro d _
    have hstep_i1 : ∑ v : Y, ‖c (patch2DB x₁ x₂ (some v) (some v) d)‖ ^ 2 ≤
        ∑ z₁ : Y, ∑ i₂ : Option Y,
          if has2Coll (patch2DB x₁ x₂ (some z₁) i₂ d) then ‖c (patch2DB x₁ x₂ (some z₁) i₂ d)‖ ^ 2 else 0 := by
      apply Finset.sum_le_sum; intro v _
      have hcoll_vv : has2Coll (patch2DB x₁ x₂ (some v) (some v) d) :=
        ⟨x₁, x₂, hne, v, by simp [patch2DB], by simp [patch2DB, hne.symm]⟩
      have hsingle := Finset.single_le_sum
        (f := fun i₂ : Option Y =>
          if has2Coll (patch2DB x₁ x₂ (some v) i₂ d) then ‖c (patch2DB x₁ x₂ (some v) i₂ d)‖ ^ 2 else 0)
        (fun i₂ _ => by dsimp only; split_ifs <;> positivity) (Finset.mem_univ (some v))
      simpa only [if_pos hcoll_vv] using hsingle
    rw [Fintype.sum_option]
    have hnone_nn : 0 ≤ ∑ i₂ : Option Y,
        if has2Coll (patch2DB x₁ x₂ none i₂ d) then ‖c (patch2DB x₁ x₂ none i₂ d)‖ ^ 2 else 0 :=
      Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
    linarith only [hstep_i1, hnone_nn]
  · rw [hdiag_reindex]
    let wV : Y → (RestSlots X x₁ x₂ → Option Y) → ℂ := fun v d =>
      ∑ i₁ : Option Y, ∑ i₂ : Option Y,
        ((stdDecompIsom Y i₁ v * stdDecompIsom Y i₂ v : ℝ) : ℂ) * cBlank (patch2DB x₁ x₂ i₁ i₂ d)
    have h1 : ∑ v : Y, ∑ g : RestSlots X x₁ x₂ → Y, ‖decompMap X cBlank (patch2Table x₁ x₂ v v g)‖ ^ 2 ≤
        ∑ v : Y, ∑ d : RestSlots X x₁ x₂ → Option Y, ‖wV v d‖ ^ 2 := by
      apply Finset.sum_le_sum; intro v _
      simp_rw [hfactor_gen cBlank v]
      exact decompMap_norm_sq_le (RestSlots X x₁ x₂) (wV v)
    refine le_trans h1 ?_
    rw [Finset.sum_comm, hreidx_all, Finset.mul_sum]
    apply Finset.sum_le_sum; intro d _
    have hwV_eq : ∀ v : Y, wV v d =
        ((stdDecompIsom Y none v * stdDecompIsom Y none v : ℝ) : ℂ) * c (patch2DB x₁ x₂ none none d) +
        (∑ z₂ : Y, ((stdDecompIsom Y none v * stdDecompIsom Y (some z₂) v : ℝ) : ℂ) *
          c (patch2DB x₁ x₂ none (some z₂) d)) +
        (∑ z₁ : Y, ((stdDecompIsom Y (some z₁) v * stdDecompIsom Y none v : ℝ) : ℂ) *
          c (patch2DB x₁ x₂ (some z₁) none d)) := by
      intro v
      have hkn : ∀ i₂, cBlank (patch2DB x₁ x₂ none i₂ d) = c (patch2DB x₁ x₂ none i₂ d) :=
        fun i₂ => by simp [cBlank, patch2DB]
      have hksn : ∀ z₁, cBlank (patch2DB x₁ x₂ (some z₁) none d) = c (patch2DB x₁ x₂ (some z₁) none d) :=
        fun z₁ => by simp [cBlank, patch2DB, hne.symm]
      have hkss : ∀ z₁ z₂, cBlank (patch2DB x₁ x₂ (some z₁) (some z₂) d) = 0 :=
        fun z₁ z₂ => by simp [cBlank, patch2DB, hne.symm]
      simp only [wV, Fintype.sum_option, hkn, hksn, hkss, mul_zero, Finset.sum_const_zero, add_zero]
    simp_rw [hwV_eq]
    have h2slot := (twoSlot_sharp_sqrt2_decomp (fun i₁ i₂ => c (patch2DB x₁ x₂ i₁ i₂ d))
      (hc_sum1 d) (hc_sum2 d)).2
    have hsum_le : ‖c (patch2DB x₁ x₂ none none d)‖ ^ 2 +
        (∑ z : Y, ‖c (patch2DB x₁ x₂ none (some z) d)‖ ^ 2) +
        (∑ z : Y, ‖c (patch2DB x₁ x₂ (some z) none d)‖ ^ 2) ≤
        ∑ i₁ : Option Y, ∑ i₂ : Option Y, ‖c (patch2DB x₁ x₂ i₁ i₂ d)‖ ^ 2 := by
      rw [Fintype.sum_option]; simp_rw [Fintype.sum_option]; rw [Finset.sum_add_distrib]
      have hnn : 0 ≤ ∑ z₁ : Y, ∑ z₂ : Y, ‖c (patch2DB x₁ x₂ (some z₁) (some z₂) d)‖ ^ 2 :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      linarith only [hnn]
    exact le_trans h2slot (mul_le_mul_of_nonneg_left hsum_le (by positivity))

omit [DecidableEq A] in
/-- **HEADLINE SHARP `√(2 / |Y|)` ZERO-QUERY STANDARD-ORACLE READOUT THEOREM (Pure Standard Axioms):**
    For EVERY finite `A, X, Y` (`[Nonempty Y]`), EVERY readout map `out : A → X × X`,
    and EVERY normalized global QROM state `ψ` (`∑ ‖ψ‖² = 1`):
      `√(stdCollisionFindProb out ψ) ≤ √(compCollisionProb ψ) + √(2 / |Y|)`!
    Improves Module 13's `√(12 / |Y|)` to the exact tight zero-query constant `√(2 / |Y|)`! -/
theorem stdCollisionFindProb_sqrt_le_sqrt2 [Nonempty Y]
    (out : A → X × X) (ψ : GlobalState A X Y)
    (hnorm : ∑ a : A, ∑ x : X, ∑ y : Y, ∑ H : X → Y, ‖ψ ⟨a, x, y, H⟩‖ ^ 2 = 1) :
    Real.sqrt (stdCollisionFindProb out ψ) ≤
      Real.sqrt (compCollisionProb ψ) + Real.sqrt (2 / (Fintype.card Y : ℝ)) := by
  classical
  letI : DecidablePred (has2Coll (X := X) (Y := Y)) := Classical.decPred _
  let cBoth : A → X → Y → (X → Option Y) → ℂ := fun a x y D =>
    if (D (out a).1).isSome ∧ (D (out a).2).isSome then allSlotsComp (fun H => ψ ⟨a, x, y, H⟩) D else 0
  let cBlank : A → X → Y → (X → Option Y) → ℂ := fun a x y D =>
    if ¬ ((D (out a).1).isSome ∧ (D (out a).2).isSome) then allSlotsComp (fun H => ψ ⟨a, x, y, H⟩) D else 0
  let U : A × X × Y × (X → Y) → ℂ := fun ⟨a, x, y, H⟩ =>
    if (out a).1 ≠ (out a).2 ∧ H (out a).1 = H (out a).2 then decompMap X (cBoth a x y) H else 0
  let V : A × X × Y × (X → Y) → ℂ := fun ⟨a, x, y, H⟩ =>
    if (out a).1 ≠ (out a).2 ∧ H (out a).1 = H (out a).2 then decompMap X (cBlank a x y) H else 0
  have hsplit_pt : ∀ s : A × X × Y × (X → Y),
      (if (out s.1).1 ≠ (out s.1).2 ∧ s.2.2.2 (out s.1).1 = s.2.2.2 (out s.1).2 then ψ s else 0) =
      U s + V s := by
    rintro ⟨a, x, y, H⟩
    by_cases hcond : (out a).1 ≠ (out a).2 ∧ H (out a).1 = H (out a).2
    · simp only [U, V, if_pos hcond]
      have hrec := congrFun (decompMap_compMap X (fun H' => ψ ⟨a, x, y, H'⟩)) H
      rw [compMap_eq_allSlotsComp] at hrec
      rw [← hrec]
      unfold decompMap; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro D _
      simp only [cBoth, cBlank]
      by_cases hb : (D (out a).1).isSome ∧ (D (out a).2).isSome
      · rw [if_pos hb, if_neg (not_not.mpr hb), mul_zero, add_zero]
      · rw [if_neg hb, if_pos hb, mul_zero, zero_add]
    · simp only [U, V, if_neg hcond, add_zero]
  have hmink : Real.sqrt (∑ s, ‖U s + V s‖ ^ 2) ≤
      Real.sqrt (∑ s, ‖U s‖ ^ 2) + Real.sqrt (∑ s, ‖V s‖ ^ 2) := by
    set SU : ℝ := ∑ s, ‖U s‖ ^ 2
    set SV : ℝ := ∑ s, ‖V s‖ ^ 2
    have hSU : 0 ≤ SU := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hSV : 0 ≤ SV := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hcs : ∑ s, ‖U s‖ * ‖V s‖ ≤ Real.sqrt SU * Real.sqrt SV := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s => ‖U s‖) (fun s => ‖V s‖)
      have hnn : 0 ≤ ∑ s, ‖U s‖ * ‖V s‖ := Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      calc ∑ s, ‖U s‖ * ‖V s‖ = Real.sqrt ((∑ s, ‖U s‖ * ‖V s‖) ^ 2) := (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt (SU * SV) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt SU * Real.sqrt SV := Real.sqrt_mul hSU SV
    have hle : ∑ s, ‖U s + V s‖ ^ 2 ≤ (Real.sqrt SU + Real.sqrt SV) ^ 2 := by
      have hpt : ∀ s, ‖U s + V s‖ ^ 2 ≤ ‖U s‖ ^ 2 + 2 * (‖U s‖ * ‖V s‖) + ‖V s‖ ^ 2 := fun s => by
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (U s) (V s)) 2; linarith
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hpt s)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
      have hsq : (Real.sqrt SU + Real.sqrt SV) ^ 2 = SU + 2 * (Real.sqrt SU * Real.sqrt SV) + SV := by
        rw [add_sq, Real.sq_sqrt hSU, Real.sq_sqrt hSV]; ring
      linarith
    calc Real.sqrt (∑ s, ‖U s + V s‖ ^ 2)
        ≤ Real.sqrt ((Real.sqrt SU + Real.sqrt SV) ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt SU + Real.sqrt SV := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hstd_eq : stdCollisionFindProb out ψ = ∑ s : A × X × Y × (X → Y), ‖U s + V s‖ ^ 2 := by
    unfold stdCollisionFindProb
    rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro a _
    rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro x _
    rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro H _
    rw [← hsplit_pt ⟨a, x, y, H⟩]; split_ifs <;> simp
  have hbranch : ∀ (a : A) (x : X) (y : Y),
      (∑ H : X → Y, ‖U ⟨a, x, y, H⟩‖ ^ 2 ≤
        ∑ D : X → Option Y, if has2Coll D then ‖allSlotsComp (fun H => ψ ⟨a, x, y, H⟩) D‖ ^ 2 else 0) ∧
      (∑ H : X → Y, ‖V ⟨a, x, y, H⟩‖ ^ 2 ≤
        (2 / (Fintype.card Y : ℝ)) * ∑ D : X → Option Y, ‖allSlotsComp (fun H => ψ ⟨a, x, y, H⟩) D‖ ^ 2) := by
    intro a x y
    by_cases hne : (out a).1 ≠ (out a).2
    · have hb := multiSlot_sharp_sqrt2_branch hne (fun H => ψ ⟨a, x, y, H⟩)
      have hU_eq : ∑ H : X → Y, ‖U ⟨a, x, y, H⟩‖ ^ 2 =
          ∑ H : X → Y, if H (out a).1 = H (out a).2 then ‖decompMap X (cBoth a x y) H‖ ^ 2 else 0 := by
        apply Finset.sum_congr rfl; intro H _; by_cases heq : H (out a).1 = H (out a).2 <;> simp [U, hne, heq]
      have hV_eq : ∑ H : X → Y, ‖V ⟨a, x, y, H⟩‖ ^ 2 =
          ∑ H : X → Y, if H (out a).1 = H (out a).2 then ‖decompMap X (cBlank a x y) H‖ ^ 2 else 0 := by
        apply Finset.sum_congr rfl; intro H _; by_cases heq : H (out a).1 = H (out a).2 <;> simp [V, hne, heq]
      rw [hU_eq, hV_eq]; exact hb
    · have hU0 : ∑ H : X → Y, ‖U ⟨a, x, y, H⟩‖ ^ 2 = 0 := by
        apply Finset.sum_eq_zero; intro H _; simp [U, hne]
      have hV0 : ∑ H : X → Y, ‖V ⟨a, x, y, H⟩‖ ^ 2 = 0 := by
        apply Finset.sum_eq_zero; intro H _; simp [V, hne]
      rw [hU0, hV0]
      exact ⟨Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity),
             mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))⟩
  have hU_tot : ∑ s : A × X × Y × (X → Y), ‖U s‖ ^ 2 ≤ compCollisionProb ψ := by
    unfold compCollisionProb globalExp globalCompPot
    rw [Fintype.sum_prod_type]; apply Finset.sum_le_sum; intro a _
    rw [Fintype.sum_prod_type]; apply Finset.sum_le_sum; intro x _
    rw [Fintype.sum_prod_type]; apply Finset.sum_le_sum; intro y _
    have hb := (hbranch a x y).1
    have hrhs : ∑ D : X → Option Y,
        (if has2Coll D then (1 : ℝ) else 0) * ‖allSlotsComp (fun H => ψ ⟨a, x, y, H⟩) D‖ ^ 2 =
        ∑ D : X → Option Y, if has2Coll D then ‖allSlotsComp (fun H => ψ ⟨a, x, y, H⟩) D‖ ^ 2 else 0 := by
      apply Finset.sum_congr rfl; intro D _; split_ifs <;> simp
    rw [hrhs]; exact hb
  have hV_tot : ∑ s : A × X × Y × (X → Y), ‖V s‖ ^ 2 ≤ 2 / (Fintype.card Y : ℝ) := by
    have hsum : ∑ s : A × X × Y × (X → Y), ‖V s‖ ^ 2 ≤
        (2 / (Fintype.card Y : ℝ)) *
          ∑ a : A, ∑ x : X, ∑ y : Y, ∑ D : X → Option Y, ‖allSlotsComp (fun H => ψ ⟨a, x, y, H⟩) D‖ ^ 2 := by
      rw [Finset.mul_sum, Fintype.sum_prod_type]; apply Finset.sum_le_sum; intro a _
      rw [Finset.mul_sum, Fintype.sum_prod_type]; apply Finset.sum_le_sum; intro x _
      rw [Finset.mul_sum, Fintype.sum_prod_type]; apply Finset.sum_le_sum; intro y _
      exact (hbranch a x y).2
    have hpars : ∑ a : A, ∑ x : X, ∑ y : Y, ∑ D : X → Option Y, ‖allSlotsComp (fun H => ψ ⟨a, x, y, H⟩) D‖ ^ 2 = 1 := by
      have hpt : ∀ a x y, ∑ D : X → Option Y, ‖allSlotsComp (fun H => ψ ⟨a, x, y, H⟩) D‖ ^ 2 =
          ∑ H : X → Y, ‖ψ ⟨a, x, y, H⟩‖ ^ 2 := fun a x y => by
        rw [← compMap_eq_allSlotsComp]; exact compMap_norm_sq X (fun H => ψ ⟨a, x, y, H⟩)
      simp_rw [hpt]; exact hnorm
    rw [hpars, mul_one] at hsum; exact hsum
  rw [hstd_eq]
  exact le_trans hmink (add_le_add (Real.sqrt_le_sqrt hU_tot) (Real.sqrt_le_sqrt hV_tot))

/-- **Immediate Sharp-Readout Upgrade of Module 30's `6893/20000` Curve (`+ √(2 / 2^n)`):**
    Replaces `+ √(12 / 2^n)` with the exact sharp zero-query readout `+ √(2 / 2^n)` directly on
    `execStdBitstringXorQROM` for EVERY `n, T`! -/
theorem unconditional_std_bitstring_xor_qrom_6893_20000_sharp_readout
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (n : Nat)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1)
    (T : Nat) (out : A → X × X) :
    stdCollisionFindProb out
        (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      (Real.sqrt ((6893 / 20000 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ)) +
        Real.sqrt (2 / ((2 ^ n : Nat) : ℝ))) ^ 2 := by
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
    have hread := stdCollisionFindProb_sqrt_le_sqrt2 out ψ_std hnorm_std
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
    have hread := stdCollisionFindProb_sqrt_le_sqrt2 out ψ_ph hnorm_ph
    rw [hcard] at hread
    have hprob_eq : stdCollisionFindProb out ψ_std = stdCollisionFindProb out ψ_ph :=
      (stdCollisionFindProb_hadamardAlg_inv n out ψ_std).symm
    have hsqrt_le : Real.sqrt (stdCollisionFindProb out ψ_std) ≤
        Real.sqrt ((6893 / 20000 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ)) +
          Real.sqrt (2 / ((2 ^ n : Nat) : ℝ)) := by
      rw [hprob_eq]; exact le_trans hread (add_le_add_right (Real.sqrt_le_sqrt hcomp_le) _)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt hprob_nn] at hsq

end SharpSqrt2Readout

end QROMExactConstants.SignSensitiveBlockAndSharpReadout
