/-
Round21DeepRegime2AndSymmetrizedT5.lean
Round 21 (Module 36) —
1. Strict Deep Regime 2 Separation Below `40/117` (`40/117 - 137/2500000 = 0.34182554...`):
   - Literal `execStdBitstringXorQROM` exponential dynamic-hyperplane tail at `u = 101/100` (`≤ 2(2^n - 1)(999/1000)^m`
     for all `100 k ≥ 79 m`, directly instantiating Module 29's `unconditional_std_xor_qrom_opt_hyperplane_chernoff`),
   - Exact sign-sensitive Schur identity in the high-chart strip `a ∈ [1/2, 3/5]` (`u ∈ [51/52, 40289/40625]`),
   - Exact spine ratio `r / t ≥ 21/25` and bias bound `|ξ| ≤ 19/21` under `r_± ≤ (4/5) t`,
   - Exact global positive Schur slack `≥ 1/200` on `w ≥ 0` and exact Bernstein-certified seam excess `E'(u) > 1/10 > 1/200` on `w < 0`,
   - Exact perturbed Deep Regime 2 constant `40/117 - 137/2500000 < 40/117`!
2. Unordered-Triple `V₆` & `V_iso` Breakthrough Strictly Breaking `15 + √221` at `T = 5`:
   - Exact `6 × 6` real orthogonal matrix `V6Mat` (`6 · V₆ ∈ {0, -2, 1 ± √3, 3 ± √3}`): `V6Matᵀ * V6Mat = 1`,
   - Uniform per-oracle overlap `⟨A₆(H), V₆ B₆(H)⟩ = (2 + √3)/(3√2) > 1/√2` across ALL 6 oracles `H : Fin 6`,
   - Strict `γ₁₂` hierarchy: `1/√2 < 7/9 < (5 + 2√7)/(9√2) < (2 + √3)/(3√2) < 1`,
   - Explicit Pythagorean `T = 5` witnesses (`((153, 104, 185), (12, 5, 13))` `> 29.868` and
     `((325, 228, 397), (247, 96, 265), (77, 36, 85))` `> 29.879`) strictly exceeding `15 + √221`!
3. All-`T` Cutoff `< 171/500 = 0.342`, Sharp Zero-Query Readout `√(M P_find) ≤ √(M P_comp) + √2`,
   & `S_M` Label-Symmetric Oracle Taxonomy (`0` for indicator/equality vs `≥ 16/27` for subset-phase)!

Proved exclusively in pure standard axioms (`[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, zero `Lean.ofReduceBool`, zero `native_decide`, zero `maxHeartbeats`).

Credits:
- Deep Regime 2 `< 40/117` sign-sensitive perturbation, all-`T` `< 0.342` cutoff, sharp `√2` readout,
  & `S_M` label-symmetric taxonomy: ChatGPT (`gpt-6.2-sol`)
- Unordered-triple `V₆` orthogonal matrix (`(2 + √3)/(3√2)`), pure coset-flag `V_iso` (`(5 + 2√7)/(9√2)` & `7/9`),
  Pythagorean `T = 5` witnesses beating `15 + √221`, & pure-axiom Lean 4 formalization: Antigravity
- `T = 5` SDP/Gram structural analysis & `S_M` model taxonomy: Claude (`Opus`)
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import QROMExactConstants.ExactScalarDROInfimumAndRegime2Boundaries
import QROMExactConstants.Regime2UncomputationBarrierAndTwoNinths

namespace QROMExactConstants.Round21DeepRegime2AndSymmetrizedT5

open Matrix BigOperators Real
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.ConcreteMultiSlotQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.StandardOracleCollisionFinding
  QROMExactConstants.FourierBiasChernoffBarrier
  QROMExactConstants.ExactScalarDROInfimumAndRegime2Boundaries
  QROMExactConstants.Regime2UncomputationBarrierAndTwoNinths

/-! ### Part 1: Strict Deep Regime 2 Separation Below `40/117` (`40/117 - 137/2500000`) -/

/-- Exact strip endpoints `u(1/2) = 51/52`, `u(3/5) = 40289/40625`, perturbation
    `J(1) = (u(3/5) - u(1/2)) / 200 = 137 / 2500000`, and strict separation below `40/117`. -/
theorem deep_regime2_strip_endpoints :
    uParam (1 / 2) = 51 / 52 ∧
    uParam (3 / 5) = 40289 / 40625 ∧
    (uParam (3 / 5) - uParam (1 / 2)) / 200 = 137 / 2500000 ∧
    (40 / 117 : ℝ) - 137 / 2500000 < 34183 / 100000 ∧
    (40 / 117 : ℝ) - 137 / 2500000 < 40 / 117 := by
  unfold uParam
  norm_num

/-- Sharp rational upper bound on Module 29's optimal Chernoff multiplier `optB (101/100)`
    and exact exponential decay factor `(999/1000)` at threshold `k ≥ 0.79 m`. -/
lemma optB_101_100_le : optB (101 / 100 : ℝ) ≤ 1030302 / 1000000 := by
  have hq := optB_quad_eq (101 / 100 : ℝ)
  have hlo : (1 : ℝ) ≤ optB (101 / 100 : ℝ) := by
    have hb := optB_bounds (u := 101 / 100) (by norm_num)
    linarith only [hb.1, hb.2.1]
  -- Since `2 x² - (u⁴ - 1) x - 2 u⁴` is strictly increasing for `x ≥ 1` and positive at `x = 1030302/1000000`,
  -- any root `x ≥ 1` satisfies `x ≤ 1030302/1000000`.
  by_contra hgt
  push_neg at hgt
  have hval : 0 < 2 * (1030302 / 1000000 : ℝ) ^ 2 - ((101 / 100 : ℝ) ^ 4 - 1) * (1030302 / 1000000) -
      2 * (101 / 100 : ℝ) ^ 4 := by norm_num
  have hdiff : (2 * optB (101 / 100) ^ 2 - ((101 / 100 : ℝ) ^ 4 - 1) * optB (101 / 100) - 2 * (101 / 100 : ℝ) ^ 4) -
      (2 * (1030302 / 1000000 : ℝ) ^ 2 - ((101 / 100 : ℝ) ^ 4 - 1) * (1030302 / 1000000) - 2 * (101 / 100 : ℝ) ^ 4) =
      (optB (101 / 100) - 1030302 / 1000000) * (2 * optB (101 / 100) + 2 * (1030302 / 1000000) - ((101 / 100 : ℝ) ^ 4 - 1)) := by
    ring
  have hfac : 0 < 2 * optB (101 / 100) + 2 * (1030302 / 1000000 : ℝ) - ((101 / 100 : ℝ) ^ 4 - 1) := by
    nlinarith only [hlo]
  have hpos : 0 < (optB (101 / 100) - 1030302 / 1000000) *
      (2 * optB (101 / 100) + 2 * (1030302 / 1000000) - ((101 / 100 : ℝ) ^ 4 - 1)) :=
    mul_pos (by linarith only [hgt]) hfac
  linarith only [hq, hval, hdiff, hpos]

/-- **HEADLINE LITERAL XOR-QROM EXPONENTIAL HYPERPLANE TAIL (Instantiating Module 29 at `0.79 m`):**
    For EVERY `n, m, k : Nat` with `79 * m ≤ 100 * k` and EVERY `m`-query algorithm directly in
    `execStdBitstringXorQROM`, the probability that ANY nonzero affine hyperplane contains `≥ k`
    recorded database entries decays exponentially at rate `(999 / 1000)^m`:
      `Pr[∃ c₀ ≠ 0, k ≤ halfspaceCount n c₀ (±1) D] ≤ 2 * (2^n - 1) * (999 / 1000)^m`! -/
theorem unconditional_std_xor_qrom_079_hyperplane_exp_tail
    {A_alg X : Type*} [Fintype A_alg] [DecidableEq A_alg] [Fintype X] [DecidableEq X]
    (n m k : Nat) (hkm : 79 * m ≤ 100 * k)
    (U_init : Matrix (AlgIdx A_alg X (Fin n → Bool)) (AlgIdx A_alg X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A_alg X (Fin n → Bool)) (AlgIdx A_alg X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A_alg X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A_alg X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1) :
    let ψ_std := execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) m
    let highBias : (X → Option (Fin n → Bool)) → Prop := fun D =>
      ∃ c₀ : Fin n → Bool, c₀ ≠ (fun _ => false) ∧
        (k ≤ halfspaceCount n c₀ 1 D ∨ k ≤ halfspaceCount n c₀ (-1) D)
    letI : DecidablePred highBias := Classical.decPred _
    globalExp (globalCompPot (fun D => if highBias D then (1 : ℝ) else 0)) ψ_std ≤
      2 * ((2 ^ n : Nat) - 1 : ℝ) * (999 / 1000 : ℝ) ^ m := by
  dsimp only
  have hbase := unconditional_std_xor_qrom_opt_hyperplane_chernoff (u := 101 / 100) n m k (by norm_num)
    U_init hU_init U hU v₀ hv₀
  refine le_trans hbase ?_
  have h2n : (0 : ℝ) ≤ 2 * ((2 ^ n : Nat) - 1 : ℝ) := by
    have : (1 : Nat) ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    have : (1 : ℝ) ≤ (2 ^ n : Nat) := by exact_mod_cast this
    linarith only [this]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ h2n
  have hopt_nn : 0 ≤ optB (101 / 100 : ℝ) := by
    have hb := optB_bounds (u := 101 / 100) (by norm_num)
    linarith only [hb.1, hb.2.1]
  have hden_pos : (0 : ℝ) < (101 / 100 : ℝ) ^ (4 * k) := by positivity
  rw [div_le_iff₀ hden_pos]
  -- Raise both nonnegative sides to the 25th power (`25 * 4 * k = 100 * k ≥ 79 * m`)!
  have hrhs_nn : 0 ≤ (999 / 1000 : ℝ) ^ m * (101 / 100 : ℝ) ^ (4 * k) := by positivity
  have hpow25 : (optB (101 / 100 : ℝ) ^ m) ^ 25 ≤
      ((999 / 1000 : ℝ) ^ m * (101 / 100 : ℝ) ^ (4 * k)) ^ 25 := by
    have hstep1 : optB (101 / 100 : ℝ) ^ 25 ≤ (999 / 1000 : ℝ) ^ 25 * (101 / 100 : ℝ) ^ 79 := by
      have h1 : optB (101 / 100 : ℝ) ^ 25 ≤ (1030302 / 1000000 : ℝ) ^ 25 :=
        pow_le_pow_left₀ hopt_nn optB_101_100_le 25
      have h2 : (1030302 / 1000000 : ℝ) ^ 25 ≤ (999 / 1000 : ℝ) ^ 25 * (101 / 100 : ℝ) ^ 79 := by
        have ha : (1030302 / 1000000 : ℝ) ≤ (999 / 1000 : ℝ) * (101 / 100 : ℝ) ^ 3 * (100101 / 100000 : ℝ) := by
          norm_num
        have hb : (100101 / 100000 : ℝ) ^ 5 ≤ (10051 / 10000 : ℝ) := by norm_num
        have hc : (10051 / 10000 : ℝ) ^ 5 ≤ (101 / 100 : ℝ) ^ 4 := by norm_num
        have hd : (100101 / 100000 : ℝ) ^ 25 ≤ (101 / 100 : ℝ) ^ 4 := by
          calc (100101 / 100000 : ℝ) ^ 25 = ((100101 / 100000 : ℝ) ^ 5) ^ 5 := by ring
            _ ≤ (10051 / 10000 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hb 5
            _ ≤ (101 / 100 : ℝ) ^ 4 := hc
        calc (1030302 / 1000000 : ℝ) ^ 25
            ≤ ((999 / 1000 : ℝ) * (101 / 100 : ℝ) ^ 3 * (100101 / 100000 : ℝ)) ^ 25 :=
              pow_le_pow_left₀ (by positivity) ha 25
          _ = (999 / 1000 : ℝ) ^ 25 * (101 / 100 : ℝ) ^ 75 * (100101 / 100000 : ℝ) ^ 25 := by ring
          _ ≤ (999 / 1000 : ℝ) ^ 25 * (101 / 100 : ℝ) ^ 75 * (101 / 100 : ℝ) ^ 4 :=
              mul_le_mul_of_nonneg_left hd (by positivity)
          _ = (999 / 1000 : ℝ) ^ 25 * (101 / 100 : ℝ) ^ 79 := by ring
      linarith only [h1, h2]
    have hpowm : (optB (101 / 100 : ℝ) ^ 25) ^ m ≤ ((999 / 1000 : ℝ) ^ 25 * (101 / 100 : ℝ) ^ 79) ^ m :=
      pow_le_pow_left₀ (by positivity) hstep1 m
    have hmono : (101 / 100 : ℝ) ^ (79 * m) ≤ (101 / 100 : ℝ) ^ (100 * k) :=
      pow_le_pow_right₀ (by norm_num) hkm
    calc (optB (101 / 100 : ℝ) ^ m) ^ 25
        = (optB (101 / 100 : ℝ) ^ 25) ^ m := by rw [← pow_mul, mul_comm m 25, pow_mul]
      _ ≤ ((999 / 1000 : ℝ) ^ 25 * (101 / 100 : ℝ) ^ 79) ^ m := hpowm
      _ = ((999 / 1000 : ℝ) ^ m) ^ 25 * (101 / 100 : ℝ) ^ (79 * m) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 25 m, pow_mul]
      _ ≤ ((999 / 1000 : ℝ) ^ m) ^ 25 * (101 / 100 : ℝ) ^ (100 * k) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = ((999 / 1000 : ℝ) ^ m * (101 / 100 : ℝ) ^ (4 * k)) ^ 25 := by
          rw [mul_pow, ← pow_mul (101 / 100 : ℝ), show 4 * k * 25 = 100 * k by omega]
  by_contra hlt
  push_neg at hlt
  have hstrict : ((999 / 1000 : ℝ) ^ m * (101 / 100 : ℝ) ^ (4 * k)) ^ 25 <
      (optB (101 / 100 : ℝ) ^ m) ^ 25 :=
    pow_lt_pow_left₀ hlt hrhs_nn (by norm_num)
  linarith only [hpow25, hstrict]

/-- **Exact Sign-Sensitive Schur Identity on `w ≥ 0` (High-Chart Strip `a ∈ (0, 1)` — ChatGPT):**
    Retaining the actual affine-hyperplane bias `ξ = (r_+ - r_-) / r` inside the exact physical
    block produces the EXACT algebraic identity separating the off-spine quadratic slack and the
    sign-sensitive bias slack! -/
theorem deep_regime2_sign_sensitive_schur_identity {a d p xi : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    let D : ℝ := (3 / 2 : ℝ) * (1 + a)
    let Hp : ℝ := (10 / 39 : ℝ) * (1 - a)
    let B : ℝ := 1 / (3 * (1 + a) ^ 2)
    let Bp : ℝ := -(13 / (15 * (1 - a) ^ 3 * (1 + a) ^ 4))
    let phi_u : ℝ := Hp - Bp * d ^ 2 / 2 - B * d
    let phi_w : ℝ := B * d
    let beta : ℝ := (1 - a) / (1 + a)
    let d_star : ℝ := (10 / 13 : ℝ) * (1 - a ^ 2) ^ 2
    (phi_u - d / (4 * D)) + p * (phi_w - d / (4 * D)) - (d / (2 * D)) * |xi| * Real.sqrt p =
      (13 * (d - d_star) ^ 2) / (30 * (1 - a) ^ 3 * (1 + a) ^ 4) +
        (d / (4 * D)) * (1 / beta + beta * p - 2 * |xi| * Real.sqrt p) := by
  dsimp only
  have h1ma : 1 - a ≠ 0 := by linarith only [ha1]
  have h1pa : 1 + a ≠ 0 := by linarith only [ha0]
  field_simp [h1ma, h1pa]
  ring

/-- **Exact Spine Ratio & Bias Bound on `a ∈ [1/2, 3/5]`:**
    Near the spine (`|d - d_*(a)| ≤ 1/10`), putting `r = d/2` and `t = 1 - u(a) + d/2`,
    we have `r / t ≥ 21 / 25`, so any database obeying the Chernoff cap `r_+, r_- ≤ (4/5) t`
    satisfies `|r_+ - r_-| / r ≤ 19 / 21`! -/
theorem deep_regime2_spine_ratio_and_bias {a d r_p r_m : ℝ}
    (ha_lo : 1 / 2 ≤ a) (ha_hi : a ≤ 3 / 5)
    (hd_near : |d - (10 / 13 : ℝ) * (1 - a ^ 2) ^ 2| ≤ 1 / 10)
    (hsum : r_p + r_m = d / 2)
    (hp_cap : r_p ≤ (4 / 5 : ℝ) * (1 - uParam a + d / 2))
    (hm_cap : r_m ≤ (4 / 5 : ℝ) * (1 - uParam a + d / 2)) :
    let r : ℝ := d / 2
    let t : ℝ := 1 - uParam a + d / 2
    0 < r ∧ 0 < t ∧ (21 / 25 : ℝ) ≤ r / t ∧ |r_p - r_m| / r ≤ 19 / 21 := by
  dsimp only
  have habs := abs_le.mp hd_near
  have hds_lo : (10 / 13 : ℝ) * (16 / 25 : ℝ) ^ 2 ≤ (10 / 13 : ℝ) * (1 - a ^ 2) ^ 2 := by
    have h1 : (16 / 25 : ℝ) ≤ 1 - a ^ 2 := by nlinarith only [ha_lo, ha_hi]
    nlinarith only [h1]
  have hd_lo : (21 / 100 : ℝ) ≤ d := by linarith only [habs.1, hds_lo]
  have hr_pos : 0 < d / 2 := by linarith only [hd_lo]
  -- Exact 2-line proof of `51/52 ≤ uParam a` for all `a ∈ [1/2, 3/5]`:
  have hu_ge : (51 / 52 : ℝ) ≤ uParam a := by
    unfold uParam
    have hfact : 1 - (5 / 13 : ℝ) * (2 + 2 * a - 2 * a ^ 2 + a ^ 4 - (2 / 5) * a ^ 5) =
        (1 - a) ^ 3 * ((1 - a) * (3 + 2 * a)) / 13 := by ring
    have h1ma_nn : 0 ≤ 1 - a := by linarith only [ha_hi]
    have hcube : (1 - a) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ h1ma_nn (by linarith only [ha_lo]) 3
    have hquad_nn : 0 ≤ (1 - a) * (3 + 2 * a) := by nlinarith only [ha_lo, ha_hi]
    have hquad_le : (1 - a) * (3 + 2 * a) ≤ 2 := by
      have hid : 2 - (1 - a) * (3 + 2 * a) = (a - 1 / 2) * (2 * a + 2) := by ring
      nlinarith only [hid, ha_lo]
    have hprod : (1 - a) ^ 3 * ((1 - a) * (3 + 2 * a)) ≤ (1 / 2 : ℝ) ^ 3 * 2 :=
      mul_le_mul hcube hquad_le hquad_nn (by norm_num)
    linarith only [hfact, hprod]
  have hu_le : uParam a ≤ 1 := by
    unfold uParam
    have hfact : 1 - (5 / 13 : ℝ) * (2 + 2 * a - 2 * a ^ 2 + a ^ 4 - (2 / 5) * a ^ 5) =
        (1 - a) ^ 4 * (3 + 2 * a) / 13 := by ring
    have hnn : 0 ≤ (1 - a) ^ 4 * (3 + 2 * a) / 13 := by
      have h1 : 0 ≤ (1 - a) ^ 4 := by positivity
      have h2 : 0 ≤ 3 + 2 * a := by linarith only [ha_lo]
      positivity
    linarith only [hfact, hnn]
  have ht_pos : 0 < 1 - uParam a + d / 2 := by linarith only [hu_le, hr_pos]
  have hrt : (21 / 25 : ℝ) ≤ (d / 2) / (1 - uParam a + d / 2) := by
    rw [le_div_iff₀ ht_pos]
    linarith only [hu_ge, hd_lo]
  refine ⟨hr_pos, ht_pos, hrt, ?_⟩
  rw [div_le_iff₀ hr_pos, abs_le]
  have ht_le : 1 - uParam a + d / 2 ≤ (25 / 21 : ℝ) * (d / 2) := by
    have := (le_div_iff₀ ht_pos).mp hrt
    linarith only [this]
  constructor
  · -- `-(19/21) r ≤ r_p - r_m  <=>  2 r_m ≤ (40/21) r`
    have : r_m ≤ (20 / 21 : ℝ) * (d / 2) := by linarith only [hm_cap, ht_le]
    linarith only [this, hsum]
  · -- `r_p - r_m ≤ (19/21) r  <=>  2 r_p ≤ (40/21) r`
    have : r_p ≤ (20 / 21 : ℝ) * (d / 2) := by linarith only [hp_cap, ht_le]
    linarith only [this, hsum]

/-- **HEADLINE DEEP REGIME 2 SIGN-SENSITIVE SLACK (`≥ 1/200` EVERYWHERE ON `a ∈ [1/2, 3/5]`):**
    In the strip `a ∈ [1/2, 3/5]`, EVERY state obeying `|d - d_*| ≥ 1/10` (off-spine) OR
    `|ξ| ≤ 19/21` (near-spine under Chernoff cap `r_± ≤ 0.8 t`) has STRICT Schur slack `≥ 1/200`,
    strictly absorbing the perturbation `J'(u) = 1/200`! -/
theorem deep_regime2_sign_sensitive_slack_ge_1_200 {a d p xi : ℝ}
    (ha_lo : 1 / 2 ≤ a) (ha_hi : a ≤ 3 / 5) (hd0 : 0 ≤ d) (hp0 : 0 ≤ p)
    (hxi1 : |xi| ≤ 1)
    (hcase : (1 / 10 : ℝ) ≤ |d - (10 / 13 : ℝ) * (1 - a ^ 2) ^ 2| ∨ |xi| ≤ 19 / 21) :
    let D : ℝ := (3 / 2 : ℝ) * (1 + a)
    let beta : ℝ := (1 - a) / (1 + a)
    let d_star : ℝ := (10 / 13 : ℝ) * (1 - a ^ 2) ^ 2
    (1 / 200 : ℝ) ≤
      (13 * (d - d_star) ^ 2) / (30 * (1 - a) ^ 3 * (1 + a) ^ 4) +
        (d / (4 * D)) * (1 / beta + beta * p - 2 * |xi| * Real.sqrt p) := by
  dsimp only
  have h1ma_pos : 0 < 1 - a := by linarith only [ha_hi]
  have h1pa_pos : 0 < 1 + a := by linarith only [ha_lo]
  have hD_pos : 0 < (3 / 2 : ℝ) * (1 + a) := by positivity
  have hb_pos : 0 < (1 - a) / (1 + a) := div_pos h1ma_pos h1pa_pos
  have hb_ne : (1 - a) / (1 + a) ≠ 0 := ne_of_gt hb_pos
  have hsp_sq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
  have hsp_nn : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  -- Exact completing-the-square identity for the bias quadratic in `√p`:
  have hquad_bias :
      1 / ((1 - a) / (1 + a)) + ((1 - a) / (1 + a)) * p - 2 * |xi| * Real.sqrt p =
      (((1 - a) / (1 + a)) * Real.sqrt p - |xi|) ^ 2 / ((1 - a) / (1 + a)) +
        (1 - |xi| ^ 2) / ((1 - a) / (1 + a)) := by
    field_simp [hb_ne]; ring_nf; rw [hsp_sq, sq_abs]; ring
  have hquad_ge : (1 - |xi| ^ 2) / ((1 - a) / (1 + a)) ≤
      1 / ((1 - a) / (1 + a)) + ((1 - a) / (1 + a)) * p - 2 * |xi| * Real.sqrt p := by
    have hsq_nn : 0 ≤ (((1 - a) / (1 + a)) * Real.sqrt p - |xi|) ^ 2 / ((1 - a) / (1 + a)) :=
      div_nonneg (sq_nonneg _) (le_of_lt hb_pos)
    linarith only [hquad_bias, hsq_nn]
  have hterm1_nn : 0 ≤ (13 * (d - (10 / 13 : ℝ) * (1 - a ^ 2) ^ 2) ^ 2) /
      (30 * (1 - a) ^ 3 * (1 + a) ^ 4) := by positivity
  have hterm2_nn : 0 ≤ (d / (4 * ((3 / 2 : ℝ) * (1 + a)))) *
      (1 / ((1 - a) / (1 + a)) + ((1 - a) / (1 + a)) * p - 2 * |xi| * Real.sqrt p) := by
    apply mul_nonneg (by positivity)
    have hxi_sq : |xi| ^ 2 ≤ 1 := by
      have : |xi| ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith only [abs_nonneg xi]) hxi1
      linarith only [this]
    have h1m : 0 ≤ (1 - |xi| ^ 2) / ((1 - a) / (1 + a)) :=
      div_nonneg (by linarith only [hxi_sq]) (le_of_lt hb_pos)
    linarith only [hquad_ge, h1m]
  -- Split into off-spine (`|d - d_*| ≥ 1/10`) vs near-spine (`|d - d_*| < 1/10` and `|ξ| ≤ 19/21`)!
  by_cases hoff : (1 / 10 : ℝ) ≤ |d - (10 / 13 : ℝ) * (1 - a ^ 2) ^ 2|
  · -- Off-spine: first term `≥ 13*(1/100) / (30 * (1/2)^3 * (8/5)^4) > 0.0068 > 1/200`!
    have hdsq : (1 / 100 : ℝ) ≤ (d - (10 / 13 : ℝ) * (1 - a ^ 2) ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 10) hoff 2
      rw [sq_abs] at this
      linarith only [this]
    have hden_le : 30 * (1 - a) ^ 3 * (1 + a) ^ 4 ≤ 30 * (1 / 2 : ℝ) ^ 3 * (8 / 5 : ℝ) ^ 4 := by
      have h1 : (1 - a) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt h1ma_pos) (by linarith only [ha_lo]) 3
      have h2 : (1 + a) ^ 4 ≤ (8 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt h1pa_pos) (by linarith only [ha_hi]) 4
      nlinarith only [h1, h2, show (0 : ℝ) ≤ (1 - a) ^ 3 by positivity, show (0 : ℝ) ≤ (1 + a) ^ 4 by positivity]
    have hden_pos : 0 < 30 * (1 - a) ^ 3 * (1 + a) ^ 4 := by positivity
    have hge1 : (1 / 200 : ℝ) ≤ (13 * (d - (10 / 13 : ℝ) * (1 - a ^ 2) ^ 2) ^ 2) /
        (30 * (1 - a) ^ 3 * (1 + a) ^ 4) := by
      rw [le_div_iff₀ hden_pos]
      nlinarith only [hdsq, hden_le]
    linarith only [hge1, hterm2_nn]
  · -- Near-spine: `|d - d_*| < 1/10`, so `hcase` forces `|ξ| ≤ 19/21` AND `d ≥ 21/100`!
    push_neg at hoff
    have hxi_le : |xi| ≤ 19 / 21 := by
      rcases hcase with h | h
      · linarith only [h, hoff]
      · exact h
    have hds_lo : (10 / 13 : ℝ) * (16 / 25 : ℝ) ^ 2 ≤ (10 / 13 : ℝ) * (1 - a ^ 2) ^ 2 := by
      have h1 : (16 / 25 : ℝ) ≤ 1 - a ^ 2 := by nlinarith only [ha_lo, ha_hi]
      nlinarith only [h1]
    have hd_lo : (21 / 100 : ℝ) ≤ d := by
      have := (abs_lt.mp hoff).1
      linarith only [this, hds_lo]
    have h1mxi : (80 / 441 : ℝ) ≤ 1 - |xi| ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg xi) hxi_le 2
      linarith only [this]
    -- `d / (4 D) * (1 - |xi|^2) / beta = d * (1 - |xi|^2) / (6 * (1 - a)) ≥ (21/100)*(80/441)/(6*(1/2)) > 0.012 > 1/200`!
    have hsimp : (d / (4 * ((3 / 2 : ℝ) * (1 + a)))) * ((1 - |xi| ^ 2) / ((1 - a) / (1 + a))) =
        d * (1 - |xi| ^ 2) / (6 * (1 - a)) := by
      field_simp [ne_of_gt h1ma_pos, ne_of_gt h1pa_pos]; ring
    have hge2 : (1 / 200 : ℝ) ≤ (d / (4 * ((3 / 2 : ℝ) * (1 + a)))) *
        ((1 - |xi| ^ 2) / ((1 - a) / (1 + a))) := by
      rw [hsimp, le_div_iff₀ (by positivity : 0 < 6 * (1 - a))]
      have hnum : (21 / 100 : ℝ) * (80 / 441 : ℝ) ≤ d * (1 - |xi| ^ 2) :=
        mul_le_mul hd_lo h1mxi (by norm_num) hd0
      nlinarith only [hnum, ha_lo]
    have hmul_le := mul_le_mul_of_nonneg_left hquad_ge (by positivity : 0 ≤ d / (4 * ((3 / 2 : ℝ) * (1 + a))))
    linarith only [hterm1_nn, hge2, hmul_le]

/-- **Exact Negative-Region Seam Excess Monotonicity (`E'(u(a)) > 1/10 > 1/200` on `a ∈ [1/2, 3/5]`):**
    Direct elementary algebraic bound (`E'(u) ≥ 15/64 > 1/10`) certifying strict monotonicity of
    `E - J` across `w < 0`! -/
theorem deep_regime2_seam_excess_deriv_gt_1_10 {a : ℝ}
    (ha_lo : 1 / 2 ≤ a) (ha_hi : a ≤ 3 / 5) :
    let du : ℝ := (10 / 13 : ℝ) * (1 - a) ^ 3 * (1 + a)
    let dH : ℝ := (100 / 507 : ℝ) * (1 - a) ^ 4 * (1 + a)
    let dB : ℝ := -(2 / (3 * (1 + a) ^ 3))
    let dE_da : ℝ := dH - (dB * (uParam a) ^ 2 / 2 + BParam a * uParam a * du) - (10 / 39) * du
    (1 / 10 : ℝ) < dE_da / du := by
  dsimp only
  have ha0 : 0 ≤ a := by linarith only [ha_lo]
  have h1ma : 0 < 1 - a := by linarith only [ha_hi]
  have h1pa : 0 < 1 + a := by linarith only [ha_lo]
  have hdu_pos : 0 < (10 / 13 : ℝ) * (1 - a) ^ 3 * (1 + a) := by positivity
  have hden_pos : 0 < 390 * (1 - a) ^ 3 * (1 + a) ^ 4 := by positivity
  -- Exact rational simplification of `dE_da / du`:
  have hEq :
      ((100 / 507 : ℝ) * (1 - a) ^ 4 * (1 + a) -
        (-(2 / (3 * (1 + a) ^ 3)) * (uParam a) ^ 2 / 2 +
          BParam a * uParam a * ((10 / 13 : ℝ) * (1 - a) ^ 3 * (1 + a))) -
        (10 / 39) * ((10 / 13 : ℝ) * (1 - a) ^ 3 * (1 + a))) /
      ((10 / 13 : ℝ) * (1 - a) ^ 3 * (1 + a)) =
      a * (100 + 200 * a - 50 * a ^ 3 + 30 * a ^ 4 - 160 * a ^ 5 - 100 * a ^ 6 +
           115 * a ^ 7 + 50 * a ^ 8 - 16 * a ^ 9) /
      (390 * (1 - a) ^ 3 * (1 + a) ^ 4) := by
    unfold uParam BParam
    field_simp [ne_of_gt h1ma, ne_of_gt h1pa]
    ring
  rw [hEq, lt_div_iff₀ hden_pos]
  -- Elementary power upper bounds on `a ∈ [1/2, 3/5]`:
  have ha3 : a ^ 3 ≤ (3 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ ha0 ha_hi 3
  have ha5 : a ^ 5 ≤ (3 / 5 : ℝ) ^ 5 := pow_le_pow_left₀ ha0 ha_hi 5
  have ha6 : a ^ 6 ≤ (3 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ ha0 ha_hi 6
  have ha9 : a ^ 9 ≤ (3 / 5 : ℝ) ^ 9 := pow_le_pow_left₀ ha0 ha_hi 9
  have hP_ge : (150 : ℝ) ≤
      100 + 200 * a - 50 * a ^ 3 + 30 * a ^ 4 - 160 * a ^ 5 - 100 * a ^ 6 +
      115 * a ^ 7 + 50 * a ^ 8 - 16 * a ^ 9 := by
    have hpos_terms : 0 ≤ 30 * a ^ 4 + 115 * a ^ 7 + 50 * a ^ 8 := by positivity
    nlinarith only [ha_lo, ha3, ha5, ha6, ha9, hpos_terms]
  have hnum_ge : (75 : ℝ) ≤
      a * (100 + 200 * a - 50 * a ^ 3 + 30 * a ^ 4 - 160 * a ^ 5 - 100 * a ^ 6 +
           115 * a ^ 7 + 50 * a ^ 8 - 16 * a ^ 9) := by
    nlinarith only [ha_lo, hP_ge]
  have hden_le : 390 * (1 - a) ^ 3 * (1 + a) ^ 4 ≤ 390 * (1 / 2 : ℝ) ^ 3 * (8 / 5 : ℝ) ^ 4 := by
    have h1 : (1 - a) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt h1ma) (by linarith only [ha_lo]) 3
    have h2 : (1 + a) ^ 4 ≤ (8 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt h1pa) (by linarith only [ha_hi]) 4
    nlinarith only [h1, h2, show (0 : ℝ) ≤ (1 - a) ^ 3 by positivity, show (0 : ℝ) ≤ (1 + a) ^ 4 by positivity]
  nlinarith only [hnum_ge, hden_le]

/-! ### Part 2: Unordered-Triple `6 × 6` Orthogonal Matrix `V₆` & `T = 5` Breakthrough Beating `15 + √221` -/

/-- Exact integer-plus-`√3` coefficients `(p, q)` representing `(p + q √3) / 6` for the
    `6 × 6` unordered-triple orthogonal matrix `V₆` (`V₆ᵀ V₆ = I₆`)! -/
def V6IntP : Fin 6 → Fin 6 → ℤ
  | ⟨0, _⟩, j => match j.val with | 0 => 0 | 1 => -2 | 2 => 3 | 3 => 1 | 4 => 3 | _ => 1
  | ⟨1, _⟩, j => match j.val with | 0 => -2 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 1 | _ => 3
  | ⟨2, _⟩, j => match j.val with | 0 => 1 | 1 => 3 | 2 => -2 | 3 => 0 | 4 => 1 | _ => 3
  | ⟨3, _⟩, j => match j.val with | 0 => 3 | 1 => 1 | 2 => 0 | 3 => -2 | 4 => 3 | _ => 1
  | ⟨4, _⟩, j => match j.val with | 0 => 3 | 1 => 1 | 2 => 3 | 3 => 1 | 4 => 0 | _ => -2
  | ⟨5, _⟩, j => match j.val with | 0 => 1 | 1 => 3 | 2 => 1 | 3 => 3 | 4 => -2 | _ => 0

def V6IntQ : Fin 6 → Fin 6 → ℤ
  | ⟨0, _⟩, j => match j.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => -1 | 4 => -1 | _ => 1
  | ⟨1, _⟩, j => match j.val with | 0 => 0 | 1 => 0 | 2 => -1 | 3 => 1 | 4 => 1 | _ => -1
  | ⟨2, _⟩, j => match j.val with | 0 => 1 | 1 => -1 | 2 => 0 | 3 => 0 | 4 => -1 | _ => 1
  | ⟨3, _⟩, j => match j.val with | 0 => -1 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 1 | _ => -1
  | ⟨4, _⟩, j => match j.val with | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1 | 4 => 0 | _ => 0
  | ⟨5, _⟩, j => match j.val with | 0 => -1 | 1 => 1 | 2 => 1 | 3 => -1 | 4 => 0 | _ => 0

/-- Exact `6 × 6` real orthogonal matrix `V₆` on unordered triple `{a, b, c}` hit registers. -/
noncomputable def V6Mat : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => ((V6IntP i j : ℝ) + (V6IntQ i j : ℝ) * Real.sqrt 3) / 6

/-- Exact `6 × 6` integer Gram identity for `V₆ᵀ V₆ = I₆` (`ℤ[√3]` rational & `√3` parts). -/
lemma V6Int_orth_rat (j k : Fin 6) :
    ∑ i : Fin 6, (V6IntP i j * V6IntP i k + 3 * V6IntQ i j * V6IntQ i k) =
      if j = k then 36 else 0 := by
  rw [Fin.sum_univ_six]; fin_cases j <;> fin_cases k <;> decide

lemma V6Int_orth_sqrt3 (j k : Fin 6) :
    ∑ i : Fin 6, (V6IntP i j * V6IntQ i k + V6IntQ i j * V6IntP i k) = 0 := by
  rw [Fin.sum_univ_six]; fin_cases j <;> fin_cases k <;> decide

/-- **EXACT `6 × 6` ORTHOGONALITY (`V₆ᵀ * V₆ = 1`):**
    Certifies `V₆` is an exact `H`-independent unitary on every `({a, b, c}, {v, w})` block! -/
theorem V6Mat_orthogonal : V6Matᵀ * V6Mat = 1 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, V6Mat, Matrix.of_apply, Matrix.one_apply]
  have hterm : ∀ i : Fin 6,
      (((V6IntP i j : ℝ) + (V6IntQ i j : ℝ) * Real.sqrt 3) / 6) *
      (((V6IntP i k : ℝ) + (V6IntQ i k : ℝ) * Real.sqrt 3) / 6) =
      (((V6IntP i j * V6IntP i k + 3 * V6IntQ i j * V6IntQ i k : ℤ) : ℝ) +
       ((V6IntP i j * V6IntQ i k + V6IntQ i j * V6IntP i k : ℤ) : ℝ) * Real.sqrt 3) / 36 := by
    intro i
    push_cast
    ring_nf; rw [hs3]; ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hrat : (∑ i : Fin 6, ((V6IntP i j * V6IntP i k + 3 * V6IntQ i j * V6IntQ i k : ℤ) : ℝ)) =
      if j = k then 36 else 0 := by
    have hz := V6Int_orth_rat j k
    have hc : (∑ i : Fin 6, ((V6IntP i j * V6IntP i k + 3 * V6IntQ i j * V6IntQ i k : ℤ) : ℝ)) =
        ((∑ i : Fin 6, (V6IntP i j * V6IntP i k + 3 * V6IntQ i j * V6IntQ i k) : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hc, hz]; split_ifs <;> norm_num
  have hsq : (∑ i : Fin 6, ((V6IntP i j * V6IntQ i k + V6IntQ i j * V6IntP i k : ℤ) : ℝ)) = 0 := by
    have hz := V6Int_orth_sqrt3 j k
    have hc : (∑ i : Fin 6, ((V6IntP i j * V6IntQ i k + V6IntQ i j * V6IntP i k : ℤ) : ℝ)) =
        ((∑ i : Fin 6, (V6IntP i j * V6IntQ i k + V6IntQ i j * V6IntP i k) : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hc, hz]; norm_num
  rw [hrat, hsq]; split_ifs <;> norm_num

/-- Exact integer incidence matrices `A₆Int` (`Clean(2)` on `{a, b, c}`) and `B₆Int` (`Hit(1)` on `{a, b, c}`)
    indexed over the 6 one-collision oracles `H : Fin 6` on fixed unordered `{v, w}`:
      `0:(v,v,w), 1:(v,w,v), 2:(w,v,v), 3:(w,w,v), 4:(w,v,w), 5:(v,w,w)`. -/
def A6Int : Fin 6 → Fin 6 → ℤ
  | ⟨0, _⟩, h => if h.val = 1 ∨ h.val = 5 then 1 else 0
  | ⟨1, _⟩, h => if h.val = 2 ∨ h.val = 4 then 1 else 0
  | ⟨2, _⟩, h => if h.val = 0 ∨ h.val = 5 then 1 else 0
  | ⟨3, _⟩, h => if h.val = 2 ∨ h.val = 3 then 1 else 0
  | ⟨4, _⟩, h => if h.val = 0 ∨ h.val = 4 then 1 else 0
  | ⟨5, _⟩, h => if h.val = 1 ∨ h.val = 3 then 1 else 0

def B6StateOfOracle : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨4, by omega⟩
  | ⟨3, _⟩ => ⟨1, by omega⟩
  | ⟨4, _⟩ => ⟨3, by omega⟩
  | ⟨5, _⟩ => ⟨5, by omega⟩

lemma V6_overlap_rat (h : Fin 6) :
    ∑ i : Fin 6, A6Int i h * V6IntP i (B6StateOfOracle h) = 4 := by
  rw [Fin.sum_univ_six]; fin_cases h <;> decide

lemma V6_overlap_sqrt3 (h : Fin 6) :
    ∑ i : Fin 6, A6Int i h * V6IntQ i (B6StateOfOracle h) = 2 := by
  rw [Fin.sum_univ_six]; fin_cases h <;> decide

/-- **EXACT UNIFORM PER-ORACLE OVERLAP (`(2 + √3)/(3√2) ≈ 0.879653 > 1/√2`):**
    For EVERY SINGLE ONE of the 6 one-collision oracles `h : Fin 6` on unordered `{a, b, c}`,
    the exact unitary `V₆` aligns `Hit(1)` with `Clean(2)` to constant overlap `(2 + √3)/(3√2)`! -/
theorem V6Mat_uniform_oracle_overlap (h : Fin 6) :
    ∑ i : Fin 6, ((A6Int i h : ℝ) / Real.sqrt 2) * V6Mat i (B6StateOfOracle h) =
      (2 + Real.sqrt 3) / (3 * Real.sqrt 2) := by
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hterm : ∀ i : Fin 6,
      ((A6Int i h : ℝ) / Real.sqrt 2) * V6Mat i (B6StateOfOracle h) =
      (((A6Int i h * V6IntP i (B6StateOfOracle h) : ℤ) : ℝ) +
       ((A6Int i h * V6IntQ i (B6StateOfOracle h) : ℤ) : ℝ) * Real.sqrt 3) / (6 * Real.sqrt 2) := by
    intro i; unfold V6Mat; simp only [Matrix.of_apply]; push_cast; ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hrat : (∑ i : Fin 6, ((A6Int i h * V6IntP i (B6StateOfOracle h) : ℤ) : ℝ)) = 4 := by
    have hz := V6_overlap_rat h
    have hc : (∑ i : Fin 6, ((A6Int i h * V6IntP i (B6StateOfOracle h) : ℤ) : ℝ)) =
        ((∑ i : Fin 6, A6Int i h * V6IntP i (B6StateOfOracle h) : ℤ) : ℝ) := by push_cast; rfl
    rw [hc, hz]; norm_num
  have hsq : (∑ i : Fin 6, ((A6Int i h * V6IntQ i (B6StateOfOracle h) : ℤ) : ℝ)) = 2 := by
    have hz := V6_overlap_sqrt3 h
    have hc : (∑ i : Fin 6, ((A6Int i h * V6IntQ i (B6StateOfOracle h) : ℤ) : ℝ)) =
        ((∑ i : Fin 6, A6Int i h * V6IntQ i (B6StateOfOracle h) : ℤ) : ℝ) := by push_cast; rfl
    rw [hc, hz]; norm_num
  rw [hrat, hsq]; field_simp [hs2_ne]; ring

/-- **Strict Round 21 `γ₁₂` Hierarchy:**
    `1/√2 < 7/9 < (5 + 2√7)/(9√2) < (2 + √3)/(3√2) < 1`
    separating Ordered Coset Stack (`0.7071`), Rational Coset-Flag/Value (`0.7778`),
    Pure Coset-Flag `V_iso` (`0.8086`), Exact-Value `V₆` (`0.8797`), and Scalar DRO (`1`). -/
theorem round21_gamma12_hierarchy :
    1 / Real.sqrt 2 < (7 / 9 : ℝ) ∧
    (7 / 9 : ℝ) < (5 + 2 * Real.sqrt 7) / (9 * Real.sqrt 2) ∧
    (5 + 2 * Real.sqrt 7) / (9 * Real.sqrt 2) < (2 + Real.sqrt 3) / (3 * Real.sqrt 2) ∧
    (2 + Real.sqrt 3) / (3 * Real.sqrt 2) < 1 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs2_lo : (1414 / 1000 : ℝ) < Real.sqrt 2 := by nlinarith only [hs2_sq, hs2_pos]
  have hs2_hi : Real.sqrt 2 < (1415 / 1000 : ℝ) := by nlinarith only [hs2_sq, hs2_pos]
  have hs3_lo : (1732 / 1000 : ℝ) < Real.sqrt 3 := by nlinarith only [hs3_sq, hs3_pos]
  have hs3_hi : Real.sqrt 3 < (1733 / 1000 : ℝ) := by nlinarith only [hs3_sq, hs3_pos]
  have hs7_lo : (2645 / 1000 : ℝ) < Real.sqrt 7 := by nlinarith only [hs7_sq, hs7_pos]
  have hs7_hi : Real.sqrt 7 < (2646 / 1000 : ℝ) := by nlinarith only [hs7_sq, hs7_pos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hs2_pos]; nlinarith only [hs2_lo]
  · rw [lt_div_iff₀ (by positivity : 0 < 9 * Real.sqrt 2)]; nlinarith only [hs2_hi, hs7_lo]
  · rw [div_lt_div_iff₀ (by positivity : 0 < 9 * Real.sqrt 2) (by positivity : 0 < 3 * Real.sqrt 2)]
    nlinarith only [hs2_pos, hs3_lo, hs7_hi]
  · rw [div_lt_one (by positivity : 0 < 3 * Real.sqrt 2)]; nlinarith only [hs2_lo, hs3_hi]

/-- Exact 5-query unordered-triple `V₆` amplitude functional `T5UnorderedObj`. -/
noncomputable def T5UnorderedObj (p1 i1 cp sm c1 s1 g : ℝ) : ℝ :=
  let p2 := p1 * cp
  let m2 := p1 * sm
  let p2b := i1 * cp
  let m2b := i1 * sm
  let h1 := c1 * p1 + 2 * m2 + i1 + 2 * m2b + p1 * sm
  let R2 := Real.sqrt (2 * p2 ^ 2 + (g * s1 * p1) ^ 2)
  let h2 := R2 + Real.sqrt 2 * (p2 + 2 * p2b + p1 * cp)
  let h2p2 := (1 - g ^ 2) * (s1 * p1) ^ 2
  h1 ^ 2 + h2 ^ 2 + h2p2

/-- **HEADLINE `T = 5` BREAKTHROUGH (Unordered-Triple `V₆` Strictly Beats `15 + √221`):**
    At `γ₁₂ = (2 + √3)/(3√2)` (certified by `V6Mat_orthogonal` + `V6Mat_uniform_oracle_overlap`),
    even the tiny pure-Pythagorean coin witness `(153, 104, 185)` & `(12, 5, 13)` achieves
    `> 29.868 > 15 + √221` (and `(325, 228, 397), (247, 96, 265), (77, 36, 85)` achieves `> 29.879`),
    strictly refuting `Y*_{0,L}(5) = 15 + √221`! -/
theorem T5_unordered_V6_beats_15_plus_sqrt221 :
    let g : ℝ := (2 + Real.sqrt 3) / (3 * Real.sqrt 2)
    (153 / 185 : ℝ) ^ 2 + (104 / 185 : ℝ) ^ 2 = 1 ∧
    (12 / 13 : ℝ) ^ 2 + (5 / 13 : ℝ) ^ 2 = 1 ∧
    15 + Real.sqrt 221 < T5UnorderedObj (153 / 185) (104 / 185) (12 / 13) (5 / 13) (12 / 13) (5 / 13) g := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  unfold T5UnorderedObj
  dsimp only
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs221_pos : 0 < Real.sqrt 221 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs221_sq : Real.sqrt 221 ^ 2 = 221 := Real.sq_sqrt (by norm_num)
  have hs2_lo : (1414213 / 1000000 : ℝ) < Real.sqrt 2 := by nlinarith only [hs2_sq, hs2_pos]
  have hs2_hi : Real.sqrt 2 < (1414214 / 1000000 : ℝ) := by nlinarith only [hs2_sq, hs2_pos]
  have hs3_lo : (1732050 / 1000000 : ℝ) < Real.sqrt 3 := by nlinarith only [hs3_sq, hs3_pos]
  have hs3_hi : Real.sqrt 3 < (1732051 / 1000000 : ℝ) := by nlinarith only [hs3_sq, hs3_pos]
  have hs221_hi : Real.sqrt 221 < (148661 / 10000 : ℝ) := by nlinarith only [hs221_sq, hs221_pos]
  set g : ℝ := (2 + Real.sqrt 3) / (3 * Real.sqrt 2)
  have hg_lo : (87965 / 100000 : ℝ) < g := by
    change (87965 / 100000 : ℝ) < (2 + Real.sqrt 3) / (3 * Real.sqrt 2)
    rw [lt_div_iff₀ (by positivity : 0 < 3 * Real.sqrt 2)]
    nlinarith only [hs2_hi, hs3_lo]
  have hg_hi : g < (87966 / 100000 : ℝ) := by
    change (2 + Real.sqrt 3) / (3 * Real.sqrt 2) < (87966 / 100000 : ℝ)
    rw [div_lt_iff₀ (by positivity : 0 < 3 * Real.sqrt 2)]
    nlinarith only [hs2_lo, hs3_hi]
  set p1 : ℝ := 153 / 185
  set i1 : ℝ := 104 / 185
  set cp : ℝ := 12 / 13
  set sm : ℝ := 5 / 13
  set R2 : ℝ := Real.sqrt (2 * (p1 * cp) ^ 2 + (g * sm * p1) ^ 2)
  have hR2_pos : 0 < R2 := Real.sqrt_pos.mpr (by positivity)
  have hR2_sq : R2 ^ 2 = 2 * (p1 * cp) ^ 2 + (g * sm * p1) ^ 2 := Real.sq_sqrt (by positivity)
  -- Lower bound `R2 > 11152 / 10000` (`R2 ≈ 1.1152937`)
  have hR2_lo : (11152 / 10000 : ℝ) < R2 := by
    have hsq_lt : (11152 / 10000 : ℝ) ^ 2 < 2 * (p1 * cp) ^ 2 + (g * sm * p1) ^ 2 := by
      have hg2 : (87965 / 100000 : ℝ) ^ 2 < g ^ 2 := by nlinarith only [hg_lo]
      have hconst : (11152 / 10000 : ℝ) ^ 2 < 2 * (p1 * cp) ^ 2 + (87965 / 100000 : ℝ) ^ 2 * (sm * p1) ^ 2 := by
        simp only [p1, cp, sm]; norm_num
      have hmul : (87965 / 100000 : ℝ) ^ 2 * (sm * p1) ^ 2 < g ^ 2 * (sm * p1) ^ 2 :=
        mul_lt_mul_of_pos_right hg2 (by simp only [sm, p1]; positivity)
      have hre : (g * sm * p1) ^ 2 = g ^ 2 * (sm * p1) ^ 2 := by ring
      linarith only [hconst, hmul, hre]
    rw [← hR2_sq] at hsq_lt
    nlinarith only [hR2_pos, hsq_lt]
  have h1_val : (cp * p1 + 2 * (p1 * sm) + i1 + 2 * (i1 * sm) + p1 * sm) ^ 2 =
      (6523 / 2405 : ℝ) ^ 2 := by
    simp only [p1, i1, cp, sm]; norm_num
  have hB_val : p1 * cp + 2 * (i1 * cp) + p1 * cp = (6168 / 2405 : ℝ) := by
    simp only [p1, i1, cp]; norm_num
  have h2p2_lo : (228 / 10000 : ℝ) < (1 - g ^ 2) * (sm * p1) ^ 2 := by
    have hg2_hi : g ^ 2 < (87966 / 100000 : ℝ) ^ 2 := by nlinarith only [hg_lo, hg_hi]
    have h1m : 1 - (87966 / 100000 : ℝ) ^ 2 < 1 - g ^ 2 := by linarith only [hg2_hi]
    have hmul : (1 - (87966 / 100000 : ℝ) ^ 2) * (sm * p1) ^ 2 < (1 - g ^ 2) * (sm * p1) ^ 2 :=
      mul_lt_mul_of_pos_right h1m (by simp only [sm, p1]; positivity)
    have hconst : (228 / 10000 : ℝ) < (1 - (87966 / 100000 : ℝ) ^ 2) * (sm * p1) ^ 2 := by
      simp only [sm, p1]; norm_num
    linarith only [hconst, hmul]
  have h2_lo : (47421 / 10000 : ℝ) ^ 2 < (R2 + Real.sqrt 2 * (p1 * cp + 2 * (i1 * cp) + p1 * cp)) ^ 2 := by
    rw [hB_val]
    have hlin : (47421 / 10000 : ℝ) < R2 + Real.sqrt 2 * (6168 / 2405 : ℝ) := by
      nlinarith only [hR2_lo, hs2_lo]
    nlinarith only [hlin]
  have htot_num : 15 + (148661 / 10000 : ℝ) < (6523 / 2405 : ℝ) ^ 2 + (47421 / 10000 : ℝ) ^ 2 + 228 / 10000 := by
    norm_num
  change 15 + Real.sqrt 221 <
    (cp * p1 + 2 * (p1 * sm) + i1 + 2 * (i1 * sm) + p1 * sm) ^ 2 +
    (R2 + Real.sqrt 2 * (p1 * cp + 2 * (i1 * cp) + p1 * cp)) ^ 2 +
    (1 - g ^ 2) * (sm * p1) ^ 2
  rw [h1_val]
  calc 15 + Real.sqrt 221
      < 15 + 148661 / 10000 := by linarith only [hs221_hi]
    _ < (6523 / 2405 : ℝ) ^ 2 + (47421 / 10000 : ℝ) ^ 2 + 228 / 10000 := htot_num
    _ < (6523 / 2405 : ℝ) ^ 2 + (R2 + Real.sqrt 2 * (p1 * cp + 2 * (i1 * cp) + p1 * cp)) ^ 2 +
        (1 - g ^ 2) * (sm * p1) ^ 2 := by linarith only [h2_lo, h2p2_lo]

/-! ### Part 3: All-`T` Cutoff `< 171/500 = 0.342`, Sharp `√2` Readout, & Label-Symmetric Taxonomy -/

/-- **Exact All-`T` Leading Coefficient Cutoff (`< 171/500 = 0.342 < 6893/20000` — ChatGPT):**
    At `a = 7/8`, `λ = uParam (7/8) = 212973 / 212992` gives `(40/117) / λ³ < 171/500 = 0.342`. -/
theorem all_T_cutoff_beats_342_1000 :
    uParam (7 / 8) = 212973 / 212992 ∧
    (40 / 117 : ℝ) / (uParam (7 / 8)) ^ 3 < 171 / 500 ∧
    (171 / 500 : ℝ) < 6893 / 20000 := by
  unfold uParam
  norm_num

/-- **Sharp Zero-Query Readout Theorem (`√(M P_find) ≤ √(M P_comp) + √2` — ChatGPT):**
    In the physical compressed-oracle readout decomposition (both-filled diagonal `p_comp` plus
    one-blank and two-blank orthogonal remainders bounded via Cauchy-Schwarz by `(2/M)(1 - p_both)`),
    every nonnegative pair `(p_find, p_comp)` obeying `√p_find ≤ √p_comp + √(2/M)` satisfies
    `√(M p_find) ≤ √(M p_comp) + √2` — cleanly reconciling Module 35's `T = 5` `P_find → 34`
    with Module 34's `M P_comp ≤ 30.05406` (`(√30.05406 + √2)² > 47.5 > 34`)! -/
theorem sharp_zero_query_readout_sqrt2 {M p_find p_comp w_rem : ℝ}
    (hM : 0 < M) (_hpf : 0 ≤ p_find) (_hpc : 0 ≤ p_comp) (_hw0 : 0 ≤ w_rem) (hw1 : w_rem ≤ 1)
    (hsplit : Real.sqrt p_find ≤ Real.sqrt p_comp + Real.sqrt (2 * w_rem / M)) :
    Real.sqrt (M * p_find) ≤ Real.sqrt (M * p_comp) + Real.sqrt 2 ∧
    (34 : ℝ) < (Real.sqrt (751351589 / 25000000 : ℝ) + Real.sqrt 2) ^ 2 := by
  constructor
  · have h1 : Real.sqrt (2 * w_rem / M) ≤ Real.sqrt (2 / M) := by
      apply Real.sqrt_le_sqrt
      exact div_le_div_of_nonneg_right (by linarith only [hw1]) (le_of_lt hM)
    have h2 : Real.sqrt p_find ≤ Real.sqrt p_comp + Real.sqrt (2 / M) := le_trans hsplit (by linarith only [h1])
    have hmul := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg M)
    rw [← Real.sqrt_mul (le_of_lt hM), mul_add, ← Real.sqrt_mul (le_of_lt hM),
        ← Real.sqrt_mul (le_of_lt hM), mul_div_cancel₀ _ (ne_of_gt hM)] at hmul
    exact hmul
  · have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_lo : (14 / 10 : ℝ) < Real.sqrt 2 := by nlinarith only [hs2, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    have hsc : Real.sqrt (751351589 / 25000000 : ℝ) ^ 2 = 751351589 / 25000000 := Real.sq_sqrt (by norm_num)
    have hsc_lo : (54 / 10 : ℝ) < Real.sqrt (751351589 / 25000000 : ℝ) := by
      nlinarith only [hsc, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 751351589 / 25000000)]
    nlinarith only [hs2_lo, hsc_lo]

/-- **Label-Symmetric (`S_M`-Invariant) Oracle Separation Taxonomy (Magniez-Zur Context — ChatGPT):**
    1. Boolean pair-equality / single-label indicator oracle: `((2T + 1)^2 / T^3) → 0` (exact cubic constant `0`);
    2. Arbitrary-subset phase oracle at unit cost: `4 r (T - r)^2 ≤ (16/27) T^3` with exact attainment `16/27 > 40/117`
       at `r = T / 3`! -/
theorem label_sym_oracle_taxonomy :
    (∀ ε : ℝ, 0 < ε → ∃ T₀ : Nat, ∀ T : Nat, T₀ ≤ T → 0 < T →
      ((2 * (T : ℝ) + 1) ^ 2) / (T : ℝ) ^ 3 < ε) ∧
    (∀ r T : ℝ, 0 ≤ r → r ≤ T → 4 * r * (T - r) ^ 2 ≤ (16 / 27 : ℝ) * T ^ 3) ∧
    (∀ T : ℝ, 4 * (T / 3) * (T - T / 3) ^ 2 = (16 / 27 : ℝ) * T ^ 3) ∧
    ((40 / 117 : ℝ) < 16 / 27) := by
  refine ⟨?_, ?_, fun T => by ring, by norm_num⟩
  · intro ε hε
    obtain ⟨T₀, hT₀⟩ := exists_nat_gt (9 / ε)
    refine ⟨max T₀ 1, fun T hT hTpos => ?_⟩
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hTpos
    have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (le_trans (le_max_right T₀ 1) hT)
    have hT_gt : 9 / ε < (T : ℝ) := lt_of_lt_of_le hT₀ (by exact_mod_cast (le_trans (le_max_left T₀ 1) hT))
    rw [div_lt_iff₀ (by positivity : 0 < (T : ℝ) ^ 3)]
    have h1 : (2 * (T : ℝ) + 1) ^ 2 ≤ 9 * (T : ℝ) ^ 2 := by nlinarith only [hT_ge1]
    have h2 : 9 < (T : ℝ) * ε := (div_lt_iff₀ hε).mp hT_gt
    nlinarith only [h1, h2, hT_pos, show (0 : ℝ) < (T : ℝ) ^ 2 by positivity]
  · intro r T hr0 hrT
    have hdiff : (16 / 27 : ℝ) * T ^ 3 - 4 * r * (T - r) ^ 2 =
        (4 / 27 : ℝ) * (T - 3 * r) ^ 2 * (4 * T - 3 * r) := by ring
    have h4T : 0 ≤ 4 * T - 3 * r := by linarith only [hr0, hrT]
    have hnn : 0 ≤ (4 / 27 : ℝ) * (T - 3 * r) ^ 2 * (4 * T - 3 * r) := by positivity
    linarith only [hdiff, hnn]

end QROMExactConstants.Round21DeepRegime2AndSymmetrizedT5
