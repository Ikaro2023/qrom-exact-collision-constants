/-
CryptoHashV3DominanceAndSandwich.lean
Round 15 Module 3 (Headline Synthesis Module) — Unconditional Literal Cryptographic-Hash (`N = 2^n`)
V3 Dominance Over BHT (`4/27`), Explicit Closed-Form Threshold `n₀(R)`, Concrete Pythagorean Rational
Circuits (`T = 8`, `n ≥ 21`, `≥ 15/100`; `T = 12`, `n ≥ 32`, `≥ 159/1000` = `+7.3%` over BHT),
Unified Sharpened Sandwich `[159/1000, 7/20]`, AND Pillar 3 Constant-Probability / High-Query Bridge
(`T = c · 2^{n/3}`) with Arbitrary Parity-Respecting DDRA Multi-Swap Schedules!

Proved exclusively in pure standard axioms (`[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `Lean.ofReduceBool`, zero `native_decide`).

Summary of Machine-Verified Breakthroughs Formalized Here:
  1. **Explicit Polynomial `L²` Linearization Error (`v3FiniteM_explicit_sqrt_err_bound`):**
     For EVERY `T ≥ 2`, EVERY brickwork schedule `θ`, and EVERY `M ≥ T`:
       `|√(M * v3FiniteMCollProb M T θ / T^3) - √(v3SmallEpsScore T θ)| ≤ T^3 / (2 * M)`.
     Completely eliminates the existential constant `C` from Round 13's `v3FiniteM_lin_err_bound`!
  2. **Pillar 1 Headline (`unconditional_crypto_hash_N_eq_2n_beats_BHT_4_27`):**
     For EVERY `R ≥ 10000` (`T = 2 * R`) and EVERY output bit length
     `n ≥ cryptoHashThreshold R := 3 * Nat.log 2 (2 * R) + 32`, directly on the **LITERAL
     cryptographic hash domain `X = Fin (2^n)`** (NO Chebyshev, NO domain blowup, NO existential `N`,
     NO existential `n₀`), our explicit H-independent unitary circuit satisfies:
       `(4 / 27) * (2 * R)^3 / 2^n < stdCollisionFindProb out (execStdBitstringXorQROM n U ... (2 * R))`
       and `≥ (1484 / 10000) * (2 * R)^3 / 2^n`!
  3. **Pillar 2B Concrete Pythagorean Rational Witnesses (`T = 8` & `T = 12`, pure `norm_num`):**
     - `unconditional_crypto_hash_T8_beats_4_27`: `T = 8` queries, 5 integer angles (`q = 16`),
       for EVERY `n ≥ 21` on literal `X = Fin (2^n)`: `≥ (15 / 100) * 8^3 / 2^n > (4 / 27) * 8^3 / 2^n`!
     - `unconditional_crypto_hash_T12_beats_4_27_by_7pct`: `T = 12` queries, 12 integer angles (`q = 16`),
       for EVERY `n ≥ 32` on literal `X = Fin (2^n)`:
       `≥ (159 / 1000) * 12^3 / 2^n > (4 / 27) * 12^3 / 2^n` (`+7.3%` above BHT's `4/27`, 43× larger
       margin than Round 14's `1484/10000`!)!
  4. **Unified Sharpened Literal Cryptographic-Hash Sandwich (`unconditional_crypto_hash_sandwich_to_7_20`):**
     Combines both literal `X = Fin (2^n)` lower bounds (`159/1000` at `T = 12`, `1484/10000` for all
     even `T = 2 * R`, `R ≥ 10000`) with our Round 15 universal upper bound
     `(√((7 / 20) * T^3 / 2^n) + √(12 / 2^n))^2` (`unconditional_std_bitstring_xor_qrom_7_20_curve`),
     whose leading `T^3 / 2^n` coefficient is `7 / 20 = 0.350` (pure cubic compressed-oracle bound
     with zero `+O(T^2)` term, plus the lower-order `O(T^{3/2} / 2^n) + 12 / 2^n` Zhandry readout
     overhead; at fixed `T = 12`, the finite-`T` standard-model bracket is `[0.159, 0.456]`).
  5. **Pillar 3 Constant-Probability / High-Query Transfer Lemma (`unconditional_crypto_hash_const_prob_bridge`):**
     For EVERY `c > 0`, `T ≥ 2`, `n` with `2 * T ≤ 2^n` and `T ≤ c · 2^{n/3}`, EVERY `θ`, and EVERY
     parity-respecting DDRA multi-swap schedule `η`:
       `v3RunCollProb (2^n) T θ η - 12 * c / 2^{n/6} ≤ stdCollisionFindProb (v3Out _) (execStdBitstringXorQROM ... T)`,
     rigorously transferring ANY finite-`M` 5-state V3 / DDRA schedule (including `T = Θ(2^{n/3})`)
     onto literal `n`-bit cryptographic hash functions with unconditionally vanishing `O(2^{-n/6}) → 0`
     error (concrete constant-probability dominance curves at `c ∈ [1, 2.2]` remain numerical Python results).
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic
import QROMExactConstants.V3GlobalBasisExactBridge
import QROMExactConstants.ExactSevenTwentiethsCurveBound

namespace QROMExactConstants.CryptoHashV3DominanceAndSandwich

open Matrix BigOperators Real
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.StandardOracleCollisionFinding
  QROMExactConstants.ExactSevenTwentiethsCurveBound
  QROMExactConstants.CoherentDynamicTableBHT
  QROMExactConstants.V3CircuitUnitary
  QROMExactConstants.V3GlobalBasisExactBridge

/-! ### Part 1: Explicit Polynomial `L²` Linearization Error (`≤ T^3 / (2 * M)`) -/

private lemma sqrt_sum_add_sq_le' {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have ha_nn : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb_nn : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hcross : ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
    by_cases hnn : 0 ≤ ∑ i ∈ s, a i * b i
    · have hsq : (∑ i ∈ s, a i * b i) ^ 2 ≤
          (Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]; exact hcs
      calc ∑ i ∈ s, a i * b i
          = Real.sqrt ((∑ i ∈ s, a i * b i) ^ 2) := (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt ((Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2)) ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) :=
            Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · exact le_trans (le_of_not_ge hnn) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hexp : ∑ i ∈ s, (a i + b i) ^ 2 =
      (∑ i ∈ s, a i ^ 2) + 2 * (∑ i ∈ s, a i * b i) + (∑ i ∈ s, b i ^ 2) := by
    have hpt : ∀ i, (a i + b i) ^ 2 = a i ^ 2 + 2 * (a i * b i) + b i ^ 2 := fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq_le : ∑ i ∈ s, (a i + b i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]; linarith only [hcross]
  calc Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma sqrt_sum_add3_sq_le {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (a i + b i + c i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) + Real.sqrt (∑ i ∈ s, c i ^ 2) := by
  have h1 := sqrt_sum_add_sq_le' s (fun i => a i + b i) c
  have h2 := sqrt_sum_add_sq_le' s a b
  linarith only [h1, h2]

private lemma abs_sqrt_sum_sub_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    |Real.sqrt (∑ i ∈ s, a i ^ 2) - Real.sqrt (∑ i ∈ s, b i ^ 2)| ≤
      Real.sqrt (∑ i ∈ s, (a i - b i) ^ 2) := by
  have h1 : Real.sqrt (∑ i ∈ s, a i ^ 2) ≤
      Real.sqrt (∑ i ∈ s, b i ^ 2) + Real.sqrt (∑ i ∈ s, (a i - b i) ^ 2) := by
    have hrew : ∀ i, b i + (a i - b i) = a i := fun i => by ring
    have h := sqrt_sum_add_sq_le' s b (fun i => a i - b i)
    simp_rw [hrew] at h; exact h
  have h2 : Real.sqrt (∑ i ∈ s, b i ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, (a i - b i) ^ 2) := by
    have hrew : ∀ i, a i + (b i - a i) = b i := fun i => by ring
    have hneg : ∀ i, (b i - a i) ^ 2 = (a i - b i) ^ 2 := fun i => by ring
    have h := sqrt_sum_add_sq_le' s a (fun i => b i - a i)
    simp_rw [hrew, hneg] at h; exact h
  rw [abs_le]
  exact ⟨by linarith only [h2], by linarith only [h1]⟩

private lemma one_sub_sqrt_one_sub_le' {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ 1 - Real.sqrt (1 - p) ∧ 1 - Real.sqrt (1 - p) ≤ p := by
  have hsq_le : Real.sqrt (1 - p) ≤ 1 := by
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hnn : 0 ≤ 1 - Real.sqrt (1 - p) := by linarith
  have hs : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  have hsnn : 0 ≤ Real.sqrt (1 - p) := Real.sqrt_nonneg _
  exact ⟨hnn, by nlinarith only [hs, hsnn, hnn]⟩

/-- Exact `L²` isometry of the V3 algorithm step on linear combinations of `(u, v)` and `(c1, c0, ic)`,
    derived in 6 lines from `v3Step_norm_sq` at `p = 0`! -/
private lemma v3Alg_diff_norm_sq {T t : Nat} (ht : t ≤ T) (θ η : Nat → Nat → ℝ)
    (stM stL : V3State) (α : ℝ) :
    let u1M : Nat → ℝ := fun r => if t = 0 then stM.u r else if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * stM.v (r - 1) + Real.cos (θ t r) * stM.u r else stM.u r
    let v1M : Nat → ℝ := fun r => if t = 0 then stM.v r else if r < t then Real.cos (θ t (r + 1)) * stM.v r - Real.sin (θ t (r + 1)) * stM.u (r + 1) else stM.v r
    let c0_1M : Nat → ℝ := fun r => if t = 0 then stM.c0 r else -stM.c0 r
    let c1_1M : Nat → ℝ := fun r => if t = 0 then stM.c1 r else if 1 ≤ r ∧ r ≤ t then -Real.cos (η t r) * stM.c1 r + Real.sin (η t r) * stM.ic r else stM.c1 r
    let ic_1M : Nat → ℝ := fun r => if t = 0 then stM.ic r else if 1 ≤ r ∧ r ≤ t then Real.sin (η t r) * stM.c1 r + Real.cos (η t r) * stM.ic r else stM.ic r
    let u1L : Nat → ℝ := fun r => if t = 0 then stL.u r else if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * stL.v (r - 1) + Real.cos (θ t r) * stL.u r else stL.u r
    let v1L : Nat → ℝ := fun r => if t = 0 then stL.v r else if r < t then Real.cos (θ t (r + 1)) * stL.v r - Real.sin (θ t (r + 1)) * stL.u (r + 1) else stL.v r
    let c0_1L : Nat → ℝ := fun r => if t = 0 then stL.c0 r else -stL.c0 r
    let c1_1L : Nat → ℝ := fun r => if t = 0 then stL.c1 r else if 1 ≤ r ∧ r ≤ t then -Real.cos (η t r) * stL.c1 r + Real.sin (η t r) * stL.ic r else stL.c1 r
    let ic_1L : Nat → ℝ := fun r => if t = 0 then stL.ic r else if 1 ≤ r ∧ r ≤ t then Real.sin (η t r) * stL.c1 r + Real.cos (η t r) * stL.ic r else stL.ic r
    (∑ r ∈ Finset.range (T + 1), ((u1M r - u1L r) ^ 2 + (v1M r - v1L r) ^ 2) =
      ∑ r ∈ Finset.range (T + 1), ((stM.u r - stL.u r) ^ 2 + (stM.v r - stL.v r) ^ 2)) ∧
    (∑ r ∈ Finset.range (T + 1), ((α * c1_1M r - c1_1L r) ^ 2 + (α * c0_1M r - c0_1L r) ^ 2 + (α * ic_1M r - ic_1L r) ^ 2) =
      ∑ r ∈ Finset.range (T + 1), ((α * stM.c1 r - stL.c1 r) ^ 2 + (α * stM.c0 r - stL.c0 r) ^ 2 + (α * stM.ic r - stL.ic r) ^ 2)) := by
  dsimp only
  have hp0 : ∀ r : Nat, 0 ≤ (fun _ : Nat => (0 : ℝ)) r ∧ (fun _ : Nat => (0 : ℝ)) r ≤ 1 :=
    fun _ => ⟨le_refl 0, zero_le_one⟩
  constructor
  · let stD : V3State := ⟨fun r => stM.u r - stL.u r, fun r => stM.v r - stL.v r,
      fun _ => 0, fun _ => 0, fun _ => 0⟩
    have h := v3Step_norm_sq ht hp0 θ η stD
    unfold v3NormSq v3Step at h
    dsimp only [stD] at h
    have hL : ∀ r ∈ Finset.range (T + 1),
        (Real.sqrt (1 - 0) * (if t = 0 then stM.v r - stL.v r else if r < t then Real.cos (θ t (r + 1)) * (stM.v r - stL.v r) - Real.sin (θ t (r + 1)) * (stM.u (r + 1) - stL.u (r + 1)) else stM.v r - stL.v r) +
          Real.sqrt 0 * (if t = 0 then (0 : ℝ) else if 1 ≤ r ∧ r ≤ t then -Real.cos (η t r) * 0 + Real.sin (η t r) * 0 else 0)) ^ 2 +
        (Real.sqrt (1 - 0) * (if t = 0 then stM.u r - stL.u r else if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * (stM.v (r - 1) - stL.v (r - 1)) + Real.cos (θ t r) * (stM.u r - stL.u r) else stM.u r - stL.u r) +
          Real.sqrt 0 * (if t = 0 then (0 : ℝ) else -0)) ^ 2 +
        (Real.sqrt 0 * (if t = 0 then stM.u r - stL.u r else if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * (stM.v (r - 1) - stL.v (r - 1)) + Real.cos (θ t r) * (stM.u r - stL.u r) else stM.u r - stL.u r) -
          Real.sqrt (1 - 0) * (if t = 0 then (0 : ℝ) else -0)) ^ 2 +
        (Real.sqrt 0 * (if t = 0 then stM.v r - stL.v r else if r < t then Real.cos (θ t (r + 1)) * (stM.v r - stL.v r) - Real.sin (θ t (r + 1)) * (stM.u (r + 1) - stL.u (r + 1)) else stM.v r - stL.v r) -
          Real.sqrt (1 - 0) * (if t = 0 then (0 : ℝ) else if 1 ≤ r ∧ r ≤ t then -Real.cos (η t r) * 0 + Real.sin (η t r) * 0 else 0)) ^ 2 +
        (if t = 0 then (0 : ℝ) else if 1 ≤ r ∧ r ≤ t then Real.sin (η t r) * 0 + Real.cos (η t r) * 0 else 0) ^ 2 =
        ((if t = 0 then stM.u r else if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * stM.v (r - 1) + Real.cos (θ t r) * stM.u r else stM.u r) -
         (if t = 0 then stL.u r else if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * stL.v (r - 1) + Real.cos (θ t r) * stL.u r else stL.u r)) ^ 2 +
        ((if t = 0 then stM.v r else if r < t then Real.cos (θ t (r + 1)) * stM.v r - Real.sin (θ t (r + 1)) * stM.u (r + 1) else stM.v r) -
         (if t = 0 then stL.v r else if r < t then Real.cos (θ t (r + 1)) * stL.v r - Real.sin (θ t (r + 1)) * stL.u (r + 1) else stL.v r)) ^ 2 := by
      intro r _; simp only [sub_zero, Real.sqrt_one, Real.sqrt_zero, one_mul, zero_mul, add_zero, sub_self, neg_zero]
      by_cases ht0 : t = 0
      · simp only [ht0, ↓reduceIte]; ring
      · simp only [ht0, ↓reduceIte]
        by_cases h1 : 1 ≤ r ∧ r ≤ t <;> by_cases h2 : r < t <;> simp only [h1, h2, and_self, ↓reduceIte] <;> ring
    have hR : ∀ r ∈ Finset.range (T + 1),
        (stM.u r - stL.u r) ^ 2 + (stM.v r - stL.v r) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 =
        (stM.u r - stL.u r) ^ 2 + (stM.v r - stL.v r) ^ 2 := fun _ _ => by ring
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR] at h
    exact h
  · apply Finset.sum_congr rfl; intro r _
    split_ifs
    · ring
    · have hrf := refl2x2_norm_sq (η t r) (α * stM.c1 r - stL.c1 r) (α * stM.ic r - stL.ic r)
      have h1 : α * (-Real.cos (η t r) * stM.c1 r + Real.sin (η t r) * stM.ic r) -
          (-Real.cos (η t r) * stL.c1 r + Real.sin (η t r) * stL.ic r) =
          -Real.cos (η t r) * (α * stM.c1 r - stL.c1 r) + Real.sin (η t r) * (α * stM.ic r - stL.ic r) := by ring
      have h2 : α * (Real.sin (η t r) * stM.c1 r + Real.cos (η t r) * stM.ic r) -
          (Real.sin (η t r) * stL.c1 r + Real.cos (η t r) * stL.ic r) =
          Real.sin (η t r) * (α * stM.c1 r - stL.c1 r) + Real.cos (η t r) * (α * stM.ic r - stL.ic r) := by ring
      have h3 : (α * -stM.c0 r - -stL.c0 r) ^ 2 = (α * stM.c0 r - stL.c0 r) ^ 2 := by ring
      rw [h1, h2, h3]; linarith only [hrf]
    · ring

/-- **EXPLICIT POLYNOMIAL `L²` LINEARIZATION ERROR BOUND (ZERO EXISTENTIAL CONSTANTS!):**
    For EVERY query count `T ≥ 2`, EVERY brickwork schedule `θ`, and EVERY finite alphabet `M ≥ T`:
      `|√(M * v3FiniteMCollProb M T θ / T^3) - √(v3SmallEpsScore T θ)| ≤ T^3 / (2 * M)`! -/
theorem v3FiniteM_explicit_sqrt_err_bound {T M : Nat} (hT : 2 ≤ T) (hTM : T ≤ M)
    (θ : Nat → Nat → ℝ) :
    |Real.sqrt ((M : ℝ) * v3FiniteMCollProb M T θ / (T : ℝ) ^ 3) -
      Real.sqrt (v3SmallEpsScore T θ)| ≤ (T : ℝ) ^ 3 / (2 * (M : ℝ)) := by
  set η := singleSwapEta T
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hsM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hp_mem : ∀ r, 0 ≤ v3Prob M r ∧ v3Prob M r ≤ 1 := fun r => by
    unfold v3Prob; exact ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hp_le : ∀ r ≤ T, v3Prob M r ≤ (T : ℝ) / (M : ℝ) := fun r hr => by
    unfold v3Prob
    exact le_trans (min_le_left _ _) (div_le_div_of_nonneg_right (by exact_mod_cast hr) (le_of_lt hM_pos))
  -- Joint induction on `t ≤ T` for `L²` non-collision error `e_uv(t)` and scaled collision error `e_c(t)`!
  have hind : ∀ t ≤ T,
      let stM := v3Run (v3Prob M) θ η t
      let stL := v3LinRun θ η t
      Real.sqrt (∑ r ∈ Finset.range (T + 1), ((stM.u r - stL.u r) ^ 2 + (stM.v r - stL.v r) ^ 2)) ≤
        ((t : ℝ) * ((t : ℝ) + 1) / 2) * ((T : ℝ) / (M : ℝ)) ∧
      Real.sqrt (∑ r ∈ Finset.range (T + 1),
        ((Real.sqrt (M : ℝ) * stM.c1 r - stL.c1 r) ^ 2 +
         (Real.sqrt (M : ℝ) * stM.c0 r - stL.c0 r) ^ 2 +
         (Real.sqrt (M : ℝ) * stM.ic r - stL.ic r) ^ 2)) ≤
        ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) + 4) / 6) * ((T : ℝ) * Real.sqrt (T : ℝ) / (M : ℝ)) := by
    intro t
    induction t with
    | zero =>
      intro _; unfold v3Run v3LinRun v3Init; simp
    | succ t ih =>
      intro ht1
      rcases ih (by omega) with ⟨huv_ih, hc_ih⟩
      set stM := v3Run (v3Prob M) θ η t
      set stL := v3LinRun θ η t
      let u1M : Nat → ℝ := fun r => if t = 0 then stM.u r else if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * stM.v (r - 1) + Real.cos (θ t r) * stM.u r else stM.u r
      let v1M : Nat → ℝ := fun r => if t = 0 then stM.v r else if r < t then Real.cos (θ t (r + 1)) * stM.v r - Real.sin (θ t (r + 1)) * stM.u (r + 1) else stM.v r
      let c0_1M : Nat → ℝ := fun r => if t = 0 then stM.c0 r else -stM.c0 r
      let c1_1M : Nat → ℝ := fun r => if t = 0 then stM.c1 r else if 1 ≤ r ∧ r ≤ t then -Real.cos (η t r) * stM.c1 r + Real.sin (η t r) * stM.ic r else stM.c1 r
      let ic_1M : Nat → ℝ := fun r => if t = 0 then stM.ic r else if 1 ≤ r ∧ r ≤ t then Real.sin (η t r) * stM.c1 r + Real.cos (η t r) * stM.ic r else stM.ic r
      let u1L : Nat → ℝ := fun r => if t = 0 then stL.u r else if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * stL.v (r - 1) + Real.cos (θ t r) * stL.u r else stL.u r
      let v1L : Nat → ℝ := fun r => if t = 0 then stL.v r else if r < t then Real.cos (θ t (r + 1)) * stL.v r - Real.sin (θ t (r + 1)) * stL.u (r + 1) else stL.v r
      let c0_1L : Nat → ℝ := fun r => if t = 0 then stL.c0 r else -stL.c0 r
      let c1_1L : Nat → ℝ := fun r => if t = 0 then stL.c1 r else if 1 ≤ r ∧ r ≤ t then -Real.cos (η t r) * stL.c1 r + Real.sin (η t r) * stL.ic r else stL.c1 r
      let ic_1L : Nat → ℝ := fun r => if t = 0 then stL.ic r else if 1 ≤ r ∧ r ≤ t then Real.sin (η t r) * stL.c1 r + Real.cos (η t r) * stL.ic r else stL.ic r
      -- Exact algorithm-step `L²` preservation on differences AND on `stM` norms!
      rcases v3Alg_diff_norm_sq (by omega : t ≤ T) θ η stM stL (Real.sqrt (M : ℝ)) with ⟨huv_alg, hc_alg⟩
      have hstM_norm : v3NormSq T stM = 1 := by
        have hgen : ∀ k ≤ T, v3NormSq T (v3Run (v3Prob M) θ η k) = 1 := by
          intro k; induction k with
          | zero => intro _; unfold v3Run v3NormSq v3Init; simp
          | succ k ihk => intro hk; unfold v3Run; rw [v3Step_norm_sq (by omega) hp_mem θ η, ihk (by omega)]
        exact hgen t (by omega)
      have huvM_le1 : ∑ r ∈ Finset.range (T + 1), (u1M r ^ 2 + v1M r ^ 2) ≤ 1 := by
        have hzero := (v3Alg_diff_norm_sq (by omega : t ≤ T) θ η stM ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ 1).1
        have h1 : ∑ r ∈ Finset.range (T + 1), (u1M r ^ 2 + v1M r ^ 2) =
            ∑ r ∈ Finset.range (T + 1), (stM.u r ^ 2 + stM.v r ^ 2) := by
          simpa [u1M, v1M] using hzero
        rw [h1, ← hstM_norm]; unfold v3NormSq
        exact Finset.sum_le_sum (fun r _ => by linarith only [sq_nonneg (stM.c1 r), sq_nonneg (stM.c0 r), sq_nonneg (stM.ic r)])
      have hcollM_le : Real.sqrt (∑ r ∈ Finset.range (T + 1), (c1_1M r ^ 2 + c0_1M r ^ 2 + ic_1M r ^ 2)) ≤
          (t : ℝ) * Real.sqrt ((T : ℝ) / (M : ℝ)) := by
        have hzero := (v3Alg_diff_norm_sq (by omega : t ≤ T) θ η stM ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ 1).2
        have h1 : ∑ r ∈ Finset.range (T + 1), (c1_1M r ^ 2 + c0_1M r ^ 2 + ic_1M r ^ 2) =
            ∑ r ∈ Finset.range (T + 1), (stM.c1 r ^ 2 + stM.c0 r ^ 2 + stM.ic r ^ 2) := by
          simpa [c1_1M, c0_1M, ic_1M] using hzero
        rw [h1]
        exact v3Run_coll_norm_le (by omega) hTM θ η t (by omega)
      have hcollM_sq : ∑ r ∈ Finset.range (T + 1), (c1_1M r ^ 2 + c0_1M r ^ 2 + ic_1M r ^ 2) ≤
          ((t : ℝ) * Real.sqrt ((T : ℝ) / (M : ℝ))) ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcollM_le 2
        rwa [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))] at hsq
      have h1mc_le : ∀ r ∈ Finset.range (T + 1),
          0 ≤ 1 - Real.sqrt (1 - v3Prob M r) ∧ 1 - Real.sqrt (1 - v3Prob M r) ≤ (T : ℝ) / (M : ℝ) := by
        intro r hr
        have hrT : r ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have h := one_sub_sqrt_one_sub_le' (hp_mem r).1 (hp_mem r).2
        exact ⟨h.1, le_trans h.2 (hp_le r hrT)⟩
      constructor
      · -- (1) Non-collision `L²` error `e_uv(t + 1) ≤ e_uv(t) + (t + 1) * (T / M)`!
        let S2 : Finset (Nat × Fin 2) := (Finset.range (T + 1)) ×ˢ (Finset.univ : Finset (Fin 2))
        let A : Nat × Fin 2 → ℝ := fun q => match q.2 with
          | ⟨0, _⟩ => v1M q.1 - v1L q.1
          | ⟨1, _⟩ => u1M q.1 - u1L q.1
        let B : Nat × Fin 2 → ℝ := fun q => match q.2 with
          | ⟨0, _⟩ => -(1 - Real.sqrt (1 - v3Prob M q.1)) * v1M q.1
          | ⟨1, _⟩ => -(1 - Real.sqrt (1 - v3Prob M q.1)) * u1M q.1
        let C : Nat × Fin 2 → ℝ := fun q => match q.2 with
          | ⟨0, _⟩ => Real.sqrt (v3Prob M q.1) * c1_1M q.1
          | ⟨1, _⟩ => Real.sqrt (v3Prob M q.1) * c0_1M q.1
        have hsum_eq : ∑ r ∈ Finset.range (T + 1),
            (((v3Run (v3Prob M) θ η (t + 1)).u r - (v3LinRun θ η (t + 1)).u r) ^ 2 +
             ((v3Run (v3Prob M) θ η (t + 1)).v r - (v3LinRun θ η (t + 1)).v r) ^ 2) =
            ∑ q ∈ S2, (A q + B q + C q) ^ 2 := by
          rw [Finset.sum_product]; apply Finset.sum_congr rfl; intro r _
          rw [Fin.sum_univ_two]
          change ((Real.sqrt (1 - v3Prob M r) * v1M r + Real.sqrt (v3Prob M r) * c1_1M r) - v1L r) ^ 2 +
                 ((Real.sqrt (1 - v3Prob M r) * u1M r + Real.sqrt (v3Prob M r) * c0_1M r) - u1L r) ^ 2 = _
          dsimp only [A, B, C]; ring
        have hA_eq : ∑ q ∈ S2, A q ^ 2 = ∑ r ∈ Finset.range (T + 1), ((stM.u r - stL.u r) ^ 2 + (stM.v r - stL.v r) ^ 2) := by
          rw [← huv_alg, Finset.sum_product]; apply Finset.sum_congr rfl; intro r _
          rw [Fin.sum_univ_two]; dsimp only [A]; ring
        have hB_le : ∑ q ∈ S2, B q ^ 2 ≤ ((T : ℝ) / (M : ℝ)) ^ 2 := by
          rw [Finset.sum_product]
          calc ∑ r ∈ Finset.range (T + 1), ∑ j : Fin 2, B (r, j) ^ 2
              = ∑ r ∈ Finset.range (T + 1), (1 - Real.sqrt (1 - v3Prob M r)) ^ 2 * (u1M r ^ 2 + v1M r ^ 2) := by
                apply Finset.sum_congr rfl; intro r _; rw [Fin.sum_univ_two]; dsimp only [B]; ring
            _ ≤ ∑ r ∈ Finset.range (T + 1), ((T : ℝ) / (M : ℝ)) ^ 2 * (u1M r ^ 2 + v1M r ^ 2) := by
                apply Finset.sum_le_sum; intro r hr
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h1mc_le r hr).1 (h1mc_le r hr).2 2) (by positivity)
            _ = ((T : ℝ) / (M : ℝ)) ^ 2 * ∑ r ∈ Finset.range (T + 1), (u1M r ^ 2 + v1M r ^ 2) := by rw [← Finset.mul_sum]
            _ ≤ ((T : ℝ) / (M : ℝ)) ^ 2 * 1 := mul_le_mul_of_nonneg_left huvM_le1 (by positivity)
            _ = ((T : ℝ) / (M : ℝ)) ^ 2 := mul_one _
        have hC_le : ∑ q ∈ S2, C q ^ 2 ≤ ((t : ℝ) * ((T : ℝ) / (M : ℝ))) ^ 2 := by
          rw [Finset.sum_product]
          calc ∑ r ∈ Finset.range (T + 1), ∑ j : Fin 2, C (r, j) ^ 2
              = ∑ r ∈ Finset.range (T + 1), v3Prob M r * (c1_1M r ^ 2 + c0_1M r ^ 2) := by
                apply Finset.sum_congr rfl; intro r _; rw [Fin.sum_univ_two]; dsimp only [C]
                rw [mul_pow, mul_pow, Real.sq_sqrt (hp_mem r).1]; ring
            _ ≤ ∑ r ∈ Finset.range (T + 1), ((T : ℝ) / (M : ℝ)) * (c1_1M r ^ 2 + c0_1M r ^ 2 + ic_1M r ^ 2) := by
                apply Finset.sum_le_sum; intro r hr
                have hrT : r ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
                have h1 := mul_le_mul (hp_le r hrT)
                  (by linarith only [sq_nonneg (ic_1M r)] : c1_1M r ^ 2 + c0_1M r ^ 2 ≤ c1_1M r ^ 2 + c0_1M r ^ 2 + ic_1M r ^ 2)
                  (by positivity) (by positivity)
                exact h1
            _ = ((T : ℝ) / (M : ℝ)) * ∑ r ∈ Finset.range (T + 1), (c1_1M r ^ 2 + c0_1M r ^ 2 + ic_1M r ^ 2) := by
                rw [← Finset.mul_sum]
            _ ≤ ((T : ℝ) / (M : ℝ)) * ((t : ℝ) * Real.sqrt ((T : ℝ) / (M : ℝ))) ^ 2 :=
                mul_le_mul_of_nonneg_left hcollM_sq (by positivity)
            _ = ((t : ℝ) * ((T : ℝ) / (M : ℝ))) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        have htri := sqrt_sum_add3_sq_le S2 A B C
        have hA_bd : Real.sqrt (∑ q ∈ S2, A q ^ 2) ≤ ((t : ℝ) * ((t : ℝ) + 1) / 2) * ((T : ℝ) / (M : ℝ)) := by
          rw [hA_eq]; exact huv_ih
        have hB_bd : Real.sqrt (∑ q ∈ S2, B q ^ 2) ≤ (T : ℝ) / (M : ℝ) := by
          calc Real.sqrt (∑ q ∈ S2, B q ^ 2) ≤ Real.sqrt (((T : ℝ) / (M : ℝ)) ^ 2) := Real.sqrt_le_sqrt hB_le
            _ = (T : ℝ) / (M : ℝ) := Real.sqrt_sq (by positivity)
        have hC_bd : Real.sqrt (∑ q ∈ S2, C q ^ 2) ≤ (t : ℝ) * ((T : ℝ) / (M : ℝ)) := by
          calc Real.sqrt (∑ q ∈ S2, C q ^ 2) ≤ Real.sqrt (((t : ℝ) * ((T : ℝ) / (M : ℝ))) ^ 2) := Real.sqrt_le_sqrt hC_le
            _ = (t : ℝ) * ((T : ℝ) / (M : ℝ)) := Real.sqrt_sq (by positivity)
        rw [hsum_eq]
        have halg : (((t + 1 : Nat) : ℝ) * (((t + 1 : Nat) : ℝ) + 1) / 2) * ((T : ℝ) / (M : ℝ)) =
            ((t : ℝ) * ((t : ℝ) + 1) / 2) * ((T : ℝ) / (M : ℝ)) + (T : ℝ) / (M : ℝ) + (t : ℝ) * ((T : ℝ) / (M : ℝ)) := by
          push_cast; ring
        linarith only [htri, hA_bd, hB_bd, hC_bd, halg]
      · -- (2) Scaled collision `L²` error `e_c(t + 1) ≤ e_c(t) + (t(t+1)/2 + t) * (T^{3/2} / M)`!
        let S3 : Finset (Nat × Fin 3) := (Finset.range (T + 1)) ×ˢ (Finset.univ : Finset (Fin 3))
        let A : Nat × Fin 3 → ℝ := fun q => match q.2 with
          | ⟨0, _⟩ => -(Real.sqrt (M : ℝ) * c0_1M q.1 - c0_1L q.1)
          | ⟨1, _⟩ => -(Real.sqrt (M : ℝ) * c1_1M q.1 - c1_1L q.1)
          | ⟨2, _⟩ => Real.sqrt (M : ℝ) * ic_1M q.1 - ic_1L q.1
        let B : Nat × Fin 3 → ℝ := fun q => match q.2 with
          | ⟨0, _⟩ => Real.sqrt (q.1 : ℝ) * (u1M q.1 - u1L q.1)
          | ⟨1, _⟩ => Real.sqrt (q.1 : ℝ) * (v1M q.1 - v1L q.1)
          | ⟨2, _⟩ => 0
        let C : Nat × Fin 3 → ℝ := fun q => match q.2 with
          | ⟨0, _⟩ => (1 - Real.sqrt (1 - v3Prob M q.1)) * (Real.sqrt (M : ℝ) * c0_1M q.1)
          | ⟨1, _⟩ => (1 - Real.sqrt (1 - v3Prob M q.1)) * (Real.sqrt (M : ℝ) * c1_1M q.1)
          | ⟨2, _⟩ => 0
        have hsum_eq : ∑ r ∈ Finset.range (T + 1),
            ((Real.sqrt (M : ℝ) * (v3Run (v3Prob M) θ η (t + 1)).c1 r - (v3LinRun θ η (t + 1)).c1 r) ^ 2 +
             (Real.sqrt (M : ℝ) * (v3Run (v3Prob M) θ η (t + 1)).c0 r - (v3LinRun θ η (t + 1)).c0 r) ^ 2 +
             (Real.sqrt (M : ℝ) * (v3Run (v3Prob M) θ η (t + 1)).ic r - (v3LinRun θ η (t + 1)).ic r) ^ 2) =
            ∑ q ∈ S3, (A q + B q + C q) ^ 2 := by
          rw [Finset.sum_product]; apply Finset.sum_congr rfl; intro r hr
          have hrT : r ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hsp_eq : Real.sqrt (M : ℝ) * Real.sqrt (v3Prob M r) = Real.sqrt (r : ℝ) := by
            rw [v3Prob_eq_div (by omega) (by omega), Real.sqrt_div (Nat.cast_nonneg r),
                mul_div_cancel₀ _ (ne_of_gt hsM_pos)]
          rw [Fin.sum_univ_three]
          change (Real.sqrt (M : ℝ) * (Real.sqrt (v3Prob M r) * u1M r - Real.sqrt (1 - v3Prob M r) * c0_1M r) -
                  (Real.sqrt (r : ℝ) * u1L r - c0_1L r)) ^ 2 +
                 (Real.sqrt (M : ℝ) * (Real.sqrt (v3Prob M r) * v1M r - Real.sqrt (1 - v3Prob M r) * c1_1M r) -
                  (Real.sqrt (r : ℝ) * v1L r - c1_1L r)) ^ 2 +
                 (Real.sqrt (M : ℝ) * ic_1M r - ic_1L r) ^ 2 = _
          have h1 : Real.sqrt (M : ℝ) * (Real.sqrt (v3Prob M r) * u1M r - Real.sqrt (1 - v3Prob M r) * c0_1M r) =
              Real.sqrt (r : ℝ) * u1M r - Real.sqrt (1 - v3Prob M r) * (Real.sqrt (M : ℝ) * c0_1M r) := by
            linear_combination u1M r * hsp_eq
          have h2 : Real.sqrt (M : ℝ) * (Real.sqrt (v3Prob M r) * v1M r - Real.sqrt (1 - v3Prob M r) * c1_1M r) =
              Real.sqrt (r : ℝ) * v1M r - Real.sqrt (1 - v3Prob M r) * (Real.sqrt (M : ℝ) * c1_1M r) := by
            linear_combination v1M r * hsp_eq
          rw [h1, h2]; dsimp only [A, B, C]; ring
        have hA_eq : ∑ q ∈ S3, A q ^ 2 = ∑ r ∈ Finset.range (T + 1),
            ((Real.sqrt (M : ℝ) * stM.c1 r - stL.c1 r) ^ 2 +
             (Real.sqrt (M : ℝ) * stM.c0 r - stL.c0 r) ^ 2 +
             (Real.sqrt (M : ℝ) * stM.ic r - stL.ic r) ^ 2) := by
          rw [← hc_alg, Finset.sum_product]; apply Finset.sum_congr rfl; intro r _
          rw [Fin.sum_univ_three]; dsimp only [A]; ring
        have huv_sq : ∑ r ∈ Finset.range (T + 1), ((u1M r - u1L r) ^ 2 + (v1M r - v1L r) ^ 2) ≤
            (((t : ℝ) * ((t : ℝ) + 1) / 2) * ((T : ℝ) / (M : ℝ))) ^ 2 := by
          rw [huv_alg]
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) huv_ih 2
          rwa [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))] at hsq
        have hB_le : ∑ q ∈ S3, B q ^ 2 ≤
            (((t : ℝ) * ((t : ℝ) + 1) / 2) * ((T : ℝ) * Real.sqrt (T : ℝ) / (M : ℝ))) ^ 2 := by
          rw [Finset.sum_product]
          calc ∑ r ∈ Finset.range (T + 1), ∑ j : Fin 3, B (r, j) ^ 2
              = ∑ r ∈ Finset.range (T + 1), (r : ℝ) * ((u1M r - u1L r) ^ 2 + (v1M r - v1L r) ^ 2) := by
                apply Finset.sum_congr rfl; intro r _; rw [Fin.sum_univ_three]; dsimp only [B]
                rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]; ring
            _ ≤ ∑ r ∈ Finset.range (T + 1), (T : ℝ) * ((u1M r - u1L r) ^ 2 + (v1M r - v1L r) ^ 2) := by
                apply Finset.sum_le_sum; intro r hr
                have hrT : r ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrT) (by positivity)
            _ = (T : ℝ) * ∑ r ∈ Finset.range (T + 1), ((u1M r - u1L r) ^ 2 + (v1M r - v1L r) ^ 2) := by
                rw [← Finset.mul_sum]
            _ ≤ (T : ℝ) * (((t : ℝ) * ((t : ℝ) + 1) / 2) * ((T : ℝ) / (M : ℝ))) ^ 2 :=
                mul_le_mul_of_nonneg_left huv_sq (le_of_lt hT_pos)
            _ = (((t : ℝ) * ((t : ℝ) + 1) / 2) * ((T : ℝ) * Real.sqrt (T : ℝ) / (M : ℝ))) ^ 2 := by
                have hsqT : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt (le_of_lt hT_pos)
                ring_nf; rw [hsqT]; ring
        have hC_le : ∑ q ∈ S3, C q ^ 2 ≤ ((t : ℝ) * ((T : ℝ) * Real.sqrt (T : ℝ) / (M : ℝ))) ^ 2 := by
          rw [Finset.sum_product]
          calc ∑ r ∈ Finset.range (T + 1), ∑ j : Fin 3, C (r, j) ^ 2
              = ∑ r ∈ Finset.range (T + 1), (1 - Real.sqrt (1 - v3Prob M r)) ^ 2 * (M : ℝ) * (c0_1M r ^ 2 + c1_1M r ^ 2) := by
                apply Finset.sum_congr rfl; intro r _; rw [Fin.sum_univ_three]; dsimp only [C]
                have hsM : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt (le_of_lt hM_pos)
                ring_nf; rw [hsM]; ring
            _ ≤ ∑ r ∈ Finset.range (T + 1), ((T : ℝ) / (M : ℝ)) ^ 2 * (M : ℝ) * (c1_1M r ^ 2 + c0_1M r ^ 2 + ic_1M r ^ 2) := by
                apply Finset.sum_le_sum; intro r hr
                have h1 := pow_le_pow_left₀ (h1mc_le r hr).1 (h1mc_le r hr).2 2
                have h2 : (1 - Real.sqrt (1 - v3Prob M r)) ^ 2 * (M : ℝ) ≤ ((T : ℝ) / (M : ℝ)) ^ 2 * (M : ℝ) :=
                  mul_le_mul_of_nonneg_right h1 (le_of_lt hM_pos)
                exact mul_le_mul h2 (by linarith only [sq_nonneg (ic_1M r)]) (by positivity) (by positivity)
            _ = (((T : ℝ) / (M : ℝ)) ^ 2 * (M : ℝ)) * ∑ r ∈ Finset.range (T + 1), (c1_1M r ^ 2 + c0_1M r ^ 2 + ic_1M r ^ 2) := by
                rw [← Finset.mul_sum]
            _ ≤ (((T : ℝ) / (M : ℝ)) ^ 2 * (M : ℝ)) * ((t : ℝ) * Real.sqrt ((T : ℝ) / (M : ℝ))) ^ 2 :=
                mul_le_mul_of_nonneg_left hcollM_sq (by positivity)
            _ = ((t : ℝ) * ((T : ℝ) * Real.sqrt (T : ℝ) / (M : ℝ))) ^ 2 := by
                have hsqT : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt (le_of_lt hT_pos)
                rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, div_pow, div_pow, mul_pow, hsqT]
                field_simp [ne_of_gt hM_pos]; ring
        have htri := sqrt_sum_add3_sq_le S3 A B C
        have hA_bd : Real.sqrt (∑ q ∈ S3, A q ^ 2) ≤
            ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) + 4) / 6) * ((T : ℝ) * Real.sqrt (T : ℝ) / (M : ℝ)) := by
          rw [hA_eq]; exact hc_ih
        have hB_bd : Real.sqrt (∑ q ∈ S3, B q ^ 2) ≤
            ((t : ℝ) * ((t : ℝ) + 1) / 2) * ((T : ℝ) * Real.sqrt (T : ℝ) / (M : ℝ)) := by
          calc Real.sqrt (∑ q ∈ S3, B q ^ 2)
              ≤ Real.sqrt ((((t : ℝ) * ((t : ℝ) + 1) / 2) * ((T : ℝ) * Real.sqrt (T : ℝ) / (M : ℝ))) ^ 2) :=
                Real.sqrt_le_sqrt hB_le
            _ = ((t : ℝ) * ((t : ℝ) + 1) / 2) * ((T : ℝ) * Real.sqrt (T : ℝ) / (M : ℝ)) := Real.sqrt_sq (by positivity)
        have hC_bd : Real.sqrt (∑ q ∈ S3, C q ^ 2) ≤ (t : ℝ) * ((T : ℝ) * Real.sqrt (T : ℝ) / (M : ℝ)) := by
          calc Real.sqrt (∑ q ∈ S3, C q ^ 2)
              ≤ Real.sqrt (((t : ℝ) * ((T : ℝ) * Real.sqrt (T : ℝ) / (M : ℝ))) ^ 2) := Real.sqrt_le_sqrt hC_le
            _ = (t : ℝ) * ((T : ℝ) * Real.sqrt (T : ℝ) / (M : ℝ)) := Real.sqrt_sq (by positivity)
        rw [hsum_eq]
        have halg : (((t + 1 : Nat) : ℝ) * (((t + 1 : Nat) : ℝ) - 1) * (((t + 1 : Nat) : ℝ) + 4) / 6) *
              ((T : ℝ) * Real.sqrt (T : ℝ) / (M : ℝ)) =
            ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) + 4) / 6) * ((T : ℝ) * Real.sqrt (T : ℝ) / (M : ℝ)) +
            ((t : ℝ) * ((t : ℝ) + 1) / 2) * ((T : ℝ) * Real.sqrt (T : ℝ) / (M : ℝ)) +
            (t : ℝ) * ((T : ℝ) * Real.sqrt (T : ℝ) / (M : ℝ)) := by
          push_cast; ring
        linarith only [htri, hA_bd, hB_bd, hC_bd, halg]
  -- Extract `t = T` and divide by `√(T^3) = T * √T`!
  have hcT := (hind T (le_refl T)).2
  set stM := v3Run (v3Prob M) θ η T
  set stL := v3LinRun θ η T
  let S2 : Finset (Nat × Fin 2) := (Finset.Ico 1 T) ×ˢ (Finset.univ : Finset (Fin 2))
  let aM : Nat × Fin 2 → ℝ := fun q => match q.2 with
    | ⟨0, _⟩ => Real.sqrt (M : ℝ) * stM.c1 q.1
    | ⟨1, _⟩ => Real.sqrt (M : ℝ) * stM.ic q.1
  let aL : Nat × Fin 2 → ℝ := fun q => match q.2 with
    | ⟨0, _⟩ => stL.c1 q.1
    | ⟨1, _⟩ => stL.ic q.1
  have hrev := abs_sqrt_sum_sub_le S2 aM aL
  have hM_sum : ∑ q ∈ S2, aM q ^ 2 = (M : ℝ) * v3FiniteMCollProb M T θ := by
    unfold v3FiniteMCollProb; rw [Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _; rw [Fin.sum_univ_two]; dsimp only [aM, stM, η]
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hM_pos)]; ring
  have hL_sum : ∑ q ∈ S2, aL q ^ 2 = (T : ℝ) ^ 3 * v3SmallEpsScore T θ := by
    unfold v3SmallEpsScore; dsimp only [stL, η]
    rw [Finset.sum_product, mul_div_cancel₀ _ (by positivity : (T : ℝ) ^ 3 ≠ 0)]
    apply Finset.sum_congr rfl; intro r _; rw [Fin.sum_univ_two]
  have hdiff_le : Real.sqrt (∑ q ∈ S2, (aM q - aL q) ^ 2) ≤
      ((T : ℝ) ^ 3 / 2) * ((T : ℝ) * Real.sqrt (T : ℝ) / (M : ℝ)) := by
    have hsub : ∑ q ∈ S2, (aM q - aL q) ^ 2 ≤
        ∑ r ∈ Finset.range (T + 1),
          ((Real.sqrt (M : ℝ) * stM.c1 r - stL.c1 r) ^ 2 +
           (Real.sqrt (M : ℝ) * stM.c0 r - stL.c0 r) ^ 2 +
           (Real.sqrt (M : ℝ) * stM.ic r - stL.ic r) ^ 2) := by
      rw [Finset.sum_product]
      have hinc : Finset.Ico 1 T ⊆ Finset.range (T + 1) := by
        intro r hr; simp only [Finset.mem_Ico] at hr; simp only [Finset.mem_range]; omega
      calc ∑ r ∈ Finset.Ico 1 T, ∑ j : Fin 2, (aM (r, j) - aL (r, j)) ^ 2
          = ∑ r ∈ Finset.Ico 1 T, ((Real.sqrt (M : ℝ) * stM.c1 r - stL.c1 r) ^ 2 +
              (Real.sqrt (M : ℝ) * stM.ic r - stL.ic r) ^ 2) := by
            apply Finset.sum_congr rfl; intro r _; rw [Fin.sum_univ_two]
        _ ≤ ∑ r ∈ Finset.Ico 1 T, ((Real.sqrt (M : ℝ) * stM.c1 r - stL.c1 r) ^ 2 +
              (Real.sqrt (M : ℝ) * stM.c0 r - stL.c0 r) ^ 2 +
              (Real.sqrt (M : ℝ) * stM.ic r - stL.ic r) ^ 2) :=
            Finset.sum_le_sum (fun r _ => by linarith only [sq_nonneg (Real.sqrt (M : ℝ) * stM.c0 r - stL.c0 r)])
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hinc (fun _ _ _ => by positivity)
    have hcub : (T : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) + 4) / 6 ≤ (T : ℝ) ^ 3 / 2 := by
      have hdiff_nn : 0 ≤ (T : ℝ) * (2 * ((T : ℝ) - 1) ^ 2 + (T : ℝ) + 2) / 6 := by positivity
      linarith only [hdiff_nn, show (T : ℝ) ^ 3 / 2 - (T : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) + 4) / 6 =
        (T : ℝ) * (2 * ((T : ℝ) - 1) ^ 2 + (T : ℝ) + 2) / 6 by ring]
    exact le_trans (Real.sqrt_le_sqrt hsub)
      (le_trans hcT (mul_le_mul_of_nonneg_right hcub (by positivity)))
  have hT32_eq : Real.sqrt ((T : ℝ) ^ 3) = (T : ℝ) * Real.sqrt (T : ℝ) := by
    rw [show (T : ℝ) ^ 3 = (T : ℝ) ^ 2 * (T : ℝ) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hT_pos)]
  have hT32_pos : 0 < (T : ℝ) * Real.sqrt (T : ℝ) := by positivity
  have hscore_nn : 0 ≤ v3SmallEpsScore T θ := by
    unfold v3SmallEpsScore; exact div_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
  have hprob_nn : 0 ≤ v3FiniteMCollProb M T θ := by
    unfold v3FiniteMCollProb; exact Finset.sum_nonneg (fun _ _ => by positivity)
  rw [hM_sum, hL_sum, Real.sqrt_mul (by positivity : 0 ≤ (T : ℝ) ^ 3), hT32_eq] at hrev
  have hdiv := div_le_div_of_nonneg_right (le_trans hrev hdiff_le) (le_of_lt hT32_pos)
  have hlhs_eq : |Real.sqrt ((M : ℝ) * v3FiniteMCollProb M T θ) - (T : ℝ) * Real.sqrt (T : ℝ) * Real.sqrt (v3SmallEpsScore T θ)| /
        ((T : ℝ) * Real.sqrt (T : ℝ)) =
      |Real.sqrt ((M : ℝ) * v3FiniteMCollProb M T θ / (T : ℝ) ^ 3) - Real.sqrt (v3SmallEpsScore T θ)| := by
    conv_lhs => arg 2; rw [← abs_of_pos hT32_pos]
    rw [← abs_div, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hT32_pos)]
    congr 2
    rw [← hT32_eq, ← Real.sqrt_div (mul_nonneg (le_of_lt hM_pos) hprob_nn)]
  have hrhs_eq : ((T : ℝ) ^ 3 / 2) * ((T : ℝ) * Real.sqrt (T : ℝ) / (M : ℝ)) / ((T : ℝ) * Real.sqrt (T : ℝ)) =
      (T : ℝ) ^ 3 / (2 * (M : ℝ)) := by
    field_simp [ne_of_gt hT32_pos, ne_of_gt hM_pos]; ring
  rwa [hlhs_eq, hrhs_eq] at hdiv

/-- **MASTER LITERAL `X = Fin (2^n)` SMALL-ε LIFTING LEMMA:**
    Combines `v3FiniteM_explicit_sqrt_err_bound` + `global_v3_small_eps_sqrt_lb` + `v3SmallEps_eq_brickScore`
    into ONE single explicit inequality on literal `X = Fin (2^n)`:
      `(√(brickScore T θ) - T^3 / (2 * 2^n) - 2 * (T - 1) / √(2^n - T)) * √(T^3 / 2^n)`
      `  ≤ √(stdCollisionFindProb (v3Out hN) (execStdBitstringXorQROM n (v3AlgUnitaryGen ...) ... T))`! -/
theorem literal_crypto_hash_sqrt_lb_of_brickScore {T n : Nat} (hT : 2 ≤ T) (hTM : T < 2 ^ n)
    (θ : Nat → Nat → ℝ) :
    let hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    (Real.sqrt (brickScore T θ) - (T : ℝ) ^ 3 / (2 * ((2 ^ n : Nat) : ℝ)) -
        2 * ((T - 1 : Nat) : ℝ) / Real.sqrt (((2 ^ n - T : Nat) : ℝ))) *
      Real.sqrt ((T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ)) ≤
      Real.sqrt (stdCollisionFindProb (v3Out hN)
        (execStdBitstringXorQROM n (v3AlgUnitaryGen T hN n θ (singleSwapEta T))
          (applyAlgUnitary 1 (uniformInitState (v3InitVec T hN n))) T)) := by
  dsimp only
  set hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  set M : Nat := 2 ^ n
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT3M_nn : 0 ≤ (T : ℝ) ^ 3 / (M : ℝ) := by positivity
  have hlin := (abs_le.mp (v3FiniteM_explicit_sqrt_err_bound hT (le_of_lt hTM) θ)).1
  rw [v3SmallEps_eq_brickScore hT θ] at hlin
  have hmul := mul_le_mul_of_nonneg_right hlin (Real.sqrt_nonneg ((T : ℝ) ^ 3 / (M : ℝ)))
  have hprob_nn : 0 ≤ v3FiniteMCollProb M T θ := by
    unfold v3FiniteMCollProb; exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hsqrt_cancel : Real.sqrt ((M : ℝ) * v3FiniteMCollProb M T θ / (T : ℝ) ^ 3) *
        Real.sqrt ((T : ℝ) ^ 3 / (M : ℝ)) = Real.sqrt (v3FiniteMCollProb M T θ) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [ne_of_gt hM_pos, ne_of_gt hT_pos]
  have hglob := global_v3_small_eps_sqrt_lb hT hTM θ (singleSwapEta T) (singleSwapEta_isParityEta (by omega))
  dsimp only at hglob
  rw [v3RunCollProb_singleSwap] at hglob
  have hmul' : (Real.sqrt (brickScore T θ) - (T : ℝ) ^ 3 / (2 * (M : ℝ))) * Real.sqrt ((T : ℝ) ^ 3 / (M : ℝ)) ≤
      Real.sqrt (v3FiniteMCollProb M T θ) := by
    rw [← hsqrt_cancel]
    have h1 : Real.sqrt (brickScore T θ) - (T : ℝ) ^ 3 / (2 * (M : ℝ)) ≤
        Real.sqrt ((M : ℝ) * v3FiniteMCollProb M T θ / (T : ℝ) ^ 3) := by linarith only [hlin]
    exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  have halg : (Real.sqrt (brickScore T θ) - (T : ℝ) ^ 3 / (2 * (M : ℝ)) -
        2 * ((T - 1 : Nat) : ℝ) / Real.sqrt (((M - T : Nat) : ℝ))) * Real.sqrt ((T : ℝ) ^ 3 / (M : ℝ)) =
      (Real.sqrt (brickScore T θ) - (T : ℝ) ^ 3 / (2 * (M : ℝ))) * Real.sqrt ((T : ℝ) ^ 3 / (M : ℝ)) -
      (2 * ((T - 1 : Nat) : ℝ) / Real.sqrt (((M - T : Nat) : ℝ))) * Real.sqrt ((T : ℝ) ^ 3 / (M : ℝ)) := by ring
  linarith only [hmul', hglob, halg]

private lemma prob_ge_of_sqrt_lb {P c T M : ℝ} (hP : 0 ≤ P) (hc : 0 ≤ c) (hT : 0 ≤ T) (hM : 0 < M)
    (h : Real.sqrt c * Real.sqrt (T ^ 3 / M) ≤ Real.sqrt P) :
    c * T ^ 3 / M ≤ P := by
  have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h 2
  rw [mul_pow, Real.sq_sqrt hc, Real.sq_sqrt (by positivity), Real.sq_sqrt hP] at hsq
  linarith only [hsq, show c * (T ^ 3 / M) = c * T ^ 3 / M by ring]

private lemma stdCollisionFindProb_nonneg' {A X : Type*} [Fintype A] [DecidableEq A]
    [Fintype X] [DecidableEq X] {n : Nat} (out : A → X × X) (ψ : GlobalState A X (Fin n → Bool)) :
    0 ≤ stdCollisionFindProb out ψ := by
  unfold stdCollisionFindProb
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> simp [sq_nonneg]))))

/-! ### Part 2: Pillar 1 Headline — Literal `X = Fin (2^n)` Dominance for ALL `R ≥ 10000` with Explicit Closed-Form `n₀(R)`! -/

/-- Explicit closed-form output bit-length threshold `n₀(R) := 3 * Nat.log 2 (2 * R) + 32`
    (only `74` bits at `R = 10000`, since `Nat.log 2 20000 = 14` — zero existential `n₀`, zero domain blowup!). -/
def cryptoHashThreshold (R : Nat) : Nat :=
  3 * Nat.log 2 (2 * R) + 32

/-- **PILLAR 1 HEADLINE THEOREM (LITERAL CRYPTOGRAPHIC HASH `X = Fin (2^n)`, EXPLICIT `n₀(R)`):**
    For EVERY `R ≥ 10000` (`T = 2 * R`) and EVERY output bit-length `n ≥ cryptoHashThreshold R`,
    directly on **LITERAL `X = Fin (2^n)`** (NO Chebyshev, NO domain blowup, NO existential `N`,
    NO existential `n₀`), there exist concrete H-independent unitaries `(U_init, U)` on finite
    ancilla `A = V3Anc (2 * R) (2 ^ n) n`, normalized `v₀`, and readout `out` achieving:
      `(4 / 27) * (2 * R)^3 / 2^n < stdCollisionFindProb out (execStdBitstringXorQROM n U ... (2 * R))`
      AND `(1484 / 10000) * (2 * R)^3 / 2^n ≤ stdCollisionFindProb out (...)`! -/
theorem unconditional_crypto_hash_N_eq_2n_beats_BHT_4_27 (R : Nat) (hR : 10000 ≤ R)
    (n : Nat) (hn : cryptoHashThreshold R ≤ n) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
      (U_init : Matrix (AlgIdx A (Fin (2 ^ n)) (Fin n → Bool)) (AlgIdx A (Fin (2 ^ n)) (Fin n → Bool)) ℂ)
      (U : Nat → Matrix (AlgIdx A (Fin (2 ^ n)) (Fin n → Bool)) (AlgIdx A (Fin (2 ^ n)) (Fin n → Bool)) ℂ)
      (v₀ : AlgIdx A (Fin (2 ^ n)) (Fin n → Bool) → ℂ)
      (out : A → Fin (2 ^ n) × Fin (2 ^ n)),
      U_initᴴ * U_init = 1 ∧
      (∀ t, (U t)ᴴ * U t = 1) ∧
      (∑ p : AlgIdx A (Fin (2 ^ n)) (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1) ∧
      (4 / 27 : ℝ) * ((2 * R : Nat) : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) <
        stdCollisionFindProb out
          (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) (2 * R)) ∧
      (1484 / 10000 : ℝ) * ((2 * R : Nat) : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) ≤
        stdCollisionFindProb out
          (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) (2 * R)) := by
  set T : Nat := 2 * R
  have hT2 : 2 ≤ T := by omega
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  -- From `n ≥ 3 * Nat.log 2 T + 32`, prove `2^29 * T^3 ≤ 2^n`!
  have hT_lt_pow : T < 2 ^ (Nat.log 2 T + 1) := Nat.lt_pow_succ_log_self (by norm_num) T
  have hT3_lt : T ^ 3 < 2 ^ (3 * Nat.log 2 T + 3) := by
    calc T ^ 3 < (2 ^ (Nat.log 2 T + 1)) ^ 3 := Nat.pow_lt_pow_left hT_lt_pow (by norm_num)
      _ = 2 ^ ((Nat.log 2 T + 1) * 3) := (pow_mul 2 _ 3).symm
      _ = 2 ^ (3 * Nat.log 2 T + 3) := by congr 1; omega
  have h2n_ge : 2 ^ 29 * T ^ 3 ≤ 2 ^ n := by
    have hn' : 3 * Nat.log 2 T + 32 ≤ n := hn
    have hpow_le : 2 ^ (3 * Nat.log 2 T + 32) ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by norm_num) hn'
    have hsplit : 2 ^ (3 * Nat.log 2 T + 32) = 2 ^ 29 * 2 ^ (3 * Nat.log 2 T + 3) := by
      rw [← pow_add]; congr 1; omega
    calc 2 ^ 29 * T ^ 3 ≤ 2 ^ 29 * 2 ^ (3 * Nat.log 2 T + 3) := Nat.mul_le_mul_left _ (le_of_lt hT3_lt)
      _ = 2 ^ (3 * Nat.log 2 T + 32) := hsplit.symm
      _ ≤ 2 ^ n := hpow_le
  have hTM : T < 2 ^ n := by
    have : T ≤ T ^ 3 := Nat.le_self_pow (by norm_num) T
    have h29 : 2 ≤ 2 ^ 29 := by norm_num
    nlinarith
  rcases stagCDF_strictly_beats_BHT_4_27 R hR with ⟨θ, _, _, h1486⟩
  rw [v3SmallEps_eq_brickScore hT2 θ] at h1486
  refine ⟨V3Anc T (2 ^ n) n, inferInstance, inferInstance,
    1, v3AlgUnitaryGen T hN n θ (singleSwapEta T), v3InitVec T hN n, v3Out hN,
    by simp, fun t => v3AlgUnitaryGen_unitary T hN n hTM θ (singleSwapEta T) t,
    v3InitVec_norm_sq T hN n, ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  -- Bound the two error terms explicitly!
  have hlin_err : (T : ℝ) ^ 3 / (2 * ((2 ^ n : Nat) : ℝ)) ≤ 1 / 100000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hcast : ((2 ^ 29 : Nat) : ℝ) * (T : ℝ) ^ 3 ≤ ((2 ^ n : Nat) : ℝ) := by
      exact_mod_cast h2n_ge
    have h29 : (100000 : ℝ) ≤ 2 * ((2 ^ 29 : Nat) : ℝ) := by norm_num
    nlinarith [pow_pos hT_pos 3]
  have hsub_ge : 2 ^ 28 * T ^ 2 ≤ 2 ^ n - T := by
    have hT2_le : T ^ 2 ≤ T ^ 3 := by nlinarith
    have hT_le : T ≤ T ^ 3 := by nlinarith
    have : 2 ^ 28 * T ^ 2 + T ≤ 2 ^ 29 * T ^ 3 := by
      have : 2 ^ 28 * T ^ 2 ≤ 2 ^ 28 * T ^ 3 := Nat.mul_le_mul_left _ hT2_le
      omega
    omega
  have hglob_err : 2 * ((T - 1 : Nat) : ℝ) / Real.sqrt (((2 ^ n - T : Nat) : ℝ)) ≤ 1 / 8192 := by
    have hsqrt_ge : (2 ^ 14 : ℝ) * (T : ℝ) ≤ Real.sqrt (((2 ^ n - T : Nat) : ℝ)) := by
      have hsq_le : ((2 ^ 14 : ℝ) * (T : ℝ)) ^ 2 ≤ ((2 ^ n - T : Nat) : ℝ) := by
        have hcast : ((2 ^ 28 * T ^ 2 : Nat) : ℝ) ≤ ((2 ^ n - T : Nat) : ℝ) := by exact_mod_cast hsub_ge
        push_cast at hcast; linarith only [hcast, show ((2 ^ 14 : ℝ) * (T : ℝ)) ^ 2 = (2 : ℝ) ^ 28 * (T : ℝ) ^ 2 by ring]
      calc (2 ^ 14 : ℝ) * (T : ℝ) = Real.sqrt (((2 ^ 14 : ℝ) * (T : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (((2 ^ n - T : Nat) : ℝ)) := Real.sqrt_le_sqrt hsq_le
    have hnum_le : 2 * ((T - 1 : Nat) : ℝ) ≤ 2 * (T : ℝ) := by
      have : ((T - 1 : Nat) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T 1
      linarith
    calc 2 * ((T - 1 : Nat) : ℝ) / Real.sqrt (((2 ^ n - T : Nat) : ℝ))
        ≤ 2 * (T : ℝ) / ((2 ^ 14 : ℝ) * (T : ℝ)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hsqrt_ge
      _ = 1 / 8192 := by field_simp [ne_of_gt hT_pos]; ring
  have hmargin : Real.sqrt (1484 / 10000 : ℝ) + 1 / 100000 + 1 / 8192 ≤ Real.sqrt (1486 / 10000 : ℝ) := by
    have hsq_lt : (Real.sqrt (1484 / 10000 : ℝ) + (1 / 100000 + 1 / 8192)) ^ 2 ≤ 1486 / 10000 := by
      have hs1 : Real.sqrt (1484 / 10000 : ℝ) ^ 2 = 1484 / 10000 := Real.sq_sqrt (by norm_num)
      have hs2 : Real.sqrt (1484 / 10000 : ℝ) ≤ 39 / 100 := by
        calc Real.sqrt (1484 / 10000 : ℝ) ≤ Real.sqrt ((39 / 100 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 39 / 100 := Real.sqrt_sq (by norm_num)
      nlinarith only [hs1, hs2]
    have h1 := Real.sqrt_le_sqrt hsq_lt
    rw [Real.sqrt_sq (by positivity)] at h1
    linarith only [h1]
  have hsqrt_brick : Real.sqrt (1486 / 10000 : ℝ) ≤ Real.sqrt (brickScore T θ) := Real.sqrt_le_sqrt h1486
  have hlb := literal_crypto_hash_sqrt_lb_of_brickScore hT2 hTM θ
  dsimp only at hlb
  have hsqrt_1484 : Real.sqrt (1484 / 10000 : ℝ) * Real.sqrt ((T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ)) ≤
      Real.sqrt (stdCollisionFindProb (v3Out hN)
        (execStdBitstringXorQROM n (v3AlgUnitaryGen T hN n θ (singleSwapEta T))
          (applyAlgUnitary 1 (uniformInitState (v3InitVec T hN n))) T)) := by
    refine le_trans ?_ hlb
    exact mul_le_mul_of_nonneg_right (by linarith only [hmargin, hsqrt_brick, hlin_err, hglob_err]) (Real.sqrt_nonneg _)
  have hge := prob_ge_of_sqrt_lb (stdCollisionFindProb_nonneg' _ _) (by norm_num) (le_of_lt hT_pos) h2n_pos hsqrt_1484
  have hstrict : (4 / 27 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) <
      (1484 / 10000 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) := by
    apply div_lt_div_of_pos_right _ h2n_pos
    exact mul_lt_mul_of_pos_right (by norm_num) (pow_pos hT_pos 3)
  exact ⟨lt_of_lt_of_le hstrict hge, hge⟩

/-! ### Part 3: Pillar 2B — Concrete Pythagorean Rational Witnesses (`T = 8`, `n ≥ 21` & `T = 12`, `n ≥ 32`, `+7.3%` Over BHT!) -/

/-- Exact Pythagorean rational angle `2 * arctan(p / q)`: its cosine and sine are EXACT rationals! -/
noncomputable def pythAngle (q : Nat) (p : ℤ) : ℝ :=
  2 * Real.arctan ((p : ℝ) / (q : ℝ))

private lemma pythAngle_zero (q : Nat) : pythAngle q 0 = 0 := by
  unfold pythAngle; simp

private lemma cos_pythAngle {q : Nat} (hq : 0 < q) (p : ℤ) :
    Real.cos (pythAngle q p) = ((q : ℝ) ^ 2 - (p : ℝ) ^ 2) / ((q : ℝ) ^ 2 + (p : ℝ) ^ 2) := by
  unfold pythAngle
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hden_pos : (0 : ℝ) < 1 + ((p : ℝ) / (q : ℝ)) ^ 2 := by positivity
  rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (le_of_lt hden_pos)]
  have hqp_pos : (0 : ℝ) < (q : ℝ) ^ 2 + (p : ℝ) ^ 2 := by positivity
  field_simp [ne_of_gt hq_pos, ne_of_gt hden_pos, ne_of_gt hqp_pos]
  ring

private lemma sin_pythAngle {q : Nat} (hq : 0 < q) (p : ℤ) :
    Real.sin (pythAngle q p) = (2 * (q : ℝ) * (p : ℝ)) / ((q : ℝ) ^ 2 + (p : ℝ) ^ 2) := by
  unfold pythAngle
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hden_pos : (0 : ℝ) < 1 + ((p : ℝ) / (q : ℝ)) ^ 2 := by positivity
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hmul : ((p : ℝ) / (q : ℝ) / Real.sqrt (1 + ((p : ℝ) / (q : ℝ)) ^ 2)) *
      (1 / Real.sqrt (1 + ((p : ℝ) / (q : ℝ)) ^ 2)) =
      ((p : ℝ) / (q : ℝ)) / (1 + ((p : ℝ) / (q : ℝ)) ^ 2) := by
    rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt (le_of_lt hden_pos)]
  rw [mul_assoc, hmul]
  have hqp_pos : (0 : ℝ) < (q : ℝ) ^ 2 + (p : ℝ) ^ 2 := by positivity
  field_simp [ne_of_gt hq_pos, ne_of_gt hden_pos, ne_of_gt hqp_pos]
  ring

private lemma brickWalk_succ_up {θ : Nat → Nat → ℝ} {t r : Nat}
    (h1 : 1 ≤ r) (h2 : r ≤ t + 1) (h3 : r % 2 = (t + 1) % 2) :
    brickWalk θ (t + 1) r =
      Real.sin (θ (t + 1) r) * brickWalk θ t (r - 1) + Real.cos (θ (t + 1) r) * brickWalk θ t r := by
  conv_lhs => unfold brickWalk
  unfold brickStep
  rw [if_neg (Nat.succ_ne_zero t), if_pos ⟨h1, h2, h3⟩]

private lemma brickWalk_succ_dn {θ : Nat → Nat → ℝ} {t r : Nat}
    (h1 : r < t + 1) (h2 : (r + 1) % 2 = (t + 1) % 2) :
    brickWalk θ (t + 1) r =
      Real.cos (θ (t + 1) (r + 1)) * brickWalk θ t r - Real.sin (θ (t + 1) (r + 1)) * brickWalk θ t (r + 1) := by
  conv_lhs => unfold brickWalk
  unfold brickStep
  rw [if_neg (Nat.succ_ne_zero t), if_neg (by omega), if_pos ⟨h1, h2⟩]

private lemma brickWalk_succ_stay {θ : Nat → Nat → ℝ} {t r : Nat}
    (h1 : ¬(1 ≤ r ∧ r ≤ t + 1 ∧ r % 2 = (t + 1) % 2))
    (h2 : ¬(r < t + 1 ∧ (r + 1) % 2 = (t + 1) % 2)) :
    brickWalk θ (t + 1) r = brickWalk θ t r := by
  conv_lhs => unfold brickWalk
  unfold brickStep
  rw [if_neg (Nat.succ_ne_zero t), if_neg h1, if_neg h2]

/-! #### Witness A: `T = 8`, `q = 16`, ONLY 5 Nonzero Integer Angles → `brickScore = 0.15827 > 158/1000`! -/

/-- Exact 5-parameter integer witness for `T = 8` (`q = 16`). -/
def pthetaT8 (t r : Nat) : ℤ :=
  match t, r with
  | 1, 1 => -16
  | 2, 2 => 13
  | 3, 3 => 12
  | 4, 2 => 2
  | 7, 3 => 2
  | _, _ => 0

noncomputable def thetaT8 (t r : Nat) : ℝ := pythAngle 16 (pthetaT8 t r)

theorem brickScore_thetaT8_ge : (158 / 1000 : ℝ) ≤ brickScore 8 thetaT8 := by
  have h_0_0 : brickWalk thetaT8 0 0 = (1 : ℝ) := by unfold brickWalk; norm_num
  have h_0_1 : brickWalk thetaT8 0 1 = (0 : ℝ) := by unfold brickWalk; norm_num
  have h_0_2 : brickWalk thetaT8 0 2 = (0 : ℝ) := by unfold brickWalk; norm_num
  have h_0_3 : brickWalk thetaT8 0 3 = (0 : ℝ) := by unfold brickWalk; norm_num
  have h_1_0 : brickWalk thetaT8 1 0 = (0 : ℝ) := by
    rw [brickWalk_succ_dn (by omega) (by omega), h_0_0, h_0_1]
    simp only [thetaT8, pthetaT8, cos_pythAngle (by norm_num : 0 < 16), sin_pythAngle (by norm_num : 0 < 16)]; norm_num
  have h_1_1 : brickWalk thetaT8 1 1 = (-1 : ℝ) := by
    rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_0_0, h_0_1]
    simp only [thetaT8, pthetaT8, cos_pythAngle (by norm_num : 0 < 16), sin_pythAngle (by norm_num : 0 < 16)]; norm_num
  have h_1_2 : brickWalk thetaT8 1 2 = (0 : ℝ) := by rw [brickWalk_succ_stay (by omega) (by omega), h_0_2]
  have h_1_3 : brickWalk thetaT8 1 3 = (0 : ℝ) := by rw [brickWalk_succ_stay (by omega) (by omega), h_0_3]
  have h_2_0 : brickWalk thetaT8 2 0 = (0 : ℝ) := by rw [brickWalk_succ_stay (by omega) (by omega), h_1_0]
  have h_2_1 : brickWalk thetaT8 2 1 = (-87 / 425 : ℝ) := by
    rw [brickWalk_succ_dn (by omega) (by omega), h_1_1, h_1_2]
    simp only [thetaT8, pthetaT8, cos_pythAngle (by norm_num : 0 < 16), sin_pythAngle (by norm_num : 0 < 16)]; norm_num
  have h_2_2 : brickWalk thetaT8 2 2 = (-416 / 425 : ℝ) := by
    rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_1_1, h_1_2]
    simp only [thetaT8, pthetaT8, cos_pythAngle (by norm_num : 0 < 16), sin_pythAngle (by norm_num : 0 < 16)]; norm_num
  have h_2_3 : brickWalk thetaT8 2 3 = (0 : ℝ) := by rw [brickWalk_succ_stay (by omega) (by omega), h_1_3]
  have h_3_0 : brickWalk thetaT8 3 0 = (0 : ℝ) := by
    rw [brickWalk_succ_dn (by omega) (by omega), h_2_0]; simp only [thetaT8, pthetaT8, pythAngle_zero, Real.cos_zero, Real.sin_zero]; ring
  have h_3_1 : brickWalk thetaT8 3 1 = (-87 / 425 : ℝ) := by
    rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_2_1]; simp only [thetaT8, pthetaT8, pythAngle_zero, Real.cos_zero, Real.sin_zero]; ring
  have h_3_2 : brickWalk thetaT8 3 2 = (-2912 / 10625 : ℝ) := by
    rw [brickWalk_succ_dn (by omega) (by omega), h_2_2, h_2_3]
    simp only [thetaT8, pthetaT8, cos_pythAngle (by norm_num : 0 < 16), sin_pythAngle (by norm_num : 0 < 16)]; norm_num
  have h_3_3 : brickWalk thetaT8 3 3 = (-9984 / 10625 : ℝ) := by
    rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_2_2, h_2_3]
    simp only [thetaT8, pthetaT8, cos_pythAngle (by norm_num : 0 < 16), sin_pythAngle (by norm_num : 0 < 16)]; norm_num
  have h_4_0 : brickWalk thetaT8 4 0 = (0 : ℝ) := by rw [brickWalk_succ_stay (by omega) (by omega), h_3_0]
  have h_4_1 : brickWalk thetaT8 4 1 = (-90433 / 690625 : ℝ) := by
    rw [brickWalk_succ_dn (by omega) (by omega), h_3_1, h_3_2]
    simp only [thetaT8, pthetaT8, cos_pythAngle (by norm_num : 0 < 16), sin_pythAngle (by norm_num : 0 < 16)]; norm_num
  have h_4_2 : brickWalk thetaT8 4 2 = (-218256 / 690625 : ℝ) := by
    rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_3_1, h_3_2]
    simp only [thetaT8, pthetaT8, cos_pythAngle (by norm_num : 0 < 16), sin_pythAngle (by norm_num : 0 < 16)]; norm_num
  have h_4_3 : brickWalk thetaT8 4 3 = (-9984 / 10625 : ℝ) := by
    rw [brickWalk_succ_dn (by omega) (by omega), h_3_3]; simp only [thetaT8, pthetaT8, pythAngle_zero, Real.cos_zero, Real.sin_zero]; ring
  have h_5_0 : brickWalk thetaT8 5 0 = (0 : ℝ) := by
    rw [brickWalk_succ_dn (by omega) (by omega), h_4_0]; simp only [thetaT8, pthetaT8, pythAngle_zero, Real.cos_zero, Real.sin_zero]; ring
  have h_5_1 : brickWalk thetaT8 5 1 = (-90433 / 690625 : ℝ) := by
    rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_4_1]; simp only [thetaT8, pthetaT8, pythAngle_zero, Real.cos_zero, Real.sin_zero]; ring
  have h_5_2 : brickWalk thetaT8 5 2 = (-218256 / 690625 : ℝ) := by
    rw [brickWalk_succ_dn (by omega) (by omega), h_4_2]; simp only [thetaT8, pthetaT8, pythAngle_zero, Real.cos_zero, Real.sin_zero]; ring
  have h_5_3 : brickWalk thetaT8 5 3 = (-9984 / 10625 : ℝ) := by
    rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_4_3]; simp only [thetaT8, pthetaT8, pythAngle_zero, Real.cos_zero, Real.sin_zero]; ring
  have h_6_0 : brickWalk thetaT8 6 0 = (0 : ℝ) := by rw [brickWalk_succ_stay (by omega) (by omega), h_5_0]
  have h_6_1 : brickWalk thetaT8 6 1 = (-90433 / 690625 : ℝ) := by
    rw [brickWalk_succ_dn (by omega) (by omega), h_5_1]; simp only [thetaT8, pthetaT8, pythAngle_zero, Real.cos_zero, Real.sin_zero]; ring
  have h_6_2 : brickWalk thetaT8 6 2 = (-218256 / 690625 : ℝ) := by
    rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_5_2]; simp only [thetaT8, pthetaT8, pythAngle_zero, Real.cos_zero, Real.sin_zero]; ring
  have h_6_3 : brickWalk thetaT8 6 3 = (-9984 / 10625 : ℝ) := by
    rw [brickWalk_succ_dn (by omega) (by omega), h_5_3]; simp only [thetaT8, pthetaT8, pythAngle_zero, Real.cos_zero, Real.sin_zero]; ring
  have h_7_1 : brickWalk thetaT8 7 1 = (-90433 / 690625 : ℝ) := by
    rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_6_1]; simp only [thetaT8, pthetaT8, pythAngle_zero, Real.cos_zero, Real.sin_zero]; ring
  have h_7_3 : brickWalk thetaT8 7 3 = (-44376576 / 44890625 : ℝ) := by
    rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_6_2, h_6_3]
    simp only [thetaT8, pthetaT8, cos_pythAngle (by norm_num : 0 < 16), sin_pythAngle (by norm_num : 0 < 16)]; norm_num
  -- Lower bound `brickScore 8 thetaT8` by summing over `r ∈ {1, 2, 3} ⊆ Ico 1 8`!
  unfold brickScore
  have hsub : ({1, 2, 3} : Finset Nat) ⊆ Finset.Ico 1 8 := by decide
  have hge : ∑ r ∈ ({1, 2, 3} : Finset Nat),
      (r : ℝ) * (∑ t ∈ Finset.Ico r (if r % 2 = 8 % 2 then 8 - 1 else 8), brickWalk thetaT8 t r) ^ 2 ≤
      ∑ r ∈ (Finset.Ico 1 8 : Finset Nat),
      (r : ℝ) * (∑ t ∈ Finset.Ico r (if r % 2 = 8 % 2 then 8 - 1 else 8), brickWalk thetaT8 t r) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hS1 : ∑ t ∈ Finset.Ico 1 8, brickWalk thetaT8 t 1 = (-1335107 / 690625 : ℝ) := by
    iterate 7 rw [Finset.sum_Ico_succ_top (by omega)]
    rw [Finset.Ico_self, Finset.sum_empty, zero_add, h_1_1, h_2_1, h_3_1, h_4_1, h_5_1, h_6_1, h_7_1]; norm_num
  have hS2 : ∑ t ∈ Finset.Ico 2 7, brickWalk thetaT8 t 2 = (-1520048 / 690625 : ℝ) := by
    iterate 5 rw [Finset.sum_Ico_succ_top (by omega)]
    rw [Finset.Ico_self, Finset.sum_empty, zero_add, h_2_2, h_3_2, h_4_2, h_5_2, h_6_2]; norm_num
  have hS3 : ∑ t ∈ Finset.Ico 3 8, brickWalk thetaT8 t 3 = (-213106176 / 44890625 : ℝ) := by
    iterate 5 rw [Finset.sum_Ico_succ_top (by omega)]
    rw [Finset.Ico_self, Finset.sum_empty, zero_add, h_3_3, h_4_3, h_5_3, h_6_3, h_7_3]; norm_num
  have h3val : ∑ r ∈ ({1, 2, 3} : Finset Nat),
      (r : ℝ) * (∑ t ∈ Finset.Ico r (if r % 2 = 8 % 2 then 8 - 1 else 8), brickWalk thetaT8 t r) ^ 2 =
      1 * (-1335107 / 690625 : ℝ) ^ 2 + 2 * (-1520048 / 690625 : ℝ) ^ 2 + 3 * (-213106176 / 44890625 : ℝ) ^ 2 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    change ((1 : Nat) : ℝ) * (∑ t ∈ Finset.Ico 1 8, brickWalk thetaT8 t 1) ^ 2 +
      (((2 : Nat) : ℝ) * (∑ t ∈ Finset.Ico 2 7, brickWalk thetaT8 t 2) ^ 2 +
      ((3 : Nat) : ℝ) * (∑ t ∈ Finset.Ico 3 8, brickWalk thetaT8 t 3) ^ 2) = _
    rw [hS1, hS2, hS3]; push_cast; ring
  have hnum : (158 / 1000 : ℝ) * (8 : ℝ) ^ 3 ≤
      1 * (-1335107 / 690625 : ℝ) ^ 2 + 2 * (-1520048 / 690625 : ℝ) ^ 2 + 3 * (-213106176 / 44890625 : ℝ) ^ 2 := by
    norm_num
  rw [Nat.cast_ofNat, le_div_iff₀ (by norm_num : (0 : ℝ) < (8 : ℝ) ^ 3)]
  linarith only [hge, h3val, hnum]

/-- **PILLAR 2B CONCRETE `T = 8`-QUERY THEOREM ON LITERAL `X = Fin (2^n)` (`n ≥ 21`):**
    Only `T = 8` queries and 5 integer angles (`q = 16`), directly on literal `X = Fin (2^n)` for
    EVERY `n ≥ 21` (`2^21 ≈ 2M`!), achieving `≥ (15 / 100) * 8^3 / 2^n > (4 / 27) * 8^3 / 2^n`! -/
theorem unconditional_crypto_hash_T8_beats_4_27 (n : Nat) (hn : 21 ≤ n) :
    let hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    let U := v3AlgUnitaryGen 8 hN n thetaT8 (singleSwapEta 8)
    let v₀ := v3InitVec 8 hN n
    (∀ t, (U t)ᴴ * U t = 1) ∧
    (∑ p : AlgIdx (V3Anc 8 (2 ^ n) n) (Fin (2 ^ n)) (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1) ∧
    (4 / 27 : ℝ) * (8 : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) <
      stdCollisionFindProb (v3Out hN)
        (execStdBitstringXorQROM n U (applyAlgUnitary 1 (uniformInitState v₀)) 8) ∧
    (15 / 100 : ℝ) * (8 : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) ≤
      stdCollisionFindProb (v3Out hN)
        (execStdBitstringXorQROM n U (applyAlgUnitary 1 (uniformInitState v₀)) 8) := by
  dsimp only
  set hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2n_ge : 2 ^ 21 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hTM : 8 < 2 ^ n := by omega
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  refine ⟨fun t => v3AlgUnitaryGen_unitary 8 hN n hTM thetaT8 (singleSwapEta 8) t,
    v3InitVec_norm_sq 8 hN n, ?_⟩
  have hlb := literal_crypto_hash_sqrt_lb_of_brickScore (T := 8) (n := n) (by norm_num) hTM thetaT8
  dsimp only at hlb
  have hlin_err : (8 : ℝ) ^ 3 / (2 * ((2 ^ n : Nat) : ℝ)) ≤ 1 / 8000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hcast : ((2 ^ 21 : Nat) : ℝ) ≤ ((2 ^ n : Nat) : ℝ) := by exact_mod_cast h2n_ge
    norm_num at hcast ⊢; linarith
  have hglob_err : 2 * ((8 - 1 : Nat) : ℝ) / Real.sqrt (((2 ^ n - 8 : Nat) : ℝ)) ≤ 14 / 1448 := by
    have hsqrt_ge : (1448 : ℝ) ≤ Real.sqrt (((2 ^ n - 8 : Nat) : ℝ)) := by
      have hsq : (1448 : ℝ) ^ 2 ≤ ((2 ^ n - 8 : Nat) : ℝ) := by
        have hnat : 1448 ^ 2 ≤ 2 ^ n - 8 := by omega
        have hcast : ((1448 ^ 2 : Nat) : ℝ) ≤ ((2 ^ n - 8 : Nat) : ℝ) := by exact_mod_cast hnat
        norm_num at hcast ⊢; linarith
      calc (1448 : ℝ) = Real.sqrt ((1448 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (((2 ^ n - 8 : Nat) : ℝ)) := Real.sqrt_le_sqrt hsq
    calc 2 * ((8 - 1 : Nat) : ℝ) / Real.sqrt (((2 ^ n - 8 : Nat) : ℝ))
        = 14 / Real.sqrt (((2 ^ n - 8 : Nat) : ℝ)) := by norm_num
      _ ≤ 14 / 1448 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt_ge
  have hmargin : Real.sqrt (15 / 100 : ℝ) + 1 / 8000 + 14 / 1448 ≤ Real.sqrt (158 / 1000 : ℝ) := by
    have hsq_lt : (Real.sqrt (15 / 100 : ℝ) + (1 / 8000 + 14 / 1448)) ^ 2 ≤ 158 / 1000 := by
      have hs1 : Real.sqrt (15 / 100 : ℝ) ^ 2 = 15 / 100 := Real.sq_sqrt (by norm_num)
      have hs2 : Real.sqrt (15 / 100 : ℝ) ≤ 388 / 1000 := by
        calc Real.sqrt (15 / 100 : ℝ) ≤ Real.sqrt ((388 / 1000 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 388 / 1000 := Real.sqrt_sq (by norm_num)
      nlinarith only [hs1, hs2]
    have h1 := Real.sqrt_le_sqrt hsq_lt
    rw [Real.sqrt_sq (by positivity)] at h1
    linarith only [h1]
  have hsqrt_brick : Real.sqrt (158 / 1000 : ℝ) ≤ Real.sqrt (brickScore 8 thetaT8) :=
    Real.sqrt_le_sqrt brickScore_thetaT8_ge
  have hsqrt_15 : Real.sqrt (15 / 100 : ℝ) * Real.sqrt ((8 : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ)) ≤
      Real.sqrt (stdCollisionFindProb (v3Out hN)
        (execStdBitstringXorQROM n (v3AlgUnitaryGen 8 hN n thetaT8 (singleSwapEta 8))
          (applyAlgUnitary 1 (uniformInitState (v3InitVec 8 hN n))) 8)) := by
    refine le_trans ?_ hlb
    exact mul_le_mul_of_nonneg_right (by linarith only [hmargin, hsqrt_brick, hlin_err, hglob_err]) (Real.sqrt_nonneg _)
  have hge := prob_ge_of_sqrt_lb (stdCollisionFindProb_nonneg' _ _) (by norm_num) (by norm_num) h2n_pos hsqrt_15
  have hstrict : (4 / 27 : ℝ) * (8 : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) <
      (15 / 100 : ℝ) * (8 : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) := by
    apply div_lt_div_of_pos_right _ h2n_pos; norm_num
  exact ⟨lt_of_lt_of_le hstrict hge, hge⟩

/-! #### Witness B: `T = 12`, `q = 16`, ONLY 12 Nonzero Integer Angles → `brickScore = 0.15936 > 1593/10000` (`+7.3%` Over BHT!) -/

/-- Exact 12-parameter integer witness for `T = 12` (`q = 16`). -/
def pthetaT12 (t r : Nat) : ℤ :=
  if t = 1 ∧ r = 1 then -16
  else if t = 2 ∧ r = 2 then -14
  else if t = 3 ∧ r = 3 then -13
  else if t = 4 ∧ r = 2 then -2
  else if t = 4 ∧ r = 4 then 10
  else if t = 5 ∧ r = 3 then -2
  else if t = 5 ∧ r = 5 then -12
  else if t = 6 ∧ r = 2 then -1
  else if t = 6 ∧ r = 4 then 2
  else if t = 7 ∧ r = 5 then -1
  else if t = 11 ∧ r = 3 then -3
  else if t = 11 ∧ r = 5 then -3
  else 0

noncomputable def thetaT12 (t r : Nat) : ℝ := pythAngle 16 (pthetaT12 t r)

private lemma thetaT12_zero {t r : Nat} (h : pthetaT12 t r = 0) : thetaT12 t r = 0 := by
  unfold thetaT12; rw [h, pythAngle_zero]

private lemma thetaT12_val {t r : Nat} {p : ℤ} (h : pthetaT12 t r = p) :
    Real.cos (thetaT12 t r) = (256 - (p : ℝ) ^ 2) / (256 + (p : ℝ) ^ 2) ∧
    Real.sin (thetaT12 t r) = (32 * (p : ℝ)) / (256 + (p : ℝ) ^ 2) := by
  unfold thetaT12; rw [h, cos_pythAngle (by norm_num), sin_pythAngle (by norm_num)]
  constructor <;> norm_num

theorem brickScore_thetaT12_ge : (1593 / 10000 : ℝ) ≤ brickScore 12 thetaT12 := by
  have h_0_0 : brickWalk thetaT12 0 0 = (1 : ℝ) := by unfold brickWalk; norm_num
  have h_0_1 : brickWalk thetaT12 0 1 = (0 : ℝ) := by unfold brickWalk; norm_num
  have h_0_2 : brickWalk thetaT12 0 2 = (0 : ℝ) := by unfold brickWalk; norm_num
  have h_0_3 : brickWalk thetaT12 0 3 = (0 : ℝ) := by unfold brickWalk; norm_num
  have h_0_4 : brickWalk thetaT12 0 4 = (0 : ℝ) := by unfold brickWalk; norm_num
  have h_0_5 : brickWalk thetaT12 0 5 = (0 : ℝ) := by unfold brickWalk; norm_num
  have hc11 := thetaT12_val (t := 1) (r := 1) (p := -16) (by decide)
  have hc22 := thetaT12_val (t := 2) (r := 2) (p := -14) (by decide)
  have hc33 := thetaT12_val (t := 3) (r := 3) (p := -13) (by decide)
  have hc42 := thetaT12_val (t := 4) (r := 2) (p := -2) (by decide)
  have hc44 := thetaT12_val (t := 4) (r := 4) (p := 10) (by decide)
  have hc53 := thetaT12_val (t := 5) (r := 3) (p := -2) (by decide)
  have hc55 := thetaT12_val (t := 5) (r := 5) (p := -12) (by decide)
  have hc62 := thetaT12_val (t := 6) (r := 2) (p := -1) (by decide)
  have hc64 := thetaT12_val (t := 6) (r := 4) (p := 2) (by decide)
  have hc75 := thetaT12_val (t := 7) (r := 5) (p := -1) (by decide)
  have hc113 := thetaT12_val (t := 11) (r := 3) (p := -3) (by decide)
  have hc115 := thetaT12_val (t := 11) (r := 5) (p := -3) (by decide)
  have h_1_0 : brickWalk thetaT12 1 0 = (0 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_0_0, h_0_1, hc11.1, hc11.2]; norm_num
  have h_1_1 : brickWalk thetaT12 1 1 = (-1 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_0_0, h_0_1, hc11.1, hc11.2]; norm_num
  have h_1_2 : brickWalk thetaT12 1 2 = (0 : ℝ) := by rw [brickWalk_succ_stay (by omega) (by omega), h_0_2]
  have h_1_3 : brickWalk thetaT12 1 3 = (0 : ℝ) := by rw [brickWalk_succ_stay (by omega) (by omega), h_0_3]
  have h_1_4 : brickWalk thetaT12 1 4 = (0 : ℝ) := by rw [brickWalk_succ_stay (by omega) (by omega), h_0_4]
  have h_1_5 : brickWalk thetaT12 1 5 = (0 : ℝ) := by rw [brickWalk_succ_stay (by omega) (by omega), h_0_5]
  have h_2_0 : brickWalk thetaT12 2 0 = (0 : ℝ) := by rw [brickWalk_succ_stay (by omega) (by omega), h_1_0]
  have h_2_1 : brickWalk thetaT12 2 1 = (-15 / 113 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_1_1, h_1_2, hc22.1, hc22.2]; norm_num
  have h_2_2 : brickWalk thetaT12 2 2 = (112 / 113 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_1_1, h_1_2, hc22.1, hc22.2]; norm_num
  have h_2_3 : brickWalk thetaT12 2 3 = (0 : ℝ) := by rw [brickWalk_succ_stay (by omega) (by omega), h_1_3]
  have h_2_4 : brickWalk thetaT12 2 4 = (0 : ℝ) := by rw [brickWalk_succ_stay (by omega) (by omega), h_1_4]
  have h_2_5 : brickWalk thetaT12 2 5 = (0 : ℝ) := by rw [brickWalk_succ_stay (by omega) (by omega), h_1_5]
  have h_3_0 : brickWalk thetaT12 3 0 = (0 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_2_0, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_3_1 : brickWalk thetaT12 3 1 = (-15 / 113 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_2_1, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_3_2 : brickWalk thetaT12 3 2 = (9744 / 48025 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_2_2, h_2_3, hc33.1, hc33.2]; norm_num
  have h_3_3 : brickWalk thetaT12 3 3 = (-46592 / 48025 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_2_2, h_2_3, hc33.1, hc33.2]; norm_num
  have h_3_4 : brickWalk thetaT12 3 4 = (0 : ℝ) := by rw [brickWalk_succ_stay (by omega) (by omega), h_2_4]
  have h_3_5 : brickWalk thetaT12 3 5 = (0 : ℝ) := by rw [brickWalk_succ_stay (by omega) (by omega), h_2_5]
  have h_4_0 : brickWalk thetaT12 4 0 = (0 : ℝ) := by rw [brickWalk_succ_stay (by omega) (by omega), h_3_0]
  have h_4_1 : brickWalk thetaT12 4 1 = (-245721 / 3121625 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_3_1, h_3_2, hc42.1, hc42.2]; norm_num
  have h_4_2 : brickWalk thetaT12 4 2 = (715872 / 3121625 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_3_1, h_3_2, hc42.1, hc42.2]; norm_num
  have h_4_3 : brickWalk thetaT12 4 3 = (-1817088 / 4274225 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_3_3, h_3_4, hc44.1, hc44.2]; norm_num
  have h_4_4 : brickWalk thetaT12 4 4 = (-745472 / 854845 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_3_3, h_3_4, hc44.1, hc44.2]; norm_num
  have h_4_5 : brickWalk thetaT12 4 5 = (0 : ℝ) := by rw [brickWalk_succ_stay (by omega) (by omega), h_3_5]
  have h_5_0 : brickWalk thetaT12 5 0 = (0 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_4_0, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_5_1 : brickWalk thetaT12 5 1 = (-245721 / 3121625 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_4_1, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_5_2 : brickWalk thetaT12 5 2 = (2124122784 / 18058600625 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_4_2, h_4_3, hc53.1, hc53.2]; norm_num
  have h_5_3 : brickWalk thetaT12 5 3 = (-8460377088 / 18058600625 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_4_2, h_4_3, hc53.1, hc53.2]; norm_num
  have h_5_4 : brickWalk thetaT12 5 4 = (-5218304 / 21371125 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_4_4, h_4_5, hc55.1, hc55.2]; norm_num
  have h_5_5 : brickWalk thetaT12 5 5 = (17891328 / 21371125 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_4_4, h_4_5, hc55.1, hc55.2]; norm_num
  have h_6_0 : brickWalk thetaT12 6 0 = (0 : ℝ) := by rw [brickWalk_succ_stay (by omega) (by omega), h_5_0]
  have h_6_1 : brickWalk thetaT12 6 1 = (-294509547087 / 4641060360625 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_5_1, h_5_2, hc62.1, hc62.2]; norm_num
  have h_6_2 : brickWalk thetaT12 6 2 = (117427836288 / 928212072125 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_5_1, h_5_2, hc62.1, hc62.2]; norm_num
  have h_6_3 : brickWalk thetaT12 6 3 = (-462452286464 / 1173809040625 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_5_3, h_5_4, hc64.1, hc64.2]; norm_num
  have h_6_4 : brickWalk thetaT12 6 4 = (-24303673344 / 69047590625 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_5_3, h_5_4, hc64.1, hc64.2]; norm_num
  have h_6_5 : brickWalk thetaT12 6 5 = (17891328 / 21371125 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_5_5, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_7_0 : brickWalk thetaT12 7 0 = (0 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_6_0, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_7_1 : brickWalk thetaT12 7 1 = (-294509547087 / 4641060360625 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_6_1, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_7_2 : brickWalk thetaT12 7 2 = (117427836288 / 928212072125 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_6_2, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_7_3 : brickWalk thetaT12 7 3 = (-462452286464 / 1173809040625 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_6_3, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_7_4 : brickWalk thetaT12 7 4 = (-14782125170688 / 60333784688125 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_6_4, h_6_5, hc75.1, hc75.2]; norm_num
  have h_7_5 : brickWalk thetaT12 7 5 = (15517935403008 / 17745230790625 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_6_4, h_6_5, hc75.1, hc75.2]; norm_num
  have h_8_1 : brickWalk thetaT12 8 1 = (-294509547087 / 4641060360625 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_7_1, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_8_2 : brickWalk thetaT12 8 2 = (117427836288 / 928212072125 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_7_2, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_8_3 : brickWalk thetaT12 8 3 = (-462452286464 / 1173809040625 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_7_3, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_8_4 : brickWalk thetaT12 8 4 = (-14782125170688 / 60333784688125 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_7_4, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_8_5 : brickWalk thetaT12 8 5 = (15517935403008 / 17745230790625 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_7_5, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_9_1 : brickWalk thetaT12 9 1 = (-294509547087 / 4641060360625 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_8_1, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_9_2 : brickWalk thetaT12 9 2 = (117427836288 / 928212072125 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_8_2, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_9_3 : brickWalk thetaT12 9 3 = (-462452286464 / 1173809040625 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_8_3, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_9_4 : brickWalk thetaT12 9 4 = (-14782125170688 / 60333784688125 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_8_4, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_9_5 : brickWalk thetaT12 9 5 = (15517935403008 / 17745230790625 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_8_5, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_10_1 : brickWalk thetaT12 10 1 = (-294509547087 / 4641060360625 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_9_1, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_10_2 : brickWalk thetaT12 10 2 = (117427836288 / 928212072125 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_9_2, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_10_3 : brickWalk thetaT12 10 3 = (-462452286464 / 1173809040625 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_9_3, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_10_4 : brickWalk thetaT12 10 4 = (-14782125170688 / 60333784688125 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_9_4, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_10_5 : brickWalk thetaT12 10 5 = (15517935403008 / 17745230790625 : ℝ) := by rw [brickWalk_succ_dn (by omega) (by omega), h_9_5, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_11_1 : brickWalk thetaT12 11 1 = (-294509547087 / 4641060360625 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_10_1, thetaT12_zero (by decide), Real.cos_zero, Real.sin_zero]; ring
  have h_11_3 : brickWalk thetaT12 11 3 = (-2539981321894912 / 6149404977828125 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_10_2, h_10_3, hc113.1, hc113.2]; norm_num
  have h_11_5 : brickWalk thetaT12 11 5 = (72255230839160832 / 79942264711765625 : ℝ) := by rw [brickWalk_succ_up (by omega) (by omega) (by omega), h_10_4, h_10_5, hc115.1, hc115.2]; norm_num
  -- Lower bound `brickScore 12 thetaT12` by summing over `r ∈ {1, 2, 3, 4, 5} ⊆ Ico 1 12`!
  unfold brickScore
  have hsub : ({1, 2, 3, 4, 5} : Finset Nat) ⊆ Finset.Ico 1 12 := by decide
  have hge : ∑ r ∈ ({1, 2, 3, 4, 5} : Finset Nat),
      (r : ℝ) * (∑ t ∈ Finset.Ico r (if r % 2 = 12 % 2 then 12 - 1 else 12), brickWalk thetaT12 t r) ^ 2 ≤
      ∑ r ∈ (Finset.Ico 1 12 : Finset Nat),
      (r : ℝ) * (∑ t ∈ Finset.Ico r (if r % 2 = 12 % 2 then 12 - 1 else 12), brickWalk thetaT12 t r) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hS1 : ∑ t ∈ Finset.Ico 1 12, brickWalk thetaT12 t 1 = (-8370906498187 / 4641060360625 : ℝ) := by
    iterate 11 rw [Finset.sum_Ico_succ_top (by omega)]
    rw [Finset.Ico_self, Finset.sum_empty, zero_add,
      h_1_1, h_2_1, h_3_1, h_4_1, h_5_1, h_6_1, h_7_1, h_8_1, h_9_1, h_10_1, h_11_1]; norm_num
  have hS2 : ∑ t ∈ Finset.Ico 2 11, brickWalk thetaT12 t 2 = (10087548422528 / 4641060360625 : ℝ) := by
    iterate 9 rw [Finset.sum_Ico_succ_top (by omega)]
    rw [Finset.Ico_self, Finset.sum_empty, zero_add,
      h_2_2, h_3_2, h_4_2, h_5_2, h_6_2, h_7_2, h_8_2, h_9_2, h_10_2]; norm_num
  have hS3 : ∑ t ∈ Finset.Ico 3 12, brickWalk thetaT12 t 3 = (-339491434955693056 / 79942264711765625 : ℝ) := by
    iterate 9 rw [Finset.sum_Ico_succ_top (by omega)]
    rw [Finset.Ico_self, Finset.sum_empty, zero_add,
      h_3_3, h_4_3, h_5_3, h_6_3, h_7_3, h_8_3, h_9_3, h_10_3, h_11_3]; norm_num
  have hS4 : ∑ t ∈ Finset.Ico 4 11, brickWalk thetaT12 t 4 = (-738557340164096 / 301668923440625 : ℝ) := by
    iterate 7 rw [Finset.sum_Ico_succ_top (by omega)]
    rw [Finset.Ico_self, Finset.sum_empty, zero_add,
      h_4_4, h_5_4, h_6_4, h_7_4, h_8_4, h_9_4, h_10_4]; norm_num
  have hS5 : ∑ t ∈ Finset.Ico 5 12, brickWalk thetaT12 t 5 = (485739431745748992 / 79942264711765625 : ℝ) := by
    iterate 7 rw [Finset.sum_Ico_succ_top (by omega)]
    rw [Finset.Ico_self, Finset.sum_empty, zero_add,
      h_5_5, h_6_5, h_7_5, h_8_5, h_9_5, h_10_5, h_11_5]; norm_num
  have h5val : ∑ r ∈ ({1, 2, 3, 4, 5} : Finset Nat),
      (r : ℝ) * (∑ t ∈ Finset.Ico r (if r % 2 = 12 % 2 then 12 - 1 else 12), brickWalk thetaT12 t r) ^ 2 =
      1 * (-8370906498187 / 4641060360625 : ℝ) ^ 2 +
      2 * (10087548422528 / 4641060360625 : ℝ) ^ 2 +
      3 * (-339491434955693056 / 79942264711765625 : ℝ) ^ 2 +
      4 * (-738557340164096 / 301668923440625 : ℝ) ^ 2 +
      5 * (485739431745748992 / 79942264711765625 : ℝ) ^ 2 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
    change ((1 : Nat) : ℝ) * (∑ t ∈ Finset.Ico 1 12, brickWalk thetaT12 t 1) ^ 2 +
      (((2 : Nat) : ℝ) * (∑ t ∈ Finset.Ico 2 11, brickWalk thetaT12 t 2) ^ 2 +
      (((3 : Nat) : ℝ) * (∑ t ∈ Finset.Ico 3 12, brickWalk thetaT12 t 3) ^ 2 +
      (((4 : Nat) : ℝ) * (∑ t ∈ Finset.Ico 4 11, brickWalk thetaT12 t 4) ^ 2 +
      ((5 : Nat) : ℝ) * (∑ t ∈ Finset.Ico 5 12, brickWalk thetaT12 t 5) ^ 2))) = _
    rw [hS1, hS2, hS3, hS4, hS5]; push_cast; ring
  have hsq1 : (18036 / 10000 : ℝ) ^ 2 ≤ (-8370906498187 / 4641060360625 : ℝ) ^ 2 := by
    have h1 : (-8370906498187 / 4641060360625 : ℝ) ≤ -(18036 / 10000 : ℝ) := by norm_num
    nlinarith only [h1]
  have hsq2 : (21735 / 10000 : ℝ) ^ 2 ≤ (10087548422528 / 4641060360625 : ℝ) ^ 2 := by
    have h2 : (21735 / 10000 : ℝ) ≤ (10087548422528 / 4641060360625 : ℝ) := by norm_num
    nlinarith only [h2]
  have hsq3 : (42467 / 10000 : ℝ) ^ 2 ≤ (-339491434955693056 / 79942264711765625 : ℝ) ^ 2 := by
    have h3 : (-339491434955693056 / 79942264711765625 : ℝ) ≤ -(42467 / 10000 : ℝ) := by norm_num
    nlinarith only [h3]
  have hsq4 : (24482 / 10000 : ℝ) ^ 2 ≤ (-738557340164096 / 301668923440625 : ℝ) ^ 2 := by
    have h4 : (-738557340164096 / 301668923440625 : ℝ) ≤ -(24482 / 10000 : ℝ) := by norm_num
    nlinarith only [h4]
  have hsq5 : (60761 / 10000 : ℝ) ^ 2 ≤ (485739431745748992 / 79942264711765625 : ℝ) ^ 2 := by
    have h5 : (60761 / 10000 : ℝ) ≤ (485739431745748992 / 79942264711765625 : ℝ) := by norm_num
    nlinarith only [h5]
  have hnum : (1593 / 10000 : ℝ) * (12 : ℝ) ^ 3 ≤
      1 * (18036 / 10000 : ℝ) ^ 2 + 2 * (21735 / 10000 : ℝ) ^ 2 +
      3 * (42467 / 10000 : ℝ) ^ 2 + 4 * (24482 / 10000 : ℝ) ^ 2 + 5 * (60761 / 10000 : ℝ) ^ 2 := by
    norm_num
  rw [Nat.cast_ofNat, le_div_iff₀ (by norm_num : (0 : ℝ) < (12 : ℝ) ^ 3)]
  linarith only [hge, h5val, hsq1, hsq2, hsq3, hsq4, hsq5, hnum]

/-- **PILLAR 2B HEADLINE `T = 12`-QUERY `+7.3%` OVER BHT ON LITERAL `X = Fin (2^n)` (`n ≥ 32`):**
    Only `T = 12` queries and 12 integer angles (`q = 16`), directly on literal `X = Fin (2^n)` for
    EVERY `n ≥ 32`, achieving **`≥ (159 / 1000) * 12^3 / 2^n > (4 / 27) * 12^3 / 2^n`**
    (`+7.3%` above Brassard–Høyer–Tapp's `4/27`, a 43× wider separation than Round 14's `1484/10000`!)! -/
theorem unconditional_crypto_hash_T12_beats_4_27_by_7pct (n : Nat) (hn : 32 ≤ n) :
    let hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    let U := v3AlgUnitaryGen 12 hN n thetaT12 (singleSwapEta 12)
    let v₀ := v3InitVec 12 hN n
    (∀ t, (U t)ᴴ * U t = 1) ∧
    (∑ p : AlgIdx (V3Anc 12 (2 ^ n) n) (Fin (2 ^ n)) (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1) ∧
    (4 / 27 : ℝ) * (12 : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) <
      stdCollisionFindProb (v3Out hN)
        (execStdBitstringXorQROM n U (applyAlgUnitary 1 (uniformInitState v₀)) 12) ∧
    (159 / 1000 : ℝ) * (12 : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) ≤
      stdCollisionFindProb (v3Out hN)
        (execStdBitstringXorQROM n U (applyAlgUnitary 1 (uniformInitState v₀)) 12) := by
  dsimp only
  set hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2n_ge : 2 ^ 32 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hTM : 12 < 2 ^ n := by omega
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  refine ⟨fun t => v3AlgUnitaryGen_unitary 12 hN n hTM thetaT12 (singleSwapEta 12) t,
    v3InitVec_norm_sq 12 hN n, ?_⟩
  have hlb := literal_crypto_hash_sqrt_lb_of_brickScore (T := 12) (n := n) (by norm_num) hTM thetaT12
  dsimp only at hlb
  have hlin_err : (12 : ℝ) ^ 3 / (2 * ((2 ^ n : Nat) : ℝ)) ≤ 1 / 1000000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hcast : ((2 ^ 32 : Nat) : ℝ) ≤ ((2 ^ n : Nat) : ℝ) := by exact_mod_cast h2n_ge
    norm_num at hcast ⊢; linarith
  have hglob_err : 2 * ((12 - 1 : Nat) : ℝ) / Real.sqrt (((2 ^ n - 12 : Nat) : ℝ)) ≤ 22 / 65535 := by
    have hsqrt_ge : (65535 : ℝ) ≤ Real.sqrt (((2 ^ n - 12 : Nat) : ℝ)) := by
      have hsq : (65535 : ℝ) ^ 2 ≤ ((2 ^ n - 12 : Nat) : ℝ) := by
        have hnat : 65535 ^ 2 ≤ 2 ^ n - 12 := by omega
        have hcast : ((65535 ^ 2 : Nat) : ℝ) ≤ ((2 ^ n - 12 : Nat) : ℝ) := by exact_mod_cast hnat
        norm_num at hcast ⊢; linarith
      calc (65535 : ℝ) = Real.sqrt ((65535 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (((2 ^ n - 12 : Nat) : ℝ)) := Real.sqrt_le_sqrt hsq
    calc 2 * ((12 - 1 : Nat) : ℝ) / Real.sqrt (((2 ^ n - 12 : Nat) : ℝ))
        = 22 / Real.sqrt (((2 ^ n - 12 : Nat) : ℝ)) := by norm_num
      _ ≤ 22 / 65535 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt_ge
  have hmargin : Real.sqrt (159 / 1000 : ℝ) + 1 / 1000000 + 22 / 65535 ≤ Real.sqrt (1593 / 10000 : ℝ) := by
    have hsq_lt : (Real.sqrt (159 / 1000 : ℝ) + (1 / 1000000 + 22 / 65535)) ^ 2 ≤ 1593 / 10000 := by
      have hs1 : Real.sqrt (159 / 1000 : ℝ) ^ 2 = 159 / 1000 := Real.sq_sqrt (by norm_num)
      have hs2 : Real.sqrt (159 / 1000 : ℝ) ≤ 4 / 10 := by
        calc Real.sqrt (159 / 1000 : ℝ) ≤ Real.sqrt ((4 / 10 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 4 / 10 := Real.sqrt_sq (by norm_num)
      nlinarith only [hs1, hs2]
    have h1 := Real.sqrt_le_sqrt hsq_lt
    rw [Real.sqrt_sq (by positivity)] at h1
    linarith only [h1]
  have hsqrt_brick : Real.sqrt (1593 / 10000 : ℝ) ≤ Real.sqrt (brickScore 12 thetaT12) :=
    Real.sqrt_le_sqrt brickScore_thetaT12_ge
  have hsqrt_159 : Real.sqrt (159 / 1000 : ℝ) * Real.sqrt ((12 : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ)) ≤
      Real.sqrt (stdCollisionFindProb (v3Out hN)
        (execStdBitstringXorQROM n (v3AlgUnitaryGen 12 hN n thetaT12 (singleSwapEta 12))
          (applyAlgUnitary 1 (uniformInitState (v3InitVec 12 hN n))) 12)) := by
    refine le_trans ?_ hlb
    exact mul_le_mul_of_nonneg_right (by linarith only [hmargin, hsqrt_brick, hlin_err, hglob_err]) (Real.sqrt_nonneg _)
  have hge := prob_ge_of_sqrt_lb (stdCollisionFindProb_nonneg' _ _) (by norm_num) (by norm_num) h2n_pos hsqrt_159
  have hstrict : (4 / 27 : ℝ) * (12 : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) <
      (159 / 1000 : ℝ) * (12 : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) := by
    apply div_lt_div_of_pos_right _ h2n_pos; norm_num
  exact ⟨lt_of_lt_of_le hstrict hge, hge⟩

/-! ### Part 4: Unified Sharpened Literal Cryptographic-Hash Sandwich (`[159/1000, 7/20]` & Asymptotic `[1484/10000, 7/20]`) -/

/-- **UNIFIED SHARPENED LITERAL CRYPTOGRAPHIC-HASH SANDWICH THEOREM:**
    Directly inside the literal standard `n`-bit bitstring XOR-QROM on `X = Fin (2^n)`:
    1. **Concrete `T = 12` Lower Bound (`n ≥ 32`):** explicit 12-angle circuit achieves
       `≥ (159 / 1000) * 12^3 / 2^n > (4 / 27) * 12^3 / 2^n` (`+7.3%` over BHT!).
    2. **Asymptotic All-`R ≥ 10000` Lower Bound (`n ≥ 3 * Nat.log 2 (2 * R) + 32`):** explicit circuit
       achieves `≥ (1484 / 10000) * (2 * R)^3 / 2^n > (4 / 27) * (2 * R)^3 / 2^n`.
    3. **Universal Upper Bound (leading constant `7 / 20 = 0.350`, zero `+O(T^2)` term):** EVERY
       `T`-query unitary quantum algorithm on ANY finite `(A, X)` satisfies
       `stdCollisionFindProb out (...) ≤ (√((7 / 20) * T^3 / 2^n) + √(12 / 2^n))^2`
       (expanding to `(7/20)*T^3/2^n + √(84/5)*T^{3/2}/2^n + 12/2^n`; pure cubic `(7/20)*T^3/2^n`
       in the compressed oracle `unconditional_comp_7_20_curve`, plus Zhandry's lower-order
       `O(T^{3/2}/2^n) + 12/2^n` readout term). -/
theorem unconditional_crypto_hash_sandwich_to_7_20 :
    -- (1) Concrete `T = 12` lower bound on literal `X = Fin (2^n)` (`≥ 159/1000 > 4/27`, all `n ≥ 32`):
    (∀ n : Nat, 32 ≤ n →
      let hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      (4 / 27 : ℝ) * (12 : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) <
        stdCollisionFindProb (v3Out hN)
          (execStdBitstringXorQROM n (v3AlgUnitaryGen 12 hN n thetaT12 (singleSwapEta 12))
            (applyAlgUnitary 1 (uniformInitState (v3InitVec 12 hN n))) 12) ∧
      (159 / 1000 : ℝ) * (12 : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) ≤
        stdCollisionFindProb (v3Out hN)
          (execStdBitstringXorQROM n (v3AlgUnitaryGen 12 hN n thetaT12 (singleSwapEta 12))
            (applyAlgUnitary 1 (uniformInitState (v3InitVec 12 hN n))) 12)) ∧
    -- (2) Asymptotic all-`R ≥ 10000` lower bound on literal `X = Fin (2^n)` with explicit `n₀(R)`:
    (∀ R : Nat, 10000 ≤ R → ∀ n : Nat, cryptoHashThreshold R ≤ n →
      ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
        (U_init : Matrix (AlgIdx A (Fin (2 ^ n)) (Fin n → Bool)) (AlgIdx A (Fin (2 ^ n)) (Fin n → Bool)) ℂ)
        (U : Nat → Matrix (AlgIdx A (Fin (2 ^ n)) (Fin n → Bool)) (AlgIdx A (Fin (2 ^ n)) (Fin n → Bool)) ℂ)
        (v₀ : AlgIdx A (Fin (2 ^ n)) (Fin n → Bool) → ℂ)
        (out : A → Fin (2 ^ n) × Fin (2 ^ n)),
        U_initᴴ * U_init = 1 ∧ (∀ t, (U t)ᴴ * U t = 1) ∧
        (∑ p : AlgIdx A (Fin (2 ^ n)) (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1) ∧
        (4 / 27 : ℝ) * ((2 * R : Nat) : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) <
          stdCollisionFindProb out
            (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) (2 * R)) ∧
        (1484 / 10000 : ℝ) * ((2 * R : Nat) : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) ≤
          stdCollisionFindProb out
            (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) (2 * R))) ∧
    -- (3) Universal `7/20` upper bound for EVERY unitary algorithm in the literal standard bitstring XOR-QROM:
    (∀ (A X : Type) [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
      (n : Nat)
      (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ)
      (_ : U_initᴴ * U_init = 1)
      (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ)
      (_ : ∀ t, (U t)ᴴ * U t = 1)
      (v₀ : AlgIdx A X (Fin n → Bool) → ℂ)
      (_ : ∑ p : AlgIdx A X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1)
      (T : Nat) (out : A → X × X),
      stdCollisionFindProb out
          (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
        (Real.sqrt ((7 / 20 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ)) +
          Real.sqrt (12 / ((2 ^ n : Nat) : ℝ))) ^ 2) :=
  ⟨fun n hn =>
      let h := unconditional_crypto_hash_T12_beats_4_27_by_7pct n hn
      ⟨h.2.2.1, h.2.2.2⟩,
   fun R hR n hn => unconditional_crypto_hash_N_eq_2n_beats_BHT_4_27 R hR n hn,
   fun _ _ _ _ _ _ n U_init hU_init U hU v₀ hv₀ T out =>
      unconditional_std_bitstring_xor_qrom_7_20_curve n U_init hU_init U hU v₀ hv₀ T out⟩

/-! ### Part 5: Pillar 3 Constant-Probability / High-Query Regime Bridge (`T = c · 2^{n/3}`) on Literal `X = Fin (2^n)`! -/

/-- **PILLAR 3 HEADLINE TRANSFER LEMMA (HIGH-QUERY / CONSTANT-PROBABILITY BRIDGE ON LITERAL `X = Fin (2^n)`):**
    For EVERY `c > 0`, EVERY `T ≥ 2`, EVERY `n` with `2 * T ≤ 2^n` and `T ≤ c · 2^{n/3}`,
    EVERY brickwork schedule `θ`, and EVERY parity-respecting DDRA multi-swap schedule `η`:
      `v3RunCollProb (2^n) T θ η - 12 * c / 2^{n/6}`
      `  ≤ stdCollisionFindProb (v3Out hN) (execStdBitstringXorQROM n (v3AlgUnitaryGen T hN n θ η) ... T)`!
    Unconditionally transfers ANY finite-`M` 5-state V3 / DDRA schedule in the regime `T ≤ c · 2^{n/3}`
    (including `T = Θ(2^{n/3})`) onto literal `n`-bit cryptographic hash functions with explicit
    vanishing error `12 * c / 2^{n/6} → 0`. (Instantiating explicit constant-probability schedules
    beating continuum BHT at `c ∈ [1, 2.2]` is left to separate numerical analysis / future work.) -/
theorem unconditional_crypto_hash_const_prob_bridge
    {c : ℝ} (_hc : 0 < c) {T n : Nat} (hT : 2 ≤ T) (h2TM : 2 * T ≤ 2 ^ n)
    (hTc : (T : ℝ) ≤ c * (2 : ℝ) ^ ((n : ℝ) / 3))
    (θ η : Nat → Nat → ℝ) (hη : isParityEta η) :
    let hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    let U := v3AlgUnitaryGen T hN n θ η
    let v₀ := v3InitVec T hN n
    (∀ t, (U t)ᴴ * U t = 1) ∧
    (∑ p : AlgIdx (V3Anc T (2 ^ n) n) (Fin (2 ^ n)) (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1) ∧
    v3RunCollProb (2 ^ n) T θ η - 12 * c / (2 : ℝ) ^ ((n : ℝ) / 6) ≤
      stdCollisionFindProb (v3Out hN)
        (execStdBitstringXorQROM n U (applyAlgUnitary 1 (uniformInitState v₀)) T) := by
  dsimp only
  set hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hTM : T < 2 ^ n := by omega
  refine ⟨fun t => v3AlgUnitaryGen_unitary T hN n hTM θ η t, v3InitVec_norm_sq T hN n, ?_⟩
  set P_ideal : ℝ := v3RunCollProb (2 ^ n) T θ η
  set P_real : ℝ := stdCollisionFindProb (v3Out hN)
    (execStdBitstringXorQROM n (v3AlgUnitaryGen T hN n θ η)
      (applyAlgUnitary 1 (uniformInitState (v3InitVec T hN n))) T)
  have hPid_nn : 0 ≤ P_ideal := v3RunCollProb_nonneg (2 ^ n) T θ η
  have hPreal_nn : 0 ≤ P_real := stdCollisionFindProb_nonneg' _ _
  have hPid_le1 : P_ideal ≤ 1 := by
    have hp_mem : ∀ r, 0 ≤ v3Prob (2 ^ n) r ∧ v3Prob (2 ^ n) r ≤ 1 := fun r => by
      unfold v3Prob; exact ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
    have hnorm := v3Run_norm_sq (T := T) hp_mem θ η
    rw [← hnorm]; unfold P_ideal v3RunCollProb v3NormSq
    have hinc : Finset.Ico 1 T ⊆ Finset.range (T + 1) := by
      intro r hr; simp only [Finset.mem_Ico] at hr; simp only [Finset.mem_range]; omega
    calc ∑ r ∈ Finset.Ico 1 T, ((v3Run (v3Prob (2 ^ n)) θ η T).c1 r ^ 2 + (v3Run (v3Prob (2 ^ n)) θ η T).ic r ^ 2)
        ≤ ∑ r ∈ Finset.Ico 1 T, ((v3Run (v3Prob (2 ^ n)) θ η T).u r ^ 2 + (v3Run (v3Prob (2 ^ n)) θ η T).v r ^ 2 +
            (v3Run (v3Prob (2 ^ n)) θ η T).c1 r ^ 2 + (v3Run (v3Prob (2 ^ n)) θ η T).c0 r ^ 2 +
            (v3Run (v3Prob (2 ^ n)) θ η T).ic r ^ 2) :=
          Finset.sum_le_sum (fun r _ => by
            linarith only [sq_nonneg ((v3Run (v3Prob (2 ^ n)) θ η T).u r),
              sq_nonneg ((v3Run (v3Prob (2 ^ n)) θ η T).v r),
              sq_nonneg ((v3Run (v3Prob (2 ^ n)) θ η T).c0 r)])
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hinc (fun _ _ _ => by positivity)
  have hsq_le1 : Real.sqrt P_ideal ≤ 1 := by
    calc Real.sqrt P_ideal ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hPid_le1
      _ = 1 := Real.sqrt_one
  -- Bound `E := 4 * (T - 1) / √(2^n - T) ≤ 6 * c / 2^{n/6}`!
  set E : ℝ := 4 * ((T - 1 : Nat) : ℝ) / Real.sqrt (((2 ^ n - T : Nat) : ℝ))
  have hE_le : E ≤ 6 * c / (2 : ℝ) ^ ((n : ℝ) / 6) := by
    have h2n_rpow : ((2 ^ n : Nat) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    have hsub_ge : (2 : ℝ) ^ (n : ℝ) / 2 ≤ ((2 ^ n - T : Nat) : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hTM), h2n_rpow]
      have hcast : 2 * (T : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
        rw [← h2n_rpow]; exact_mod_cast h2TM
      linarith
    have hsqrt_ge : (2 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt 2 ≤ Real.sqrt (((2 ^ n - T : Nat) : ℝ)) := by
      have hr : Real.sqrt ((2 : ℝ) ^ (n : ℝ) / 2) = (2 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt 2 := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 2; ring
      rw [← hr]; exact Real.sqrt_le_sqrt hsub_ge
    have hnum_le : 4 * ((T - 1 : Nat) : ℝ) ≤ 4 * (T : ℝ) := by
      have : ((T - 1 : Nat) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T 1
      linarith
    have h4s2 : 4 * Real.sqrt 2 ≤ 6 := by
      have hsq : (4 * Real.sqrt 2) ^ 2 ≤ 6 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at h1
    have hpow_split : (2 : ℝ) ^ ((n : ℝ) / 2) = (2 : ℝ) ^ ((n : ℝ) / 3) * (2 : ℝ) ^ ((n : ℝ) / 6) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    have h2_pos1 : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 3) := by positivity
    have h2_pos2 : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 6) := by positivity
    have h2_pos3 : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
    calc E ≤ (4 * (T : ℝ)) / ((2 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt 2) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hsqrt_ge
      _ = (4 * Real.sqrt 2) * ((T : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 2)) := by
          field_simp [ne_of_gt h2_pos3, show (0 : ℝ) < Real.sqrt 2 by positivity]; ring
      _ ≤ 6 * ((c * (2 : ℝ) ^ ((n : ℝ) / 3)) / (2 : ℝ) ^ ((n : ℝ) / 2)) := by
          apply mul_le_mul h4s2 (div_le_div_of_nonneg_right hTc (le_of_lt h2_pos3)) (by positivity) (by norm_num)
      _ = 6 * c / (2 : ℝ) ^ ((n : ℝ) / 6) := by
          rw [hpow_split]; field_simp [ne_of_gt h2_pos1, ne_of_gt h2_pos2]; ring
  have hglob := global_v3_const_prob_sqrt_lb hT hTM θ η hη
  dsimp only at hglob
  change Real.sqrt P_ideal - E ≤ Real.sqrt P_real at hglob
  -- Convert `√P_ideal - E ≤ √P_real` into `P_ideal - 2 * E ≤ P_real`!
  have hP_sub : P_ideal - 2 * E ≤ P_real := by
    by_cases hle : E ≤ Real.sqrt P_ideal
    · have hsq := pow_le_pow_left₀ (by linarith only [hle]) hglob 2
      rw [Real.sq_sqrt hPreal_nn, sub_sq, Real.sq_sqrt hPid_nn] at hsq
      have hE_nn : 0 ≤ E := by positivity
      have hmul : E * Real.sqrt P_ideal ≤ E := by
        have := mul_le_mul_of_nonneg_left hsq_le1 hE_nn
        rwa [mul_one] at this
      nlinarith only [hsq, hmul, sq_nonneg E]
    · have hlt : Real.sqrt P_ideal < E := lt_of_not_ge hle
      have hsq : Real.sqrt P_ideal ^ 2 = P_ideal := Real.sq_sqrt hPid_nn
      have hsnn : 0 ≤ Real.sqrt P_ideal := Real.sqrt_nonneg _
      nlinarith only [hlt, hsq, hsnn, hsq_le1, hPreal_nn]
  have h2E : 2 * E ≤ 12 * c / (2 : ℝ) ^ ((n : ℝ) / 6) := by
    linarith only [hE_le, show 2 * (6 * c / (2 : ℝ) ^ ((n : ℝ) / 6)) = 12 * c / (2 : ℝ) ^ ((n : ℝ) / 6) by ring]
  linarith only [hP_sub, h2E]

end QROMExactConstants.CryptoHashV3DominanceAndSandwich
