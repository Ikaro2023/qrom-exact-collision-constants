/-
Concrete256BitPureCubicCorollaries.lean
Round 22 (Post-Web-Review Polish, Module 41) — Pure-Cubic 256-Bit Random-Oracle Security,
Best-of-Regimes Bound, Exact Constant Identities, and Exact L^2-vs-L^1 Deficit Identity:
  1. `concrete_256bit_qrom_pure_cubic_lt_339`:
       For EVERY T ≥ 2^44, EVERY unitary algorithm on a 256-bit random oracle (execStdBitstringXorQROM 256):
         stdCollisionFindProb out ψ_T ≤ (339 / 1000) * T^3 / 2^256  (pure cubic, zero O(T^2) or readout overhead!).
  2. `concrete_256bit_qrom_best_of_regimes`:
       For EVERY T ≥ 1, explicit min combining Module 30/38 zero-O(T^2) curve (6893/20000) with Deep Regime 2 (< 339/1000).
  3. `cAll342_eq_exact_rational` and `cDeep339_eq_exact_tail_integral_ratio`:
       Exact machine-checked rational derivation of cAll342 and cDeep339 from HParam(7/8), JCont76, and lam78.
  4. `coset_stack_L2_vs_L1_exact_deficit`:
       Exact nonnegative algebraic identity for the weighted Minkowski / L^2-vs-L^1 gap:
         (∑ j, √(R j) * h j)^2 - ∑ k, Δr k * (∑ j ≥ k, h j)^2
           = 2 * ∑ j < ℓ, h j * h ℓ * √(R j) * (√(R ℓ) - √(R j)).

Proved exclusively in pure standard axioms ([propext, Classical.choice, Quot.sound],
zero sorry, zero admit, zero native_decide, zero Lean.ofReduceBool, zero maxHeartbeats).
-/
import Mathlib.Tactic
import QROMExactConstants.EndToEndAllT342AndDeepRegime2Below339
import QROMExactConstants.Round22GramObstructionAndTheta75Bracket

namespace QROMExactConstants.Concrete256BitPureCubicCorollaries

open Matrix BigOperators Real
  QROMExactConstants.ConcreteMultiSlotQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.StandardOracleCollisionFinding
  QROMExactConstants.ExactScalarDROInfimumAndRegime2Boundaries
  QROMExactConstants.SignSensitiveBlockAndSharpReadout
  QROMExactConstants.ShiftedCutoffPotentialCore
  QROMExactConstants.EndToEndAllT342AndDeepRegime2Below339

/-- Exact rational equality for `cAll342` (Module 39a). -/
theorem cAll342_eq_exact_rational :
    cAll342 = (40 / 117 : ℝ) / lam78 ^ 3 ∧
    cAll342 = 29730794415063040 / 86939303191301853 :=
  ⟨rfl, cAll342_bounds.1⟩

/-- Exact derivation of `cDeep339`: equals `(HParam (7/8) - (JCont76 (7/8) - JCont76 (1/4))) / lam78^3`,
    conservatively dropping the positive ramp integral `JCont76 (1/4) = 140530178173 / 5200000000000000`! -/
theorem cDeep339_eq_exact_tail_integral_ratio :
    JCont76 (1 / 4) = 140530178173 / 5200000000000000 ∧
    cDeep339 = (HParam (7 / 8) - (JCont76 (7 / 8) - JCont76 (1 / 4))) / lam78 ^ 3 ∧
    cDeep339 = 618700761229131776 / 1825725367017338913 := by
  refine ⟨?_, ?_, rfl⟩
  · unfold JCont76 Jramp76; rw [if_neg (by norm_num), if_pos (by norm_num)]; norm_num
  · unfold cDeep339 HParam JCont76 J76Poly Jramp76
    rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num), lam78_eq]
    norm_num

/-- **PURE-CUBIC 256-BIT RANDOM-ORACLE SECURITY (`∀ T ≥ 2^44`):**
    For EVERY finite `A, X`, EVERY unitary `(U_init, U)`, EVERY normalized `v₀`, EVERY output map `out`,
    and EVERY query budget `T ≥ 2^44` on a 256-bit random oracle (`execStdBitstringXorQROM 256`):
      `stdCollisionFindProb out ψ_T ≤ (339 / 1000) * T^3 / 2^256`
    (pure cubic bound with ALL `O(T^2)`, exponential hyperplane tail, and `√2` readout terms absorbed!). -/
theorem concrete_256bit_qrom_pure_cubic_lt_339
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (U_init : Matrix (AlgIdx A X (Fin 256 → Bool)) (AlgIdx A X (Fin 256 → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin 256 → Bool)) (AlgIdx A X (Fin 256 → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin 256 → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin 256 → Bool), ‖v₀ p‖ ^ 2 = 1)
    (T : Nat) (hT : 2 ^ 44 ≤ T) (out : A → X × X) :
    stdCollisionFindProb out
        (execStdBitstringXorQROM 256 U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      (339 / 1000 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ) := by
  have hdeep := (unconditional_std_bitstring_xor_qrom_deep_regime2_lt_339 256 U_init hU_init U hU v₀ hv₀ T out).2
  have h256_pos : (0 : ℝ) < ((2 ^ 256 : Nat) : ℝ) := by positivity
  have hT_ge : ((2 ^ 44 : Nat) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT_ge
  have hT3_pos : (0 : ℝ) < (T : ℝ) ^ 3 := pow_pos hT_pos 3
  -- 1. Exponential tail factor `144 * (2^256 - 1) * (4981/5000)^(T/4000) ≤ 1 / 10^6`:
  have hrho187 : (4981 / 5000 : ℝ) ^ 187 ≤ 1 / 2 := by
    have h11 : (4981 / 5000 : ℝ) ^ 11 ≤ 24 / 25 := by norm_num
    have h17 : (24 / 25 : ℝ) ^ 17 ≤ 1 / 2 := by norm_num
    calc (4981 / 5000 : ℝ) ^ 187 = ((4981 / 5000 : ℝ) ^ 11) ^ 17 := by rw [← pow_mul]
      _ ≤ (24 / 25 : ℝ) ^ 17 := pow_le_pow_left₀ (by positivity) h11 17
      _ ≤ 1 / 2 := h17
  have hk_ge : 187 * 512 ≤ T / 4000 := by omega
  have hrho_tail : (4981 / 5000 : ℝ) ^ (T / 4000) ≤ (1 / 2 : ℝ) ^ 512 := by
    calc (4981 / 5000 : ℝ) ^ (T / 4000)
        ≤ (4981 / 5000 : ℝ) ^ (187 * 512) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge
      _ = ((4981 / 5000 : ℝ) ^ 187) ^ 512 := by rw [pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ 512 := pow_le_pow_left₀ (by positivity) hrho187 512
  have htail_coeff : 144 * (((2 ^ 256 : Nat) : ℝ) - 1) * (4981 / 5000 : ℝ) ^ (T / 4000) ≤ 1 / 1000000 := by
    have hM1_nn : 0 ≤ (((2 ^ 256 : Nat) : ℝ) - 1) := by
      have : (1 : ℝ) ≤ ((2 ^ 256 : Nat) : ℝ) := by exact_mod_cast Nat.one_le_pow 256 2 (by omega)
      linarith only [this]
    have h1 : 144 * (((2 ^ 256 : Nat) : ℝ) - 1) * (4981 / 5000 : ℝ) ^ (T / 4000) ≤
        144 * ((2 ^ 256 : Nat) : ℝ) * (1 / 2 : ℝ) ^ 512 :=
      mul_le_mul (by linarith) hrho_tail (by positivity) (by positivity)
    have hpow : ((2 ^ 256 : Nat) : ℝ) * (1 / 2 : ℝ) ^ 512 = (1 / 2 : ℝ) ^ 256 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, show (512 : Nat) = 256 + 256 from rfl,
          pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, ← inv_pow]
    have h2 : 144 * ((2 ^ 256 : Nat) : ℝ) * (1 / 2 : ℝ) ^ 512 ≤ 1 / 1000000 := by
      rw [mul_assoc, hpow]
      have h256_le : (1 / 2 : ℝ) ^ 256 ≤ (1 / 2 : ℝ) ^ 32 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num : 32 ≤ 256)
      have h32 : 144 * (1 / 2 : ℝ) ^ 32 ≤ 1 / 1000000 := by norm_num
      linarith only [mul_le_mul_of_nonneg_left h256_le (by norm_num : (0 : ℝ) ≤ 144), h32]
    exact le_trans h1 h2
  -- 2. Quadratic term `2^30 * T^2 ≤ 2^(-14) * T^3`:
  have hquad_le : (2 : ℝ) ^ 30 * (T : ℝ) ^ 2 ≤ (1 / 16384 : ℝ) * (T : ℝ) ^ 3 := by
    have h1 : (2 : ℝ) ^ 30 ≤ (1 / 16384 : ℝ) * (T : ℝ) := by
      have h44 : ((2 ^ 44 : Nat) : ℝ) = 17592186044416 := by norm_num
      linarith only [hT_ge, h44]
    have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg (T : ℝ))
    calc (2 : ℝ) ^ 30 * (T : ℝ) ^ 2 ≤ (1 / 16384 : ℝ) * (T : ℝ) * (T : ℝ) ^ 2 := hmul
      _ = (1 / 16384 : ℝ) * (T : ℝ) ^ 3 := by ring
  -- 3. Combine numerator `≤ (5822 / 10000)^2 * T^3`:
  have hnum_le : cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2 +
      144 * (((2 ^ 256 : Nat) : ℝ) - 1) * (T : ℝ) ^ 3 * (4981 / 5000 : ℝ) ^ (T / 4000) ≤
      (5822 / 10000 : ℝ) ^ 2 * (T : ℝ) ^ 3 := by
    have htail_mul : 144 * (((2 ^ 256 : Nat) : ℝ) - 1) * (T : ℝ) ^ 3 * (4981 / 5000 : ℝ) ^ (T / 4000) ≤
        (1 / 1000000 : ℝ) * (T : ℝ) ^ 3 := by
      rw [show 144 * (((2 ^ 256 : Nat) : ℝ) - 1) * (T : ℝ) ^ 3 * (4981 / 5000 : ℝ) ^ (T / 4000) =
          (144 * (((2 ^ 256 : Nat) : ℝ) - 1) * (4981 / 5000 : ℝ) ^ (T / 4000)) * (T : ℝ) ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right htail_coeff (le_of_lt hT3_pos)
    have hcoeff : cDeep339 + 1 / 16384 + 1 / 1000000 ≤ (5822 / 10000 : ℝ) ^ 2 := by
      unfold cDeep339; norm_num
    have hsum_coeff := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hT3_pos)
    linarith only [hquad_le, htail_mul, hsum_coeff]
  -- 4. Absorb sharp `√2` readout term: `2 ≤ (1/100000)^2 * T^3`:
  have hread_num : (2 : ℝ) ≤ (1 / 100000 : ℝ) ^ 2 * (T : ℝ) ^ 3 := by
    have hT_ge10 : (100000 : ℝ) ≤ (T : ℝ) := by
      have h44 : ((2 ^ 44 : Nat) : ℝ) = 17592186044416 := by norm_num
      linarith only [hT_ge, h44]
    have hT3_ge : (100000 : ℝ) ^ 3 ≤ (T : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hT_ge10 3
    have h1 : (2 : ℝ) ≤ (1 / 100000 : ℝ) ^ 2 * (100000 : ℝ) ^ 3 := by norm_num
    have h2 : (1 / 100000 : ℝ) ^ 2 * (100000 : ℝ) ^ 3 ≤ (1 / 100000 : ℝ) ^ 2 * (T : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hT3_ge (by positivity)
    exact le_trans h1 h2
  -- 5. Combine square roots and square back!
  have hsq1 : Real.sqrt ((cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2 +
      144 * (((2 ^ 256 : Nat) : ℝ) - 1) * (T : ℝ) ^ 3 * (4981 / 5000 : ℝ) ^ (T / 4000)) / ((2 ^ 256 : Nat) : ℝ)) ≤
      (5822 / 10000 : ℝ) * Real.sqrt ((T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right hnum_le (le_of_lt h256_pos)
    rw [mul_div_assoc] at hdiv
    calc Real.sqrt _ ≤ Real.sqrt ((5822 / 10000 : ℝ) ^ 2 * ((T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ))) := Real.sqrt_le_sqrt hdiv
      _ = Real.sqrt ((5822 / 10000 : ℝ) ^ 2) * Real.sqrt ((T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ)) := Real.sqrt_mul (by positivity) _
      _ = (5822 / 10000 : ℝ) * Real.sqrt ((T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ)) := by rw [Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt (2 / ((2 ^ 256 : Nat) : ℝ)) ≤
      (1 / 100000 : ℝ) * Real.sqrt ((T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right hread_num (le_of_lt h256_pos)
    rw [mul_div_assoc] at hdiv
    calc Real.sqrt _ ≤ Real.sqrt ((1 / 100000 : ℝ) ^ 2 * ((T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ))) := Real.sqrt_le_sqrt hdiv
      _ = Real.sqrt ((1 / 100000 : ℝ) ^ 2) * Real.sqrt ((T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ)) := Real.sqrt_mul (by positivity) _
      _ = (1 / 100000 : ℝ) * Real.sqrt ((T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ)) := by rw [Real.sqrt_sq (by norm_num)]
  have hsum : Real.sqrt ((cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2 +
      144 * (((2 ^ 256 : Nat) : ℝ) - 1) * (T : ℝ) ^ 3 * (4981 / 5000 : ℝ) ^ (T / 4000)) / ((2 ^ 256 : Nat) : ℝ)) +
      Real.sqrt (2 / ((2 ^ 256 : Nat) : ℝ)) ≤
      (58221 / 100000 : ℝ) * Real.sqrt ((T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ)) := by
    have hadd := add_le_add hsq1 hsq2
    calc _ ≤ (5822 / 10000 : ℝ) * Real.sqrt ((T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ)) +
          (1 / 100000 : ℝ) * Real.sqrt ((T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ)) := hadd
      _ = (58221 / 100000 : ℝ) * Real.sqrt ((T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ)) := by ring
  have hsq_all := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsum 2
  have hrhs_sq : ((58221 / 100000 : ℝ) * Real.sqrt ((T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ))) ^ 2 =
      (58221 / 100000 : ℝ) ^ 2 * ((T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (le_of_lt hT3_pos) (le_of_lt h256_pos))]
  rw [hrhs_sq] at hsq_all
  have hfinal : (58221 / 100000 : ℝ) ^ 2 * ((T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ)) ≤
      (339 / 1000 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg (le_of_lt hT3_pos) (le_of_lt h256_pos))
  exact le_trans hdeep (le_trans hsq_all hfinal)

/-- **BEST-OF-REGIMES BOUND (`∀ n, T`):**
    Simultaneously captures the zero-`O(T^2)` curve (`6893/20000`, optimal at small `T`),
    the universal all-`T` bound (`cAll342 < 0.342`), and the Deep Regime 2 bound (`cDeep339 < 0.339`). -/
theorem unconditional_std_bitstring_xor_qrom_best_of_three
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (n : Nat)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1)
    (T : Nat) (out : A → X × X) :
    let ψ_std := execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T
    let M : ℝ := ((2 ^ n : Nat) : ℝ)
    let B1 : ℝ := (6893 / 20000 : ℝ) * (T : ℝ) ^ 3 / M
    let B2 : ℝ := (cAll342 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / M
    let B3 : ℝ := (cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2 +
        144 * (M - 1) * (T : ℝ) ^ 3 * (4981 / 5000 : ℝ) ^ (T / 4000)) / M
    stdCollisionFindProb out ψ_std ≤
      min ((Real.sqrt B1 + Real.sqrt (2 / M)) ^ 2)
        (min ((Real.sqrt B2 + Real.sqrt (2 / M)) ^ 2)
             ((Real.sqrt B3 + Real.sqrt (2 / M)) ^ 2)) := by
  dsimp only
  have h1 := unconditional_std_bitstring_xor_qrom_6893_20000_sharp_readout n U_init hU_init U hU v₀ hv₀ T out
  have h2 := unconditional_std_bitstring_xor_qrom_all_T_lt_342 n U_init hU_init U hU v₀ hv₀ T out
  have h3 := (unconditional_std_bitstring_xor_qrom_deep_regime2_lt_339 n U_init hU_init U hU v₀ hv₀ T out).2
  exact le_min h1 (le_min h2 h3)

/-- **EXACT ALGEBRAIC `L^2`-vs-`L^1` DEFICIT IDENTITY (ChatGPT 6 Pro Review Enhancement):**
    For any `m : Nat`, `dr, h : Fin m → ℝ` with `dr k ≥ 0`, `h j ≥ 0`, and cumulative depth
    `R j = ∑ k ≤ j, dr k`, the gap between rank-1 `L^1` collapse and orthogonal-depth `L^2`
    accumulation equals the exact nonnegative sum over pairs `(j < ℓ)`:
      `(∑ j, √(R j) * h j)^2 - ∑ k, dr k * (∑ j ≥ k, h j)^2`
      `  = 2 * ∑ j, ∑ ℓ with j < ℓ, h j * h ℓ * √(R j) * (√(R ℓ) - √(R j))`! -/
theorem coset_stack_L2_vs_L1_exact_deficit (m : Nat) (dr h : Fin m → ℝ)
    (hdr : ∀ k, 0 ≤ dr k) :
    let R : Fin m → ℝ := fun j => ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ≤ j), dr k
    (∑ j : Fin m, Real.sqrt (R j) * h j) ^ 2 -
      ∑ k : Fin m, dr k * (∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j), h j) ^ 2 =
    ∑ j : Fin m, ∑ l : Fin m,
      if j < l then 2 * h j * h l * Real.sqrt (R j) * (Real.sqrt (R l) - Real.sqrt (R j)) else 0 := by
  dsimp only
  set R : Fin m → ℝ := fun j => ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ≤ j), dr k
  have hR_nn : ∀ j, 0 ≤ R j := fun j => Finset.sum_nonneg (fun k _ => hdr k)
  -- Expand LHS1 = `∑ j, ∑ l, h j * h l * √(R j) * √(R l)` and LHS2 = `∑ j, ∑ l, h j * h l * R (min j l)`:
  have hlhs1 : (∑ j : Fin m, Real.sqrt (R j) * h j) ^ 2 =
      ∑ j : Fin m, ∑ l : Fin m, h j * h l * (Real.sqrt (R j) * Real.sqrt (R l)) := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _; ring
  have hlhs2 : ∑ k : Fin m, dr k * (∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j), h j) ^ 2 =
      ∑ j : Fin m, ∑ l : Fin m, h j * h l * R (min j l) := by
    have hstep1 : ∀ k : Fin m, dr k * (∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j), h j) ^ 2 =
        ∑ j : Fin m, ∑ l : Fin m, if k ≤ min j l then dr k * (h j * h l) else 0 := fun k => by
      rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro j _
      by_cases hkj : k ≤ j
      · rw [if_pos hkj, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro l _
        by_cases hkl : k ≤ l
        · rw [if_pos hkl, if_pos (le_min hkj hkl)]
        · rw [if_neg hkl, if_neg (fun hm => hkl (le_trans hm (min_le_right j l)))]
      · rw [if_neg hkj]; symm; apply Finset.sum_eq_zero; intro l _
        rw [if_neg (fun hm => hkj (le_trans hm (min_le_left j l)))]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    simp only [R]; ring
  rw [hlhs1, hlhs2, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  -- Pair `(j, l)` with `(l, j)` using symmetry!
  have hsym : ∀ f : Fin m → Fin m → ℝ, (∀ j l, f j l = f l j) → (∀ j, f j j = 0) →
      ∑ j : Fin m, ∑ l : Fin m, f j l = ∑ j : Fin m, ∑ l : Fin m, if j < l then 2 * f j l else 0 := by
    intro f hfs hf0
    have hsplit : ∀ j l : Fin m, f j l = (if j < l then f j l else 0) + (if l < j then f j l else 0) := fun j l => by
      rcases lt_trichotomy j l with hlt | rfl | hgt
      · rw [if_pos hlt, if_neg (not_lt.mpr (le_of_lt hlt)), add_zero]
      · simp [hf0 j]
      · rw [if_neg (not_lt.mpr (le_of_lt hgt)), if_pos hgt, zero_add]
    have hsum_split : ∑ j : Fin m, ∑ l : Fin m, f j l =
        ∑ j : Fin m, ∑ l : Fin m, ((if j < l then f j l else 0) + (if l < j then f j l else 0)) :=
      Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => hsplit j l))
    rw [hsum_split]
    simp_rw [Finset.sum_add_distrib]
    have hswap : ∑ j : Fin m, ∑ l : Fin m, (if l < j then f j l else 0) =
        ∑ j : Fin m, ∑ l : Fin m, (if j < l then f j l else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro l _
      rw [hfs l j]
    rw [hswap, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro l _
    split_ifs <;> ring
  let f : Fin m → Fin m → ℝ := fun j l => h j * h l * (Real.sqrt (R j) * Real.sqrt (R l)) - h j * h l * R (min j l)
  have hfeq := hsym f
    (fun j l => by simp only [f, min_comm]; ring)
    (fun j => by simp only [f, min_self, Real.mul_self_sqrt (hR_nn j)]; ring)
  rw [show (∑ j : Fin m, ∑ l : Fin m, (h j * h l * (Real.sqrt (R j) * Real.sqrt (R l)) - h j * h l * R (min j l))) =
      ∑ j : Fin m, ∑ l : Fin m, f j l from rfl, hfeq]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro l _
  split_ifs with hlt
  · simp only [f, min_eq_left (le_of_lt hlt)]
    have hmul : Real.sqrt (R j) * Real.sqrt (R j) = R j := Real.mul_self_sqrt (hR_nn j)
    linear_combination 2 * h j * h l * hmul
  · rfl

end QROMExactConstants.Concrete256BitPureCubicCorollaries
