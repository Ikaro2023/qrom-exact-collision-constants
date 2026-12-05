/-
ShiftedCutoffPotentialCore.lean
Round 22 (/boost, Module 39) — Unconditional Literal `execStdBitstringXorQROM` End-to-End Theorems:
  1. Universal All-`T` Bound Strictly Below `171/500 = 0.342` (`c_all = 40/(117 λ^3) = 0.34197185...`)
     with Exact Sharp `√(2 / 2^n)` Zero-Query Readout!
  2. Concrete 256-Bit Security Sharpened Below `(341975/1000000)/2^64 < (171/500)/2^64` at `T ≤ 2^64`!
  3. Deep Regime 2 End-to-End Bound Strictly Below `339/1000 < 17/50 < 40/117`
     (`c_deep_cont < c_deep = 618700761229131776/1825725367017338913 = 0.33887942... < 339/1000`,
     a 55× larger drop below `40/117` than Round 21's `0.000055`!) directly on literal
     `execStdBitstringXorQROM`, using Module 38's exact finite-`M` sign-sensitive 4×4 physical Schur
     theorem, Module 29's exponential hyperplane Chernoff tail (`μ = 23/20`, `ρ = 4981/5000`), and
     ChatGPT's "freeze subtraction on bad context" defective-step induction!

Proved exclusively in pure standard axioms (`[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, zero `Lean.ofReduceBool`, zero `native_decide`, zero `maxHeartbeats`).
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import QROMExactConstants.ExactSharpUniversalDROBound
import QROMExactConstants.Regime2UncomputationBarrierAndTwoNinths
import QROMExactConstants.ExactScalarDROInfimumAndRegime2Boundaries
import QROMExactConstants.SignSensitiveBlockAndSharpReadout

namespace QROMExactConstants.ShiftedCutoffPotentialCore

open Matrix BigOperators Real Complex Set
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.ConcreteMultiSlotQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.ExactPhysical4x4Block
  QROMExactConstants.HypothesisFreeCollisionBound
  QROMExactConstants.StandardOracleCollisionFinding
  QROMExactConstants.ExactSharpUniversalDROBound
  QROMExactConstants.Regime2UncomputationBarrierAndTwoNinths
  QROMExactConstants.ExactScalarDROInfimumAndRegime2Boundaries
  QROMExactConstants.SignSensitiveBlockAndSharpReadout

/-! ### Part 1: Cutoff Constants, Continuous Piecewise-Polynomial `R76` Ramp, & `aOfU` Inverse -/

/-- Exact cutoff `λ = uParam (7/8) = 212973 / 212992`. -/
noncomputable def lam78 : ℝ := uParam (7 / 8)

/-- Exact all-`T` leading constant `c_all = 40 / (117 * λ^3) = 29730794415063040 / 86939303191301853 < 171/500`. -/
noncomputable def cAll342 : ℝ := (40 / 117 : ℝ) / lam78 ^ 3

/-- Exact Deep Regime 2 leading constant `c_deep = 618700761229131776 / 1825725367017338913 < 339/1000`. -/
noncomputable def cDeep339 : ℝ := (618700761229131776 : ℝ) / 1825725367017338913

lemma lam78_eq : lam78 = 212973 / 212992 := by
  unfold lam78 uParam; norm_num

lemma cAll342_bounds :
    cAll342 = 29730794415063040 / 86939303191301853 ∧
    cAll342 < 171 / 500 ∧ (0 : ℝ) < cAll342 := by
  unfold cAll342; rw [lam78_eq]; norm_num

lemma cDeep339_bounds :
    cDeep339 < 339 / 1000 ∧ (339 / 1000 : ℝ) < 17 / 50 ∧ (17 / 50 : ℝ) < 40 / 117 := by
  unfold cDeep339; norm_num

/-- Degree-5 Deep Regime 2 (`θ = 19/25`) Schur slack polynomial `R76(a)`. -/
noncomputable def R76 (a : ℝ) : ℝ :=
  (76 / 3046875 : ℝ) * (a - 1) * (342 * a ^ 4 + 6118 * a ^ 3 - 4073 * a ^ 2 - 15632 * a + 3717)

/-- Linear ramp matching `0` at `a = 23/100` and `R76 (1/4) = 6783/1040000` at `a = 1/4`. -/
noncomputable def ramp76 (a : ℝ) : ℝ :=
  (6783 / 20800 : ℝ) * (a - 23 / 100)

/-- Continuous piecewise-polynomial perturbation slope `rCont76(a)` on `[0, 7/8]`:
    vanishes on `[0, 23/100]`, ramps linearly on `[23/100, 1/4]`, equals `R76(a)` on `[1/4, 7/8]`. -/
noncomputable def rCont76 (a : ℝ) : ℝ :=
  if a ≤ 23 / 100 then 0 else if a ≤ 1 / 4 then ramp76 a else R76 a

/-- Exact degree-6 polynomial antiderivative `J_ramp76(a) = ∫_{23/100}^a u'(x) ramp76(x) dx`. -/
noncomputable def Jramp76 (a : ℝ) : ℝ :=
  -(2261 / 54080 : ℝ) * a ^ 6 + (1512609 / 13520000 : ℝ) * a ^ 5 -
  (156009 / 5408000 : ℝ) * a ^ 4 - (2261 / 13520 : ℝ) * a ^ 3 +
  (495159 / 2704000 : ℝ) * a ^ 2 - (156009 / 2704000 : ℝ) * a +
  (1523038692311871 / 270400000000000000 : ℝ)

/-- Exact degree-10 polynomial antiderivative `J76Poly(a) = ∫_{1/4}^a u'(x) R76(x) dx`. -/
noncomputable def J76Poly (a : ℝ) : ℝ :=
  -(8664 / 13203125 : ℝ) * a ^ 10 - (773984 / 71296875 : ℝ) * a ^ 9 +
  (413117 / 7921875 : ℝ) * a ^ 8 - (481688 / 18484375 : ℝ) * a ^ 7 -
  (313804 / 1828125 : ℝ) * a ^ 6 + (10423096 / 39609375 : ℝ) * a ^ 5 +
  (69578 / 2640625 : ℝ) * a ^ 4 - (7639064 / 23765625 : ℝ) * a ^ 3 +
  (2035508 / 7921875 : ℝ) * a ^ 2 - (188328 / 2640625 : ℝ) * a +
  (2118100489793 / 327075840000000 : ℝ)

/-- `C^1` piecewise-polynomial antiderivative `JCont76(a) = ∫_0^a u'(x) rCont76(x) dx`! -/
noncomputable def JCont76 (a : ℝ) : ℝ :=
  if a ≤ 23 / 100 then 0
  else if a ≤ 1 / 4 then Jramp76 a
  else Jramp76 (1 / 4) + J76Poly a

lemma Jramp76_endpoints :
    Jramp76 (23 / 100) = 0 ∧ Jramp76 (1 / 4) = 140530178173 / 5200000000000000 := by
  unfold Jramp76; norm_num

lemma J76Poly_endpoints :
    J76Poly (1 / 4) = 0 ∧ J76Poly (7 / 8) = 13244050301 / 4287048450048 := by
  unfold J76Poly; norm_num

lemma rCont76_seams :
    ramp76 (23 / 100) = 0 ∧ ramp76 (1 / 4) = R76 (1 / 4) := by
  unfold ramp76 R76; norm_num

lemma JCont76_78_bound :
    (HParam (7 / 8) - JCont76 (7 / 8)) / lam78 ^ 3 < cDeep339 := by
  unfold HParam JCont76 lam78 uParam cDeep339
  rw [if_neg (by norm_num), if_neg (by norm_num), Jramp76_endpoints.2, J76Poly_endpoints.2]
  norm_num

lemma hasDerivAt_Jramp76 (a : ℝ) :
    HasDerivAt Jramp76 ((10 / 13 : ℝ) * (1 - a) ^ 3 * (1 + a) * ramp76 a) a := by
  unfold Jramp76 ramp76
  have h := (((((((hasDerivAt_pow 6 a).const_mul (-(2261 / 54080 : ℝ))).add
    ((hasDerivAt_pow 5 a).const_mul (1512609 / 13520000 : ℝ))).sub
    ((hasDerivAt_pow 4 a).const_mul (156009 / 5408000 : ℝ))).sub
    ((hasDerivAt_pow 3 a).const_mul (2261 / 13520 : ℝ))).add
    ((hasDerivAt_pow 2 a).const_mul (495159 / 2704000 : ℝ))).sub
    ((hasDerivAt_id a).const_mul (156009 / 2704000 : ℝ))).add
    (hasDerivAt_const a (1523038692311871 / 270400000000000000 : ℝ))
  convert h using 1; simp only [Nat.cast_ofNat]; ring

lemma hasDerivAt_J76Poly (a : ℝ) :
    HasDerivAt J76Poly ((10 / 13 : ℝ) * (1 - a) ^ 3 * (1 + a) * R76 a) a := by
  unfold J76Poly R76
  have h := (((((((((((hasDerivAt_pow 10 a).const_mul (-(8664 / 13203125 : ℝ))).sub
    ((hasDerivAt_pow 9 a).const_mul (773984 / 71296875 : ℝ))).add
    ((hasDerivAt_pow 8 a).const_mul (413117 / 7921875 : ℝ))).sub
    ((hasDerivAt_pow 7 a).const_mul (481688 / 18484375 : ℝ))).sub
    ((hasDerivAt_pow 6 a).const_mul (313804 / 1828125 : ℝ))).add
    ((hasDerivAt_pow 5 a).const_mul (10423096 / 39609375 : ℝ))).add
    ((hasDerivAt_pow 4 a).const_mul (69578 / 2640625 : ℝ))).sub
    ((hasDerivAt_pow 3 a).const_mul (7639064 / 23765625 : ℝ))).add
    ((hasDerivAt_pow 2 a).const_mul (2035508 / 7921875 : ℝ))).sub
    ((hasDerivAt_id a).const_mul (188328 / 2640625 : ℝ))).add
    (hasDerivAt_const a (2118100489793 / 327075840000000 : ℝ))
  convert h using 1; simp only [Nat.cast_ofNat]; ring

/-- Fast zero-overhead positivity helper for 4th-degree Bernstein polynomials with natural coefficients. -/
private lemma bernstein4_nat {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (c0 c1 c2 c3 c4 : ℕ) :
    0 ≤ (c0 : ℝ) * u ^ 4 + (c1 : ℝ) * v * u ^ 3 + (c2 : ℝ) * v ^ 2 * u ^ 2 +
        (c3 : ℝ) * v ^ 3 * u + (c4 : ℝ) * v ^ 4 := by
  have t0 : 0 ≤ (c0 : ℝ) * u ^ 4 := mul_nonneg (Nat.cast_nonneg c0) (pow_nonneg hu 4)
  have t1 : 0 ≤ (c1 : ℝ) * v * u ^ 3 := mul_nonneg (mul_nonneg (Nat.cast_nonneg c1) hv) (pow_nonneg hu 3)
  have t2 : 0 ≤ (c2 : ℝ) * v ^ 2 * u ^ 2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg c2) (sq_nonneg v)) (sq_nonneg u)
  have t3 : 0 ≤ (c3 : ℝ) * v ^ 3 * u := mul_nonneg (mul_nonneg (Nat.cast_nonneg c3) (pow_nonneg hv 3)) hu
  have t4 : 0 ≤ (c4 : ℝ) * v ^ 4 := mul_nonneg (Nat.cast_nonneg c4) (pow_nonneg hv 4)
  linarith only [t0, t1, t2, t3, t4]

/-- Fast zero-overhead positivity helper for 5th-degree Bernstein polynomials with natural coefficients. -/
private lemma bernstein5_nat {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (c0 c1 c2 c3 c4 c5 : ℕ) :
    0 ≤ (c0 : ℝ) * u ^ 5 + (c1 : ℝ) * v * u ^ 4 + (c2 : ℝ) * v ^ 2 * u ^ 3 +
        (c3 : ℝ) * v ^ 3 * u ^ 2 + (c4 : ℝ) * v ^ 4 * u + (c5 : ℝ) * v ^ 5 := by
  have t0 : 0 ≤ (c0 : ℝ) * u ^ 5 := mul_nonneg (Nat.cast_nonneg c0) (pow_nonneg hu 5)
  have t1 : 0 ≤ (c1 : ℝ) * v * u ^ 4 := mul_nonneg (mul_nonneg (Nat.cast_nonneg c1) hv) (pow_nonneg hu 4)
  have t2 : 0 ≤ (c2 : ℝ) * v ^ 2 * u ^ 3 := mul_nonneg (mul_nonneg (Nat.cast_nonneg c2) (sq_nonneg v)) (pow_nonneg hu 3)
  have t3 : 0 ≤ (c3 : ℝ) * v ^ 3 * u ^ 2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg c3) (pow_nonneg hv 3)) (sq_nonneg u)
  have t4 : 0 ≤ (c4 : ℝ) * v ^ 4 * u := mul_nonneg (mul_nonneg (Nat.cast_nonneg c4) (pow_nonneg hv 4)) hu
  have t5 : 0 ≤ (c5 : ℝ) * v ^ 5 := mul_nonneg (Nat.cast_nonneg c5) (pow_nonneg hv 5)
  linarith only [t0, t1, t2, t3, t4, t5]

/-- Exact pure-integer fraction-free Bernstein positivity certificates for `R76`, `ramp76`, `rCont76`, `A_min`, and `E'`. -/
lemma R76_bernstein_bounds {a : ℝ} (ha_lo : 1 / 4 ≤ a) (ha_hi : a ≤ 7 / 8) :
    0 ≤ R76 a ∧ R76 a ≤ 1 / 12 ∧ R76 a ≤ (10 / 39 : ℝ) * (1 - a) ∧
    R76 a ≤ (5 / 78 : ℝ) * (3 - a) * (1 - a) * (1 + a) := by
  have h1ma : 0 ≤ 1 - a := by linarith only [ha_hi]
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = 4 - 4 * a := ⟨_, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ v : ℝ, v = 4 * a - 1 := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by linarith only [ha_hi, hu_def]
  have hv0 : 0 ≤ v := by linarith only [ha_lo, hv_def]
  obtain ⟨u8, hu8_def⟩ : ∃ u8 : ℝ, u8 = 7 - 8 * a := ⟨_, rfl⟩
  obtain ⟨v8, hv8_def⟩ : ∃ v8 : ℝ, v8 = 8 * a - 2 := ⟨_, rfl⟩
  have hu8 : 0 ≤ u8 := by linarith only [ha_hi, hu8_def]
  have hv8 : 0 ≤ v8 := by linarith only [ha_lo, hv8_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hq : 3456 * (-(342 * a ^ 4 + 6118 * a ^ 3 - 4073 * a ^ 2 - 15632 * a + 3717)) =
        14875 * u ^ 4 + 587500 * v * u ^ 3 + 1657800 * v ^ 2 * u ^ 2 +
        1496320 * v ^ 3 * u + 406528 * v ^ 4 := by rw [hu_def, hv_def]; ring
    have hq_nn : 0 ≤ -(342 * a ^ 4 + 6118 * a ^ 3 - 4073 * a ^ 2 - 15632 * a + 3717) := by
      have h := bernstein4_nat hu0 hv0 14875 587500 1657800 1496320 406528
      simp only [Nat.cast_ofNat] at h; linarith only [hq, h]
    have hR : R76 a = (76 / 3046875 : ℝ) * (1 - a) *
        (-(342 * a ^ 4 + 6118 * a ^ 3 - 4073 * a ^ 2 - 15632 * a + 3717)) := by unfold R76; ring
    have hcoeff : (0 : ℝ) ≤ 76 / 3046875 := div_nonneg (by norm_num) (by norm_num)
    rw [hR]; exact mul_nonneg (mul_nonneg hcoeff h1ma) hq_nn
  · have hd : 2592 * (3046875 - 12 * 76 * (a - 1) *
        (342 * a ^ 4 + 6118 * a ^ 3 - 4073 * a ^ 2 - 15632 * a + 3717)) =
        29956375 * u ^ 5 + 62037500 * v * u ^ 4 + 41516200 * v ^ 2 * u ^ 3 +
        69129280 * v ^ 3 * u ^ 2 + 92983712 * v ^ 4 * u + 32500000 * v ^ 5 := by
      rw [hu_def, hv_def]; ring
    have hnn : 0 ≤ 3046875 - 12 * 76 * (a - 1) *
        (342 * a ^ 4 + 6118 * a ^ 3 - 4073 * a ^ 2 - 15632 * a + 3717) := by
      have h := bernstein5_nat hu0 hv0 29956375 62037500 41516200 69129280 92983712 32500000
      simp only [Nat.cast_ofNat] at h; linarith only [hd, h]
    have hR : (1 / 12 : ℝ) - R76 a = (3046875 - 12 * 76 * (a - 1) *
        (342 * a ^ 4 + 6118 * a ^ 3 - 4073 * a ^ 2 - 15632 * a + 3717)) / (12 * 3046875) := by
      unfold R76; ring
    have : 0 ≤ (1 / 12 : ℝ) - R76 a := by rw [hR]; exact div_nonneg hnn (by positivity)
    linarith only [this]
  · have hd : 864 * (10 * 3046875 + 39 * 76 *
        (342 * a ^ 4 + 6118 * a ^ 3 - 4073 * a ^ 2 - 15632 * a + 3717)) =
        313977625 * u ^ 4 + 864662500 * v * u ^ 3 + 721570200 * v ^ 2 * u ^ 2 +
        191226880 * v ^ 3 * u + 23762752 * v ^ 4 := by rw [hu_def, hv_def]; ring
    have hnn : 0 ≤ 10 * 3046875 + 39 * 76 *
        (342 * a ^ 4 + 6118 * a ^ 3 - 4073 * a ^ 2 - 15632 * a + 3717) := by
      have h := bernstein4_nat hu0 hv0 313977625 864662500 721570200 191226880 23762752
      simp only [Nat.cast_ofNat] at h; linarith only [hd, h]
    have hR : (10 / 39 : ℝ) * (1 - a) - R76 a = (1 - a) * (10 * 3046875 + 39 * 76 *
        (342 * a ^ 4 + 6118 * a ^ 3 - 4073 * a ^ 2 - 15632 * a + 3717)) / (39 * 3046875) := by
      unfold R76; ring
    have : 0 ≤ (10 / 39 : ℝ) * (1 - a) - R76 a := by rw [hR]; exact div_nonneg (mul_nonneg h1ma hnn) (by positivity)
    linarith only [this]
  · have hd : 1280 * (5 * 3046875 * (3 - a) * (1 + a) + 78 * 76 *
        (342 * a ^ 4 + 6118 * a ^ 3 - 4073 * a ^ 2 - 15632 * a + 3717)) =
        103017408 * u8 ^ 4 + 316120272 * v8 * u8 ^ 3 + 321121788 * v8 ^ 2 * u8 ^ 2 +
        125099832 * v8 ^ 3 * u8 + 17714463 * v8 ^ 4 := by rw [hu8_def, hv8_def]; ring
    have hnn : 0 ≤ 5 * 3046875 * (3 - a) * (1 + a) + 78 * 76 *
        (342 * a ^ 4 + 6118 * a ^ 3 - 4073 * a ^ 2 - 15632 * a + 3717) := by
      have h := bernstein4_nat hu8 hv8 103017408 316120272 321121788 125099832 17714463
      simp only [Nat.cast_ofNat] at h; linarith only [hd, h]
    have hR : (5 / 78 : ℝ) * (3 - a) * (1 - a) * (1 + a) - R76 a =
        (1 - a) * (5 * 3046875 * (3 - a) * (1 + a) + 78 * 76 *
          (342 * a ^ 4 + 6118 * a ^ 3 - 4073 * a ^ 2 - 15632 * a + 3717)) / (78 * 3046875) := by
      unfold R76; ring
    have : 0 ≤ (5 / 78 : ℝ) * (3 - a) * (1 - a) * (1 + a) - R76 a := by
      rw [hR]; exact div_nonneg (mul_nonneg h1ma hnn) (by positivity)
    linarith only [this]

lemma ramp76_le_R76 {a : ℝ} (ha_lo : 23 / 100 ≤ a) (ha_hi : a ≤ 1 / 4) :
    0 ≤ ramp76 a ∧ ramp76 a ≤ R76 a ∧ ramp76 a ≤ 6783 / 1040000 := by
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = 25 - 100 * a := ⟨_, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ v : ℝ, v = 100 * a - 23 := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by linarith only [ha_hi, hu_def]
  have hv0 : 0 ≤ v := by linarith only [ha_lo, hv_def]
  refine ⟨by unfold ramp76; linarith only [ha_lo], ?_, by unfold ramp76; linarith only [ha_hi]⟩
  have hd : 156250000 * (256 * 76 * (a - 1) *
      (342 * a ^ 4 + 6118 * a ^ 3 - 4073 * a ^ 2 - 15632 * a + 3717) -
      375 * 6783 * (100 * a - 23)) =
      1347930498607 * u ^ 5 + 6030400505700 * v * u ^ 4 + 10007093731250 * v ^ 2 * u ^ 3 +
      7314614062500 * v ^ 3 * u ^ 2 + 1989990234375 * v ^ 4 * u + (0 : ℝ) * v ^ 5 := by
    rw [hu_def, hv_def]; ring
  have hnn : 0 ≤ 256 * 76 * (a - 1) *
      (342 * a ^ 4 + 6118 * a ^ 3 - 4073 * a ^ 2 - 15632 * a + 3717) -
      375 * 6783 * (100 * a - 23) := by
    have h := bernstein5_nat hu0 hv0 1347930498607 6030400505700 10007093731250 7314614062500 1989990234375 0
    simp only [Nat.cast_ofNat, Nat.cast_zero] at h; linarith only [hd, h]
  have hR : R76 a - ramp76 a = (256 * 76 * (a - 1) *
      (342 * a ^ 4 + 6118 * a ^ 3 - 4073 * a ^ 2 - 15632 * a + 3717) -
      375 * 6783 * (100 * a - 23)) / 780000000 := by unfold R76 ramp76; ring
  have : 0 ≤ R76 a - ramp76 a := by rw [hR]; exact div_nonneg hnn (by norm_num)
  linarith only [this]

/-- Exact derivative of `R76`. -/
lemma hasDerivAt_R76 (a : ℝ) :
    HasDerivAt R76 ((76 / 3046875 : ℝ) * (1710 * a ^ 4 + 23104 * a ^ 3 - 30573 * a ^ 2 - 23118 * a + 19349)) a := by
  have hfn : R76 = fun y => (76 / 3046875 : ℝ) * ((y - 1) * (342 * y ^ 4 + 6118 * y ^ 3 - 4073 * y ^ 2 - 15632 * y + 3717)) := by
    funext y; unfold R76; ring
  rw [hfn]
  have h1 := (hasDerivAt_id a).sub (hasDerivAt_const a (1 : ℝ))
  have h2 := (((((hasDerivAt_pow 4 a).const_mul (342 : ℝ)).add
    ((hasDerivAt_pow 3 a).const_mul (6118 : ℝ))).sub
    ((hasDerivAt_pow 2 a).const_mul (4073 : ℝ))).sub
    ((hasDerivAt_id a).const_mul (15632 : ℝ))).add (hasDerivAt_const a (3717 : ℝ))
  have h := (h1.mul h2).const_mul (76 / 3046875 : ℝ)
  convert h using 1; simp only [id_eq, Nat.cast_ofNat]; ring

/-- Exact 1-Lipschitz property of `R76` on `[1/4, 7/8]` (`|R76'(a)| ≤ 1`). -/
lemma hasDerivAt_R76_abs_le_one {a : ℝ} (ha_lo : 1 / 4 ≤ a) (ha_hi : a ≤ 7 / 8) :
    |(76 / 3046875 : ℝ) * (1710 * a ^ 4 + 23104 * a ^ 3 - 30573 * a ^ 2 - 23118 * a + 19349)| ≤ 1 := by
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = 7 - 8 * a := ⟨_, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ v : ℝ, v = 8 * a - 2 := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by linarith only [ha_hi, hu_def]
  have hv0 : 0 ≤ v := by linarith only [ha_lo, hv_def]
  rw [abs_le]; constructor
  · have hlo : 2560 * (3046875 + 76 * (1710 * a ^ 4 + 23104 * a ^ 3 - 30573 * a ^ 2 - 23118 * a + 19349)) =
        16223760 * u ^ 4 + 58286688 * v * u ^ 3 + 75984888 * v ^ 2 * u ^ 2 +
        43890616 * v ^ 3 * u + 10049881 * v ^ 4 := by rw [hu_def, hv_def]; ring
    have hnn : 0 ≤ 3046875 + 76 * (1710 * a ^ 4 + 23104 * a ^ 3 - 30573 * a ^ 2 - 23118 * a + 19349) := by
      have h := bernstein4_nat hu0 hv0 16223760 58286688 75984888 43890616 10049881
      simp only [Nat.cast_ofNat] at h; linarith only [hlo, h]
    have hR : 1 + (76 / 3046875 : ℝ) * (1710 * a ^ 4 + 23104 * a ^ 3 - 30573 * a ^ 2 - 23118 * a + 19349) =
        (3046875 + 76 * (1710 * a ^ 4 + 23104 * a ^ 3 - 30573 * a ^ 2 - 23118 * a + 19349)) / 3046875 := by ring
    have : 0 ≤ 1 + (76 / 3046875 : ℝ) * (1710 * a ^ 4 + 23104 * a ^ 3 - 30573 * a ^ 2 - 23118 * a + 19349) := by
      rw [hR]; exact div_nonneg hnn (by norm_num)
    linarith only [this]
  · have hhi : 2560 * (3046875 - 76 * (1710 * a ^ 4 + 23104 * a ^ 3 - 30573 * a ^ 2 - 23118 * a + 19349)) =
        8736240 * u ^ 4 + 41553312 * v * u ^ 3 + 73775112 * v ^ 2 * u ^ 2 +
        55949384 * v ^ 3 * u + 14910119 * v ^ 4 := by rw [hu_def, hv_def]; ring
    have hnn : 0 ≤ 3046875 - 76 * (1710 * a ^ 4 + 23104 * a ^ 3 - 30573 * a ^ 2 - 23118 * a + 19349) := by
      have h := bernstein4_nat hu0 hv0 8736240 41553312 73775112 55949384 14910119
      simp only [Nat.cast_ofNat] at h; linarith only [hhi, h]
    have hR : 1 - (76 / 3046875 : ℝ) * (1710 * a ^ 4 + 23104 * a ^ 3 - 30573 * a ^ 2 - 23118 * a + 19349) =
        (3046875 - 76 * (1710 * a ^ 4 + 23104 * a ^ 3 - 30573 * a ^ 2 - 23118 * a + 19349)) / 3046875 := by ring
    have : 0 ≤ 1 - (76 / 3046875 : ℝ) * (1710 * a ^ 4 + 23104 * a ^ 3 - 30573 * a ^ 2 - 23118 * a + 19349) := by
      rw [hR]; exact div_nonneg hnn (by norm_num)
    linarith only [this]

/-- Exact 1-Lipschitz bound on `rCont76` over ALL of `[0, 7/8]`! -/
lemma rCont76_lipschitz {a₁ a₂ : ℝ} (h1_lo : 0 ≤ a₁) (h1_hi : a₁ ≤ 7 / 8)
    (h2_lo : 0 ≤ a₂) (h2_hi : a₂ ≤ 7 / 8) :
    |rCont76 a₂ - rCont76 a₁| ≤ |a₂ - a₁| := by
  have hR_lip : ∀ x y : ℝ, 1 / 4 ≤ x → x ≤ y → y ≤ 7 / 8 → |R76 y - R76 x| ≤ y - x := by
    intro x y hx hxy hy
    by_cases heq : x = y
    · subst heq; simp
    · have hlt : x < y := lt_of_le_of_ne hxy heq
      have hcont : ContinuousOn R76 (Icc x y) := fun z _ => (hasDerivAt_R76 z).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope R76 _ hlt hcont (fun z _ => hasDerivAt_R76 z)
      have hd1 := hasDerivAt_R76_abs_le_one (le_trans hx (le_of_lt hc.1)) (le_trans (le_of_lt hc.2) hy)
      rw [hslope, abs_div, _root_.abs_of_pos (sub_pos.mpr hlt), div_le_one (sub_pos.mpr hlt)] at hd1
      exact hd1
  have hramp_lip : ∀ x y : ℝ, |ramp76 y - ramp76 x| ≤ |y - x| := by
    intro x y
    have hdiff : ramp76 y - ramp76 x = (6783 / 20800 : ℝ) * (y - x) := by unfold ramp76; ring
    rw [hdiff, abs_mul, _root_.abs_of_nonneg (by norm_num)]
    nlinarith only [abs_nonneg (y - x)]
  -- WLOG `a₁ ≤ a₂` via symmetry!
  have hord : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 7 / 8 → |rCont76 y - rCont76 x| ≤ y - x := by
    intro x y hx hxy hy
    have hseam1 : ramp76 (23 / 100) = 0 := rCont76_seams.1
    have hseam2 : ramp76 (1 / 4) = R76 (1 / 4) := rCont76_seams.2
    have h23_14 : (23 / 100 : ℝ) ≤ 1 / 4 := by norm_num
    by_cases hx1 : x ≤ 23 / 100
    · have hrx : rCont76 x = 0 := by unfold rCont76; rw [if_pos hx1]
      rw [hrx, sub_zero]
      by_cases hy1 : y ≤ 23 / 100
      · have hry : rCont76 y = 0 := by unfold rCont76; rw [if_pos hy1]
        rw [hry, abs_zero]; linarith only [hxy]
      · by_cases hy2 : y ≤ 1 / 4
        · have hry : rCont76 y = ramp76 y := by unfold rCont76; rw [if_neg hy1, if_pos hy2]
          rw [hry, show ramp76 y = ramp76 y - ramp76 (23 / 100) by rw [hseam1, sub_zero]]
          have h1 := hramp_lip (23 / 100) y
          rw [_root_.abs_of_nonneg (by linarith only [hy1] : (0 : ℝ) ≤ y - 23 / 100)] at h1
          linarith only [h1, hx1]
        · have hry : rCont76 y = R76 y := by unfold rCont76; rw [if_neg hy1, if_neg hy2]
          rw [hry]
          have h1 := hR_lip (1 / 4) y le_rfl (by linarith only [hy2]) hy
          have h2 := hramp_lip (23 / 100) (1 / 4)
          rw [_root_.abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4 - 23 / 100), hseam1, sub_zero, hseam2] at h2
          have htri : |R76 y| ≤ |R76 y - R76 (1 / 4)| + |R76 (1 / 4)| := by
            have := abs_add_le (R76 y - R76 (1 / 4)) (R76 (1 / 4)); simpa using this
          linarith only [htri, h1, h2, hx1]
    · by_cases hx2 : x ≤ 1 / 4
      · have hrx : rCont76 x = ramp76 x := by unfold rCont76; rw [if_neg hx1, if_pos hx2]
        have hy1 : ¬ y ≤ 23 / 100 := by linarith only [hx1, hxy]
        by_cases hy2 : y ≤ 1 / 4
        · have hry : rCont76 y = ramp76 y := by unfold rCont76; rw [if_neg hy1, if_pos hy2]
          rw [hrx, hry]; have h1 := hramp_lip x y
          rwa [_root_.abs_of_nonneg (by linarith only [hxy] : (0 : ℝ) ≤ y - x)] at h1
        · have hry : rCont76 y = R76 y := by unfold rCont76; rw [if_neg hy1, if_neg hy2]
          rw [hrx, hry]
          have h1 := hR_lip (1 / 4) y le_rfl (by linarith only [hy2]) hy
          have h2 := hramp_lip x (1 / 4)
          rw [_root_.abs_of_nonneg (by linarith only [hx2] : (0 : ℝ) ≤ 1 / 4 - x), hseam2] at h2
          have htri : |R76 y - ramp76 x| ≤ |R76 y - R76 (1 / 4)| + |R76 (1 / 4) - ramp76 x| := by
            have := abs_add_le (R76 y - R76 (1 / 4)) (R76 (1 / 4) - ramp76 x); simpa using this
          linarith only [htri, h1, h2]
      · have hrx : rCont76 x = R76 x := by unfold rCont76; rw [if_neg hx1, if_neg hx2]
        have hry : rCont76 y = R76 y := by
          unfold rCont76; rw [if_neg (by linarith only [hx1, hxy]), if_neg (by linarith only [hx2, hxy])]
        rw [hrx, hry]; exact hR_lip x y (by linarith only [hx2]) hxy hy
  rcases le_total a₁ a₂ with hle | hle
  · rw [_root_.abs_of_nonneg (sub_nonneg.mpr hle)]; exact hord a₁ a₂ h1_lo hle h2_hi
  · rw [abs_sub_comm, abs_sub_comm a₂ a₁, _root_.abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hord a₂ a₁ h2_lo hle h1_hi

/-- Exact `E'(u(a)) ≥ rCont76(a)` and `H'(u(a)) ≥ rCont76(a)` and `A_min(a) ≥ rCont76(a)` on `[0, 7/8]`! -/
lemma rCont76_dominance_bounds {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 7 / 8) :
    0 ≤ rCont76 a ∧ rCont76 a ≤ 1 / 12 ∧ rCont76 a ≤ (10 / 39 : ℝ) * (1 - a) ∧
    rCont76 a ≤ (5 / 78 : ℝ) * (3 - a) * (1 - a) * (1 + a) ∧
    rCont76 a ≤ a * (-16 * a ^ 9 + 50 * a ^ 8 + 115 * a ^ 7 - 100 * a ^ 6 - 160 * a ^ 5 +
        30 * a ^ 4 - 50 * a ^ 3 + 200 * a + 100) / (390 * (1 - a) ^ 3 * (1 + a) ^ 4) := by
  have h1ma : 0 < 1 - a := by linarith only [ha1]
  have h1pa : 0 < 1 + a := by linarith only [ha0]
  have hP9_nn := (algebraic_40_117_neg_region_positivity ha0 (by linarith only [ha1])).2.2
  have hE_nn : 0 ≤ a * (-16 * a ^ 9 + 50 * a ^ 8 + 115 * a ^ 7 - 100 * a ^ 6 - 160 * a ^ 5 +
      30 * a ^ 4 - 50 * a ^ 3 + 200 * a + 100) / (390 * (1 - a) ^ 3 * (1 + a) ^ 4) := by positivity
  -- Helper: on `[23/100, 7/8]`, `P9(a) ≥ 135` via 5ms pure-integer identity!
  have hP9_ge : 23 / 100 ≤ a → 135 ≤ -16 * a ^ 9 + 50 * a ^ 8 + 115 * a ^ 7 - 100 * a ^ 6 -
      160 * a ^ 5 + 30 * a ^ 4 - 50 * a ^ 3 + 200 * a + 100 := by
    intro hlo
    obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = 1 - a := ⟨_, rfl⟩
    obtain ⟨x, hx_def⟩ : ∃ x : ℝ, x = 7 * a - 2 * b := ⟨_, rfl⟩
    have hb0 : 0 ≤ b := by linarith only [ha1, hb_def]
    have hx0 : 0 ≤ x := by linarith only [hlo, hb_def, hx_def]
    have hQ4 : 0 ≤ -35 * b ^ 4 - 115 * a * b ^ 3 + 340 * a ^ 2 * b ^ 2 + 2610 * a ^ 3 * b + 6520 * a ^ 4 := by
      have hid : 2401 * (-35 * b ^ 4 - 115 * a * b ^ 3 + 340 * a ^ 2 * b ^ 2 + 2610 * a ^ 3 * b + 6520 * a ^ 4) =
          154195 * b ^ 4 + 455075 * x * b ^ 3 + 282760 * x ^ 2 * b ^ 2 + 70430 * x ^ 3 * b + 6520 * x ^ 4 := by
        rw [hx_def]; ring
      have hnn : 0 ≤ 2401 * (-35 * b ^ 4 - 115 * a * b ^ 3 + 340 * a ^ 2 * b ^ 2 + 2610 * a ^ 3 * b + 6520 * a ^ 4) := by
        have h := bernstein4_nat hb0 hx0 154195 455075 282760 70430 6520
        simp only [Nat.cast_ofNat] at h; rw [hid]; exact h
      linarith only [hnn]
    have hsplit : (-16 * a ^ 9 + 50 * a ^ 8 + 115 * a ^ 7 - 100 * a ^ 6 - 160 * a ^ 5 +
        30 * a ^ 4 - 50 * a ^ 3 + 200 * a + 100) - 135 =
        b ^ 5 * (-35 * b ^ 4 - 115 * a * b ^ 3 + 340 * a ^ 2 * b ^ 2 + 2610 * a ^ 3 * b + 6520 * a ^ 4) +
        a ^ 5 * (8830 * b ^ 4 + 6820 * a * b ^ 3 + 2745 * a ^ 2 * b ^ 2 + 475 * a ^ 3 * b + 34 * a ^ 4) := by
      rw [hb_def]; ring
    have hrest : 0 ≤ a ^ 5 * (8830 * b ^ 4 + 6820 * a * b ^ 3 + 2745 * a ^ 2 * b ^ 2 +
        475 * a ^ 3 * b + 34 * a ^ 4) := by
      have h := bernstein4_nat hb0 ha0 8830 6820 2745 475 34
      simp only [Nat.cast_ofNat] at h; exact mul_nonneg (pow_nonneg ha0 5) h
    have hprod : 0 ≤ b ^ 5 * (-35 * b ^ 4 - 115 * a * b ^ 3 + 340 * a ^ 2 * b ^ 2 +
        2610 * a ^ 3 * b + 6520 * a ^ 4) := mul_nonneg (pow_nonneg hb0 5) hQ4
    linarith only [hsplit, hrest, hprod]
  -- Helper: `(1 - a)^3 * (1 + a)^4` is DECREASING on `[1/7, 1]`!
  have hden_anti : ∀ x y : ℝ, 1 / 7 ≤ x → x ≤ y → y ≤ 1 →
      (1 - y) ^ 3 * (1 + y) ^ 4 ≤ (1 - x) ^ 3 * (1 + x) ^ 4 := by
    intro x y hx hxy hy
    by_cases heq : x = y
    · subst heq; exact le_rfl
    · have hlt : x < y := lt_of_le_of_ne hxy heq
      have hder : ∀ z : ℝ, HasDerivAt (fun w : ℝ => (1 - w) ^ 3 * (1 + w) ^ 4)
          ((1 - z) ^ 2 * (1 + z) ^ 3 * (1 - 7 * z)) z := fun z => by
        have h1 := (((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).pow 3)
        have h2 := (((hasDerivAt_const z (1 : ℝ)).add (hasDerivAt_id z)).pow 4)
        convert h1.mul h2 using 1; simp only [id_eq, Nat.cast_ofNat]; ring
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun w : ℝ => (1 - w) ^ 3 * (1 + w) ^ 4) _
        hlt (fun z _ => (hder z).continuousAt.continuousWithinAt) (fun z _ => hder z)
      have hneg : (1 - c) ^ 2 * (1 + c) ^ 3 * (1 - 7 * c) ≤ 0 := by
        have h1 : 0 ≤ (1 - c) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (1 + c) ^ 3 := by
          have : 0 ≤ 1 + c := by linarith only [hx, hc.1]
          positivity
        have h3 : 1 - 7 * c ≤ 0 := by linarith only [hx, hc.1]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1 h2) h3
      rw [hslope, div_nonpos_iff] at hneg
      rcases hneg with ⟨_, hbad⟩ | ⟨hsub, _⟩
      · exfalso; linarith only [hlt, hbad]
      · linarith only [hsub]
  unfold rCont76
  split_ifs with h1 h2
  · exact ⟨le_rfl, by norm_num, by linarith only [h1ma], by
      have : 0 ≤ 3 - a := by linarith only [ha1]
      positivity, hE_nn⟩
  · have hr := ramp76_le_R76 (by linarith only [h1]) h2
    have hden_le : (1 - a) ^ 3 * (1 + a) ^ 4 ≤ (1 - 23 / 100 : ℝ) ^ 3 * (1 + 23 / 100) ^ 4 :=
      hden_anti (23 / 100) a (by norm_num) (by linarith only [h1]) (by linarith only [ha1])
    have hP9 := hP9_ge (by linarith only [h1])
    have hE_ge : (1 / 16 : ℝ) ≤ a * (-16 * a ^ 9 + 50 * a ^ 8 + 115 * a ^ 7 - 100 * a ^ 6 -
        160 * a ^ 5 + 30 * a ^ 4 - 50 * a ^ 3 + 200 * a + 100) / (390 * (1 - a) ^ 3 * (1 + a) ^ 4) := by
      rw [le_div_iff₀ (by positivity)]
      have hnum : (23 / 100 : ℝ) * 135 ≤ a * (-16 * a ^ 9 + 50 * a ^ 8 + 115 * a ^ 7 - 100 * a ^ 6 -
          160 * a ^ 5 + 30 * a ^ 4 - 50 * a ^ 3 + 200 * a + 100) :=
        mul_le_mul (by linarith only [h1]) hP9 (by norm_num) ha0
      have hconst : (1 / 16 : ℝ) * (390 * ((1 - 23 / 100 : ℝ) ^ 3 * (1 + 23 / 100) ^ 4)) ≤ (23 / 100 : ℝ) * 135 := by norm_num
      have hscaled : (1 / 16 : ℝ) * (390 * (1 - a) ^ 3 * (1 + a) ^ 4) ≤
          (1 / 16 : ℝ) * (390 * ((1 - 23 / 100 : ℝ) ^ 3 * (1 + 23 / 100) ^ 4)) := by linarith only [hden_le]
      linarith only [hscaled, hconst, hnum]
    refine ⟨hr.1, by linarith only [hr.2.2], by linarith only [hr.2.2, h2], ?_, by linarith only [hr.2.2, hE_ge]⟩
    have hA_lo : (5 / 78 : ℝ) * (3 - 1 / 4) * (1 - 1 / 4) * (1 + 23 / 100) ≤
        (5 / 78 : ℝ) * (3 - a) * (1 - a) * (1 + a) := by
      have h3 : (3 - 1 / 4 : ℝ) ≤ 3 - a := by linarith only [h2]
      have h4 : (1 - 1 / 4 : ℝ) ≤ 1 - a := by linarith only [h2]
      have h5 : (1 + 23 / 100 : ℝ) ≤ 1 + a := by linarith only [h1]
      have hp1 : (3 - 1 / 4 : ℝ) * (1 - 1 / 4) ≤ (3 - a) * (1 - a) :=
        mul_le_mul h3 h4 (by norm_num) (by linarith only [h3])
      have hp2 : (3 - 1 / 4 : ℝ) * (1 - 1 / 4) * (1 + 23 / 100) ≤ (3 - a) * (1 - a) * (1 + a) :=
        mul_le_mul hp1 h5 (by norm_num) (by linarith only [hp1])
      linarith only [hp2]
    linarith only [hr.2.2, hA_lo]
  · have hR := R76_bernstein_bounds (by linarith only [h2]) ha1
    have hden_le : (1 - a) ^ 3 * (1 + a) ^ 4 ≤ (1 - 1 / 4 : ℝ) ^ 3 * (1 + 1 / 4) ^ 4 :=
      hden_anti (1 / 4) a (by norm_num) (by linarith only [h2]) (by linarith only [ha1])
    have hP9 := hP9_ge (by linarith only [h2])
    have hE_ge : (1 / 12 : ℝ) ≤ a * (-16 * a ^ 9 + 50 * a ^ 8 + 115 * a ^ 7 - 100 * a ^ 6 -
        160 * a ^ 5 + 30 * a ^ 4 - 50 * a ^ 3 + 200 * a + 100) / (390 * (1 - a) ^ 3 * (1 + a) ^ 4) := by
      rw [le_div_iff₀ (by positivity)]
      have hnum : (1 / 4 : ℝ) * 135 ≤ a * (-16 * a ^ 9 + 50 * a ^ 8 + 115 * a ^ 7 - 100 * a ^ 6 -
          160 * a ^ 5 + 30 * a ^ 4 - 50 * a ^ 3 + 200 * a + 100) :=
        mul_le_mul (by linarith only [h2]) hP9 (by norm_num) ha0
      have hconst : (1 / 12 : ℝ) * (390 * ((1 - 1 / 4 : ℝ) ^ 3 * (1 + 1 / 4) ^ 4)) ≤ (1 / 4 : ℝ) * 135 := by norm_num
      have hscaled : (1 / 12 : ℝ) * (390 * (1 - a) ^ 3 * (1 + a) ^ 4) ≤
          (1 / 12 : ℝ) * (390 * ((1 - 1 / 4 : ℝ) ^ 3 * (1 + 1 / 4) ^ 4)) := by linarith only [hden_le]
      linarith only [hscaled, hconst, hnum]
    exact ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2, le_trans hR.2.1 hE_ge⟩

/-- Exact `uParam` monotonicity & lower slope bound `u'(a) > 1/1024` on `[0, 7/8]`. -/
lemma uParam_deriv_gt_inv1024 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 7 / 8) :
    (1 / 1024 : ℝ) < (10 / 13 : ℝ) * (1 - a) ^ 3 * (1 + a) := by
  have h1 : (1 / 8 : ℝ) ≤ 1 - a := by linarith only [ha1]
  have h2 : (1 : ℝ) ≤ 1 + a := by linarith only [ha0]
  have h3 : (1 / 8 : ℝ) ^ 3 ≤ (1 - a) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  nlinarith only [h2, h3]

lemma uParam_strictMono_78 {a₁ a₂ : ℝ} (h1_lo : 0 ≤ a₁) (h2_hi : a₂ ≤ 7 / 8) (hlt : a₁ < a₂) :
    uParam a₁ < uParam a₂ ∧ (1 / 1024 : ℝ) * (a₂ - a₁) < uParam a₂ - uParam a₁ := by
  have hcont : ContinuousOn uParam (Icc a₁ a₂) := fun z hz =>
    (algebraic_40_117_derivatives z (by linarith only [h1_lo, hz.1])).1.continuousAt.continuousWithinAt
  have hdiff : ∀ z ∈ Ioo a₁ a₂, HasDerivAt uParam ((10 / 13 : ℝ) * (1 - z) ^ 3 * (1 + z)) z := fun z hz =>
    (algebraic_40_117_derivatives z (by linarith only [h1_lo, hz.1])).1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope uParam _ hlt hcont hdiff
  have hd_gt := uParam_deriv_gt_inv1024 (le_trans h1_lo (le_of_lt hc.1)) (le_trans (le_of_lt hc.2) h2_hi)
  rw [hslope, lt_div_iff₀ (sub_pos.mpr hlt)] at hd_gt
  exact ⟨by nlinarith only [hd_gt, hlt], hd_gt⟩

/-- Existence of a unique preimage `a ∈ [0, 7/8]` for every `u ∈ [10/13, lam78]`. -/
lemma exists_a_of_u {u : ℝ} (hu_lo : 10 / 13 ≤ u) (hu_hi : u ≤ lam78) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 7 / 8 ∧ uParam a = u := by
  have hcont : ContinuousOn uParam (Icc (0 : ℝ) (7 / 8)) := fun z hz =>
    (algebraic_40_117_derivatives z (by linarith only [hz.1])).1.continuousAt.continuousWithinAt
  have hmem : u ∈ Icc (uParam 0) (uParam (7 / 8)) := by
    rw [algebraic_40_117_endpoints_and_seams.1]; exact ⟨hu_lo, hu_hi⟩
  obtain ⟨a, ⟨ha0, ha1⟩, hau⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 7 / 8) hcont hmem
  exact ⟨a, ha0, ha1, hau⟩

/-- Inverse map `aOfU u ∈ [0, 7/8]` on `u ∈ [10/13, lam78]` (defaulting to `0` outside). -/
noncomputable def aOfU (u : ℝ) : ℝ :=
  if h : 10 / 13 ≤ u ∧ u ≤ lam78 then Classical.choose (exists_a_of_u h.1 h.2) else 0

lemma aOfU_spec {u : ℝ} (hu_lo : 10 / 13 ≤ u) (hu_hi : u ≤ lam78) :
    0 ≤ aOfU u ∧ aOfU u ≤ 7 / 8 ∧ uParam (aOfU u) = u := by
  unfold aOfU; rw [dif_pos ⟨hu_lo, hu_hi⟩]
  exact Classical.choose_spec (exists_a_of_u hu_lo hu_hi)

lemma aOfU_uParam {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 7 / 8) :
    aOfU (uParam a) = a := by
  have hu_lo : 10 / 13 ≤ uParam a := by
    rw [← algebraic_40_117_endpoints_and_seams.1]
    rcases eq_or_lt_of_le ha0 with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (uParam_strictMono_78 le_rfl ha1 hlt).1
  have hu_hi : uParam a ≤ lam78 := by
    unfold lam78
    rcases eq_or_lt_of_le ha1 with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (uParam_strictMono_78 ha0 le_rfl hlt).1
  have hs := aOfU_spec hu_lo hu_hi
  rcases lt_trichotomy (aOfU (uParam a)) a with hlt | heq | hgt
  · exfalso; have := (uParam_strictMono_78 hs.1 ha1 hlt).1; linarith only [this, hs.2.2]
  · exact heq
  · exfalso; have := (uParam_strictMono_78 ha0 hs.2.1 hgt).1; linarith only [this, hs.2.2]

lemma aOfU_mono_and_lip {u₁ u₂ : ℝ} (h1_lo : 10 / 13 ≤ u₁) (h2_hi : u₂ ≤ lam78) (hle : u₁ ≤ u₂) :
    aOfU u₁ ≤ aOfU u₂ ∧ aOfU u₂ - aOfU u₁ ≤ 1024 * (u₂ - u₁) := by
  have hs1 := aOfU_spec h1_lo (le_trans hle h2_hi)
  have hs2 := aOfU_spec (le_trans h1_lo hle) h2_hi
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact ⟨le_rfl, by simp⟩
  · have ha_lt : aOfU u₁ < aOfU u₂ := by
      by_contra hge; push_neg at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · linarith only [hlt, hs1.2.2, hs2.2.2, congrArg uParam heq]
      · have := (uParam_strictMono_78 hs2.1 hs1.2.1 hgt).1; linarith only [this, hlt, hs1.2.2, hs2.2.2]
    have hdiff := (uParam_strictMono_78 hs1.1 hs2.2.1 ha_lt).2
    rw [hs1.2.2, hs2.2.2] at hdiff
    exact ⟨le_of_lt ha_lt, by linarith only [hdiff]⟩

/-! ### Part 2: Extended Potential Profiles `fExt`, `HExt`, `BExt`, `EExt`, `JExt`, `PhiGamma` -/

noncomputable def fExt (u : ℝ) : ℝ :=
  if u ≤ 10 / 13 then (39 / 40 : ℝ) * u ^ 2 else fParam (aOfU u)

noncomputable def HExt (u : ℝ) : ℝ :=
  if u ≤ 10 / 13 then (5 / 13 : ℝ) * u else HParam (aOfU u)

noncomputable def BExt (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 10 / 13 then (10 / 39 : ℝ) / u else BParam (aOfU u)

noncomputable def EExt (u : ℝ) : ℝ :=
  if u ≤ 10 / 13 then 0 else EParam (aOfU u)

noncomputable def JExt (u : ℝ) : ℝ :=
  if u ≤ 10 / 13 then 0 else JCont76 (aOfU u)

noncomputable def rExt (u : ℝ) : ℝ :=
  if u ≤ 10 / 13 then 0 else rCont76 (aOfU u)

/-- Extended clean potential `PhiGamma γ u w = Φ(u, w) - γ * JExt(u)` (`γ = 0` for All-`T`, `γ = 1` for Deep R2). -/
noncomputable def PhiGamma (γ u w : ℝ) : ℝ :=
  (if 0 ≤ w then HExt u - BExt u * (u - w) ^ 2 / 2
   else EExt u + (10 / 39 : ℝ) * (u + w)) - γ * JExt u

/-- Seam continuity of `fExt, HExt, BExt, EExt, JExt` at `u = 10/13` and `w = 0`. -/
lemma ext_at_u0 :
    fExt (10 / 13) = fParam 0 ∧ HExt (10 / 13) = HParam 0 ∧
    BExt (10 / 13) = BParam 0 ∧ EExt (10 / 13) = EParam 0 ∧ JExt (10 / 13) = JCont76 0 := by
  have he := algebraic_40_117_endpoints_and_seams
  unfold fExt HExt BExt EExt JExt JCont76
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [if_pos le_rfl, he.2.2.1]
  · rw [if_pos le_rfl, he.2.2.2.2.1]
  · rw [if_neg (by norm_num), if_pos le_rfl, he.2.2.2.2.2.2.1]
  · rw [if_pos le_rfl, he.2.2.2.2.2.2.2.2]
  · rw [if_pos le_rfl, if_pos (by norm_num)]

lemma PhiGamma_w0 (_γ u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ lam78) :
    HExt u - BExt u * u ^ 2 / 2 = EExt u + (10 / 39 : ℝ) * u := by
  unfold HExt BExt EExt
  by_cases h0 : u = 0
  · subst h0; norm_num
  · have hpos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
    by_cases hle : u ≤ 10 / 13
    · rw [if_pos hle, if_neg (not_le_of_gt hpos), if_pos hle, if_pos hle]
      field_simp [ne_of_gt hpos]; ring
    · push_neg at hle
      rw [if_neg (not_le_of_gt hle), if_neg (not_le_of_gt hpos), if_neg (not_le_of_gt hle), if_neg (not_le_of_gt hle)]
      have hs := aOfU_spec (le_of_lt hle) hu1
      unfold EParam; rw [hs.2.2]; ring

/-- **Cauchy MVT Ratio Lemma on `uParam`:**
    For ANY `g` continuous on `[a₁, a₂]` with derivative `g'` on `(a₁, a₂)`,
    there exists `c ∈ (a₁, a₂)` such that
      `g a₂ - g a₁ = (uParam a₂ - uParam a₁) * (g' c / ((10/13) * (1 - c)^3 * (1 + c)))`! -/
lemma cauchy_mvt_on_uParam (g g' : ℝ → ℝ) {a₁ a₂ : ℝ}
    (ha1 : 0 ≤ a₁) (ha2 : a₂ ≤ 7 / 8) (hlt : a₁ < a₂)
    (hg_cont : ContinuousOn g (Icc a₁ a₂))
    (hg_diff : ∀ z ∈ Ioo a₁ a₂, HasDerivAt g (g' z) z) :
    ∃ c ∈ Ioo a₁ a₂,
      g a₂ - g a₁ = (uParam a₂ - uParam a₁) * (g' c / ((10 / 13 : ℝ) * (1 - c) ^ 3 * (1 + c))) := by
  have hu_cont : ContinuousOn uParam (Icc a₁ a₂) := fun z hz =>
    (algebraic_40_117_derivatives z (by linarith only [ha1, hz.1])).1.continuousAt.continuousWithinAt
  have hu_diff : ∀ z ∈ Ioo a₁ a₂, HasDerivAt uParam ((10 / 13 : ℝ) * (1 - z) ^ 3 * (1 + z)) z :=
    fun z hz => (algebraic_40_117_derivatives z (by linarith only [ha1, hz.1])).1
  obtain ⟨c, hc, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope uParam _ hlt hu_cont hu_diff g _ hg_cont hg_diff
  have hup_pos : 0 < (10 / 13 : ℝ) * (1 - c) ^ 3 * (1 + c) := by
    have h1 := uParam_deriv_gt_inv1024 (le_trans ha1 (le_of_lt hc.1)) (le_trans (le_of_lt hc.2) ha2)
    linarith only [h1]
  refine ⟨c, hc, ?_⟩
  rw [← mul_div_assoc, eq_div_iff (ne_of_gt hup_pos)]
  exact hrat

/-- Helper: glue left (`Iic`) and right (`Ici`) derivatives into a full `HasDerivAt`. -/
private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {a d : ℝ}
    (hL : HasDerivWithinAt f d (Iic a) a) (hR : HasDerivWithinAt f d (Ici a) a) :
    HasDerivAt f d a := by
  have hu : HasDerivWithinAt f d (Iic a ∪ Ici a) a := hL.union hR
  rw [Iic_union_Ici] at hu
  exact hasDerivWithinAt_univ.mp hu

/-- `C^1` derivative of `JCont76` on `(0, 7/8)`! -/
lemma hasDerivAt_JCont76 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 7 / 8) :
    HasDerivAt JCont76 ((10 / 13 : ℝ) * (1 - a) ^ 3 * (1 + a) * rCont76 a) a := by
  by_cases h1 : a < 23 / 100
  · have hloc : JCont76 =ᶠ[nhds a] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds h1] with x hx
      unfold JCont76; rw [if_pos (le_of_lt hx)]
    rw [show rCont76 a = 0 by unfold rCont76; rw [if_pos (le_of_lt h1)], mul_zero]
    exact (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq hloc
  · by_cases h1e : a = 23 / 100
    · subst h1e
      have hr0 : rCont76 (23 / 100) = 0 := by unfold rCont76; rw [if_pos le_rfl]
      rw [hr0, mul_zero]
      apply hasDerivAt_of_Iic_Ici
      · have hloc : JCont76 =ᶠ[nhdsWithin (23 / 100) (Iic (23 / 100))] fun _ => (0 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with x hx
          unfold JCont76; rw [if_pos (Set.mem_Iic.mp hx)]
        exact (hasDerivAt_const (23 / 100 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hloc
          (by unfold JCont76; rw [if_pos le_rfl])
      · have hloc : JCont76 =ᶠ[nhdsWithin (23 / 100) (Ici (23 / 100))] Jramp76 := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (23 / 100 : ℝ) < 1 / 4))] with x hx1 hx2
          unfold JCont76
          by_cases h : x ≤ 23 / 100
          · have : x = 23 / 100 := le_antisymm h hx1
            subst this; rw [if_pos le_rfl, Jramp76_endpoints.1]
          · rw [if_neg h, if_pos (le_of_lt hx2)]
        have hder := (hasDerivAt_Jramp76 (23 / 100)).hasDerivWithinAt (s := Ici (23 / 100))
        rw [rCont76_seams.1, mul_zero] at hder
        exact hder.congr_of_eventuallyEq hloc (by unfold JCont76; rw [if_pos le_rfl, Jramp76_endpoints.1])
    · have h1gt : 23 / 100 < a := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h1e)
      by_cases h2 : a < 1 / 4
      · have hloc : JCont76 =ᶠ[nhds a] Jramp76 := by
          filter_upwards [lt_mem_nhds h1gt, gt_mem_nhds h2] with x hx1 hx2
          unfold JCont76; rw [if_neg (not_le_of_gt hx1), if_pos (le_of_lt hx2)]
        rw [show rCont76 a = ramp76 a by unfold rCont76; rw [if_neg (not_le_of_gt h1gt), if_pos (le_of_lt h2)]]
        exact (hasDerivAt_Jramp76 a).congr_of_eventuallyEq hloc
      · by_cases h2e : a = 1 / 4
        · subst h2e
          have hr1 : rCont76 (1 / 4) = ramp76 (1 / 4) := by
            unfold rCont76; rw [if_neg (by norm_num), if_pos le_rfl]
          rw [hr1]
          apply hasDerivAt_of_Iic_Ici
          · have hloc : JCont76 =ᶠ[nhdsWithin (1 / 4) (Iic (1 / 4))] Jramp76 := by
              filter_upwards [self_mem_nhdsWithin,
                nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (23 / 100 : ℝ) < 1 / 4))] with x hx1 hx2
              unfold JCont76; rw [if_neg (not_le_of_gt hx2), if_pos (Set.mem_Iic.mp hx1)]
            exact (hasDerivAt_Jramp76 (1 / 4)).hasDerivWithinAt.congr_of_eventuallyEq hloc
              (by unfold JCont76; rw [if_neg (by norm_num), if_pos le_rfl])
          · have hloc : JCont76 =ᶠ[nhdsWithin (1 / 4) (Ici (1 / 4))] fun x => Jramp76 (1 / 4) + J76Poly x := by
              filter_upwards [self_mem_nhdsWithin] with x hx
              have hx' : (1 / 4 : ℝ) ≤ x := Set.mem_Ici.mp hx
              unfold JCont76; rw [if_neg (by linarith only [hx'])]
              by_cases h : x ≤ 1 / 4
              · have : x = 1 / 4 := le_antisymm h hx'
                subst this; rw [if_pos le_rfl, J76Poly_endpoints.1, add_zero]
              · rw [if_neg h]
            have hder := ((hasDerivAt_const (1 / 4 : ℝ) (Jramp76 (1 / 4))).add
              (hasDerivAt_J76Poly (1 / 4))).hasDerivWithinAt (s := Ici (1 / 4))
            rw [zero_add, ← rCont76_seams.2] at hder
            exact hder.congr_of_eventuallyEq hloc
              (by unfold JCont76; rw [if_neg (by norm_num), if_pos le_rfl, J76Poly_endpoints.1, add_zero])
        · have h2gt : 1 / 4 < a := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h2e)
          have hloc : JCont76 =ᶠ[nhds a] fun x => Jramp76 (1 / 4) + J76Poly x := by
            filter_upwards [lt_mem_nhds h2gt] with x hx
            unfold JCont76; rw [if_neg (by linarith only [hx]), if_neg (not_le_of_gt hx)]
          rw [show rCont76 a = R76 a by unfold rCont76; rw [if_neg (by linarith only [h2gt]), if_neg (not_le_of_gt h2gt)]]
          have hder := (hasDerivAt_const a (Jramp76 (1 / 4))).add (hasDerivAt_J76Poly a)
          rw [zero_add] at hder
          exact hder.congr_of_eventuallyEq hloc

lemma continuousOn_JCont76 : ContinuousOn JCont76 (Icc (0 : ℝ) (7 / 8)) := by
  intro a ha
  by_cases ha0 : a = 0
  · subst ha0
    have hloc : JCont76 =ᶠ[nhds (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 23 / 100)] with x hx
      unfold JCont76; rw [if_pos (le_of_lt hx)]
    exact (continuousAt_const.congr hloc.symm).continuousWithinAt
  · by_cases ha1 : a = 7 / 8
    · subst ha1
      have hloc : JCont76 =ᶠ[nhds (7 / 8 : ℝ)] fun x => Jramp76 (1 / 4) + J76Poly x := by
        filter_upwards [lt_mem_nhds (by norm_num : (1 / 4 : ℝ) < 7 / 8)] with x hx
        unfold JCont76; rw [if_neg (by linarith only [hx]), if_neg (not_le_of_gt hx)]
      have hc : ContinuousAt (fun x => Jramp76 (1 / 4) + J76Poly x) (7 / 8) :=
        continuousAt_const.add (hasDerivAt_J76Poly (7 / 8)).continuousAt
      exact (hc.congr hloc.symm).continuousWithinAt
    · exact (hasDerivAt_JCont76 (lt_of_le_of_ne ha.1 (Ne.symm ha0)) (lt_of_le_of_ne ha.2 ha1)).continuousAt.continuousWithinAt

/-! ### Part 3: Finite-Difference & Slope Lemmas on `fExt`, `JExt`, `EExt`, `PhiGamma` -/

/-- Exact derivative of `fExt` on `[0, lam78]`: `2*(39/40)*u` for `u ≤ 10/13`, `(3/2)*(1 + aOfU u)` above. -/
noncomputable def fDeriv (u : ℝ) : ℝ :=
  if u ≤ 10 / 13 then 2 * (39 / 40 : ℝ) * u else (3 / 2 : ℝ) * (1 + aOfU u)

lemma fDeriv_mono {u₁ u₂ : ℝ} (h1 : 0 ≤ u₁) (h2 : u₂ ≤ lam78) (hle : u₁ ≤ u₂) :
    fDeriv u₁ ≤ fDeriv u₂ := by
  unfold fDeriv
  by_cases ha : u₁ ≤ 10 / 13 <;> by_cases hb : u₂ ≤ 10 / 13
  · rw [if_pos ha, if_pos hb]; linarith only [hle]
  · rw [if_pos ha, if_neg hb]
    have hs := aOfU_spec (by linarith only [hb]) h2
    linarith only [ha, hs.1]
  · exfalso; linarith only [hle, ha, hb]
  · rw [if_neg ha, if_neg hb]
    have hm := (aOfU_mono_and_lip (by linarith only [ha]) h2 hle).1
    linarith only [hm]

lemma fDeriv_ge_2nu {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ lam78) :
    2 * (39 / 40 : ℝ) * u ≤ fDeriv u := by
  unfold fDeriv
  split_ifs with hle
  · exact le_rfl
  · have hs := aOfU_spec (by linarith only [hle]) h1
    have h := (algebraic_40_117_neg_region_positivity hs.1 (by linarith only [hs.2.1])).1
    rwa [hs.2.2] at h

/-- **Exact Convexity of `fExt` on `[0, lam78]`:**
    `fDeriv u₁ * (u₂ - u₁) ≤ fExt u₂ - fExt u₁` for ALL `0 ≤ u₁ ≤ u₂ ≤ lam78`! -/
lemma fExt_sub_ge_fDeriv {u₁ u₂ : ℝ} (h0 : 0 ≤ u₁) (h2 : u₂ ≤ lam78) (hle : u₁ ≤ u₂) :
    fDeriv u₁ * (u₂ - u₁) ≤ fExt u₂ - fExt u₁ := by
  have hhigh : ∀ x y : ℝ, 10 / 13 ≤ x → x ≤ y → y ≤ lam78 →
      (3 / 2 : ℝ) * (1 + aOfU x) * (y - x) ≤ fParam (aOfU y) - fParam (aOfU x) := by
    intro x y hx hxy hy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hsx := aOfU_spec hx (le_trans hxy hy)
      have hsy := aOfU_spec (le_trans hx hxy) hy
      have halt : aOfU x < aOfU y := by
        have hm := (aOfU_mono_and_lip hx hy hxy).1
        rcases eq_or_lt_of_le hm with heq | hl
        · exfalso; linarith only [hlt, hsx.2.2, hsy.2.2, congrArg uParam heq]
        · exact hl
      obtain ⟨c, hc, hcmvt⟩ := cauchy_mvt_on_uParam fParam
        (fun z => (15 / 13 : ℝ) * (1 - z) ^ 3 * (1 + z) ^ 2) hsx.1 hsy.2.1 halt
        (fun z hz => (algebraic_40_117_derivatives z (by linarith only [hsx.1, hz.1])).2.1.continuousAt.continuousWithinAt)
        (fun z hz => (algebraic_40_117_derivatives z (by linarith only [hsx.1, hz.1])).2.1)
      rw [hsx.2.2, hsy.2.2] at hcmvt
      have h1mc : 0 < 1 - c := by linarith only [hsy.2.1, hc.2]
      have h1pc : 0 < 1 + c := by linarith only [hsx.1, hc.1]
      have hrat : (15 / 13 : ℝ) * (1 - c) ^ 3 * (1 + c) ^ 2 / ((10 / 13 : ℝ) * (1 - c) ^ 3 * (1 + c)) =
          (3 / 2 : ℝ) * (1 + c) := by field_simp [ne_of_gt h1mc, ne_of_gt h1pc]; ring
      rw [hrat] at hcmvt
      rw [hcmvt]
      have h1 : (3 / 2 : ℝ) * (1 + aOfU x) ≤ (3 / 2 : ℝ) * (1 + c) := by linarith only [hc.1]
      nlinarith only [h1, hlt]
  by_cases h2le : u₂ ≤ 10 / 13
  · have h1le : u₁ ≤ 10 / 13 := le_trans hle h2le
    unfold fExt fDeriv; rw [if_pos h1le, if_pos h2le, if_pos h1le]
    nlinarith only [hle]
  · push_neg at h2le
    by_cases h1le : u₁ ≤ 10 / 13
    · -- Split at `10/13`!
      have hlow : (39 / 40 : ℝ) * (10 / 13) ^ 2 - (39 / 40 : ℝ) * u₁ ^ 2 ≥
          2 * (39 / 40 : ℝ) * u₁ * (10 / 13 - u₁) := by nlinarith only [h1le]
      have hhi := hhigh (10 / 13) u₂ le_rfl (le_of_lt h2le) h2
      have ha0 : aOfU (10 / 13) = 0 := by
        rw [← algebraic_40_117_endpoints_and_seams.1]; exact aOfU_uParam le_rfl (by norm_num)
      rw [ha0, ← ext_at_u0.1] at hhi
      have hf0 : fExt (10 / 13) = (39 / 40 : ℝ) * (10 / 13) ^ 2 := by unfold fExt; rw [if_pos le_rfl]
      rw [hf0] at hhi
      unfold fExt fDeriv; rw [if_neg (not_le_of_gt h2le), if_pos h1le, if_pos h1le]
      have hslope_le : 2 * (39 / 40 : ℝ) * u₁ ≤ (3 / 2 : ℝ) * (1 + 0) := by linarith only [h1le]
      nlinarith only [hlow, hhi, hslope_le, h2le]
    · push_neg at h1le
      unfold fExt fDeriv; rw [if_neg (not_le_of_gt h2le), if_neg (not_le_of_gt h1le), if_neg (not_le_of_gt h1le)]
      exact hhigh u₁ u₂ (le_of_lt h1le) hle h2

lemma fExt_mono {u₁ u₂ : ℝ} (h0 : 0 ≤ u₁) (h2 : u₂ ≤ lam78) (hle : u₁ ≤ u₂) :
    fExt u₁ ≤ fExt u₂ := by
  have h := fExt_sub_ge_fDeriv h0 h2 hle
  have hd : 0 ≤ fDeriv u₁ := le_trans (by positivity) (fDeriv_ge_2nu h0 (le_trans hle h2))
  nlinarith only [h, hd, hle]

lemma fExt_bounds {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ lam78) :
    0 ≤ fExt u ∧ fExt u ≤ 6814011 / 6815744 := by
  have hf0 : fExt 0 = 0 := by unfold fExt; rw [if_pos (by norm_num)]; ring
  have hflam : fExt lam78 = 6814011 / 6815744 := by
    unfold fExt
    have hgt : 10 / 13 < lam78 := by rw [lam78_eq]; norm_num
    rw [if_neg (not_le_of_gt hgt)]
    unfold lam78; rw [aOfU_uParam (by norm_num) le_rfl]
    unfold fParam; norm_num
  exact ⟨by rw [← hf0]; exact fExt_mono le_rfl h1 h0,
         by rw [← hflam]; exact fExt_mono h0 le_rfl h1⟩

/-- Exact monotonicity & 1-Lipschitz bound on `JExt`: `0 ≤ JExt u₂ - JExt u₁ ≤ (1/12) * (u₂ - u₁) ≤ u₂ - u₁`! -/
lemma JExt_diff_bounds {u₁ u₂ : ℝ} (h0 : 0 ≤ u₁) (h2 : u₂ ≤ lam78) (hle : u₁ ≤ u₂) :
    0 ≤ JExt u₂ - JExt u₁ ∧ JExt u₂ - JExt u₁ ≤ (1 / 12 : ℝ) * (u₂ - u₁) := by
  have hhigh : ∀ x y : ℝ, 10 / 13 ≤ x → x ≤ y → y ≤ lam78 →
      0 ≤ JCont76 (aOfU y) - JCont76 (aOfU x) ∧
      JCont76 (aOfU y) - JCont76 (aOfU x) ≤ (1 / 12 : ℝ) * (y - x) := by
    intro x y hx hxy hy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hsx := aOfU_spec hx (le_trans hxy hy)
      have hsy := aOfU_spec (le_trans hx hxy) hy
      have halt : aOfU x < aOfU y := by
        have hm := (aOfU_mono_and_lip hx hy hxy).1
        rcases eq_or_lt_of_le hm with heq | hl
        · exfalso; linarith only [hlt, hsx.2.2, hsy.2.2, congrArg uParam heq]
        · exact hl
      obtain ⟨c, hc, hcmvt⟩ := cauchy_mvt_on_uParam JCont76
        (fun z => (10 / 13 : ℝ) * (1 - z) ^ 3 * (1 + z) * rCont76 z) hsx.1 hsy.2.1 halt
        (continuousOn_JCont76.mono (Icc_subset_Icc hsx.1 hsy.2.1))
        (fun z hz => hasDerivAt_JCont76 (lt_of_le_of_lt hsx.1 hz.1) (lt_of_lt_of_le hz.2 hsy.2.1))
      rw [hsx.2.2, hsy.2.2] at hcmvt
      have hup_pos : 0 < (10 / 13 : ℝ) * (1 - c) ^ 3 * (1 + c) := by
        have := uParam_deriv_gt_inv1024 (le_trans hsx.1 (le_of_lt hc.1)) (le_trans (le_of_lt hc.2) hsy.2.1)
        linarith only [this]
      have hrat : (10 / 13 : ℝ) * (1 - c) ^ 3 * (1 + c) * rCont76 c / ((10 / 13 : ℝ) * (1 - c) ^ 3 * (1 + c)) =
          rCont76 c := mul_div_cancel_left₀ _ (ne_of_gt hup_pos)
      rw [hrat] at hcmvt
      have hr := rCont76_dominance_bounds (le_trans hsx.1 (le_of_lt hc.1)) (le_trans (le_of_lt hc.2) hsy.2.1)
      rw [hcmvt]
      refine ⟨mul_nonneg (sub_nonneg.mpr hxy) hr.1, ?_⟩
      rw [mul_comm (1 / 12 : ℝ)]
      exact mul_le_mul_of_nonneg_left hr.2.1 (sub_nonneg.mpr hxy)
  by_cases h2le : u₂ ≤ 10 / 13
  · have h1le : u₁ ≤ 10 / 13 := le_trans hle h2le
    unfold JExt; rw [if_pos h1le, if_pos h2le, sub_self]
    exact ⟨le_rfl, by linarith only [hle]⟩
  · push_neg at h2le
    by_cases h1le : u₁ ≤ 10 / 13
    · have ha0 : aOfU (10 / 13) = 0 := by
        rw [← algebraic_40_117_endpoints_and_seams.1]; exact aOfU_uParam le_rfl (by norm_num)
      have hhi := hhigh (10 / 13) u₂ le_rfl (le_of_lt h2le) h2
      have hJ0 : JCont76 0 = 0 := by unfold JCont76; rw [if_pos (by norm_num)]
      rw [ha0, hJ0, sub_zero] at hhi
      unfold JExt; rw [if_neg (not_le_of_gt h2le), if_pos h1le, sub_zero]
      exact ⟨hhi.1, by linarith only [hhi.2, h1le]⟩
    · push_neg at h1le
      unfold JExt; rw [if_neg (not_le_of_gt h2le), if_neg (not_le_of_gt h1le)]
      exact hhigh u₁ u₂ (le_of_lt h1le) hle h2

/-- Exact monotonicity of `EExt - γ * JExt` and `HExt - γ * JExt` on `[0, lam78]` for `0 ≤ γ ≤ 1`! -/
lemma hasDerivAt_EParam (a : ℝ) (ha_ne : 1 + a ≠ 0) :
    HasDerivAt EParam
      (a * (-16 * a ^ 9 + 50 * a ^ 8 + 115 * a ^ 7 - 100 * a ^ 6 - 160 * a ^ 5 +
        30 * a ^ 4 - 50 * a ^ 3 + 200 * a + 100) / (507 * (1 + a) ^ 3)) a := by
  have hd := algebraic_40_117_derivatives a ha_ne
  unfold EParam
  have h1 := ((hd.2.2.2.mul (hd.1.pow 2)).div_const 2)
  have h2 := hd.1.const_mul (10 / 39 : ℝ)
  have h := (hd.2.2.1.sub h1).sub h2
  convert h using 1
  unfold uParam BParam
  simp only [Nat.cast_ofNat]
  field_simp [ha_ne]; ring

lemma EExt_sub_gamma_JExt_mono {γ u₁ u₂ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (h0 : 0 ≤ u₁) (h2 : u₂ ≤ lam78) (hle : u₁ ≤ u₂) :
    EExt u₁ - γ * JExt u₁ ≤ EExt u₂ - γ * JExt u₂ := by
  have hhigh : ∀ x y : ℝ, 10 / 13 ≤ x → x ≤ y → y ≤ lam78 →
      EParam (aOfU x) - γ * JCont76 (aOfU x) ≤ EParam (aOfU y) - γ * JCont76 (aOfU y) := by
    intro x y hx hxy hy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have hsx := aOfU_spec hx (le_trans hxy hy)
      have hsy := aOfU_spec (le_trans hx hxy) hy
      have halt : aOfU x < aOfU y := by
        have hm := (aOfU_mono_and_lip hx hy hxy).1
        rcases eq_or_lt_of_le hm with heq | hl
        · exfalso; linarith only [hlt, hsx.2.2, hsy.2.2, congrArg uParam heq]
        · exact hl
      have hcont : ContinuousOn (fun z => EParam z - γ * JCont76 z) (Icc (aOfU x) (aOfU y)) := by
        have hE : ContinuousOn EParam (Icc (aOfU x) (aOfU y)) := fun z hz =>
          (hasDerivAt_EParam z (by linarith only [hsx.1, hz.1])).continuousAt.continuousWithinAt
        exact hE.sub (continuousOn_const.mul (continuousOn_JCont76.mono (Icc_subset_Icc hsx.1 hsy.2.1)))
      have hdiff : ∀ z ∈ Ioo (aOfU x) (aOfU y), HasDerivAt (fun w => EParam w - γ * JCont76 w)
          (z * (-16 * z ^ 9 + 50 * z ^ 8 + 115 * z ^ 7 - 100 * z ^ 6 - 160 * z ^ 5 +
            30 * z ^ 4 - 50 * z ^ 3 + 200 * z + 100) / (507 * (1 + z) ^ 3) -
            γ * ((10 / 13 : ℝ) * (1 - z) ^ 3 * (1 + z) * rCont76 z)) z := fun z hz =>
        (hasDerivAt_EParam z (by linarith only [hsx.1, hz.1])).sub
          ((hasDerivAt_JCont76 (lt_of_le_of_lt hsx.1 hz.1) (lt_of_lt_of_le hz.2 hsy.2.1)).const_mul γ)
      obtain ⟨c, hc, hcmvt⟩ := cauchy_mvt_on_uParam _ _ hsx.1 hsy.2.1 halt hcont hdiff
      rw [hsx.2.2, hsy.2.2] at hcmvt
      have h1mc : 0 < 1 - c := by linarith only [hsy.2.1, hc.2]
      have h1pc : 0 < 1 + c := by linarith only [hsx.1, hc.1]
      have hrat : (c * (-16 * c ^ 9 + 50 * c ^ 8 + 115 * c ^ 7 - 100 * c ^ 6 - 160 * c ^ 5 +
            30 * c ^ 4 - 50 * c ^ 3 + 200 * c + 100) / (507 * (1 + c) ^ 3) -
            γ * ((10 / 13 : ℝ) * (1 - c) ^ 3 * (1 + c) * rCont76 c)) /
            ((10 / 13 : ℝ) * (1 - c) ^ 3 * (1 + c)) =
          c * (-16 * c ^ 9 + 50 * c ^ 8 + 115 * c ^ 7 - 100 * c ^ 6 - 160 * c ^ 5 +
            30 * c ^ 4 - 50 * c ^ 3 + 200 * c + 100) / (390 * (1 - c) ^ 3 * (1 + c) ^ 4) -
            γ * rCont76 c := by
        field_simp [ne_of_gt h1mc, ne_of_gt h1pc]; ring
      rw [hrat] at hcmvt
      have hdom := rCont76_dominance_bounds (le_trans hsx.1 (le_of_lt hc.1)) (le_trans (le_of_lt hc.2) hsy.2.1)
      have hslope_nn : 0 ≤ c * (-16 * c ^ 9 + 50 * c ^ 8 + 115 * c ^ 7 - 100 * c ^ 6 - 160 * c ^ 5 +
            30 * c ^ 4 - 50 * c ^ 3 + 200 * c + 100) / (390 * (1 - c) ^ 3 * (1 + c) ^ 4) -
            γ * rCont76 c := by nlinarith only [hdom.1, hdom.2.2.2.2, hγ0, hγ1]
      have hnn : 0 ≤ (y - x) * (c * (-16 * c ^ 9 + 50 * c ^ 8 + 115 * c ^ 7 - 100 * c ^ 6 - 160 * c ^ 5 +
            30 * c ^ 4 - 50 * c ^ 3 + 200 * c + 100) / (390 * (1 - c) ^ 3 * (1 + c) ^ 4) -
            γ * rCont76 c) := mul_nonneg (sub_nonneg.mpr hxy) hslope_nn
      linarith only [hcmvt, hnn]
  by_cases h2le : u₂ ≤ 10 / 13
  · have h1le : u₁ ≤ 10 / 13 := le_trans hle h2le
    simp only [EExt, JExt, if_pos h1le, if_pos h2le]; exact le_rfl
  · push_neg at h2le
    by_cases h1le : u₁ ≤ 10 / 13
    · have ha0 : aOfU (10 / 13) = 0 := by
        rw [← algebraic_40_117_endpoints_and_seams.1]; exact aOfU_uParam le_rfl (by norm_num)
      have hhi := hhigh (10 / 13) u₂ le_rfl (le_of_lt h2le) h2
      have hE0 : EParam 0 = 0 := algebraic_40_117_endpoints_and_seams.2.2.2.2.2.2.2.2
      have hJ0 : JCont76 0 = 0 := by unfold JCont76; rw [if_pos (by norm_num)]
      rw [ha0, hE0, hJ0, mul_zero, sub_zero] at hhi
      simp only [EExt, JExt, if_pos h1le, if_neg (not_le_of_gt h2le)]; linarith only [hhi]
    · push_neg at h1le
      simp only [EExt, JExt, if_neg (not_le_of_gt h1le), if_neg (not_le_of_gt h2le)]
      exact hhigh u₁ u₂ (le_of_lt h1le) hle h2

lemma HExt_sub_gamma_JExt_mono {γ u₁ u₂ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (h0 : 0 ≤ u₁) (h2 : u₂ ≤ lam78) (hle : u₁ ≤ u₂) :
    HExt u₁ - γ * JExt u₁ ≤ HExt u₂ - γ * JExt u₂ := by
  have hhigh : ∀ x y : ℝ, 10 / 13 ≤ x → x ≤ y → y ≤ lam78 →
      HParam (aOfU x) - γ * JCont76 (aOfU x) ≤ HParam (aOfU y) - γ * JCont76 (aOfU y) := by
    intro x y hx hxy hy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have hsx := aOfU_spec hx (le_trans hxy hy)
      have hsy := aOfU_spec (le_trans hx hxy) hy
      have halt : aOfU x < aOfU y := by
        have hm := (aOfU_mono_and_lip hx hy hxy).1
        rcases eq_or_lt_of_le hm with heq | hl
        · exfalso; linarith only [hlt, hsx.2.2, hsy.2.2, congrArg uParam heq]
        · exact hl
      have hcont : ContinuousOn (fun z => HParam z - γ * JCont76 z) (Icc (aOfU x) (aOfU y)) := by
        have hH : ContinuousOn HParam (Icc (aOfU x) (aOfU y)) := fun z hz =>
          (algebraic_40_117_derivatives z (by linarith only [hsx.1, hz.1])).2.2.1.continuousAt.continuousWithinAt
        exact hH.sub (continuousOn_const.mul (continuousOn_JCont76.mono (Icc_subset_Icc hsx.1 hsy.2.1)))
      have hdiff : ∀ z ∈ Ioo (aOfU x) (aOfU y), HasDerivAt (fun w => HParam w - γ * JCont76 w)
          ((100 / 507 : ℝ) * (1 - z) ^ 4 * (1 + z) -
            γ * ((10 / 13 : ℝ) * (1 - z) ^ 3 * (1 + z) * rCont76 z)) z := fun z hz =>
        (algebraic_40_117_derivatives z (by linarith only [hsx.1, hz.1])).2.2.1.sub
          ((hasDerivAt_JCont76 (lt_of_le_of_lt hsx.1 hz.1) (lt_of_lt_of_le hz.2 hsy.2.1)).const_mul γ)
      obtain ⟨c, hc, hcmvt⟩ := cauchy_mvt_on_uParam _ _ hsx.1 hsy.2.1 halt hcont hdiff
      rw [hsx.2.2, hsy.2.2] at hcmvt
      have h1mc : 0 < 1 - c := by linarith only [hsy.2.1, hc.2]
      have h1pc : 0 < 1 + c := by linarith only [hsx.1, hc.1]
      have hrat : ((100 / 507 : ℝ) * (1 - c) ^ 4 * (1 + c) -
            γ * ((10 / 13 : ℝ) * (1 - c) ^ 3 * (1 + c) * rCont76 c)) /
            ((10 / 13 : ℝ) * (1 - c) ^ 3 * (1 + c)) =
          (10 / 39 : ℝ) * (1 - c) - γ * rCont76 c := by
        field_simp [ne_of_gt h1mc, ne_of_gt h1pc]; ring
      rw [hrat] at hcmvt
      have hdom := rCont76_dominance_bounds (le_trans hsx.1 (le_of_lt hc.1)) (le_trans (le_of_lt hc.2) hsy.2.1)
      have hslope_nn : 0 ≤ (10 / 39 : ℝ) * (1 - c) - γ * rCont76 c := by
        nlinarith only [hdom.1, hdom.2.2.1, hγ0, hγ1]
      have hnn := mul_nonneg (sub_nonneg.mpr hxy) hslope_nn
      linarith only [hcmvt, hnn]
  by_cases h2le : u₂ ≤ 10 / 13
  · have h1le : u₁ ≤ 10 / 13 := le_trans hle h2le
    simp only [HExt, JExt, if_pos h1le, if_pos h2le]; linarith only [hle]
  · push_neg at h2le
    by_cases h1le : u₁ ≤ 10 / 13
    · have ha0 : aOfU (10 / 13) = 0 := by
        rw [← algebraic_40_117_endpoints_and_seams.1]; exact aOfU_uParam le_rfl (by norm_num)
      have hhi := hhigh (10 / 13) u₂ le_rfl (le_of_lt h2le) h2
      have hH0 : HParam 0 = (5 / 13 : ℝ) * (10 / 13) := algebraic_40_117_endpoints_and_seams.2.2.2.2.1
      have hJ0 : JCont76 0 = 0 := by unfold JCont76; rw [if_pos (by norm_num)]
      rw [ha0, hH0, hJ0, mul_zero, sub_zero] at hhi
      simp only [HExt, JExt, if_pos h1le, if_neg (not_le_of_gt h2le)]; linarith only [hhi, h1le]
    · push_neg at h1le
      simp only [HExt, JExt, if_neg (not_le_of_gt h1le), if_neg (not_le_of_gt h2le)]
      exact hhigh u₁ u₂ (le_of_lt h1le) hle h2

lemma BExt_nonneg_and_mul_u_le_K {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ lam78) :
    0 ≤ BExt u ∧ BExt u * u ≤ 10 / 39 := by
  unfold BExt
  by_cases hu0 : u ≤ 0
  · rw [if_pos hu0]; norm_num
  · push_neg at hu0
    rw [if_neg (not_le_of_gt hu0)]
    by_cases hle : u ≤ 10 / 13
    · rw [if_pos hle]
      exact ⟨div_nonneg (by norm_num) (le_of_lt hu0), by rw [div_mul_cancel₀ _ (ne_of_gt hu0)]⟩
    · push_neg at hle
      rw [if_neg (not_le_of_gt hle)]
      have hs := aOfU_spec (le_of_lt hle) h1
      set a := aOfU u
      have h1pa : 0 < 1 + a := by linarith only [hs.1]
      refine ⟨by unfold BParam; positivity, ?_⟩
      rw [← hs.2.2]; unfold BParam uParam
      have hd : (10 / 39 : ℝ) - 1 / (3 * (1 + a) ^ 2) *
          ((5 / 13 : ℝ) * (2 + 2 * a - 2 * a ^ 2 + a ^ 4 - (2 / 5) * a ^ 5)) =
          a * (10 + 15 * a + 5 * a * (1 - a ^ 2) + 2 * a ^ 4) / (39 * (1 + a) ^ 2) := by
        field_simp [ne_of_gt h1pa]; ring
      have h1ma2 : 0 ≤ 1 - a ^ 2 := by nlinarith only [hs.1, hs.2.1]
      have hnn : 0 ≤ a * (10 + 15 * a + 5 * a * (1 - a ^ 2) + 2 * a ^ 4) / (39 * (1 + a) ^ 2) := by
        have ha0 := hs.1; positivity
      linarith only [hd, hnn]

/-- Uniform bounds `0 ≤ PhiGamma γ u w ≤ HParam (7/8) - γ * JCont76 (7/8)` on `0 ≤ u ≤ lam78`, `|w| ≤ u`. -/
lemma PhiGamma_bounds {γ u w : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ lam78) (hw_lo : -u ≤ w) (hw_hi : w ≤ u) :
    0 ≤ PhiGamma γ u w ∧ PhiGamma γ u w ≤ HParam (7 / 8) - γ * JCont76 (7 / 8) := by
  have hEJ_nn : 0 ≤ EExt u - γ * JExt u := by
    have h0 := EExt_sub_gamma_JExt_mono hγ0 hγ1 le_rfl hu1 hu0
    have hz : EExt 0 - γ * JExt 0 = 0 := by unfold EExt JExt; rw [if_pos (by norm_num), if_pos (by norm_num)]; ring
    linarith only [h0, hz]
  have hHJ_le : HExt u - γ * JExt u ≤ HParam (7 / 8) - γ * JCont76 (7 / 8) := by
    have h1 := HExt_sub_gamma_JExt_mono hγ0 hγ1 hu0 le_rfl hu1
    have hlam : HExt lam78 - γ * JExt lam78 = HParam (7 / 8) - γ * JCont76 (7 / 8) := by
      have hgt : 10 / 13 < lam78 := by rw [lam78_eq]; norm_num
      unfold HExt JExt; rw [if_neg (not_le_of_gt hgt), if_neg (not_le_of_gt hgt)]
      unfold lam78; rw [aOfU_uParam (by norm_num) le_rfl]
    linarith only [h1, hlam]
  have hB := (BExt_nonneg_and_mul_u_le_K hu0 hu1).1
  unfold PhiGamma
  split_ifs with hw
  · have hsq_le : (u - w) ^ 2 ≤ u ^ 2 := by nlinarith only [hw, hw_hi, hu0]
    have hlow : HExt u - BExt u * u ^ 2 / 2 ≤ HExt u - BExt u * (u - w) ^ 2 / 2 := by
      nlinarith only [hB, hsq_le]
    rw [PhiGamma_w0 γ u hu0 hu1] at hlow
    have hhi : HExt u - BExt u * (u - w) ^ 2 / 2 ≤ HExt u := by nlinarith only [hB, sq_nonneg (u - w)]
    exact ⟨by linarith only [hlow, hEJ_nn, hu0], by linarith only [hhi, hHJ_le]⟩
  · push_neg at hw
    have hhi : EExt u + (10 / 39 : ℝ) * (u + w) ≤ EExt u + (10 / 39 : ℝ) * u := by linarith only [hw]
    rw [← PhiGamma_w0 γ u hu0 hu1] at hhi
    have hhi2 : HExt u - BExt u * u ^ 2 / 2 ≤ HExt u := by nlinarith only [hB, sq_nonneg u]
    exact ⟨by linarith only [hEJ_nn, hw_lo], by linarith only [hhi, hhi2, hHJ_le]⟩

/-- Monotonicity of `PhiGamma γ u w` in `w` (`w₁ ≤ w₂ ⇒ PhiGamma γ u w₁ ≤ PhiGamma γ u w₂`). -/
lemma PhiGamma_mono_w {γ u w₁ w₂ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ lam78)
    (hw12 : w₁ ≤ w₂) (hw2 : w₂ ≤ u) :
    PhiGamma γ u w₁ ≤ PhiGamma γ u w₂ := by
  have hB := (BExt_nonneg_and_mul_u_le_K hu0 hu1).1
  unfold PhiGamma
  by_cases h1 : 0 ≤ w₁ <;> by_cases h2 : 0 ≤ w₂
  · rw [if_pos h1, if_pos h2]
    have hsq : (u - w₂) ^ 2 ≤ (u - w₁) ^ 2 := by nlinarith only [hw12, hw2]
    nlinarith only [hB, hsq]
  · exfalso; linarith only [hw12, h1, h2]
  · rw [if_neg h1, if_pos h2]
    push_neg at h1
    have hlow : EExt u + (10 / 39 : ℝ) * (u + w₁) ≤ EExt u + (10 / 39 : ℝ) * u := by linarith only [h1]
    rw [← PhiGamma_w0 γ u hu0 hu1] at hlow
    have hsq : (u - w₂) ^ 2 ≤ u ^ 2 := by nlinarith only [h2, hw2]
    nlinarith only [hlow, hB, hsq]
  · rw [if_neg h1, if_neg h2]; linarith only [hw12]

/-- High-chart `A_high(a, d) = H'(u) - B'(u) d^2/2 - B(u) d` with exact lower bound `≥ A_min(a)`. -/
noncomputable def AHigh (a d : ℝ) : ℝ :=
  (10 / 39 : ℝ) * (1 - a) + 13 / (30 * (1 - a) ^ 3 * (1 + a) ^ 4) * d ^ 2 - d / (3 * (1 + a) ^ 2)

lemma AHigh_ge_Amin {a d : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (5 / 78 : ℝ) * (3 - a) * (1 - a) * (1 + a) ≤ AHigh a d := by
  have h1ma : 0 < 1 - a := by linarith only [ha1]
  have h1pa : 0 < 1 + a := by linarith only [ha0]
  have hid : AHigh a d - (5 / 78 : ℝ) * (3 - a) * (1 - a) * (1 + a) =
      13 / (30 * (1 - a) ^ 3 * (1 + a) ^ 4) * (d - (5 / 13 : ℝ) * (1 - a) ^ 3 * (1 + a) ^ 2) ^ 2 := by
    unfold AHigh; field_simp [ne_of_gt h1ma, ne_of_gt h1pa]; ring
  have hnn : 0 ≤ 13 / (30 * (1 - a) ^ 3 * (1 + a) ^ 4) *
      (d - (5 / 13 : ℝ) * (1 - a) ^ 3 * (1 + a) ^ 2) ^ 2 := by positivity
  linarith only [hid, hnn]

/-- Exact derivative of the high-chart `w' ≥ 0` potential along `uParam(a)`! -/
lemma cauchy_mvt_PhiGamma_high {γ w' u₁ u₂ : ℝ}
    (h1_lo : 10 / 13 ≤ u₁) (h2_hi : u₂ ≤ lam78) (hlt : u₁ < u₂) :
    ∃ c ∈ Ioo (aOfU u₁) (aOfU u₂),
      (HParam (aOfU u₂) - BParam (aOfU u₂) * (uParam (aOfU u₂) - w') ^ 2 / 2 - γ * JCont76 (aOfU u₂)) -
      (HParam (aOfU u₁) - BParam (aOfU u₁) * (uParam (aOfU u₁) - w') ^ 2 / 2 - γ * JCont76 (aOfU u₁)) =
      (u₂ - u₁) * (AHigh c (uParam c - w') - γ * rCont76 c) := by
  have hs1 := aOfU_spec h1_lo (le_trans (le_of_lt hlt) h2_hi)
  have hs2 := aOfU_spec (le_trans h1_lo (le_of_lt hlt)) h2_hi
  have halt : aOfU u₁ < aOfU u₂ := by
    have hm := (aOfU_mono_and_lip h1_lo h2_hi (le_of_lt hlt)).1
    rcases eq_or_lt_of_le hm with heq | hl
    · exfalso; linarith only [hlt, hs1.2.2, hs2.2.2, congrArg uParam heq]
    · exact hl
  let g : ℝ → ℝ := fun z => HParam z - BParam z * (uParam z - w') ^ 2 / 2 - γ * JCont76 z
  have hg_cont : ContinuousOn g (Icc (aOfU u₁) (aOfU u₂)) := by
    have hH : ContinuousOn HParam (Icc (aOfU u₁) (aOfU u₂)) := fun z hz =>
      (algebraic_40_117_derivatives z (by linarith only [hs1.1, hz.1])).2.2.1.continuousAt.continuousWithinAt
    have hB : ContinuousOn BParam (Icc (aOfU u₁) (aOfU u₂)) := fun z hz =>
      (algebraic_40_117_derivatives z (by linarith only [hs1.1, hz.1])).2.2.2.continuousAt.continuousWithinAt
    have hu : ContinuousOn uParam (Icc (aOfU u₁) (aOfU u₂)) := fun z hz =>
      (algebraic_40_117_derivatives z (by linarith only [hs1.1, hz.1])).1.continuousAt.continuousWithinAt
    exact (hH.sub ((hB.mul ((hu.sub continuousOn_const).pow 2)).div_const 2)).sub
      (continuousOn_const.mul (continuousOn_JCont76.mono (Icc_subset_Icc hs1.1 hs2.2.1)))
  have hg_diff : ∀ z ∈ Ioo (aOfU u₁) (aOfU u₂), HasDerivAt g
      ((10 / 13 : ℝ) * (1 - z) ^ 3 * (1 + z) * (AHigh z (uParam z - w') - γ * rCont76 z)) z := by
    intro z hz
    have h1mz : 0 < 1 - z := by linarith only [hs2.2.1, hz.2]
    have h1pz : 0 < 1 + z := by linarith only [hs1.1, hz.1]
    have hd := algebraic_40_117_derivatives z (ne_of_gt h1pz)
    have hJ := hasDerivAt_JCont76 (lt_of_le_of_lt hs1.1 hz.1) (lt_of_lt_of_le hz.2 hs2.2.1)
    have huw := (hd.1.sub (hasDerivAt_const z w')).pow 2
    have hprod := (hd.2.2.2.mul huw).div_const 2
    have hall := (hd.2.2.1.sub hprod).sub (hJ.const_mul γ)
    convert hall using 1
    unfold AHigh BParam
    simp only [Nat.cast_ofNat]
    field_simp [ne_of_gt h1mz, ne_of_gt h1pz]; ring
  obtain ⟨c, hc, hcmvt⟩ := cauchy_mvt_on_uParam g _ hs1.1 hs2.2.1 halt hg_cont hg_diff
  rw [hs1.2.2, hs2.2.2] at hcmvt
  have hup_pos : 0 < (10 / 13 : ℝ) * (1 - c) ^ 3 * (1 + c) := by
    have := uParam_deriv_gt_inv1024 (le_trans hs1.1 (le_of_lt hc.1)) (le_trans (le_of_lt hc.2) hs2.2.1)
    linarith only [this]
  rw [mul_div_cancel_left₀ _ (ne_of_gt hup_pos)] at hcmvt
  exact ⟨c, hc, hcmvt⟩

/-- Exact monotonicity of `PhiGamma γ u w'` in `u` (`0 ≤ u₁ ≤ u₂ ≤ lam78`, `w' ≤ u₁`)! -/
lemma PhiGamma_mono_u {γ w' u₁ u₂ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hu1 : 0 ≤ u₁) (hu2 : u₂ ≤ lam78) (hle : u₁ ≤ u₂) (hw_le : w' ≤ u₁) :
    PhiGamma γ u₁ w' ≤ PhiGamma γ u₂ w' := by
  by_cases hw : 0 ≤ w'
  · have hlow_mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 10 / 13 → w' ≤ x →
        HExt x - BExt x * (x - w') ^ 2 / 2 ≤ HExt y - BExt y * (y - w') ^ 2 / 2 := by
      intro x y hx hxy hy hwx
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · have hw0 : w' = 0 := le_antisymm hwx hw
        subst hw0
        rcases eq_or_lt_of_le hxy with rfl | hy_pos
        · exact le_rfl
        · unfold HExt BExt
          rw [if_pos (by norm_num), if_pos hy, if_pos le_rfl, if_neg (not_le_of_gt hy_pos), if_pos hy]
          have h1 : (5 / 13 : ℝ) * y - (10 / 39 : ℝ) / y * (y - 0) ^ 2 / 2 = (10 / 39 : ℝ) * y := by
            field_simp [ne_of_gt hy_pos]; ring
          rw [h1]; linarith only [hy_pos]
      · have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
        unfold HExt BExt
        rw [if_pos (le_trans hxy hy), if_pos hy, if_neg (not_le_of_gt hx_pos), if_pos (le_trans hxy hy),
            if_neg (not_le_of_gt hy_pos), if_pos hy]
        have hx_eq : (5 / 13 : ℝ) * x - (10 / 39 : ℝ) / x * (x - w') ^ 2 / 2 =
            (10 / 39 : ℝ) * x + (10 / 39 : ℝ) * w' - (10 / 39 : ℝ) * w' ^ 2 / (2 * x) := by
          field_simp [ne_of_gt hx_pos]; ring
        have hy_eq : (5 / 13 : ℝ) * y - (10 / 39 : ℝ) / y * (y - w') ^ 2 / 2 =
            (10 / 39 : ℝ) * y + (10 / 39 : ℝ) * w' - (10 / 39 : ℝ) * w' ^ 2 / (2 * y) := by
          field_simp [ne_of_gt hy_pos]; ring
        rw [hx_eq, hy_eq]
        have hinv : (10 / 39 : ℝ) * w' ^ 2 / (2 * y) ≤ (10 / 39 : ℝ) * w' ^ 2 / (2 * x) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith only [hx_pos]) (by linarith only [hxy])
        linarith only [hxy, hinv]
    have hhigh_mono : ∀ x y : ℝ, 10 / 13 ≤ x → x ≤ y → y ≤ lam78 →
        (HParam (aOfU x) - BParam (aOfU x) * (uParam (aOfU x) - w') ^ 2 / 2 - γ * JCont76 (aOfU x)) ≤
        (HParam (aOfU y) - BParam (aOfU y) * (uParam (aOfU y) - w') ^ 2 / 2 - γ * JCont76 (aOfU y)) := by
      intro x y hx hxy hy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · have hsx := aOfU_spec hx (le_trans hxy hy)
        have hsy := aOfU_spec (le_trans hx hxy) hy
        obtain ⟨c, hc, hcmvt⟩ := cauchy_mvt_PhiGamma_high (γ := γ) (w' := w') hx hy hlt
        have hc0 : 0 ≤ c := le_trans hsx.1 (le_of_lt hc.1)
        have hc1 : c ≤ 7 / 8 := le_trans (le_of_lt hc.2) hsy.2.1
        have hA := AHigh_ge_Amin (d := uParam c - w') hc0 (by linarith only [hc1])
        have hdom := rCont76_dominance_bounds hc0 hc1
        have hslope_nn : 0 ≤ AHigh c (uParam c - w') - γ * rCont76 c := by
          nlinarith only [hA, hdom.1, hdom.2.2.2.1, hγ0, hγ1]
        have hnn := mul_nonneg (sub_nonneg.mpr hxy) hslope_nn
        linarith only [hcmvt, hnn]
    unfold PhiGamma; rw [if_pos hw, if_pos hw]
    by_cases h2le : u₂ ≤ 10 / 13
    · have h1le : u₁ ≤ 10 / 13 := le_trans hle h2le
      have hJ1 : JExt u₁ = 0 := by unfold JExt; rw [if_pos h1le]
      have hJ2 : JExt u₂ = 0 := by unfold JExt; rw [if_pos h2le]
      rw [hJ1, hJ2]; linarith only [hlow_mono u₁ u₂ hu1 hle h2le hw_le]
    · push_neg at h2le
      by_cases h1le : u₁ ≤ 10 / 13
      · have hlow := hlow_mono u₁ (10 / 13) hu1 h1le le_rfl hw_le
        have hhi := hhigh_mono (10 / 13) u₂ le_rfl (le_of_lt h2le) hu2
        have ha0 : aOfU (10 / 13) = 0 := by
          rw [← algebraic_40_117_endpoints_and_seams.1]; exact aOfU_uParam le_rfl (by norm_num)
        have hhs2 := aOfU_spec (le_of_lt h2le) hu2
        have hJ1 : JExt u₁ = 0 := by unfold JExt; rw [if_pos h1le]
        have hJ0 : JCont76 0 = 0 := by unfold JCont76; rw [if_pos (by norm_num)]
        have he := ext_at_u0
        have hu0_eq : uParam 0 = 10 / 13 := algebraic_40_117_endpoints_and_seams.1
        rw [ha0, hu0_eq, hJ0, mul_zero, sub_zero, ← he.2.1, ← he.2.2.1, hhs2.2.2] at hhi
        have hH2 : HExt u₂ = HParam (aOfU u₂) := by unfold HExt; rw [if_neg (not_le_of_gt h2le)]
        have hB2 : BExt u₂ = BParam (aOfU u₂) := by
          unfold BExt; rw [if_neg (by linarith only [h2le]), if_neg (not_le_of_gt h2le)]
        have hJ2 : JExt u₂ = JCont76 (aOfU u₂) := by unfold JExt; rw [if_neg (not_le_of_gt h2le)]
        rw [hJ1, mul_zero, sub_zero, hH2, hB2, hJ2]
        exact le_trans hlow hhi
      · push_neg at h1le
        have hhs1 := aOfU_spec (le_of_lt h1le) (le_trans hle hu2)
        have hhs2 := aOfU_spec (le_of_lt h2le) hu2
        have hhi := hhigh_mono u₁ u₂ (le_of_lt h1le) hle hu2
        rw [hhs1.2.2, hhs2.2.2] at hhi
        have hH1 : HExt u₁ = HParam (aOfU u₁) := by unfold HExt; rw [if_neg (not_le_of_gt h1le)]
        have hB1 : BExt u₁ = BParam (aOfU u₁) := by
          unfold BExt; rw [if_neg (by linarith only [h1le]), if_neg (not_le_of_gt h1le)]
        have hJ1 : JExt u₁ = JCont76 (aOfU u₁) := by unfold JExt; rw [if_neg (not_le_of_gt h1le)]
        have hH2 : HExt u₂ = HParam (aOfU u₂) := by unfold HExt; rw [if_neg (not_le_of_gt h2le)]
        have hB2 : BExt u₂ = BParam (aOfU u₂) := by
          unfold BExt; rw [if_neg (by linarith only [h2le]), if_neg (not_le_of_gt h2le)]
        have hJ2 : JExt u₂ = JCont76 (aOfU u₂) := by unfold JExt; rw [if_neg (not_le_of_gt h2le)]
        rw [hH1, hB1, hJ1, hH2, hB2, hJ2]; exact hhi
  · push_neg at hw
    unfold PhiGamma; rw [if_neg (not_le_of_gt hw), if_neg (not_le_of_gt hw)]
    have hEJ := EExt_sub_gamma_JExt_mono hγ0 hγ1 hu1 hu2 hle
    linarith only [hEJ, hle]

/-- Exact Lipschitz estimate for `AHigh a d - γ * rCont76 a` on `a ∈ [0, 7/8]`, `d ∈ [0, 1]`, `0 ≤ γ ≤ 1`:
    `|(AHigh a₂ d₂ - γ rCont76 a₂) - (AHigh a₁ d₁ - γ rCont76 a₁)| ≤ 2^23 * |uParam a₂ - uParam a₁| + 512 * |d₂ - d₁|`! -/
lemma AHigh_sub_rCont_lip {γ a₁ a₂ d₁ d₂ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ha1_lo : 0 ≤ a₁) (ha1_hi : a₁ ≤ 7 / 8) (ha2_lo : 0 ≤ a₂) (ha2_hi : a₂ ≤ 7 / 8)
    (hd1_lo : 0 ≤ d₁) (hd1_hi : d₁ ≤ 1) (hd2_lo : 0 ≤ d₂) (hd2_hi : d₂ ≤ 1) :
    |(AHigh a₂ d₂ - γ * rCont76 a₂) - (AHigh a₁ d₁ - γ * rCont76 a₁)| ≤
      2 ^ 24 * |uParam a₂ - uParam a₁| + 512 * |d₂ - d₁| := by
  have ha_lip : |a₂ - a₁| ≤ 1024 * |uParam a₂ - uParam a₁| := by
    rcases le_total a₁ a₂ with hle | hle
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · simp
      · have h := (uParam_strictMono_78 ha1_lo ha2_hi hlt).2
        rw [_root_.abs_of_nonneg (sub_nonneg.mpr hle),
            _root_.abs_of_pos (by linarith only [h, hlt] : 0 < uParam a₂ - uParam a₁)]
        linarith only [h]
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · simp
      · have h := (uParam_strictMono_78 ha2_lo ha1_hi hlt).2
        rw [abs_sub_comm a₂ a₁, abs_sub_comm (uParam a₂) (uParam a₁),
            _root_.abs_of_nonneg (sub_nonneg.mpr hle),
            _root_.abs_of_pos (by linarith only [h, hlt] : 0 < uParam a₁ - uParam a₂)]
        linarith only [h]
  -- Helper for MVT Lipschitz on `[0, 7/8]` for `f1(a) = 13/(30(1-a)^3(1+a)^4)` and `f2(a) = 1/(3(1+a)^2)`!
  have hf1_lip : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 7 / 8 →
      |13 / (30 * (1 - y) ^ 3 * (1 + y) ^ 4) - 13 / (30 * (1 - x) ^ 3 * (1 + x) ^ 4)| ≤ 12000 * (y - x) := by
    intro x y hx hxy hy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · let f1 : ℝ → ℝ := fun z => 13 / (30 * (1 - z) ^ 3 * (1 + z) ^ 4)
      have hdiff_all : ∀ z ∈ Icc x y, HasDerivAt f1 (13 * (7 * z - 1) / (30 * (1 - z) ^ 4 * (1 + z) ^ 5)) z := by
        intro z hz
        have h1mz : 0 < 1 - z := by linarith only [hy, hz.2]
        have h1pz : 0 < 1 + z := by linarith only [hx, hz.1]
        have hd1 := ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).pow 3
        have hd2 := ((hasDerivAt_const z (1 : ℝ)).add (hasDerivAt_id z)).pow 4
        have hden := (hd1.const_mul (30 : ℝ)).mul hd2
        have hq := (hasDerivAt_const z (13 : ℝ)).div hden (by positivity)
        convert hq using 1
        simp only [id_eq, Nat.cast_ofNat]
        field_simp [ne_of_gt h1mz, ne_of_gt h1pz]; ring
      have hcont : ContinuousOn f1 (Icc x y) := fun z hz => (hdiff_all z hz).continuousAt.continuousWithinAt
      have hdiff : ∀ z ∈ Ioo x y, HasDerivAt f1 (13 * (7 * z - 1) / (30 * (1 - z) ^ 4 * (1 + z) ^ 5)) z :=
        fun z hz => hdiff_all z ⟨le_of_lt hz.1, le_of_lt hz.2⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f1 _ hlt hcont hdiff
      have h1mc : (1 / 8 : ℝ) ≤ 1 - c := by linarith only [hy, hc.2]
      have h1pc : (1 : ℝ) ≤ 1 + c := by linarith only [hx, hc.1]
      have h7c : |7 * c - 1| ≤ 6 := by rw [abs_le]; constructor <;> linarith only [hx, hy, hc.1, hc.2]
      have hpow4 : (1 / 8 : ℝ) ^ 4 ≤ (1 - c) ^ 4 := pow_le_pow_left₀ (by norm_num) h1mc 4
      have hpow5 : (1 : ℝ) ≤ (1 + c) ^ 5 := one_le_pow₀ h1pc
      have hden_ge : 30 * (1 / 8 : ℝ) ^ 4 ≤ 30 * (1 - c) ^ 4 * (1 + c) ^ 5 := by nlinarith only [hpow4, hpow5]
      have hbound : |13 * (7 * c - 1) / (30 * (1 - c) ^ 4 * (1 + c) ^ 5)| ≤ 12000 := by
        rw [abs_div, abs_mul, _root_.abs_of_pos (by norm_num : (0 : ℝ) < 13),
            _root_.abs_of_pos (by linarith only [hden_ge] : 0 < 30 * (1 - c) ^ 4 * (1 + c) ^ 5),
            div_le_iff₀ (by linarith only [hden_ge])]
        nlinarith only [h7c, hden_ge]
      rw [hslope, abs_div, _root_.abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at hbound
      exact hbound
  have hf1_abs : |13 / (30 * (1 - a₂) ^ 3 * (1 + a₂) ^ 4) - 13 / (30 * (1 - a₁) ^ 3 * (1 + a₁) ^ 4)| ≤
      12000 * |a₂ - a₁| := by
    rcases le_total a₁ a₂ with hle | hle
    · rw [_root_.abs_of_nonneg (sub_nonneg.mpr hle)]; exact hf1_lip a₁ a₂ ha1_lo hle ha2_hi
    · rw [abs_sub_comm, abs_sub_comm a₂ a₁, _root_.abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hf1_lip a₂ a₁ ha2_lo hle ha1_hi
  have hf2_abs : |1 / (3 * (1 + a₂) ^ 2) - 1 / (3 * (1 + a₁) ^ 2)| ≤ |a₂ - a₁| := by
    have h1 : 0 < 1 + a₁ := by linarith only [ha1_lo]
    have h2 : 0 < 1 + a₂ := by linarith only [ha2_lo]
    have hid : 1 / (3 * (1 + a₂) ^ 2) - 1 / (3 * (1 + a₁) ^ 2) =
        -((a₂ - a₁) * (2 + a₁ + a₂) / (3 * (1 + a₁) ^ 2 * (1 + a₂) ^ 2)) := by
      field_simp [ne_of_gt h1, ne_of_gt h2]; ring
    rw [hid, abs_neg, abs_div, abs_mul,
        _root_.abs_of_pos (by linarith only [ha1_lo, ha2_lo] : 0 < 2 + a₁ + a₂),
        _root_.abs_of_pos (by positivity : 0 < 3 * (1 + a₁) ^ 2 * (1 + a₂) ^ 2)]
    have hge1 : (1 : ℝ) ≤ (1 + a₁) ^ 2 := by nlinarith only [ha1_lo]
    have hge2 : (1 : ℝ) ≤ (1 + a₂) ^ 2 := by nlinarith only [ha2_lo]
    have hnum : 2 + a₁ + a₂ ≤ 3 * (1 + a₁) ^ 2 * (1 + a₂) ^ 2 := by nlinarith only [ha1_lo, ha1_hi, ha2_lo, ha2_hi, hge1, hge2]
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hnum (abs_nonneg (a₂ - a₁))
  have hf1_val : 0 ≤ 13 / (30 * (1 - a₁) ^ 3 * (1 + a₁) ^ 4) ∧
      13 / (30 * (1 - a₁) ^ 3 * (1 + a₁) ^ 4) ≤ 250 := by
    have h1m : (1 / 8 : ℝ) ^ 3 ≤ (1 - a₁) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [ha1_hi]) 3
    have h1p : (1 : ℝ) ≤ (1 + a₁) ^ 4 := one_le_pow₀ (by linarith only [ha1_lo])
    have hden : 30 * (1 / 8 : ℝ) ^ 3 ≤ 30 * (1 - a₁) ^ 3 * (1 + a₁) ^ 4 := by nlinarith only [h1m, h1p]
    exact ⟨by positivity, by rw [div_le_iff₀ (by linarith only [hden])]; linarith only [hden]⟩
  have hf2_val : 0 ≤ 1 / (3 * (1 + a₁) ^ 2) ∧ 1 / (3 * (1 + a₁) ^ 2) ≤ 1 := by
    have h1p : (1 : ℝ) ≤ (1 + a₁) ^ 2 := by nlinarith only [ha1_lo]
    exact ⟨by positivity, by rw [div_le_iff₀ (by linarith only [h1p])]; linarith only [h1p]⟩
  have hr_lip := rCont76_lipschitz ha1_lo ha1_hi ha2_lo ha2_hi
  -- Split `AHigh a₂ d₂ - AHigh a₁ d₁` into 6 elementary terms and apply triangle inequality!
  have hdecomp : (AHigh a₂ d₂ - γ * rCont76 a₂) - (AHigh a₁ d₁ - γ * rCont76 a₁) =
      (-(10 / 39 : ℝ) * (a₂ - a₁)) +
      ((13 / (30 * (1 - a₂) ^ 3 * (1 + a₂) ^ 4) - 13 / (30 * (1 - a₁) ^ 3 * (1 + a₁) ^ 4)) * d₂ ^ 2) +
      (13 / (30 * (1 - a₁) ^ 3 * (1 + a₁) ^ 4) * ((d₂ + d₁) * (d₂ - d₁))) +
      (-((1 / (3 * (1 + a₂) ^ 2) - 1 / (3 * (1 + a₁) ^ 2)) * d₂)) +
      (-(1 / (3 * (1 + a₁) ^ 2) * (d₂ - d₁))) +
      (-(γ * (rCont76 a₂ - rCont76 a₁))) := by unfold AHigh; ring
  rw [hdecomp]
  have ht1 : |-(10 / 39 : ℝ) * (a₂ - a₁)| ≤ |a₂ - a₁| := by
    rw [abs_mul, abs_neg, _root_.abs_of_pos (by norm_num)]; nlinarith only [abs_nonneg (a₂ - a₁)]
  have ht2 : |(13 / (30 * (1 - a₂) ^ 3 * (1 + a₂) ^ 4) - 13 / (30 * (1 - a₁) ^ 3 * (1 + a₁) ^ 4)) * d₂ ^ 2| ≤
      12000 * |a₂ - a₁| := by
    rw [abs_mul, _root_.abs_of_nonneg (sq_nonneg d₂)]
    have hd2_sq : d₂ ^ 2 ≤ 1 := by nlinarith only [hd2_lo, hd2_hi]
    nlinarith only [hf1_abs, hd2_sq, abs_nonneg (a₂ - a₁), sq_nonneg d₂]
  have ht3 : |13 / (30 * (1 - a₁) ^ 3 * (1 + a₁) ^ 4) * ((d₂ + d₁) * (d₂ - d₁))| ≤ 500 * |d₂ - d₁| := by
    rw [abs_mul, abs_mul, _root_.abs_of_nonneg hf1_val.1,
        _root_.abs_of_nonneg (by linarith only [hd1_lo, hd2_lo] : 0 ≤ d₂ + d₁)]
    have hdsum : d₂ + d₁ ≤ 2 := by linarith only [hd1_hi, hd2_hi]
    have hm1 : 13 / (30 * (1 - a₁) ^ 3 * (1 + a₁) ^ 4) * (d₂ + d₁) ≤ 500 := by nlinarith only [hf1_val.1, hf1_val.2, hdsum, hd1_lo, hd2_lo]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm1 (abs_nonneg (d₂ - d₁))
  have ht4 : |-((1 / (3 * (1 + a₂) ^ 2) - 1 / (3 * (1 + a₁) ^ 2)) * d₂)| ≤ |a₂ - a₁| := by
    rw [abs_neg, abs_mul, _root_.abs_of_nonneg hd2_lo]
    nlinarith only [hf2_abs, hd2_lo, hd2_hi, abs_nonneg (a₂ - a₁)]
  have ht5 : |-(1 / (3 * (1 + a₁) ^ 2) * (d₂ - d₁))| ≤ |d₂ - d₁| := by
    rw [abs_neg, abs_mul, _root_.abs_of_nonneg hf2_val.1]
    nlinarith only [hf2_val.1, hf2_val.2, abs_nonneg (d₂ - d₁)]
  have ht6 : |-(γ * (rCont76 a₂ - rCont76 a₁))| ≤ |a₂ - a₁| := by
    rw [abs_neg, abs_mul, _root_.abs_of_nonneg hγ0]
    nlinarith only [hγ0, hγ1, hr_lip, abs_nonneg (rCont76 a₂ - rCont76 a₁)]
  have htri : ∀ x1 x2 x3 x4 x5 x6 : ℝ, |x1 + x2 + x3 + x4 + x5 + x6| ≤ |x1| + |x2| + |x3| + |x4| + |x5| + |x6| := by
    intro x1 x2 x3 x4 x5 x6
    have := abs_add_le (x1 + x2 + x3 + x4 + x5) x6
    have := abs_add_le (x1 + x2 + x3 + x4) x5
    have := abs_add_le (x1 + x2 + x3) x4
    have := abs_add_le (x1 + x2) x3
    have := abs_add_le x1 x2
    linarith
  refine le_trans (htri _ _ _ _ _ _) ?_
  linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ha_lip, abs_nonneg (uParam a₂ - uParam a₁), abs_nonneg (d₂ - d₁)]

/-- **Forward Clean Drop (`W ≥ 1`, i.e., `h ≤ w`):**
    `2 * h * BExt u_* * (u - w) ≤ PhiGamma γ u w - PhiGamma γ u (w - 2 * h)` with ZERO error term! -/
lemma PhiGamma_dp_ge {γ u w h : ℝ}
    (hh : 0 < h) (hu_hi : u ≤ lam78) (hw_ge : h ≤ w) (hw_le : w ≤ u) :
    let ustar : ℝ := max u (10 / 13)
    2 * h * (BExt ustar * (u - w)) ≤ PhiGamma γ u w - PhiGamma γ u (w - 2 * h) := by
  dsimp only
  have hu_pos : 0 < u := by linarith only [hh, hw_ge, hw_le]
  have hd_nn : 0 ≤ u - w := by linarith only [hw_le]
  have hBu_ge : BExt (max u (10 / 13)) ≤ BExt u := by
    by_cases hle : u ≤ 10 / 13
    · rw [max_eq_right hle]
      unfold BExt
      rw [if_neg (by norm_num), if_pos le_rfl, if_neg (not_le_of_gt hu_pos), if_pos hle]
      exact div_le_div_of_nonneg_left (by norm_num) hu_pos hle
    · rw [max_eq_left (le_of_not_ge hle)]
  have hB := BExt_nonneg_and_mul_u_le_K (le_of_lt hu_pos) hu_hi
  have hstep : 2 * h * (BExt u * (u - w)) ≤ PhiGamma γ u w - PhiGamma γ u (w - 2 * h) := by
    unfold PhiGamma
    rw [if_pos (by linarith only [hh, hw_ge])]
    by_cases hw2 : 2 * h ≤ w
    · rw [if_pos (by linarith only [hw2])]
      have hid : (HExt u - BExt u * (u - w) ^ 2 / 2 - γ * JExt u) -
          (HExt u - BExt u * (u - (w - 2 * h)) ^ 2 / 2 - γ * JExt u) =
          2 * h * BExt u * (u - w) + 2 * h ^ 2 * BExt u := by ring
      rw [hid]
      have hnn : 0 ≤ 2 * h ^ 2 * BExt u := mul_nonneg (by positivity) hB.1
      linarith only [hnn]
    · push_neg at hw2
      rw [if_neg (by linarith only [hw2])]
      have hw0 := PhiGamma_w0 γ u (le_of_lt hu_pos) hu_hi
      have hid : (HExt u - BExt u * (u - w) ^ 2 / 2 - γ * JExt u) -
          (EExt u + (10 / 39 : ℝ) * (u + (w - 2 * h)) - γ * JExt u) =
          (HExt u - BExt u * u ^ 2 / 2 - (EExt u + (10 / 39 : ℝ) * u)) +
          BExt u * (u ^ 2 - (u - w) ^ 2) / 2 + (10 / 39 : ℝ) * (2 * h - w) := by ring
      rw [hid, hw0, sub_self, zero_add]
      have hK_ge : BExt u * u * (2 * h - w) ≤ (10 / 39 : ℝ) * (2 * h - w) :=
        mul_le_mul_of_nonneg_right hB.2 (by linarith only [hw2])
      have halg : BExt u * (u ^ 2 - (u - w) ^ 2) / 2 + BExt u * u * (2 * h - w) -
          2 * h * (BExt u * (u - w)) = BExt u * w * (4 * h - w) / 2 := by ring
      have hnn : 0 ≤ BExt u * w * (4 * h - w) / 2 := by
        have h4 : 0 ≤ 4 * h - w := by linarith only [hw2, hh]
        have hw_nn : 0 ≤ w := by linarith only [hh, hw_ge]
        have := hB.1; positivity
      linarith only [hK_ge, halg, hnn]
  have hm : 2 * h * (BExt (max u (10 / 13)) * (u - w)) ≤ 2 * h * (BExt u * (u - w)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBu_ge hd_nn) (by linarith only [hh])
  exact le_trans hm hstep

/-- **Low-Chart Backward Clean Drop (`W ≥ 1`, `u + h ≤ 10/13`):**
    `2 * h * (10/39) ≤ PhiGamma γ (u + h) (w - h) - PhiGamma γ (u - h) (w - h)` (ZERO error!). -/
lemma PhiGamma_dm_low_ge {γ u w h : ℝ}
    (hh : 0 < h) (huh : u + h ≤ 10 / 13) (hw_ge : h ≤ w) (hw_le : w ≤ u) :
    2 * h * (10 / 39 : ℝ) ≤ PhiGamma γ (u + h) (w - h) - PhiGamma γ (u - h) (w - h) := by
  have h1 : u - h ≤ 10 / 13 := by linarith only [hh, huh]
  have hw' : 0 ≤ w - h := by linarith only [hw_ge]
  have humh_nn : 0 ≤ u - h := by linarith only [hw', hw_le]
  unfold PhiGamma; rw [if_pos hw', if_pos hw']
  have hJ1 : JExt (u + h) = 0 := by unfold JExt; rw [if_pos huh]
  have hJ2 : JExt (u - h) = 0 := by unfold JExt; rw [if_pos h1]
  rw [hJ1, hJ2, mul_zero, sub_zero, sub_zero]
  have hup_pos : 0 < u + h := by linarith only [hh, humh_nn]
  rcases eq_or_lt_of_le humh_nn with h0 | humh_pos
  · have hw'0 : w - h = 0 := by linarith only [h0, hw', hw_le]
    unfold HExt BExt
    rw [if_pos huh, if_pos h1, if_neg (not_le_of_gt hup_pos), if_pos huh, if_pos (by linarith only [h0]), ← h0, hw'0]
    have hcalc : (5 / 13 : ℝ) * (u + h) - (10 / 39 : ℝ) / (u + h) * (u + h - 0) ^ 2 / 2 =
        (10 / 39 : ℝ) * (u + h) := by field_simp [ne_of_gt hup_pos]; ring
    rw [hcalc]; linarith only [h0]
  · unfold HExt BExt
    rw [if_pos huh, if_pos h1, if_neg (not_le_of_gt hup_pos), if_pos huh,
        if_neg (not_le_of_gt humh_pos), if_pos h1]
    have hp : (5 / 13 : ℝ) * (u + h) - (10 / 39 : ℝ) / (u + h) * (u + h - (w - h)) ^ 2 / 2 =
        (10 / 39 : ℝ) * (u + h) + (10 / 39 : ℝ) * (w - h) - (10 / 39 : ℝ) * (w - h) ^ 2 / (2 * (u + h)) := by
      field_simp [ne_of_gt hup_pos]; ring
    have hm : (5 / 13 : ℝ) * (u - h) - (10 / 39 : ℝ) / (u - h) * (u - h - (w - h)) ^ 2 / 2 =
        (10 / 39 : ℝ) * (u - h) + (10 / 39 : ℝ) * (w - h) - (10 / 39 : ℝ) * (w - h) ^ 2 / (2 * (u - h)) := by
      field_simp [ne_of_gt humh_pos]; ring
    rw [hp, hm]
    have hinv : (10 / 39 : ℝ) * (w - h) ^ 2 / (2 * (u + h)) ≤ (10 / 39 : ℝ) * (w - h) ^ 2 / (2 * (u - h)) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith only [humh_pos]) (by linarith only [hh])
    linarith only [hinv]

/-- **High-Chart & Seam-Crossing Backward Clean Drop (`W ≥ 1`, `u + h > 10/13`, `0 < h ≤ 1/10000`):**
    `2 * h * (AHigh (aOfU u_*) (u - w) - γ * rCont76 (aOfU u_*))`
    `  ≤ PhiGamma γ (u + h) (w - h) - PhiGamma γ (u - h) (w - h) + 2^27 * h^2`! -/
lemma PhiGamma_dm_high_ge {γ u w h : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hh_pos : 0 < h) (hh_le : h ≤ 1 / 10000)
    (huh_gt : 10 / 13 < u + h) (huh_le : u + h ≤ lam78)
    (hw_ge : h ≤ w) (hw_le : w ≤ u) :
    let ustar : ℝ := max u (10 / 13)
    2 * h * (AHigh (aOfU ustar) (u - w) - γ * rCont76 (aOfU ustar)) ≤
      PhiGamma γ (u + h) (w - h) - PhiGamma γ (u - h) (w - h) + 2 ^ 27 * h ^ 2 := by
  dsimp only
  set ustar : ℝ := max u (10 / 13)
  set w' : ℝ := w - h
  set d : ℝ := u - w
  have hw'_nn : 0 ≤ w' := by simp only [w']; linarith only [hw_ge]
  have hd_lo : 0 ≤ d := by simp only [d]; linarith only [hw_le]
  have hlam_lt1 : lam78 < 1 := by rw [lam78_eq]; norm_num
  have hd_hi : d ≤ 1 := by simp only [d]; linarith only [hh_pos, huh_le, hlam_lt1, hw_ge]
  have hustar_lo : 10 / 13 ≤ ustar := le_max_right _ _
  have hustar_hi : ustar ≤ lam78 := max_le (by linarith only [hh_pos, huh_le]) (by rw [lam78_eq]; norm_num)
  have hss := aOfU_spec hustar_lo hustar_hi
  unfold PhiGamma; rw [if_pos hw'_nn, if_pos hw'_nn]
  have hH_uh : HExt (u + h) = HParam (aOfU (u + h)) := by unfold HExt; rw [if_neg (not_le_of_gt huh_gt)]
  have hB_uh : BExt (u + h) = BParam (aOfU (u + h)) := by
    unfold BExt; rw [if_neg (by linarith only [huh_gt]), if_neg (not_le_of_gt huh_gt)]
  have hJ_uh : JExt (u + h) = JCont76 (aOfU (u + h)) := by unfold JExt; rw [if_neg (not_le_of_gt huh_gt)]
  have hsuh := aOfU_spec (le_of_lt huh_gt) huh_le
  by_cases hcase : 10 / 13 ≤ u - h
  · -- Subcase A: Pure high-chart (`10/13 ≤ u - h < u + h ≤ lam78`), so `ustar = u`!
    have hustar_eq : ustar = u := max_eq_left (by linarith only [hcase, hh_pos])
    have hsumh := aOfU_spec hcase (by linarith only [hh_pos, huh_le])
    obtain ⟨c, hc, hcmvt⟩ := cauchy_mvt_PhiGamma_high (γ := γ) (w' := w') hcase huh_le (by linarith only [hh_pos])
    have hc_lo : 0 ≤ c := le_trans hsumh.1 (le_of_lt hc.1)
    have hc_hi : c ≤ 7 / 8 := le_trans (le_of_lt hc.2) hsuh.2.1
    have huc_gt : u - h < uParam c := by
      rw [← hsumh.2.2]; exact (uParam_strictMono_78 hsumh.1 hc_hi hc.1).1
    have huc_lt : uParam c < u + h := by
      rw [← hsuh.2.2]; exact (uParam_strictMono_78 hc_lo hsuh.2.1 hc.2).1
    have hdu_abs : |uParam c - uParam (aOfU ustar)| ≤ h := by
      rw [hss.2.2, hustar_eq, abs_le]; constructor <;> linarith only [huc_gt, huc_lt]
    have hdc_lo : 0 ≤ uParam c - w' := by simp only [w']; linarith only [huc_gt, hw_le]
    have hdc_hi : uParam c - w' ≤ 1 := by linarith only [huc_lt, huh_le, hlam_lt1, hw'_nn]
    have hdd_abs : |(uParam c - w') - d| ≤ 2 * h := by
      simp only [w', d]; rw [abs_le]; constructor <;> linarith only [huc_gt, huc_lt]
    have hlip := AHigh_sub_rCont_lip hγ0 hγ1 hss.1 hss.2.1 hc_lo hc_hi hd_lo hd_hi hdc_lo hdc_hi
    have herr : |(AHigh c (uParam c - w') - γ * rCont76 c) - (AHigh (aOfU ustar) d - γ * rCont76 (aOfU ustar))| ≤
        (2 ^ 24 + 1024) * h := by nlinarith only [hlip, hdu_abs, hdd_abs]
    have hdiff_eq : (HExt (u + h) - BExt (u + h) * (u + h - w') ^ 2 / 2 - γ * JExt (u + h)) -
        (HExt (u - h) - BExt (u - h) * (u - h - w') ^ 2 / 2 - γ * JExt (u - h)) =
        2 * h * (AHigh c (uParam c - w') - γ * rCont76 c) := by
      have hH_umh : HExt (u - h) = HParam (aOfU (u - h)) := by
        by_cases heq : u - h = 10 / 13
        · rw [heq, ext_at_u0.2.1, show aOfU (10 / 13) = 0 by
            rw [← algebraic_40_117_endpoints_and_seams.1]; exact aOfU_uParam le_rfl (by norm_num)]
        · unfold HExt; rw [if_neg (fun hle => heq (le_antisymm hle hcase))]
      have hB_umh : BExt (u - h) = BParam (aOfU (u - h)) := by
        by_cases heq : u - h = 10 / 13
        · rw [heq, ext_at_u0.2.2.1, show aOfU (10 / 13) = 0 by
            rw [← algebraic_40_117_endpoints_and_seams.1]; exact aOfU_uParam le_rfl (by norm_num)]
        · unfold BExt; rw [if_neg (by linarith only [hcase]), if_neg (fun hle => heq (le_antisymm hle hcase))]
      have hJ_umh : JExt (u - h) = JCont76 (aOfU (u - h)) := by
        by_cases heq : u - h = 10 / 13
        · rw [heq, ext_at_u0.2.2.2.2, show aOfU (10 / 13) = 0 by
            rw [← algebraic_40_117_endpoints_and_seams.1]; exact aOfU_uParam le_rfl (by norm_num)]
        · unfold JExt; rw [if_neg (fun hle => heq (le_antisymm hle hcase))]
      have hcmvt' := hcmvt
      rw [hsuh.2.2, hsumh.2.2] at hcmvt'
      rw [hH_uh, hB_uh, hJ_uh, hH_umh, hB_umh, hJ_umh, hcmvt']; ring
    rw [hdiff_eq]
    have hlo := (abs_le.mp herr).1
    nlinarith only [hlo, hh_pos]
  · -- Subcase B: Seam crossing (`u - h < 10/13 < u + h`, `h ≤ 1/10000`)!
    push_neg at hcase
    have ha0 : aOfU (10 / 13) = 0 := by
      rw [← algebraic_40_117_endpoints_and_seams.1]; exact aOfU_uParam le_rfl (by norm_num)
    have hlow_pos : 0 < u - h := by linarith only [hcase, huh_gt, hh_le]
    have hw'_le_u0 : w' ≤ 10 / 13 := by simp only [w']; linarith only [hw_le, hcase]
    -- Split at `10/13`: `[u - h, 10/13]` (low chart!) + `[10/13, u + h]` (high chart!)!
    have hpiece1 : (10 / 13 - (u - h)) * AHigh 0 (10 / 13 - w') ≤
        (HExt (10 / 13) - BExt (10 / 13) * (10 / 13 - w') ^ 2 / 2 - γ * JExt (10 / 13)) -
        (HExt (u - h) - BExt (u - h) * (u - h - w') ^ 2 / 2 - γ * JExt (u - h)) := by
      have hJ0 : JExt (10 / 13) = 0 := by unfold JExt; rw [if_pos le_rfl]
      have hJ1 : JExt (u - h) = 0 := by unfold JExt; rw [if_pos (le_of_lt hcase)]
      rw [hJ0, hJ1, mul_zero, sub_zero, sub_zero]
      unfold HExt BExt
      rw [if_pos le_rfl, if_pos (le_of_lt hcase), if_neg (by norm_num), if_pos le_rfl,
          if_neg (not_le_of_gt hlow_pos), if_pos (le_of_lt hcase)]
      have hrew : ((5 / 13 : ℝ) * (10 / 13) - (10 / 39 : ℝ) / (10 / 13) * (10 / 13 - w') ^ 2 / 2) -
          ((5 / 13 : ℝ) * (u - h) - (10 / 39 : ℝ) / (u - h) * (u - h - w') ^ 2 / 2) =
          (10 / 13 - (u - h)) * ((10 / 39 : ℝ) + (10 / 39 : ℝ) * w' ^ 2 / (2 * (10 / 13) * (u - h))) := by
        field_simp [ne_of_gt hlow_pos]; ring
      rw [hrew]
      have hge1 : (10 / 39 : ℝ) + (10 / 39 : ℝ) * w' ^ 2 / (2 * (10 / 13) ^ 2) ≤
          (10 / 39 : ℝ) + (10 / 39 : ℝ) * w' ^ 2 / (2 * (10 / 13) * (u - h)) := by
        have hdiv : (10 / 39 : ℝ) * w' ^ 2 / (2 * (10 / 13) ^ 2) ≤
            (10 / 39 : ℝ) * w' ^ 2 / (2 * (10 / 13) * (u - h)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [hcase])
        linarith only [hdiv]
      have hseam_ge : AHigh 0 (10 / 13 - w') ≤ (10 / 39 : ℝ) + (10 / 39 : ℝ) * w' ^ 2 / (2 * (10 / 13) ^ 2) := by
        have hdiff : ((10 / 39 : ℝ) + (10 / 39 : ℝ) * w' ^ 2 / (2 * (10 / 13) ^ 2)) - AHigh 0 (10 / 13 - w') =
            (100 - 169 * (10 / 13 - w') ^ 2) / 780 := by unfold AHigh; ring
        have hnn : 0 ≤ (100 - 169 * (10 / 13 - w') ^ 2) / 780 := by
          have : (10 / 13 - w') ^ 2 ≤ (10 / 13 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (sub_nonneg.mpr hw'_le_u0) (sub_le_self (10 / 13 : ℝ) hw'_nn) 2
          linarith only [this]
        linarith only [hdiff, hnn]
      exact mul_le_mul_of_nonneg_left (le_trans hseam_ge hge1) (by linarith only [hcase])
    -- Second piece `[10/13, u + h]` via `cauchy_mvt_PhiGamma_high`!
    obtain ⟨c, hc, hcmvt⟩ := cauchy_mvt_PhiGamma_high (γ := γ) (w' := w') le_rfl huh_le huh_gt
    have hc_lo : 0 ≤ c := by rw [ha0] at hc; exact le_of_lt hc.1
    have hc_hi : c ≤ 7 / 8 := le_trans (le_of_lt hc.2) hsuh.2.1
    have huc_gt : 10 / 13 < uParam c := by
      rw [← algebraic_40_117_endpoints_and_seams.1]
      exact (uParam_strictMono_78 le_rfl hc_hi (by rw [ha0] at hc; exact hc.1)).1
    have huc_lt : uParam c < u + h := by
      rw [← hsuh.2.2]; exact (uParam_strictMono_78 hc_lo hsuh.2.1 hc.2).1
    have hpiece2_eq : (HExt (u + h) - BExt (u + h) * (u + h - w') ^ 2 / 2 - γ * JExt (u + h)) -
        (HExt (10 / 13) - BExt (10 / 13) * (10 / 13 - w') ^ 2 / 2 - γ * JExt (10 / 13)) =
        (u + h - 10 / 13) * (AHigh c (uParam c - w') - γ * rCont76 c) := by
      have he := ext_at_u0
      have hcmvt' := hcmvt
      rw [ha0, algebraic_40_117_endpoints_and_seams.1, hsuh.2.2] at hcmvt'
      rw [hH_uh, hB_uh, hJ_uh, he.2.1, he.2.2.1, he.2.2.2.2, hcmvt']
    -- Both `AHigh 0 (10/13 - w')` (note `rCont76 0 = 0`) and `AHigh c (uParam c - w') - γ rCont76 c`
    -- are within `(2^25 + 1024) * h` of `AHigh (aOfU ustar) d - γ rCont76 (aOfU ustar)`!
    have hustar_abs : |uParam (aOfU ustar) - 10 / 13| ≤ h := by
      rw [hss.2.2, abs_le]; constructor
      · linarith only [hustar_lo, hh_pos]
      · have hle_u : ustar ≤ 10 / 13 + h := max_le (by linarith only [hcase]) (by linarith only [hh_pos])
        linarith only [hle_u]
    have hu0_du : |uParam 0 - uParam (aOfU ustar)| ≤ h := by
      rw [algebraic_40_117_endpoints_and_seams.1, abs_sub_comm]; exact hustar_abs
    have hu0_dd : |(10 / 13 - w') - d| ≤ 2 * h := by
      simp only [w', d]; rw [abs_le]; constructor <;> linarith only [hcase, huh_gt, hh_pos]
    have hlip1 := AHigh_sub_rCont_lip (a₁ := aOfU ustar) (a₂ := 0) (d₁ := d) (d₂ := 10 / 13 - w')
      hγ0 hγ1 hss.1 hss.2.1 le_rfl (by norm_num) hd_lo hd_hi
      (sub_nonneg.mpr hw'_le_u0) (le_trans (sub_le_self (10 / 13 : ℝ) hw'_nn) (by norm_num))
    have hr0 : rCont76 0 = 0 := by unfold rCont76; rw [if_pos (by norm_num)]
    rw [hr0, mul_zero, sub_zero] at hlip1
    have herr1 : AHigh (aOfU ustar) d - γ * rCont76 (aOfU ustar) - (2 ^ 25 + 1024) * h ≤ AHigh 0 (10 / 13 - w') := by
      have h1 := (abs_le.mp hlip1).1; linarith only [h1, hu0_du, hu0_dd, hh_pos]
    have huc_du : |uParam c - uParam (aOfU ustar)| ≤ 2 * h := by
      rw [hss.2.2, abs_le]; constructor
      · have hle_u : ustar ≤ 10 / 13 + h := max_le (by linarith only [hcase]) (by linarith only [hh_pos])
        have h1 : 10 / 13 - (10 / 13 + h) ≤ uParam c - ustar := sub_le_sub (le_of_lt huc_gt) hle_u
        linarith only [h1, hh_pos]
      · have h1 : uParam c - ustar ≤ (u + h) - 10 / 13 := sub_le_sub (le_of_lt huc_lt) hustar_lo
        linarith only [h1, hcase, hh_pos]
    have huc_dd : |(uParam c - w') - d| ≤ 2 * h := by
      simp only [w', d]; rw [abs_le]; constructor <;> linarith only [huc_gt, huc_lt, hcase, huh_gt, hh_pos]
    have hlip2 := AHigh_sub_rCont_lip (a₁ := aOfU ustar) (a₂ := c) (d₁ := d) (d₂ := uParam c - w')
      hγ0 hγ1 hss.1 hss.2.1 hc_lo hc_hi hd_lo hd_hi
      (sub_nonneg.mpr (le_trans hw'_le_u0 (le_of_lt huc_gt)))
      (le_trans (sub_le_self (uParam c) hw'_nn) (by linarith only [huc_lt, huh_le, hlam_lt1]))
    have herr2 : AHigh (aOfU ustar) d - γ * rCont76 (aOfU ustar) - (2 ^ 25 + 1024) * h ≤
        AHigh c (uParam c - w') - γ * rCont76 c := by
      have h2 := (abs_le.mp hlip2).1; linarith only [h2, huc_du, huc_dd]
    have hlen1 : 0 ≤ 10 / 13 - (u - h) := by linarith only [hcase]
    have hlen2 : 0 ≤ u + h - 10 / 13 := by linarith only [huh_gt]
    have hmul1 := mul_le_mul_of_nonneg_left herr1 hlen1
    have hmul2 := mul_le_mul_of_nonneg_left herr2 hlen2
    have hcombine : (10 / 13 - (u - h)) * (AHigh (aOfU ustar) d - γ * rCont76 (aOfU ustar) - (2 ^ 25 + 1024) * h) +
        (u + h - 10 / 13) * (AHigh (aOfU ustar) d - γ * rCont76 (aOfU ustar) - (2 ^ 25 + 1024) * h) =
        2 * h * (AHigh (aOfU ustar) d - γ * rCont76 (aOfU ustar)) - 2 * (2 ^ 25 + 1024) * h ^ 2 := by ring
    have h27 : 2 * (2 ^ 25 + 1024) * h ^ 2 ≤ 2 ^ 27 * h ^ 2 := by nlinarith only [sq_nonneg h]
    linarith only [hpiece1, hpiece2_eq, hmul1, hmul2, hcombine, h27]

/-- **Region `W ≤ 0` Clean Drops (`w ≤ 0`):** Both `dp` and `dm` are `≥ 2 * h * (10/39)`! -/
lemma PhiGamma_W_le_zero_drops {γ u w h : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hh : 0 < h) (hu_lo : h ≤ u) (hu_hi : u + h ≤ lam78) (hw0 : w ≤ 0) :
    2 * h * (10 / 39 : ℝ) ≤ PhiGamma γ u w - PhiGamma γ u (w - 2 * h) ∧
    2 * h * (10 / 39 : ℝ) ≤ PhiGamma γ (u + h) (w - h) - PhiGamma γ (u - h) (w - h) := by
  have hw2 : w - 2 * h < 0 := by linarith only [hh, hw0]
  have hw1 : w - h < 0 := by linarith only [hh, hw0]
  constructor
  · unfold PhiGamma; rw [if_neg (not_le_of_gt hw2)]
    by_cases hweq : w = 0
    · subst hweq; rw [if_pos le_rfl, sub_zero, PhiGamma_w0 γ u (by linarith only [hh, hu_lo]) (by linarith only [hh, hu_hi])]; ring_nf; exact le_rfl
    · rw [if_neg (not_le_of_gt (lt_of_le_of_ne hw0 hweq))]; ring_nf; exact le_rfl
  · unfold PhiGamma; rw [if_neg (not_le_of_gt hw1), if_neg (not_le_of_gt hw1)]
    have hEJ := EExt_sub_gamma_JExt_mono (u₁ := u - h) (u₂ := u + h) hγ0 hγ1 (by linarith only [hu_lo]) hu_hi (by linarith only [hh])
    linarith only [hEJ]

/-! ### Part 4: Exact High-Chart Sign-Sensitive Schur Core & Good-Context Bias Bound -/

/-- **Exact High-Chart Sign-Sensitive 2×2 Schur Theorem (1 Complete Square!):**
    For ALL `a ∈ [0, 7/8]`, `d > 0`, `r_val ≤ R76 a` (or `r_val = 0`), `|ξ| ≤ 1`:
    Let `D0 = (3/2)(1 + a)`, `L = BParam a * d`, `A = AHigh a d - r_val`, `q = d / (4 * D0)`.
    If either `r_val = 0` OR (`23/100 ≤ a`, `r_val ≤ R76 a`, and `d * (1 - ξ^2) ≥ 4*(19/25)*(6/25)*(d - d0)`
    where `d0 = (38/6)*(1 - uParam a)`), then:
      `q ≤ L ∧ q ≤ A ∧ (ξ * q)^2 ≤ (L - q) * (A - q)`! -/
lemma high_chart_sign_sensitive_schur {a d r_val xi : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 7 / 8) (hd_pos : 0 < d) (hxi1 : |xi| ≤ 1)
    (hcase : r_val = 0 ∨
      (r_val ≤ R76 a ∧ (4 * (19 / 25 : ℝ) * (6 / 25)) * (d - (19 / 3 : ℝ) * (1 - uParam a)) ≤ d * (1 - xi ^ 2))) :
    let D0 : ℝ := (3 / 2 : ℝ) * (1 + a)
    let L : ℝ := BParam a * d
    let A : ℝ := AHigh a d - r_val
    let q : ℝ := d / (4 * D0)
    q ≤ L ∧ q ≤ A ∧ (xi * q) ^ 2 ≤ (L - q) * (A - q) := by
  dsimp only
  have h1ma : 0 < 1 - a := by linarith only [ha1]
  have h1pa : 0 < 1 + a := by linarith only [ha0]
  have h1ma_ne : 1 - a ≠ 0 := ne_of_gt h1ma
  have h1pa_ne : 1 + a ≠ 0 := ne_of_gt h1pa
  set D0 : ℝ := (3 / 2 : ℝ) * (1 + a)
  set L : ℝ := BParam a * d
  set q : ℝ := d / (4 * D0)
  have hLm_eq : L - q = d * (1 - a) / (6 * (1 + a) ^ 2) := by
    simp only [L, q, D0, BParam]; field_simp [h1pa_ne]; ring
  have hLm_pos : 0 < L - q := by rw [hLm_eq]; positivity
  have hq_le_L : q ≤ L := by linarith only [hLm_pos]
  -- Core identity: `(AHigh a d - r_val) - (q + xi^2 * q^2 / (L - q))`
  --   `= α * (d - ds)^2 + d * (1 - xi^2) / (6 * (1 - a)) - r_val`!
  have hcore_id : (AHigh a d - r_val) - (q + xi ^ 2 * q ^ 2 / (L - q)) =
      13 / (30 * (1 - a) ^ 3 * (1 + a) ^ 4) * (d - (10 / 13 : ℝ) * (1 - a ^ 2) ^ 2) ^ 2 +
      d * (1 - xi ^ 2) / (6 * (1 - a)) - r_val := by
    rw [hLm_eq]; simp only [AHigh, q, D0]
    field_simp [h1ma_ne, h1pa_ne, ne_of_gt hd_pos]; ring
  have hcore_nn : 0 ≤ (AHigh a d - r_val) - (q + xi ^ 2 * q ^ 2 / (L - q)) := by
    rw [hcore_id]
    rcases hcase with rfl | ⟨hr_le, hbias⟩
    · have h1 : 0 ≤ 13 / (30 * (1 - a) ^ 3 * (1 + a) ^ 4) * (d - (10 / 13 : ℝ) * (1 - a ^ 2) ^ 2) ^ 2 := by positivity
      have hxi_sq : xi ^ 2 ≤ 1 := by
        have h := abs_le.mp hxi1; nlinarith only [h.1, h.2]
      have h2 : 0 ≤ d * (1 - xi ^ 2) / (6 * (1 - a)) := div_nonneg (mul_nonneg (le_of_lt hd_pos) (by linarith only [hxi_sq])) (by linarith only [h1ma])
      linarith only [h1, h2]
    · set m : ℝ := (2 * (19 / 25 : ℝ) * (6 / 25)) / (3 * (1 - a))
      set α : ℝ := 13 / (30 * (1 - a) ^ 3 * (1 + a) ^ 4)
      set ds : ℝ := (10 / 13 : ℝ) * (1 - a ^ 2) ^ 2
      set d0 : ℝ := (19 / 3 : ℝ) * (1 - uParam a)
      have hα_pos : 0 < α := by simp only [α]; positivity
      have hdiv : m * (d - d0) ≤ d * (1 - xi ^ 2) / (6 * (1 - a)) := by
        have h1 := div_le_div_of_nonneg_right hbias (by linarith only [h1ma] : 0 ≤ 6 * (1 - a))
        have h2 : (4 * (19 / 25 : ℝ) * (6 / 25)) * (d - d0) / (6 * (1 - a)) = m * (d - d0) := by
          simp only [m]; field_simp [h1ma_ne]; ring
        linarith only [h1, h2]
      have hcsq : m * (ds - d0) - m ^ 2 / (4 * α) ≤ α * (d - ds) ^ 2 + m * (d - d0) := by
        have hsq : 0 ≤ α * (d - ds + m / (2 * α)) ^ 2 := by positivity
        have hid : α * (d - ds) ^ 2 + m * (d - d0) - (m * (ds - d0) - m ^ 2 / (4 * α)) =
            α * (d - ds + m / (2 * α)) ^ 2 := by field_simp [ne_of_gt hα_pos]; ring
        linarith only [hsq, hid]
      have hR76_eq : m * (ds - d0) - m ^ 2 / (4 * α) = R76 a := by
        simp only [m, ds, d0, α, uParam, R76]; field_simp [h1ma_ne, h1pa_ne]; ring
      linarith only [hdiv, hcsq, hR76_eq, hr_le]
  have hterm_nn : 0 ≤ xi ^ 2 * q ^ 2 / (L - q) := div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (le_of_lt hLm_pos)
  have hq_le_A : q ≤ AHigh a d - r_val := by linarith only [hcore_nn, hterm_nn]
  have hdet : (xi * q) ^ 2 ≤ (L - q) * ((AHigh a d - r_val) - q) := by
    have h1 : xi ^ 2 * q ^ 2 / (L - q) ≤ (AHigh a d - r_val) - q := by linarith only [hcore_nn]
    rw [div_le_iff₀ hLm_pos] at h1
    nlinarith only [h1]
  exact ⟨hq_le_L, hq_le_A, hdet⟩

/-- **Good-Context Bias Bound (`max(r_+, r_-) ≤ (19/25) * t` OR `t < T / 4000`):**
    Yields the exact linear lower bound `(4*(19/25)*(6/25)) * (d - (19/3)*(1 - u)) ≤ d * (1 - ξ^2)`! -/
lemma good_context_xi_bound {T t : Nat} {r rp rm : ℝ} (hT : 1000000 ≤ T) (_ht : t < T)
    (hr_pos : 0 < r) (hrp_nn : 0 ≤ rp) (hrm_nn : 0 ≤ rm) (hr_sum : rp + rm = r)
    (hr_le_t : r ≤ (t : ℝ))
    (hgood : t < T / 4000 ∨ (rp ≤ (19 / 25 : ℝ) * (t : ℝ) ∧ rm ≤ (19 / 25 : ℝ) * (t : ℝ))) :
    let h : ℝ := lam78 / ((T : ℝ) + 2)
    let u : ℝ := ((T : ℝ) - (t : ℝ) + r) * h
    let d : ℝ := 2 * r * h
    let xi : ℝ := (rp - rm) / r
    (4 * (19 / 25 : ℝ) * (6 / 25)) * (d - (19 / 3 : ℝ) * (1 - u)) ≤ d * (1 - xi ^ 2) := by
  dsimp only
  set h : ℝ := lam78 / ((T : ℝ) + 2)
  set u : ℝ := ((T : ℝ) - (t : ℝ) + r) * h
  set d : ℝ := 2 * r * h
  set xi : ℝ := (rp - rm) / r
  have hh_pos : 0 < h := by simp only [h]; rw [lam78_eq]; positivity
  have hd_pos : 0 < d := by simp only [d]; positivity
  have hxi1 : |xi| ≤ 1 := by
    simp only [xi]; rw [abs_div, _root_.abs_of_pos hr_pos, div_le_one hr_pos, abs_le]
    constructor <;> linarith only [hrp_nn, hrm_nn, hr_sum]
  have hxi_sq1 : xi ^ 2 ≤ 1 := by have := abs_le.mp hxi1; nlinarith only [this.1, this.2]
  have hu_le_lam : u ≤ lam78 := by
    have hT_r : (T : ℝ) - (t : ℝ) + r ≤ (T : ℝ) := by linarith only [hr_le_t]
    have hlam_pos : 0 < lam78 := by rw [lam78_eq]; norm_num
    have hmul : ((T : ℝ) - (t : ℝ) + r) * h ≤ (T : ℝ) * h := mul_le_mul_of_nonneg_right hT_r (le_of_lt hh_pos)
    have hTh : (T : ℝ) * h ≤ lam78 := by
      simp only [h]; rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (T : ℝ) + 2)]
      nlinarith only [hlam_pos]
    exact le_trans hmul hTh
  by_cases hd_le : d ≤ (19 / 3 : ℝ) * (1 - u)
  · have h1 : (4 * (19 / 25 : ℝ) * (6 / 25)) * (d - (19 / 3 : ℝ) * (1 - u)) ≤ 0 := by linarith only [hd_le]
    have h2 : 0 ≤ d * (1 - xi ^ 2) := mul_nonneg (le_of_lt hd_pos) (by linarith only [hxi_sq1])
    linarith only [h1, h2]
  · push_neg at hd_le
    rcases hgood with ht_small | ⟨hrp_le, hrm_le⟩
    · -- Contradiction! `t < T / 4000` implies `d < 2/4000 < (19/3)*(1 - lam78) ≤ (19/3)*(1 - u)`!
      exfalso
      have ht_r : (t : ℝ) ≤ (T : ℝ) / 4000 := by
        have hnat : 4000 * t ≤ T := by omega
        have : (4000 : ℝ) * (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast hnat
        linarith only [this]
      have hd_small : d < 2 / 4000 := by
        have h1 : d ≤ 2 * ((T : ℝ) / 4000) * h := by
          simp only [d]; nlinarith only [hr_le_t, ht_r, hh_pos]
        have hTh : (T : ℝ) * h < lam78 := by
          simp only [h]; rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (T : ℝ) + 2)]
          have : 0 < lam78 := by rw [lam78_eq]; norm_num
          nlinarith only [this]
        have hlam_lt1 : lam78 < 1 := by rw [lam78_eq]; norm_num
        nlinarith only [h1, hTh, hlam_lt1]
      have hd0_lo : (2 / 4000 : ℝ) < (19 / 3 : ℝ) * (1 - lam78) := by rw [lam78_eq]; norm_num
      linarith only [hd_le, hd_small, hd0_lo, hu_le_lam]
    · -- `d > d0` and `rp, rm ≤ (19/25) t` ⇒ `|xi| ≤ xm := 13/25 + (76/25)*(1 - u)/d`!
      have htau_le : (t : ℝ) * h ≤ 1 - u + d / 2 := by
        have hTh : (T : ℝ) * h ≤ 1 := by
          simp only [h]; rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (T : ℝ) + 2)]
          rw [lam78_eq]; linarith only [show (0 : ℝ) ≤ (T : ℝ) from Nat.cast_nonneg T]
        have heq : (t : ℝ) * h = (T : ℝ) * h - u + d / 2 := by simp only [u, d]; ring
        linarith only [hTh, heq]
      set xm : ℝ := (13 / 25 : ℝ) + (76 / 25 : ℝ) * (1 - u) / d
      have h1mu : 0 ≤ 1 - u := by
        have : lam78 < 1 := by rw [lam78_eq]; norm_num
        linarith only [hu_le_lam, this]
      have hxm_nn : 0 ≤ xm := by
        simp only [xm]; exact add_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) h1mu) (le_of_lt hd_pos))
      have hxi_cap : |xi| ≤ xm := by
        have hdiff_le : |rp - rm| ≤ 2 * ((19 / 25 : ℝ) * (t : ℝ)) - r := by
          rw [abs_le]; constructor <;> linarith only [hr_sum, hrp_le, hrm_le]
        have h1 : |xi| ≤ (2 * ((19 / 25 : ℝ) * (t : ℝ)) - r) / r := by
          simp only [xi]; rw [abs_div, _root_.abs_of_pos hr_pos]
          exact div_le_div_of_nonneg_right hdiff_le (le_of_lt hr_pos)
        have h2 : (2 * ((19 / 25 : ℝ) * (t : ℝ)) - r) / r = (76 / 25 : ℝ) * ((t : ℝ) * h) / d - 1 := by
          simp only [d]; field_simp [ne_of_gt hr_pos, ne_of_gt hh_pos]; ring
        have h3 : (76 / 25 : ℝ) * ((t : ℝ) * h) / d - 1 ≤ (76 / 25 : ℝ) * (1 - u + d / 2) / d - 1 := by
          have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htau_le (by norm_num : (0 : ℝ) ≤ 76 / 25)) (le_of_lt hd_pos)
          linarith only [this]
        have h4 : (76 / 25 : ℝ) * (1 - u + d / 2) / d - 1 = xm := by
          simp only [xm]; field_simp [ne_of_gt hd_pos]; ring
        calc |xi| ≤ (2 * ((19 / 25 : ℝ) * (t : ℝ)) - r) / r := h1
          _ = (76 / 25 : ℝ) * ((t : ℝ) * h) / d - 1 := h2
          _ ≤ (76 / 25 : ℝ) * (1 - u + d / 2) / d - 1 := h3
          _ = xm := h4
      have hxi_sq : xi ^ 2 ≤ xm ^ 2 := by
        rw [← _root_.sq_abs xi]; nlinarith only [hxi_cap, abs_nonneg xi, hxm_nn]
      have hstep1 : d * (1 - xm ^ 2) ≤ d * (1 - xi ^ 2) := by nlinarith only [hxi_sq, hd_pos]
      have hstep2 : (4 * (19 / 25 : ℝ) * (6 / 25)) * (d - (19 / 3 : ℝ) * (1 - u)) ≤ d * (1 - xm ^ 2) := by
        have hid : d * (1 - xm ^ 2) - (4 * (19 / 25 : ℝ) * (6 / 25)) * (d - (19 / 3 : ℝ) * (1 - u)) =
            (912 / 625 : ℝ) * (1 - u) * (d - (19 / 3 : ℝ) * (1 - u)) / d := by
          simp only [xm]; field_simp [ne_of_gt hd_pos]; ring
        have hnn : 0 ≤ (912 / 625 : ℝ) * (1 - u) * (d - (19 / 3 : ℝ) * (1 - u)) / d :=
          div_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1mu) (by linarith only [hd_le])) (le_of_lt hd_pos)
        linarith only [hid, hnn]
      exact le_trans hstep2 hstep1


end QROMExactConstants.ShiftedCutoffPotentialCore
