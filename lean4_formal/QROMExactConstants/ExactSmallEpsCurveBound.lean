/-
ExactSmallEpsCurveBound.lean
Exact closed-form small-epsilon collision-finding probability curve for the standard bitstring
XOR-QROM in Lean 4.16.0 + Mathlib4, proved exclusively in pure standard axioms
(`[propext, Classical.choice, Quot.sound]`, zero `native_decide`, zero `Lean.ofReduceBool`, zero `sorry`).

Main result (`unconditional_std_bitstring_xor_qrom_4_9_curve`):
For every output bit length `n : Nat`, every query count `T : Nat`, every finite ancilla `A` and
domain `X`, every sequence of algorithm unitaries `U_init, U t`, every normalized initial state `v₀`,
and every deterministic output map `out : A → X × X`:
  `stdCollisionFindProb out (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T)`
  `  ≤ (√((4/9) * T^3 / 2^n + (4/3) * T^2 / 2^n) + √(12 / 2^n))^2`.

This achieves the exact leading constant `4/9`, strictly improving by a factor of 2 over the sharp
single-variable compressed-oracle amplitude-triangle bound `(8/9) * T^3 / 2^n`, via the closed-form
degree-3 Eikonal potential `V(t, r) = (T - t) * r + T(T - t)/2 + (T - t)^3 / (6T)`.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import QROMExactConstants.EikonalPolyCert
import QROMExactConstants.StandardOracleCollisionFinding

namespace QROMExactConstants.ExactSmallEpsCurveBound

open Matrix BigOperators Real Complex
  QROMExactConstants.EikonalPolyCert
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.ConcreteMultiSlotQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.ExactPhysical4x4Block
  QROMExactConstants.HypothesisFreeCollisionBound
  QROMExactConstants.StandardOracleCollisionFinding

/-! ### Part 1: Exact Rational 4x4 Physical Schur-Complement Lemma (Pure Standard Axioms) -/

private lemma quad3_nonneg_of_schur {p q d α β x y z : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hschur : α ^ 2 / p + β ^ 2 / q ≤ d) :
    0 ≤ p * x ^ 2 + q * y ^ 2 + d * z ^ 2 + 2 * α * x * z + 2 * β * y * z := by
  have h1 : p * x ^ 2 + 2 * α * x * z = p * (x + α * z / p) ^ 2 - (α ^ 2 / p) * z ^ 2 := by
    field_simp [ne_of_gt hp]; ring
  have h2 : q * y ^ 2 + 2 * β * y * z = q * (y + β * z / q) ^ 2 - (β ^ 2 / q) * z ^ 2 := by
    field_simp [ne_of_gt hq]; ring
  have hsq1 : 0 ≤ p * (x + α * z / p) ^ 2 := mul_nonneg (le_of_lt hp) (sq_nonneg _)
  have hsq2 : 0 ≤ q * (y + β * z / q) ^ 2 := mul_nonneg (le_of_lt hq) (sq_nonneg _)
  have hrem : 0 ≤ (d - α ^ 2 / p - β ^ 2 / q) * z ^ 2 := mul_nonneg (by linarith) (sq_nonneg z)
  linarith

private lemma cancel_rp_div {rp r M F d h : ℝ} (hrp : rp ≠ 0) (hr : r ≠ 0) (hh : h ≠ 0) :
    d * (rp / M * F) / ((rp / r) * h) = F * ((r / M) * (d / h)) := by
  have h1 : rp / r ≠ 0 := div_ne_zero hrp hr
  rw [div_eq_iff (mul_ne_zero h1 hh)]
  have hrhs : F * ((r / M) * (d / h)) * ((rp / r) * h) =
      F * ((r / r) * (rp / M) * ((d / h) * h)) := by ring
  rw [hrhs, div_self hr, one_mul, div_mul_cancel₀ _ hh]
  ring

private lemma quad4_nonneg_of_rational_schur
    {M rp rm r b f g b' f' g' x0 x1 zp zm : ℝ}
    (hM_pos : 0 < M) (hrp_nn : 0 ≤ rp) (hrm_nn : 0 ≤ rm)
    (hsum_r : rp + rm = r) (h2r_lt : 2 * r < M)
    (hf_mono : f' ≤ f) (hg_mono : g' ≤ g)
    (h00_pos : 0 < (b - f') - (r / M) * (g' - f'))
    (h11_pos : 0 < (f - b') + (r / M) * (g - f))
    (hschur : (r / M) *
        ((g' - f') ^ 2 / ((b - f') - (r / M) * (g' - f')) +
         (g - f) ^ 2 / ((f - b') + (r / M) * (g - f))) ≤ g - g') :
    0 ≤
      ((b - f') - ((rp + rm) / M) * (g' - f')) * x0 ^ 2 +
      ((f - b') + ((rp + rm) / M) * (g - f)) * x1 ^ 2 +
      ((g - g') - (2 * rp / M) * ((g - g') - (f - f'))) * zp ^ 2 +
      ((g - g') - (2 * rm / M) * ((g - g') - (f - f'))) * zm ^ 2 -
      2 * (g' - f') * Real.sqrt ((rp / M) * (1 - 2 * rp / M)) * x0 * zp +
      2 * (g - f) * Real.sqrt ((rp / M) * (1 - 2 * rp / M)) * x1 * zp -
      2 * (g' - f') * Real.sqrt ((rm / M) * (1 - 2 * rm / M)) * x0 * zm -
      2 * (g - f) * Real.sqrt ((rm / M) * (1 - 2 * rm / M)) * x1 * zm := by
  rw [hsum_r]
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  set h00 : ℝ := (b - f') - (r / M) * (g' - f')
  set h11 : ℝ := (f - b') + (r / M) * (g - f)
  change 0 < h00 at h00_pos
  change 0 < h11 at h11_pos
  change (r / M) * ((g' - f') ^ 2 / h00 + (g - f) ^ 2 / h11) ≤ g - g' at hschur
  clear_value h00 h11
  have hfac_p_nn : 0 ≤ 1 - 2 * rp / M := by
    have : 2 * rp / M ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
    linarith
  have hfac_m_nn : 0 ≤ 1 - 2 * rm / M := by
    have : 2 * rm / M ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
    linarith
  have h22_ge : (1 - 2 * rp / M) * (g - g') ≤ (g - g') - (2 * rp / M) * ((g - g') - (f - f')) := by
    have hnn : 0 ≤ (2 * rp / M) * (f - f') :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hrp_nn) (le_of_lt hM_pos)) (by linarith)
    linarith
  have h33_ge : (1 - 2 * rm / M) * (g - g') ≤ (g - g') - (2 * rm / M) * ((g - g') - (f - f')) := by
    have hnn : 0 ≤ (2 * rm / M) * (f - f') :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hrm_nn) (le_of_lt hM_pos)) (by linarith)
    linarith
  have hrp_M_nn : 0 ≤ (rp / M) * (1 - 2 * rp / M) :=
    mul_nonneg (div_nonneg hrp_nn (le_of_lt hM_pos)) hfac_p_nn
  have hrm_M_nn : 0 ≤ (rm / M) * (1 - 2 * rm / M) :=
    mul_nonneg (div_nonneg hrm_nn (le_of_lt hM_pos)) hfac_m_nn
  by_cases hr0 : r = 0
  · have hrp0 : rp = 0 := by linarith
    have hrm0 : rm = 0 := by linarith
    rw [hrp0, hrm0]
    simp only [zero_div, zero_mul, Real.sqrt_zero, mul_zero, sub_zero, add_zero]
    have h0 : 0 ≤ h00 * x0 ^ 2 := mul_nonneg (le_of_lt h00_pos) (sq_nonneg x0)
    have h1 : 0 ≤ h11 * x1 ^ 2 := mul_nonneg (le_of_lt h11_pos) (sq_nonneg x1)
    have h2 : 0 ≤ (g - g') * zp ^ 2 := mul_nonneg (by linarith) (sq_nonneg zp)
    have h3 : 0 ≤ (g - g') * zm ^ 2 := mul_nonneg (by linarith) (sq_nonneg zm)
    linarith only [h0, h1, h2, h3]
  · have hr_pos : 0 < r := lt_of_le_of_ne (by linarith) (Ne.symm hr0)
    have hsplit_00 : h00 = (rp / r) * h00 + (rm / r) * h00 := by
      calc h00 = 1 * h00 := (one_mul _).symm
        _ = (r / r) * h00 := by rw [div_self (ne_of_gt hr_pos)]
        _ = ((rp + rm) / r) * h00 := by rw [hsum_r]
        _ = (rp / r) * h00 + (rm / r) * h00 := by ring
    have hsplit_11 : h11 = (rp / r) * h11 + (rm / r) * h11 := by
      calc h11 = 1 * h11 := (one_mul _).symm
        _ = (r / r) * h11 := by rw [div_self (ne_of_gt hr_pos)]
        _ = ((rp + rm) / r) * h11 := by rw [hsum_r]
        _ = (rp / r) * h11 + (rm / r) * h11 := by ring
    have hpiece_p : 0 ≤ ((rp / r) * h00) * x0 ^ 2 + ((rp / r) * h11) * x1 ^ 2 +
        ((1 - 2 * rp / M) * (g - g')) * zp ^ 2 +
        2 * (-(g' - f') * Real.sqrt ((rp / M) * (1 - 2 * rp / M))) * x0 * zp +
        2 * ((g - f) * Real.sqrt ((rp / M) * (1 - 2 * rp / M))) * x1 * zp := by
      by_cases hrp0 : rp = 0
      · rw [hrp0]; simp only [zero_div, zero_mul, Real.sqrt_zero, mul_zero, sub_zero, one_mul, add_zero, zero_add]
        exact mul_nonneg (by linarith) (sq_nonneg zp)
      · have hrp_pos : 0 < rp := lt_of_le_of_ne hrp_nn (Ne.symm hrp0)
        have hp0 : 0 < (rp / r) * h00 := mul_pos (div_pos hrp_pos hr_pos) h00_pos
        have hp1 : 0 < (rp / r) * h11 := mul_pos (div_pos hrp_pos hr_pos) h11_pos
        apply quad3_nonneg_of_schur hp0 hp1
        rw [mul_pow, neg_sq, Real.sq_sqrt hrp_M_nn, mul_pow, Real.sq_sqrt hrp_M_nn]
        have halg : (g' - f') ^ 2 * (rp / M * (1 - 2 * rp / M)) / ((rp / r) * h00) +
            (g - f) ^ 2 * (rp / M * (1 - 2 * rp / M)) / ((rp / r) * h11) =
            (1 - 2 * rp / M) * ((r / M) * ((g' - f') ^ 2 / h00 + (g - f) ^ 2 / h11)) := by
          rw [cancel_rp_div (ne_of_gt hrp_pos) (ne_of_gt hr_pos) (ne_of_gt h00_pos),
              cancel_rp_div (ne_of_gt hrp_pos) (ne_of_gt hr_pos) (ne_of_gt h11_pos)]
          ring
        rw [halg]
        exact mul_le_mul_of_nonneg_left hschur hfac_p_nn
    have hpiece_m : 0 ≤ ((rm / r) * h00) * x0 ^ 2 + ((rm / r) * h11) * x1 ^ 2 +
        ((1 - 2 * rm / M) * (g - g')) * zm ^ 2 +
        2 * (-(g' - f') * Real.sqrt ((rm / M) * (1 - 2 * rm / M))) * x0 * zm +
        2 * (-(g - f) * Real.sqrt ((rm / M) * (1 - 2 * rm / M))) * x1 * zm := by
      by_cases hrm0 : rm = 0
      · rw [hrm0]; simp only [zero_div, zero_mul, Real.sqrt_zero, mul_zero, sub_zero, one_mul, add_zero, zero_add]
        exact mul_nonneg (by linarith) (sq_nonneg zm)
      · have hrm_pos : 0 < rm := lt_of_le_of_ne hrm_nn (Ne.symm hrm0)
        have hm0 : 0 < (rm / r) * h00 := mul_pos (div_pos hrm_pos hr_pos) h00_pos
        have hm1 : 0 < (rm / r) * h11 := mul_pos (div_pos hrm_pos hr_pos) h11_pos
        apply quad3_nonneg_of_schur hm0 hm1
        rw [mul_pow, neg_sq, Real.sq_sqrt hrm_M_nn, mul_pow, neg_sq, Real.sq_sqrt hrm_M_nn]
        have halg : (g' - f') ^ 2 * (rm / M * (1 - 2 * rm / M)) / ((rm / r) * h00) +
            (g - f) ^ 2 * (rm / M * (1 - 2 * rm / M)) / ((rm / r) * h11) =
            (1 - 2 * rm / M) * ((r / M) * ((g' - f') ^ 2 / h00 + (g - f) ^ 2 / h11)) := by
          rw [cancel_rp_div (ne_of_gt hrm_pos) (ne_of_gt hr_pos) (ne_of_gt h00_pos),
              cancel_rp_div (ne_of_gt hrm_pos) (ne_of_gt hr_pos) (ne_of_gt h11_pos)]
          ring
        rw [halg]
        exact mul_le_mul_of_nonneg_left hschur hfac_m_nn
    have h22_z : ((1 - 2 * rp / M) * (g - g')) * zp ^ 2 ≤
        ((g - g') - (2 * rp / M) * ((g - g') - (f - f'))) * zp ^ 2 :=
      mul_le_mul_of_nonneg_right h22_ge (sq_nonneg zp)
    have h33_z : ((1 - 2 * rm / M) * (g - g')) * zm ^ 2 ≤
        ((g - g') - (2 * rm / M) * ((g - g') - (f - f'))) * zm ^ 2 :=
      mul_le_mul_of_nonneg_right h33_ge (sq_nonneg zm)
    have hsum_00 : ((rp / r) * h00) * x0 ^ 2 + ((rm / r) * h00) * x0 ^ 2 = h00 * x0 ^ 2 := by
      rw [← add_mul, ← hsplit_00]
    have hsum_11 : ((rp / r) * h11) * x1 ^ 2 + ((rm / r) * h11) * x1 ^ 2 = h11 * x1 ^ 2 := by
      rw [← add_mul, ← hsplit_11]
    linarith only [hpiece_p, hpiece_m, h22_z, h33_z, hsum_00, hsum_11]

/-- Exact finite-`M` single-slot fixed-time monotonicity from a single rational Schur-complement
    inequality `(r / M) * ((g' - f')^2 / h00 + (g - f)^2 / h11) ≤ g - g'`.
    The finite-`M` factor `(1 - 2 * r_± / M)` cancels identically between the off-diagonal
    entries and the diagonal entries `h22, h33`. -/
theorem physical_one_query_fixed_of_rational_schur
    {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (A : Finset Y) (c : Y → ℝ) (hc_sq : ∀ y, c y ^ 2 = 1) (hc_bal : ∑ y : Y, c y = 0)
    (h2A_lt : 2 * A.card < Fintype.card Y)
    {b f g b' f' g' : ℝ}
    (hf_mono : f' ≤ f) (hg_mono : g' ≤ g)
    (h00_pos : 0 < (b - f') - ((A.card : ℝ) / (Fintype.card Y : ℝ)) * (g' - f'))
    (h11_pos : 0 < (f - b') + ((A.card : ℝ) / (Fintype.card Y : ℝ)) * (g - f))
    (hschur : ((A.card : ℝ) / (Fintype.card Y : ℝ)) *
        ((g' - f') ^ 2 / ((b - f') - ((A.card : ℝ) / (Fintype.card Y : ℝ)) * (g' - f')) +
         (g - f) ^ 2 / ((f - b') + ((A.card : ℝ) / (Fintype.card Y : ℝ)) * (g - f))) ≤ g - g')
    (u : Y → ℝ) :
    let d : Y → ℝ := fun y => if y ∈ A then g else f
    let d' : Y → ℝ := fun y => if y ∈ A then g' else f'
    singleSlotPotReal d' b' (fun y => c y * u y) ≤ singleSlotPotReal d b u := by
  classical
  dsimp only
  rcases singleSlotPotReal_exact_4x4_fixed A c hc_sq hc_bal h2A_lt b f g b' f' g' u
    with ⟨x0, x1, zp, zm, _, hexact⟩
  rw [← sub_nonneg, hexact]
  have hsum_r : ((A.filter (fun y => c y = 1)).card : ℝ) + ((A.filter (fun y => c y ≠ 1)).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast (Finset.filter_card_add_filter_neg_card_eq_card (s := A) (fun y => c y = 1))
  have hmain := quad4_nonneg_of_rational_schur
    (M := (Fintype.card Y : ℝ))
    (rp := ((A.filter (fun y => c y = 1)).card : ℝ))
    (rm := ((A.filter (fun y => c y ≠ 1)).card : ℝ))
    (r := (A.card : ℝ))
    (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hsum_r (by exact_mod_cast h2A_lt) hf_mono hg_mono h00_pos h11_pos hschur
    (x0 := x0) (x1 := x1) (zp := zp) (zm := zm)
  have hperpA : 0 ≤ (g - g') * ∑ y ∈ A, perpProj4D A c u y ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hg_mono) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hperpQ : 0 ≤ (f - f') * ∑ y ∈ Aᶜ, perpProj4D A c u y ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hf_mono) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  linarith only [hmain, hperpA, hperpQ]

/-! ### Part 2: Soundness of Ring Reflection over `ℤ[a][b][s]` (`EikonalPolyCert`) -/

private def evalP1 (a : ℝ) : P1 → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) + a * evalP1 a cs

private def evalP2 (a b : ℝ) : P2 → ℝ
  | [] => 0
  | p :: ps => evalP1 a p + b * evalP2 a b ps

private def evalP3 (a b s : ℝ) : P3 → ℝ
  | [] => 0
  | p :: ps => evalP2 a b p + s * evalP3 a b s ps

private lemma evalP1_add (a : ℝ) : ∀ p q, evalP1 a (p1Add p q) = evalP1 a p + evalP1 a q
  | [], q => by simp [p1Add, evalP1]
  | c :: cs, [] => by simp [p1Add, evalP1]
  | c :: cs, d :: ds => by simp [p1Add, evalP1, evalP1_add a cs ds]; ring

private lemma evalP1_neg (a : ℝ) : ∀ p, evalP1 a (p1Neg p) = -evalP1 a p
  | [] => by simp [p1Neg, evalP1]
  | c :: cs => by simp [p1Neg, evalP1, evalP1_neg a cs]; ring

private lemma evalP1_scale (a : ℝ) (k : Int) : ∀ p, evalP1 a (p1Scale k p) = (k : ℝ) * evalP1 a p
  | [] => by simp [p1Scale, evalP1]
  | c :: cs => by simp [p1Scale, evalP1, evalP1_scale a k cs]; ring

private lemma evalP1_mul (a : ℝ) : ∀ p q, evalP1 a (p1Mul p q) = evalP1 a p * evalP1 a q
  | [], q => by simp [p1Mul, evalP1]
  | c :: cs, q => by simp [p1Mul, evalP1, evalP1_add, evalP1_scale, evalP1_mul a cs q]; ring

private lemma evalP1_nonneg {a : ℝ} (ha : 0 ≤ a) : ∀ p, p1AllNonneg p = true → 0 ≤ evalP1 a p
  | [], _ => by simp [evalP1]
  | c :: cs, h => by
    simp only [p1AllNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : (0 : ℝ) ≤ (c : ℝ) := Int.cast_nonneg.mpr h.1
    have hcs := evalP1_nonneg ha cs h.2
    simp only [evalP1]; positivity

private lemma evalP2_add (a b : ℝ) : ∀ p q, evalP2 a b (p2Add p q) = evalP2 a b p + evalP2 a b q
  | [], q => by simp [p2Add, evalP2]
  | c :: cs, [] => by simp [p2Add, evalP2]
  | c :: cs, d :: ds => by simp [p2Add, evalP2, evalP1_add, evalP2_add a b cs ds]; ring

private lemma evalP2_neg (a b : ℝ) : ∀ p, evalP2 a b (p2Neg p) = -evalP2 a b p
  | [] => by simp [p2Neg, evalP2]
  | c :: cs => by simp [p2Neg, evalP2, evalP1_neg, evalP2_neg a b cs]; ring

private lemma evalP2_scale (a b : ℝ) (k : P1) : ∀ p, evalP2 a b (p2Scale k p) = evalP1 a k * evalP2 a b p
  | [] => by simp [p2Scale, evalP2]
  | c :: cs => by simp [p2Scale, evalP2, evalP1_mul, evalP2_scale a b k cs]; ring

private lemma evalP2_mul (a b : ℝ) : ∀ p q, evalP2 a b (p2Mul p q) = evalP2 a b p * evalP2 a b q
  | [], q => by simp [p2Mul, evalP2]
  | c :: cs, q => by simp [p2Mul, evalP2, evalP1, evalP2_add, evalP2_scale, evalP2_mul a b cs q]; ring

private lemma evalP2_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ∀ p, p2AllNonneg p = true → 0 ≤ evalP2 a b p
  | [], _ => by simp [evalP2]
  | c :: cs, h => by
    simp only [p2AllNonneg, Bool.and_eq_true] at h
    have hc := evalP1_nonneg ha c h.1
    have hcs := evalP2_nonneg ha hb cs h.2
    simp only [evalP2]; positivity

private lemma evalP3_add (a b s : ℝ) : ∀ p q, evalP3 a b s (p3Add p q) = evalP3 a b s p + evalP3 a b s q
  | [], q => by simp [p3Add, evalP3]
  | c :: cs, [] => by simp [p3Add, evalP3]
  | c :: cs, d :: ds => by simp [p3Add, evalP3, evalP2_add, evalP3_add a b s cs ds]; ring

private lemma evalP3_neg (a b s : ℝ) : ∀ p, evalP3 a b s (p3Neg p) = -evalP3 a b s p
  | [] => by simp [p3Neg, evalP3]
  | c :: cs => by simp [p3Neg, evalP3, evalP2_neg, evalP3_neg a b s cs]; ring

private lemma evalP3_sub (a b s : ℝ) (p q : P3) :
    evalP3 a b s (p3Sub p q) = evalP3 a b s p - evalP3 a b s q := by
  simp [p3Sub, evalP3_add, evalP3_neg, sub_eq_add_neg]

private lemma evalP3_scale (a b s : ℝ) (k : P2) : ∀ p, evalP3 a b s (p3Scale k p) = evalP2 a b k * evalP3 a b s p
  | [] => by simp [p3Scale, evalP3]
  | c :: cs => by simp [p3Scale, evalP3, evalP2_mul, evalP3_scale a b s k cs]; ring

private lemma evalP3_mul (a b s : ℝ) : ∀ p q, evalP3 a b s (p3Mul p q) = evalP3 a b s p * evalP3 a b s q
  | [], q => by simp [p3Mul, evalP3]
  | c :: cs, q => by simp [p3Mul, evalP3, evalP2, evalP3_add, evalP3_scale, evalP3_mul a b s cs q]; ring

private lemma evalP3_pow (a b s : ℝ) (p : P3) : ∀ n, evalP3 a b s (p3Pow p n) = evalP3 a b s p ^ n
  | 0 => by simp [p3Pow, p3Const, evalP3, evalP2, evalP1]
  | n + 1 => by simp [p3Pow, evalP3_mul, evalP3_pow a b s p n, pow_succ']

private lemma evalP3_nonneg {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    ∀ p, p3AllNonneg p = true → 0 ≤ evalP3 a b s p
  | [], _ => by simp [evalP3]
  | c :: cs, h => by
    simp only [p3AllNonneg, Bool.and_eq_true] at h
    have hc := evalP2_nonneg ha hb c h.1
    have hcs := evalP3_nonneg ha hb hs cs h.2
    simp only [evalP3]; positivity

private lemma evalP3_const (a b s : ℝ) (c : Int) : evalP3 a b s (p3Const c) = (c : ℝ) := by
  simp [p3Const, evalP3, evalP2, evalP1]
private lemma evalP3_A (a b s : ℝ) : evalP3 a b s p3A = a := by simp [p3A, evalP3, evalP2, evalP1]
private lemma evalP3_B (a b s : ℝ) : evalP3 a b s p3B = b := by simp [p3B, evalP3, evalP2, evalP1]
private lemma evalP3_S (a b s : ℝ) : evalP3 a b s p3S = s := by simp [p3S, evalP3, evalP2, evalP1]

private lemma eik_n1_pos_cert {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    let T := a + b + s + 1
    let t := a + b
    let r := a
    let DW := 6 * T * r + 3 * T + 3 * t ^ 2 + 3 * t + 1
    let B11 := 4 * T ^ 3 + 12 * T ^ 2 - 6 * T * (T - t - 1) * (r + 1) - 3 * T ^ 2 * (T - t - 1) - (T - t - 1) ^ 3
    1 ≤ B11 * DW - 36 * T ^ 3 * r := by
  have hnn : 0 ≤ evalP3 a b s polyN1_minus_one := evalP3_nonneg ha hb hs polyN1_minus_one polyN1_minus_one_allNonneg
  have heq : evalP3 a b s polyN1_minus_one =
      ((4 * (a + b + s + 1) ^ 3 + 12 * (a + b + s + 1) ^ 2 -
        6 * (a + b + s + 1) * (a + b + s + 1 - (a + b) - 1) * (a + 1) -
        3 * (a + b + s + 1) ^ 2 * (a + b + s + 1 - (a + b) - 1) -
        (a + b + s + 1 - (a + b) - 1) ^ 3) *
       (6 * (a + b + s + 1) * a + 3 * (a + b + s + 1) + 3 * (a + b) ^ 2 + 3 * (a + b) + 1) -
       36 * (a + b + s + 1) ^ 3 * a) - 1 := by
    simp only [polyN1_minus_one, polyN1, polyB11, polyDW, polyT3r, polyT, poly_t, poly_r, poly_u1,
      evalP3_add, evalP3_sub, evalP3_mul, evalP3_pow, evalP3_const, evalP3_A, evalP3_B, evalP3_S]
    push_cast; ring
  dsimp only; linarith only [hnn, heq]

private lemma eik_n2_nonneg_cert {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    let T := a + b + s + 1
    let t := a + b
    let r := a
    let DW := 6 * T * r + 3 * T + 3 * t ^ 2 + 3 * t + 1
    let DZ := 12 * T ^ 2 + 6 * T * r - 12 * T * t - 3 * T + 3 * t ^ 2 + 3 * t + 1
    let DT := 6 * T ^ 2 + 6 * T * r - 6 * T * t + 3 * T + 3 * t ^ 2 + 3 * t + 1
    let B01 := 4 * T ^ 3 + 12 * T ^ 2 - 6 * T * (T - t) * (r + 1) - 3 * T ^ 2 * (T - t) - (T - t) ^ 3
    let B11 := 4 * T ^ 3 + 12 * T ^ 2 - 6 * T * (T - t - 1) * (r + 1) - 3 * T ^ 2 * (T - t - 1) - (T - t - 1) ^ 3
    let QQ := 2 * T * r - 2 * T * t + t ^ 2
    0 ≤ 2 * (DT * (B11 * DW - 36 * T ^ 3 * r) * B01 * DZ -
             36 * T ^ 3 * r * (B01 ^ 2 * DZ + B11 * (B11 * DW - 36 * T ^ 3 * r))) -
          9 * (DW + DZ) * B11 * B01 * QQ ^ 2 := by
  have hnn : 0 ≤ evalP3 a b s polyN2 := evalP3_nonneg ha hb hs polyN2 polyN2_allNonneg
  set T := a + b + s + 1
  set t := a + b
  set r := a
  have hT : evalP3 a b s polyT = T := by
    simp only [polyT, evalP3_add, evalP3_const, evalP3_A, evalP3_B, evalP3_S]; push_cast; ring
  have ht : evalP3 a b s poly_t = t := by simp only [poly_t, evalP3_add, evalP3_A, evalP3_B]; rfl
  have hr : evalP3 a b s poly_r = r := evalP3_A a b s
  have hu0 : evalP3 a b s poly_u0 = T - t := by
    simp only [poly_u0, evalP3_add, evalP3_const, evalP3_S]; push_cast; simp only [T, t]; ring
  have hu1 : evalP3 a b s poly_u1 = T - t - 1 := by
    simp only [poly_u1, evalP3_S]; simp only [T, t]; ring
  have hDW : evalP3 a b s polyDW = 6 * T * r + 3 * T + 3 * t ^ 2 + 3 * t + 1 := by
    simp only [polyDW, evalP3_add, evalP3_mul, evalP3_pow, evalP3_const, hT, ht, hr]; push_cast; ring
  have hDZ : evalP3 a b s polyDZ = 12 * T ^ 2 + 6 * T * r - 12 * T * t - 3 * T + 3 * t ^ 2 + 3 * t + 1 := by
    simp only [polyDZ, evalP3_add, evalP3_sub, evalP3_mul, evalP3_pow, evalP3_const, hT, ht, hr]; push_cast; ring
  have hDT : evalP3 a b s polyDT = 6 * T ^ 2 + 6 * T * r - 6 * T * t + 3 * T + 3 * t ^ 2 + 3 * t + 1 := by
    simp only [polyDT, evalP3_add, evalP3_sub, evalP3_mul, evalP3_pow, evalP3_const, hT, ht, hr]; push_cast; ring
  have hB01 : evalP3 a b s polyB01 = 4 * T ^ 3 + 12 * T ^ 2 - 6 * T * (T - t) * (r + 1) - 3 * T ^ 2 * (T - t) - (T - t) ^ 3 := by
    simp only [polyB01, evalP3_add, evalP3_sub, evalP3_mul, evalP3_pow, evalP3_const, hT, hr, hu0]; push_cast; ring
  have hB11 : evalP3 a b s polyB11 = 4 * T ^ 3 + 12 * T ^ 2 - 6 * T * (T - t - 1) * (r + 1) - 3 * T ^ 2 * (T - t - 1) - (T - t - 1) ^ 3 := by
    simp only [polyB11, evalP3_add, evalP3_sub, evalP3_mul, evalP3_pow, evalP3_const, hT, hr, hu1]; push_cast; ring
  have hQQ : evalP3 a b s polyQQ = 2 * T * r - 2 * T * t + t ^ 2 := by
    simp only [polyQQ, evalP3_add, evalP3_sub, evalP3_mul, evalP3_pow, evalP3_const, hT, ht, hr]; push_cast; ring
  have hT3r : evalP3 a b s polyT3r = 36 * T ^ 3 * r := by
    simp only [polyT3r, evalP3_mul, evalP3_pow, evalP3_const, hT, hr]; push_cast; ring
  have hN1 : evalP3 a b s polyN1 = evalP3 a b s polyB11 * evalP3 a b s polyDW - evalP3 a b s polyT3r := by
    simp only [polyN1, evalP3_sub, evalP3_mul]
  have hN2_eq : evalP3 a b s polyN2 =
      2 * (evalP3 a b s polyDT * evalP3 a b s polyN1 * evalP3 a b s polyB01 * evalP3 a b s polyDZ -
           evalP3 a b s polyT3r * (evalP3 a b s polyB01 ^ 2 * evalP3 a b s polyDZ +
             evalP3 a b s polyB11 * evalP3 a b s polyN1)) -
        9 * (evalP3 a b s polyDW + evalP3 a b s polyDZ) * evalP3 a b s polyB11 * evalP3 a b s polyB01 *
          evalP3 a b s polyQQ ^ 2 := by
    simp only [polyN2, evalP3_add, evalP3_sub, evalP3_mul, evalP3_pow, evalP3_const]
    push_cast; ring
  rw [hN2_eq, hN1, hDW, hDZ, hDT, hB01, hB11, hQQ, hT3r] at hnn
  exact hnn

/-! ### Part 3: Closed-Form Degree-3 Eikonal Potential & Rational Schur Step -/

/-- Closed-form degree-3 Eikonal potential `V(t, r) = (T - t)*r + T(T - t)/2 + (T - t)^3/(6T)`. -/
noncomputable def eikV (T t r : Nat) : ℝ :=
  ((T : ℝ) - (t : ℝ)) * (r : ℝ) + ((T : ℝ) * ((T : ℝ) - (t : ℝ))) / 2 +
    ((T : ℝ) - (t : ℝ)) ^ 3 / (6 * (T : ℝ))

/-- Upper barrier constant `A(T) = (2/3) T^2 + 2 T` ensuring `A - V(t, r) ≥ T > 0` for `r ≤ t + 1`. -/
noncomputable def eikA (T : Nat) : ℝ :=
  (2 / 3 : ℝ) * (T : ℝ) ^ 2 + 2 * (T : ℝ)

noncomputable def eikF (T : Nat) (M : ℝ) (t r : Nat) : ℝ :=
  (eikA T / ((T : ℝ) * M)) * eikV T t r

noncomputable def eikG (T t r : Nat) : ℝ :=
  eikA T / (eikA T - eikV T t r)

/-- Database-level potential built from `(eikF, eikG)` on reachable databases (`dbSize D ≤ t + 1`). -/
noncomputable def eikW {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (T : Nat) (M : ℝ) (t : Nat) (D : X → Option Y) : ℝ :=
  letI : DecidablePred (has2Coll (X := X) (Y := Y)) := Classical.decPred _
  if has2Coll D then (if dbSize D ≤ t + 1 then eikG T t (dbSize D) else 1)
  else (if dbSize D ≤ t + 1 then eikF T M t (dbSize D) else 0)

lemma eikV_nonneg {T t r : Nat} (hT : 1 ≤ T) (ht : t ≤ T) : 0 ≤ eikV T t r := by
  unfold eikV
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hu : (0 : ℝ) ≤ (T : ℝ) - (t : ℝ) := by
    have : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
    linarith
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  positivity

lemma eikA_sub_V_ge_T {T t r : Nat} (hT : 1 ≤ T) (ht : t ≤ T) (hr : r ≤ t + 1) :
    (T : ℝ) ≤ eikA T - eikV T t r := by
  unfold eikA eikV
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hTr : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
  have hrr : (r : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hr
  have hmul : ((T : ℝ) - (t : ℝ)) * (r : ℝ) ≤ ((T : ℝ) - (t : ℝ)) * ((t : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hrr (by linarith)
  have hdiff : ((2 / 3 : ℝ) * (T : ℝ) ^ 2 + 2 * (T : ℝ)) -
      (((T : ℝ) - (t : ℝ)) * ((t : ℝ) + 1) + (T : ℝ) * ((T : ℝ) - (t : ℝ)) / 2 +
        ((T : ℝ) - (t : ℝ)) ^ 3 / (6 * (T : ℝ))) - (T : ℝ) =
      (t : ℝ) + (t : ℝ) ^ 2 / 2 + (t : ℝ) ^ 3 / (6 * (T : ℝ)) := by
    field_simp [ne_of_gt hT_pos]; ring
  have hnn : (0 : ℝ) ≤ (t : ℝ) + (t : ℝ) ^ 2 / 2 + (t : ℝ) ^ 3 / (6 * (T : ℝ)) := by positivity
  linarith

lemma eikV_diffs {T t r : Nat} (hT : 1 ≤ T) (ht : t < T) (_hr : r ≤ t) :
    let Tr : ℝ := (T : ℝ)
    let tr : ℝ := (t : ℝ)
    let rr : ℝ := (r : ℝ)
    (eikV T t r - eikV T (t + 1) (r + 1) = (6 * Tr * rr + 3 * Tr + 3 * tr ^ 2 + 3 * tr + 1) / (6 * Tr)) ∧
    (eikV T t (r + 1) - eikV T (t + 1) r = (12 * Tr ^ 2 + 6 * Tr * rr - 12 * Tr * tr - 3 * Tr + 3 * tr ^ 2 + 3 * tr + 1) / (6 * Tr)) ∧
    (eikV T t (r + 1) - eikV T (t + 1) (r + 1) = (6 * Tr ^ 2 + 6 * Tr * rr - 6 * Tr * tr + 3 * Tr + 3 * tr ^ 2 + 3 * tr + 1) / (6 * Tr)) ∧
    (0 < eikV T t r - eikV T (t + 1) (r + 1)) ∧
    (0 < eikV T t (r + 1) - eikV T (t + 1) r) ∧
    (0 < eikV T t (r + 1) - eikV T (t + 1) (r + 1)) := by
  dsimp only
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hdw : eikV T t r - eikV T (t + 1) (r + 1) =
      (6 * (T : ℝ) * (r : ℝ) + 3 * (T : ℝ) + 3 * (t : ℝ) ^ 2 + 3 * (t : ℝ) + 1) / (6 * (T : ℝ)) := by
    unfold eikV; push_cast; field_simp [ne_of_gt hT_pos]; ring
  have hdz : eikV T t (r + 1) - eikV T (t + 1) r =
      (12 * (T : ℝ) ^ 2 + 6 * (T : ℝ) * (r : ℝ) - 12 * (T : ℝ) * (t : ℝ) - 3 * (T : ℝ) +
        3 * (t : ℝ) ^ 2 + 3 * (t : ℝ) + 1) / (6 * (T : ℝ)) := by
    unfold eikV; push_cast; field_simp [ne_of_gt hT_pos]; ring
  have hdt : eikV T t (r + 1) - eikV T (t + 1) (r + 1) =
      (6 * (T : ℝ) ^ 2 + 6 * (T : ℝ) * (r : ℝ) - 6 * (T : ℝ) * (t : ℝ) + 3 * (T : ℝ) +
        3 * (t : ℝ) ^ 2 + 3 * (t : ℝ) + 1) / (6 * (T : ℝ)) := by
    unfold eikV; push_cast; field_simp [ne_of_gt hT_pos]; ring
  have hT_ge : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  refine ⟨hdw, hdz, hdt, ?_, ?_, ?_⟩
  · rw [hdw]; exact div_pos (by nlinarith only [hT_pos, hr_nn, ht_nn]) (by linarith only [hT_pos])
  · rw [hdz]
    have hnum : 0 < 12 * (T : ℝ) ^ 2 + 6 * (T : ℝ) * (r : ℝ) - 12 * (T : ℝ) * (t : ℝ) - 3 * (T : ℝ) +
        3 * (t : ℝ) ^ 2 + 3 * (t : ℝ) + 1 := by
      have h1 : 12 * (T : ℝ) * ((T : ℝ) - (t : ℝ) - 1) ≥ 0 := mul_nonneg (by linarith only [hT_pos]) (by linarith only [hT_ge])
      nlinarith only [h1, hT_pos, hT_ge, hr_nn, ht_nn]
    exact div_pos hnum (by linarith only [hT_pos])
  · rw [hdt]
    have hnum : 0 < 6 * (T : ℝ) ^ 2 + 6 * (T : ℝ) * (r : ℝ) - 6 * (T : ℝ) * (t : ℝ) + 3 * (T : ℝ) +
        3 * (t : ℝ) ^ 2 + 3 * (t : ℝ) + 1 := by
      have h1 : 6 * (T : ℝ) * ((T : ℝ) - (t : ℝ)) ≥ 0 := mul_nonneg (by linarith only [hT_pos]) (by linarith only [hT_ge])
      nlinarith only [h1, hT_pos, hr_nn, ht_nn]
    exact div_pos hnum (by linarith only [hT_pos])

lemma eikF_le_eikG {T t r : Nat} {M : ℝ} (hT : 1 ≤ T) (hM16 : 16 ≤ M)
    (hcurve : (4 / 9 : ℝ) * (T : ℝ) ^ 3 + (4 / 3 : ℝ) * (T : ℝ) ^ 2 < M)
    (ht : t ≤ T) (hr : r ≤ t + 1) :
    eikF T M t r ≤ eikG T t r := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hM_pos : 0 < M := by linarith
  have hA_pos : 0 < eikA T := by unfold eikA; positivity
  have hAV : (T : ℝ) ≤ eikA T - eikV T t r := eikA_sub_V_ge_T hT ht hr
  have hAV_pos : 0 < eikA T - eikV T t r := by linarith
  unfold eikF eikG
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hT_pos hM_pos) hAV_pos]
  have ham : eikV T t r * (eikA T - eikV T t r) ≤ (eikA T) ^ 2 / 4 := by
    nlinarith [sq_nonneg (eikV T t r - eikA T / 2)]
  have hA2 : (eikA T) ^ 2 / 4 = (T : ℝ) * ((1 / 9 : ℝ) * (T : ℝ) ^ 3 + (2 / 3 : ℝ) * (T : ℝ) ^ 2 + (T : ℝ)) := by
    unfold eikA; ring
  have hbound : (1 / 9 : ℝ) * (T : ℝ) ^ 3 + (2 / 3 : ℝ) * (T : ℝ) ^ 2 + (T : ℝ) ≤ M := by
    by_cases hT1 : T = 1
    · subst hT1; norm_num; linarith
    · have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 2 ≤ T)
      nlinarith
  have hprod : eikV T t r * (eikA T - eikV T t r) ≤ (T : ℝ) * M := by
    calc eikV T t r * (eikA T - eikV T t r) ≤ (eikA T) ^ 2 / 4 := ham
      _ = (T : ℝ) * ((1 / 9 : ℝ) * (T : ℝ) ^ 3 + (2 / 3 : ℝ) * (T : ℝ) ^ 2 + (T : ℝ)) := hA2
      _ ≤ (T : ℝ) * M := mul_le_mul_of_nonneg_left hbound (le_of_lt hT_pos)
  nlinarith

private lemma schur_diff_alg {Tr rr DW DZ DT B01 B11 : ℝ}
    (hT : Tr ≠ 0) (hB01 : B01 ≠ 0) (hDZ : DZ ≠ 0) (hN1 : B11 * DW - 36 * Tr ^ 3 * rr ≠ 0) :
    DT / (6 * Tr) - Tr * rr *
      ((B01 / (6 * Tr)) / ((B11 / (6 * Tr)) * (DW / (6 * Tr)) - Tr * rr) +
       (B11 / (6 * Tr)) / ((B01 / (6 * Tr)) * (DZ / (6 * Tr)))) =
    (DT * (B11 * DW - 36 * Tr ^ 3 * rr) * B01 * DZ -
      36 * Tr ^ 3 * rr * (B01 ^ 2 * DZ + B11 * (B11 * DW - 36 * Tr ^ 3 * rr))) /
    (6 * Tr * (B11 * DW - 36 * Tr ^ 3 * rr) * B01 * DZ) := by
  have h6T : (6 : ℝ) * Tr ≠ 0 := mul_ne_zero (by norm_num) hT
  have h36T2 : (36 : ℝ) * Tr ^ 2 ≠ 0 := by positivity
  have ht1 : (B01 / (6 * Tr)) / ((B11 / (6 * Tr)) * (DW / (6 * Tr)) - Tr * rr) =
      (6 * Tr * B01) / (B11 * DW - 36 * Tr ^ 3 * rr) := by
    have hd : (B11 / (6 * Tr)) * (DW / (6 * Tr)) - Tr * rr =
        (B11 * DW - 36 * Tr ^ 3 * rr) / (36 * Tr ^ 2) := by
      rw [eq_div_iff h36T2]; field_simp [hT]; ring
    rw [hd, div_div_div_eq]
    field_simp [h6T, hN1]; ring
  have ht2 : (B11 / (6 * Tr)) / ((B01 / (6 * Tr)) * (DZ / (6 * Tr))) =
      (6 * Tr * B11) / (B01 * DZ) := by
    have hd : (B01 / (6 * Tr)) * (DZ / (6 * Tr)) = (B01 * DZ) / (36 * Tr ^ 2) := by
      rw [div_mul_div_comm]; ring
    rw [hd, div_div_div_eq]
    field_simp [h6T, hB01, hDZ]; ring
  rw [ht1, ht2]
  field_simp [hT, hB01, hDZ, hN1]
  ring

private lemma schur_rhs_alg {Tr rr M A A01 A11 dw dz : ℝ}
    (hT : Tr ≠ 0) (hM : M ≠ 0) (hA : A ≠ 0) (hA01 : A01 ≠ 0) (hA11 : A11 ≠ 0)
    (hdz : dz ≠ 0) (hN1 : A11 * dw - Tr * rr ≠ 0) :
    (rr / M) *
      ((A / A11) ^ 2 / ((A / (Tr * M)) * (dw - Tr * rr / A11)) +
       (A / A01) ^ 2 / ((A / (Tr * M)) * dz)) =
    ((A / A01) * (A / A11) / A) *
      (Tr * rr * (A01 / (A11 * dw - Tr * rr) + A11 / (A01 * dz))) := by
  have ht1 : (rr / M) * ((A / A11) ^ 2 / ((A / (Tr * M)) * (dw - Tr * rr / A11))) =
      (A * Tr * rr) / (A11 * (A11 * dw - Tr * rr)) := by
    have hd : dw - Tr * rr / A11 = (A11 * dw - Tr * rr) / A11 := by
      rw [eq_div_iff hA11, sub_mul, div_mul_cancel₀ _ hA11]; ring
    rw [hd]
    have hden : (A / (Tr * M)) * ((A11 * dw - Tr * rr) / A11) ≠ 0 :=
      mul_ne_zero (div_ne_zero hA (mul_ne_zero hT hM)) (div_ne_zero hN1 hA11)
    have h1 : (A / A11) ^ 2 / ((A / (Tr * M)) * ((A11 * dw - Tr * rr) / A11)) =
        (A * Tr * M) / (A11 * (A11 * dw - Tr * rr)) := by
      rw [div_eq_iff hden, div_pow]
      field_simp [hT, hM, hA, hA11, hN1]; ring
    rw [h1]
    field_simp [hM, hA11, hN1]; ring
  have ht2 : (rr / M) * ((A / A01) ^ 2 / ((A / (Tr * M)) * dz)) =
      (A * Tr * rr) / (A01 ^ 2 * dz) := by
    have hden : (A / (Tr * M)) * dz ≠ 0 := mul_ne_zero (div_ne_zero hA (mul_ne_zero hT hM)) hdz
    have h1 : (A / A01) ^ 2 / ((A / (Tr * M)) * dz) = (A * Tr * M) / (A01 ^ 2 * dz) := by
      rw [div_eq_iff hden, div_pow]
      field_simp [hT, hM, hA, hA01, hdz]; ring
    rw [h1]
    field_simp [hM, hA01, hdz]; ring
  rw [mul_add, ht1, ht2]
  field_simp [hA, hA01, hA11, hdz, hN1]; ring

/-- Core one-step algebraic verification that `(eikF, eikG)` satisfies all hypotheses of
    `physical_one_query_fixed_of_rational_schur` for every `aCard ≤ r ≤ t < T`. -/
lemma eik_rational_schur_step {T t r aCard : Nat} {M : ℝ}
    (hT : 1 ≤ T) (hM16 : 16 ≤ M)
    (hcurve : (4 / 9 : ℝ) * (T : ℝ) ^ 3 + (4 / 3 : ℝ) * (T : ℝ) ^ 2 < M)
    (ht : t < T) (hr : r ≤ t) (haCard : aCard ≤ r) :
    let b := eikF T M t r
    let f := eikF T M t (r + 1)
    let g := eikG T t (r + 1)
    let b' := eikF T M (t + 1) r
    let f' := eikF T M (t + 1) (r + 1)
    let g' := eikG T (t + 1) (r + 1)
    (f' ≤ f) ∧ (g' ≤ g) ∧
    (0 < (b - f') - ((aCard : ℝ) / M) * (g' - f')) ∧
    (0 < (f - b') + ((aCard : ℝ) / M) * (g - f)) ∧
    (((aCard : ℝ) / M) *
      ((g' - f') ^ 2 / ((b - f') - ((aCard : ℝ) / M) * (g' - f')) +
       (g - f) ^ 2 / ((f - b') + ((aCard : ℝ) / M) * (g - f))) ≤ g - g') := by
  dsimp only
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hM_pos : 0 < M := by linarith
  have hA_pos : 0 < eikA T := by unfold eikA; positivity
  have hdiffs := eikV_diffs hT ht hr
  have hAV01 : (T : ℝ) ≤ eikA T - eikV T t (r + 1) := eikA_sub_V_ge_T hT (by omega) (by omega)
  have hAV11 : (T : ℝ) ≤ eikA T - eikV T (t + 1) (r + 1) := eikA_sub_V_ge_T hT (by omega) (by omega)
  have hA01_pos : 0 < eikA T - eikV T t (r + 1) := by linarith
  have hA11_pos : 0 < eikA T - eikV T (t + 1) (r + 1) := by linarith
  have hf_mono : eikF T M (t + 1) (r + 1) ≤ eikF T M t (r + 1) := by
    unfold eikF
    have hcoeff : 0 ≤ eikA T / ((T : ℝ) * M) := div_nonneg (le_of_lt hA_pos) (mul_nonneg (le_of_lt hT_pos) (le_of_lt hM_pos))
    have : eikV T (t + 1) (r + 1) ≤ eikV T t (r + 1) := by linarith [hdiffs.2.2.2.2.2]
    exact mul_le_mul_of_nonneg_left this hcoeff
  have hgg'_eq : eikG T t (r + 1) - eikG T (t + 1) (r + 1) =
      (eikG T t (r + 1) * eikG T (t + 1) (r + 1) / eikA T) * (eikV T t (r + 1) - eikV T (t + 1) (r + 1)) := by
    unfold eikG
    field_simp [ne_of_gt hA01_pos, ne_of_gt hA11_pos, ne_of_gt hA_pos]
    ring
  have hg_pos : 0 < eikG T t (r + 1) := div_pos hA_pos hA01_pos
  have hg'_pos : 0 < eikG T (t + 1) (r + 1) := div_pos hA_pos hA11_pos
  have hg_mono : eikG T (t + 1) (r + 1) ≤ eikG T t (r + 1) := by
    have : 0 < eikG T t (r + 1) - eikG T (t + 1) (r + 1) := by
      rw [hgg'_eq]
      exact mul_pos (div_pos (mul_pos hg_pos hg'_pos) hA_pos) hdiffs.2.2.2.2.2
    linarith
  have hf_nn : 0 ≤ eikF T M t (r + 1) :=
    mul_nonneg (div_nonneg (le_of_lt hA_pos) (mul_nonneg (le_of_lt hT_pos) (le_of_lt hM_pos)))
      (eikV_nonneg hT (by omega))
  have hf'_nn : 0 ≤ eikF T M (t + 1) (r + 1) :=
    mul_nonneg (div_nonneg (le_of_lt hA_pos) (mul_nonneg (le_of_lt hT_pos) (le_of_lt hM_pos)))
      (eikV_nonneg hT (by omega))
  have hf_le_g : eikF T M t (r + 1) ≤ eikG T t (r + 1) :=
    eikF_le_eikG hT hM16 hcurve (by omega) (by omega)
  have hf'_le_g' : eikF T M (t + 1) (r + 1) ≤ eikG T (t + 1) (r + 1) :=
    eikF_le_eikG hT hM16 hcurve (by omega) (by omega)
  set a : ℝ := (r : ℝ)
  set bv : ℝ := ((t - r : Nat) : ℝ)
  set sv : ℝ := ((T - 1 - t : Nat) : ℝ)
  have ha_nn : 0 ≤ a := Nat.cast_nonneg r
  have hb_nn : 0 ≤ bv := Nat.cast_nonneg _
  have hs_nn : 0 ≤ sv := Nat.cast_nonneg _
  have ht_eq : (t : ℝ) = a + bv := by
    have : t = r + (t - r) := by omega
    simp only [a, bv]; exact_mod_cast this
  have hT_eq : (T : ℝ) = a + bv + sv + 1 := by
    have : T = r + (t - r) + (T - 1 - t) + 1 := by omega
    simp only [a, bv, sv]; exact_mod_cast this
  set DW : ℝ := 6 * (T : ℝ) * (r : ℝ) + 3 * (T : ℝ) + 3 * (t : ℝ) ^ 2 + 3 * (t : ℝ) + 1
  set DZ : ℝ := 12 * (T : ℝ) ^ 2 + 6 * (T : ℝ) * (r : ℝ) - 12 * (T : ℝ) * (t : ℝ) - 3 * (T : ℝ) +
    3 * (t : ℝ) ^ 2 + 3 * (t : ℝ) + 1
  set DT : ℝ := 6 * (T : ℝ) ^ 2 + 6 * (T : ℝ) * (r : ℝ) - 6 * (T : ℝ) * (t : ℝ) + 3 * (T : ℝ) +
    3 * (t : ℝ) ^ 2 + 3 * (t : ℝ) + 1
  set B01 : ℝ := 6 * (T : ℝ) * (eikA T - eikV T t (r + 1))
  set B11 : ℝ := 6 * (T : ℝ) * (eikA T - eikV T (t + 1) (r + 1))
  have hB01_eq : B01 = 4 * (T : ℝ) ^ 3 + 12 * (T : ℝ) ^ 2 - 6 * (T : ℝ) * ((T : ℝ) - (t : ℝ)) * ((r : ℝ) + 1) -
      3 * (T : ℝ) ^ 2 * ((T : ℝ) - (t : ℝ)) - ((T : ℝ) - (t : ℝ)) ^ 3 := by
    simp only [B01, eikA, eikV]; push_cast; field_simp [ne_of_gt hT_pos]; ring
  have hB11_eq : B11 = 4 * (T : ℝ) ^ 3 + 12 * (T : ℝ) ^ 2 - 6 * (T : ℝ) * ((T : ℝ) - (t : ℝ) - 1) * ((r : ℝ) + 1) -
      3 * (T : ℝ) ^ 2 * ((T : ℝ) - (t : ℝ) - 1) - ((T : ℝ) - (t : ℝ) - 1) ^ 3 := by
    simp only [B11, eikA, eikV]; push_cast; field_simp [ne_of_gt hT_pos]; ring
  have hDW_pos : 0 < DW := by
    have : 0 < DW / (6 * (T : ℝ)) := by rw [← hdiffs.1]; exact hdiffs.2.2.2.1
    exact (div_pos_iff_of_pos_right (by linarith)).mp this
  have hDZ_pos : 0 < DZ := by
    have : 0 < DZ / (6 * (T : ℝ)) := by rw [← hdiffs.2.1]; exact hdiffs.2.2.2.2.1
    exact (div_pos_iff_of_pos_right (by linarith)).mp this
  have hB01_pos : 0 < B01 := mul_pos (by linarith) hA01_pos
  have hB11_pos : 0 < B11 := mul_pos (by linarith) hA11_pos
  have hN1_pos : 0 < B11 * DW - 36 * (T : ℝ) ^ 3 * (r : ℝ) := by
    have hcert := eik_n1_pos_cert ha_nn hb_nn hs_nn
    dsimp only at hcert
    have hge1 : 1 ≤ B11 * DW - 36 * (T : ℝ) ^ 3 * (r : ℝ) := by
      rw [hB11_eq]; simp only [DW]; rw [hT_eq, ht_eq]; exact hcert
    linarith
  have hA11dw_pos : 0 < (eikA T - eikV T (t + 1) (r + 1)) * (eikV T t r - eikV T (t + 1) (r + 1)) - (T : ℝ) * (r : ℝ) := by
    have hA11_B : eikA T - eikV T (t + 1) (r + 1) = B11 / (6 * (T : ℝ)) := by
      simp only [B11]; field_simp [ne_of_gt hT_pos]
    have heq : (eikA T - eikV T (t + 1) (r + 1)) * (eikV T t r - eikV T (t + 1) (r + 1)) - (T : ℝ) * (r : ℝ) =
        (B11 * DW - 36 * (T : ℝ) ^ 3 * (r : ℝ)) / (36 * (T : ℝ) ^ 2) := by
      rw [hdiffs.1, hA11_B]; change (B11 / (6 * (T : ℝ))) * (DW / (6 * (T : ℝ))) - (T : ℝ) * (r : ℝ) = _
      field_simp [ne_of_gt hT_pos]; ring
    rw [heq]; exact div_pos hN1_pos (by positivity)
  have haCard_le : (aCard : ℝ) ≤ (r : ℝ) := by exact_mod_cast haCard
  have h00_lb : (eikA T / ((T : ℝ) * M)) *
      ((eikV T t r - eikV T (t + 1) (r + 1)) - (T : ℝ) * (r : ℝ) / (eikA T - eikV T (t + 1) (r + 1))) ≤
      (eikF T M t r - eikF T M (t + 1) (r + 1)) - ((aCard : ℝ) / M) * (eikG T (t + 1) (r + 1) - eikF T M (t + 1) (r + 1)) := by
    have h1 : ((aCard : ℝ) / M) * (eikG T (t + 1) (r + 1) - eikF T M (t + 1) (r + 1)) ≤ ((r : ℝ) / M) * eikG T (t + 1) (r + 1) := by
      have hgf_le : eikG T (t + 1) (r + 1) - eikF T M (t + 1) (r + 1) ≤ eikG T (t + 1) (r + 1) := by linarith
      have hgf_nn : 0 ≤ eikG T (t + 1) (r + 1) - eikF T M (t + 1) (r + 1) := by linarith
      have hrM : (aCard : ℝ) / M ≤ (r : ℝ) / M := div_le_div_of_nonneg_right haCard_le (le_of_lt hM_pos)
      exact mul_le_mul hrM hgf_le hgf_nn (div_nonneg (Nat.cast_nonneg r) (le_of_lt hM_pos))
    have h2 : (eikA T / ((T : ℝ) * M)) *
        ((eikV T t r - eikV T (t + 1) (r + 1)) - (T : ℝ) * (r : ℝ) / (eikA T - eikV T (t + 1) (r + 1))) =
        (eikF T M t r - eikF T M (t + 1) (r + 1)) - ((r : ℝ) / M) * eikG T (t + 1) (r + 1) := by
      unfold eikF eikG; field_simp [ne_of_gt hT_pos, ne_of_gt hM_pos, ne_of_gt hA11_pos]; ring
    linarith
  have h00_lb_pos : 0 < (eikA T / ((T : ℝ) * M)) *
      ((eikV T t r - eikV T (t + 1) (r + 1)) - (T : ℝ) * (r : ℝ) / (eikA T - eikV T (t + 1) (r + 1))) := by
    apply mul_pos (div_pos hA_pos (mul_pos hT_pos hM_pos))
    have : (eikV T t r - eikV T (t + 1) (r + 1)) - (T : ℝ) * (r : ℝ) / (eikA T - eikV T (t + 1) (r + 1)) =
        ((eikA T - eikV T (t + 1) (r + 1)) * (eikV T t r - eikV T (t + 1) (r + 1)) - (T : ℝ) * (r : ℝ)) /
          (eikA T - eikV T (t + 1) (r + 1)) := by
      field_simp [ne_of_gt hA11_pos]; ring
    rw [this]; exact div_pos hA11dw_pos hA11_pos
  have h00_pos : 0 < (eikF T M t r - eikF T M (t + 1) (r + 1)) -
      ((aCard : ℝ) / M) * (eikG T (t + 1) (r + 1) - eikF T M (t + 1) (r + 1)) := lt_of_lt_of_le h00_lb_pos h00_lb
  have h11_lb : (eikA T / ((T : ℝ) * M)) * (eikV T t (r + 1) - eikV T (t + 1) r) ≤
      (eikF T M t (r + 1) - eikF T M (t + 1) r) + ((aCard : ℝ) / M) * (eikG T t (r + 1) - eikF T M t (r + 1)) := by
    have hnn : 0 ≤ ((aCard : ℝ) / M) * (eikG T t (r + 1) - eikF T M t (r + 1)) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg aCard) (le_of_lt hM_pos)) (by linarith only [hf_le_g])
    have heq : eikF T M t (r + 1) - eikF T M (t + 1) r =
        (eikA T / ((T : ℝ) * M)) * (eikV T t (r + 1) - eikV T (t + 1) r) := by
      unfold eikF; ring
    linarith only [heq, hnn]
  have h11_lb_pos : 0 < (eikA T / ((T : ℝ) * M)) * (eikV T t (r + 1) - eikV T (t + 1) r) :=
    mul_pos (div_pos hA_pos (mul_pos hT_pos hM_pos)) hdiffs.2.2.2.2.1
  have h11_pos : 0 < (eikF T M t (r + 1) - eikF T M (t + 1) r) +
      ((aCard : ℝ) / M) * (eikG T t (r + 1) - eikF T M t (r + 1)) := lt_of_lt_of_le h11_lb_pos h11_lb
  refine ⟨hf_mono, hg_mono, h00_pos, h11_pos, ?_⟩
  have hN2_nn : 0 ≤ DT * (B11 * DW - 36 * (T : ℝ) ^ 3 * (r : ℝ)) * B01 * DZ -
      36 * (T : ℝ) ^ 3 * (r : ℝ) * (B01 ^ 2 * DZ + B11 * (B11 * DW - 36 * (T : ℝ) ^ 3 * (r : ℝ))) := by
    have hcert := eik_n2_nonneg_cert ha_nn hb_nn hs_nn
    dsimp only at hcert
    set QQ : ℝ := 2 * (T : ℝ) * (r : ℝ) - 2 * (T : ℝ) * (t : ℝ) + (t : ℝ) ^ 2
    have hge : 0 ≤ 2 * (DT * (B11 * DW - 36 * (T : ℝ) ^ 3 * (r : ℝ)) * B01 * DZ -
          36 * (T : ℝ) ^ 3 * (r : ℝ) * (B01 ^ 2 * DZ + B11 * (B11 * DW - 36 * (T : ℝ) ^ 3 * (r : ℝ)))) -
        9 * (DW + DZ) * B11 * B01 * QQ ^ 2 := by
      rw [hB01_eq, hB11_eq]; simp only [DT, DW, DZ, QQ]; rw [hT_eq, ht_eq]; exact hcert
    have hsq_nn : 0 ≤ 9 * (DW + DZ) * B11 * B01 * QQ ^ 2 := by
      have hDWZ : 0 ≤ DW + DZ := by linarith only [hDW_pos, hDZ_pos]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hDWZ) (le_of_lt hB11_pos)) (le_of_lt hB01_pos)) (sq_nonneg QQ)
    linarith only [hge, hsq_nn]
  have hfrac_le : (T : ℝ) * (r : ℝ) *
      ((eikA T - eikV T t (r + 1)) /
          ((eikA T - eikV T (t + 1) (r + 1)) * (eikV T t r - eikV T (t + 1) (r + 1)) - (T : ℝ) * (r : ℝ)) +
       (eikA T - eikV T (t + 1) (r + 1)) /
          ((eikA T - eikV T t (r + 1)) * (eikV T t (r + 1) - eikV T (t + 1) r))) ≤
      eikV T t (r + 1) - eikV T (t + 1) (r + 1) := by
    rw [← sub_nonneg]
    have hdiff_eq : (eikV T t (r + 1) - eikV T (t + 1) (r + 1)) -
        (T : ℝ) * (r : ℝ) *
          ((eikA T - eikV T t (r + 1)) /
              ((eikA T - eikV T (t + 1) (r + 1)) * (eikV T t r - eikV T (t + 1) (r + 1)) - (T : ℝ) * (r : ℝ)) +
           (eikA T - eikV T (t + 1) (r + 1)) /
              ((eikA T - eikV T t (r + 1)) * (eikV T t (r + 1) - eikV T (t + 1) r))) =
        (DT * (B11 * DW - 36 * (T : ℝ) ^ 3 * (r : ℝ)) * B01 * DZ -
          36 * (T : ℝ) ^ 3 * (r : ℝ) * (B01 ^ 2 * DZ + B11 * (B11 * DW - 36 * (T : ℝ) ^ 3 * (r : ℝ)))) /
        (6 * (T : ℝ) * (B11 * DW - 36 * (T : ℝ) ^ 3 * (r : ℝ)) * B01 * DZ) := by
      have hA01_B : eikA T - eikV T t (r + 1) = B01 / (6 * (T : ℝ)) := by
        simp only [B01]; field_simp [ne_of_gt hT_pos]
      have hA11_B : eikA T - eikV T (t + 1) (r + 1) = B11 / (6 * (T : ℝ)) := by
        simp only [B11]; field_simp [ne_of_gt hT_pos]
      rw [hdiffs.1, hdiffs.2.1, hdiffs.2.2.1, hA01_B, hA11_B]
      exact schur_diff_alg (ne_of_gt hT_pos) (ne_of_gt hB01_pos) (ne_of_gt hDZ_pos) (ne_of_gt hN1_pos)
    rw [hdiff_eq]
    have hden_nn : 0 ≤ 6 * (T : ℝ) * (B11 * DW - 36 * (T : ℝ) ^ 3 * (r : ℝ)) * B01 * DZ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hT_pos)) (le_of_lt hN1_pos)) (le_of_lt hB01_pos)) (le_of_lt hDZ_pos)
    exact div_nonneg hN2_nn hden_nn
  have hg'f'_sq : (eikG T (t + 1) (r + 1) - eikF T M (t + 1) (r + 1)) ^ 2 ≤ eikG T (t + 1) (r + 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hgf_sq : (eikG T t (r + 1) - eikF T M t (r + 1)) ^ 2 ≤ eikG T t (r + 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hterm1 : (eikG T (t + 1) (r + 1) - eikF T M (t + 1) (r + 1)) ^ 2 /
      ((eikF T M t r - eikF T M (t + 1) (r + 1)) - ((aCard : ℝ) / M) * (eikG T (t + 1) (r + 1) - eikF T M (t + 1) (r + 1))) ≤
      eikG T (t + 1) (r + 1) ^ 2 /
        ((eikA T / ((T : ℝ) * M)) *
          ((eikV T t r - eikV T (t + 1) (r + 1)) - (T : ℝ) * (r : ℝ) / (eikA T - eikV T (t + 1) (r + 1)))) :=
    div_le_div₀ (sq_nonneg _) hg'f'_sq h00_lb_pos h00_lb
  have hterm2 : (eikG T t (r + 1) - eikF T M t (r + 1)) ^ 2 /
      ((eikF T M t (r + 1) - eikF T M (t + 1) r) + ((aCard : ℝ) / M) * (eikG T t (r + 1) - eikF T M t (r + 1))) ≤
      eikG T t (r + 1) ^ 2 /
        ((eikA T / ((T : ℝ) * M)) * (eikV T t (r + 1) - eikV T (t + 1) r)) :=
    div_le_div₀ (sq_nonneg _) hgf_sq h11_lb_pos h11_lb
  have hsum_terms : ((aCard : ℝ) / M) *
      ((eikG T (t + 1) (r + 1) - eikF T M (t + 1) (r + 1)) ^ 2 /
          ((eikF T M t r - eikF T M (t + 1) (r + 1)) - ((aCard : ℝ) / M) * (eikG T (t + 1) (r + 1) - eikF T M (t + 1) (r + 1))) +
       (eikG T t (r + 1) - eikF T M t (r + 1)) ^ 2 /
          ((eikF T M t (r + 1) - eikF T M (t + 1) r) + ((aCard : ℝ) / M) * (eikG T t (r + 1) - eikF T M t (r + 1)))) ≤
      ((r : ℝ) / M) *
      (eikG T (t + 1) (r + 1) ^ 2 /
          ((eikA T / ((T : ℝ) * M)) *
            ((eikV T t r - eikV T (t + 1) (r + 1)) - (T : ℝ) * (r : ℝ) / (eikA T - eikV T (t + 1) (r + 1)))) +
       eikG T t (r + 1) ^ 2 /
          ((eikA T / ((T : ℝ) * M)) * (eikV T t (r + 1) - eikV T (t + 1) r))) := by
    apply mul_le_mul (div_le_div_of_nonneg_right haCard_le (le_of_lt hM_pos)) (add_le_add hterm1 hterm2)
      (add_nonneg (div_nonneg (sq_nonneg _) (le_of_lt h00_pos)) (div_nonneg (sq_nonneg _) (le_of_lt h11_pos)))
      (div_nonneg (Nat.cast_nonneg r) (le_of_lt hM_pos))
  have hrhs_eq : ((r : ℝ) / M) *
      (eikG T (t + 1) (r + 1) ^ 2 /
          ((eikA T / ((T : ℝ) * M)) *
            ((eikV T t r - eikV T (t + 1) (r + 1)) - (T : ℝ) * (r : ℝ) / (eikA T - eikV T (t + 1) (r + 1)))) +
       eikG T t (r + 1) ^ 2 /
          ((eikA T / ((T : ℝ) * M)) * (eikV T t (r + 1) - eikV T (t + 1) r))) =
      (eikG T t (r + 1) * eikG T (t + 1) (r + 1) / eikA T) *
      ((T : ℝ) * (r : ℝ) *
        ((eikA T - eikV T t (r + 1)) /
            ((eikA T - eikV T (t + 1) (r + 1)) * (eikV T t r - eikV T (t + 1) (r + 1)) - (T : ℝ) * (r : ℝ)) +
         (eikA T - eikV T (t + 1) (r + 1)) /
            ((eikA T - eikV T t (r + 1)) * (eikV T t (r + 1) - eikV T (t + 1) r)))) := by
    unfold eikG
    exact schur_rhs_alg (ne_of_gt hT_pos) (ne_of_gt hM_pos) (ne_of_gt hA_pos)
      (ne_of_gt hA01_pos) (ne_of_gt hA11_pos) (ne_of_gt hdiffs.2.2.2.2.1) (ne_of_gt hA11dw_pos)
  rw [hgg'_eq]
  calc _ ≤ _ := hsum_terms
    _ = _ := hrhs_eq
    _ ≤ (eikG T t (r + 1) * eikG T (t + 1) (r + 1) / eikA T) * (eikV T t (r + 1) - eikV T (t + 1) (r + 1)) :=
        mul_le_mul_of_nonneg_left hfrac_le (div_nonneg (mul_nonneg (le_of_lt hg_pos) (le_of_lt hg'_pos)) (le_of_lt hA_pos))

/-! ### Part 4: Unconditional Standard-Model Bitstring XOR-QROM `(4/9) T^3 / 2^n` Curve Theorem -/

/-- Exact `4/9` compressed-database collision probability bound for every finite alphabet `Y`
    with `16 ≤ |Y|`, every `T ≥ 1` with `(4/9) T^3 + (4/3) T^2 < |Y|`, and every balanced `±1`
    character family `χ`. Pure standard axioms (`[propext, Classical.choice, Quot.sound]`). -/
theorem unconditional_comp_4_9_curve
    {A X Y : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (hM16 : (16 : ℝ) ≤ (Fintype.card Y : ℝ))
    (χ : Y → Y → ℝ)
    (hχ_sq : ∀ c y : Y, χ c y ^ 2 = 1)
    (hχ_bal : ∀ c : Y, (∀ y : Y, χ c y = 1) ∨ (∑ y : Y, χ c y = 0))
    (U_init : Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X Y → ℂ) (hv₀ : ∑ p : AlgIdx A X Y, ‖v₀ p‖ ^ 2 = 1)
    (T : Nat) (hT : 1 ≤ T)
    (hcurve : (4 / 9 : ℝ) * (T : ℝ) ^ 3 + (4 / 3 : ℝ) * (T : ℝ) ^ 2 < (Fintype.card Y : ℝ)) :
    compCollisionProb (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      (4 / 9 : ℝ) * (T : ℝ) ^ 3 / (Fintype.card Y : ℝ) + (4 / 3 : ℝ) * (T : ℝ) ^ 2 / (Fintype.card Y : ℝ) := by
  classical
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := by linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have h2T_lt : 2 * T < Fintype.card Y := by
    have h1 : ((2 * T : Nat) : ℝ) < M := by
      push_cast
      by_cases hT1 : T = 1
      · subst hT1; norm_num; linarith only [hM16]
      · have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 2 ≤ T)
        nlinarith only [hT2, hcurve]
    simp only [M] at h1
    exact_mod_cast h1
  have hterm : ∀ D : X → Option Y,
      (letI : DecidablePred (has2Coll (X := X) (Y := Y)) := Classical.decPred _
       if has2Coll D then (1 : ℝ) else 0) ≤ eikW T M T D := by
    intro D; unfold eikW
    split_ifs with hcoll hsz1 hsz2
    · unfold eikG eikV
      simp only [sub_self, zero_mul, mul_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero, sub_zero]
      have hA_pos : 0 < eikA T := by unfold eikA; positivity
      rw [div_self (ne_of_gt hA_pos)]
    · exact le_refl 1
    · unfold eikF eikV
      simp only [sub_self, zero_mul, mul_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero, mul_zero]
      exact le_refl (0 : ℝ)
    · exact le_refl 0
  have hmono_term : compCollisionProb (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      globalExp (globalCompPot (eikW T M T)) (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) := by
    unfold compCollisionProb globalExp globalCompPot
    apply Finset.sum_le_sum; intro a _
    apply Finset.sum_le_sum; intro x _
    apply Finset.sum_le_sum; intro c _
    apply Finset.sum_le_sum; intro D _
    exact mul_le_mul_of_nonneg_right (hterm D) (sq_nonneg _)
  have hstep_all : ∀ t < T, ∀ (x : X) (c : Y) (d : CompCtx X Y x), ctxSize d ≤ t →
      ∀ u : Y → ℝ,
        singleSlotPotReal (fun y => eikW T M (t + 1) (patchOpt x (some y) d))
          (eikW T M (t + 1) (patchOpt x none d)) (fun y => χ c y * u y) ≤
        singleSlotPotReal (fun y => eikW T M t (patchOpt x (some y) d))
          (eikW T M t (patchOpt x none d)) u := by
    intro t ht x c d hctx u
    set r : Nat := ctxSize d
    have hdb_none : dbSize (patchOpt x none d) = r := dbSize_patchOpt_none x d
    have hdb_some : ∀ y : Y, dbSize (patchOpt x (some y) d) = r + 1 := fun y => dbSize_patchOpt_some x y d
    have hdiffs := eikV_diffs hT ht hctx
    have hA_pos : 0 < eikA T := by unfold eikA; positivity
    have hA_gt : ∀ t' r', t' ≤ T → r' ≤ t' + 1 → 0 < eikA T - eikV T t' r' := fun t' r' ht' hr' => by
      have := eikA_sub_V_ge_T hT ht' hr'; linarith
    by_cases hcoll_ctx : has2CollCtx d
    · have hb_eq : eikW T M t (patchOpt x none d) = eikG T t r := by
        unfold eikW; rw [if_pos ((has2Coll_patchOpt_none x d).mpr hcoll_ctx), hdb_none, if_pos (by omega)]
      have hb'_eq : eikW T M (t + 1) (patchOpt x none d) = eikG T (t + 1) r := by
        unfold eikW; rw [if_pos ((has2Coll_patchOpt_none x d).mpr hcoll_ctx), hdb_none, if_pos (by omega)]
      have hd_eq : (fun y => eikW T M t (patchOpt x (some y) d)) = fun _ => eikG T t (r + 1) := by
        funext y; unfold eikW
        rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inl hcoll_ctx)), hdb_some y, if_pos (by omega)]
      have hd'_eq : (fun y => eikW T M (t + 1) (patchOpt x (some y) d)) = fun _ => eikG T (t + 1) (r + 1) := by
        funext y; unfold eikW
        rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inl hcoll_ctx)), hdb_some y, if_pos (by omega)]
      rw [hb_eq, hb'_eq, hd_eq, hd'_eq]
      have hG_mono : ∀ {t1 r1 t2 r2 : Nat}, t1 ≤ T → r1 ≤ t1 + 1 → t2 ≤ T → r2 ≤ t2 + 1 →
          eikV T t2 r2 ≤ eikV T t1 r1 → eikG T t2 r2 ≤ eikG T t1 r1 := by
        intro t1 r1 t2 r2 ht1 hr1 ht2 hr2 hle
        unfold eikG
        exact div_le_div_of_nonneg_left (le_of_lt hA_pos) (hA_gt t1 r1 ht1 hr1) (by linarith)
      have hG_bf' : eikG T (t + 1) (r + 1) ≤ eikG T t r :=
        hG_mono (by omega) (by omega) (by omega) (by omega) (by linarith [hdiffs.2.2.2.1])
      have hG_fb' : eikG T (t + 1) r ≤ eikG T t (r + 1) :=
        hG_mono (by omega) (by omega) (by omega) (by omega) (by linarith [hdiffs.2.2.2.2.1])
      have hG_bb' : eikG T (t + 1) r ≤ eikG T t r := by
        have hV_bb' : eikV T (t + 1) r ≤ eikV T t r := by
          have : eikV T t r - eikV T (t + 1) r = (eikV T t (r + 1) - eikV T (t + 1) (r + 1)) - 1 := by
            unfold eikV; push_cast; field_simp [ne_of_gt hT_pos]; ring
          have h1 : 1 ≤ eikV T t (r + 1) - eikV T (t + 1) (r + 1) := by
            rw [hdiffs.2.2.1]
            have hT_ge : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
            have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
            have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
            rw [le_div_iff₀ (by linarith only [hT_pos])]
            have hTm : 6 * (T : ℝ) * ((T : ℝ) - (t : ℝ) - 1) ≥ 0 := mul_nonneg (by linarith only [hT_pos]) (by linarith only [hT_ge])
            nlinarith only [hTm, hT_pos, hT_ge, hr_nn, ht_nn]
          linarith
        exact hG_mono (by omega) (by omega) (by omega) (by omega) hV_bb'
      have hG_ff' : eikG T (t + 1) (r + 1) ≤ eikG T t (r + 1) :=
        hG_mono (by omega) (by omega) (by omega) (by omega) (by linarith [hdiffs.2.2.2.2.2])
      have hconst_eq : ∀ b0 f0 (v : Y → ℝ),
          singleSlotPotReal (fun _ => f0) b0 v =
            b0 * ((∑ y : Y, v y) ^ 2 / M) + f0 * ((∑ y : Y, v y ^ 2) - (∑ y : Y, v y) ^ 2 / M) := by
        intro b0 f0 v
        unfold singleSlotPotReal
        dsimp only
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
      have hnorm_cu : ∑ y : Y, (χ c y * u y) ^ 2 = ∑ y : Y, u y ^ 2 := by
        apply Finset.sum_congr rfl; intro y _; rw [mul_pow, hχ_sq c y, one_mul]
      rw [hnorm_cu]
      set S0 : ℝ := (∑ y : Y, u y) ^ 2 / M
      set S1 : ℝ := (∑ y : Y, χ c y * u y) ^ 2 / M
      set N2 : ℝ := ∑ y : Y, u y ^ 2
      have hS0_nn : 0 ≤ S0 := div_nonneg (sq_nonneg _) (le_of_lt hM_pos)
      have hS1_nn : 0 ≤ S1 := div_nonneg (sq_nonneg _) (le_of_lt hM_pos)
      rcases hχ_bal c with htriv | hbal
      · have hS1_eq : S1 = S0 := by
          simp only [S1, S0]; congr 2; apply Finset.sum_congr rfl; intro y _; rw [htriv y, one_mul]
        rw [hS1_eq]
        have hperp_nn : 0 ≤ N2 - S0 := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y) (fun _ => (1 : ℝ)) u
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
          have : S0 ≤ N2 := (div_le_iff₀ hM_pos).mpr (by linarith)
          linarith
        nlinarith only [hG_bb', hG_ff', hS0_nn, hperp_nn]
      · have horth : S0 + S1 ≤ N2 := by
          let μ0 : ℝ := (∑ y : Y, u y) / M
          let μ1 : ℝ := (∑ y : Y, χ c y * u y) / M
          have hres : 0 ≤ ∑ y : Y, (u y - μ0 - μ1 * χ c y) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          have hexp : ∑ y : Y, (u y - μ0 - μ1 * χ c y) ^ 2 = N2 - S0 - S1 := by
            have hpt : ∀ y : Y, (u y - μ0 - μ1 * χ c y) ^ 2 =
                u y ^ 2 - 2 * μ0 * u y - 2 * μ1 * (χ c y * u y) +
                μ0 ^ 2 + 2 * μ0 * μ1 * χ c y + μ1 ^ 2 * χ c y ^ 2 := fun y => by ring
            simp_rw [hpt, hχ_sq c, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, hbal, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            change N2 - 2 * μ0 * (∑ y : Y, u y) - 2 * μ1 * (∑ y : Y, χ c y * u y) + M * μ0 ^ 2 + M * μ1 ^ 2 = _
            simp only [μ0, μ1, S0, S1]; field_simp [ne_of_gt hM_pos]; ring
          linarith
        nlinarith only [hG_bf', hG_fb', hG_ff', hS0_nn, hS1_nn, horth]
    · let Aset : Finset Y := ctxValues d
      have hA_le_r : Aset.card ≤ r := ctxValues_card_le d
      have hb_eq : eikW T M t (patchOpt x none d) = eikF T M t r := by
        unfold eikW; rw [if_neg (mt (has2Coll_patchOpt_none x d).mp hcoll_ctx), hdb_none, if_pos (by omega)]
      have hb'_eq : eikW T M (t + 1) (patchOpt x none d) = eikF T M (t + 1) r := by
        unfold eikW; rw [if_neg (mt (has2Coll_patchOpt_none x d).mp hcoll_ctx), hdb_none, if_pos (by omega)]
      have hd_eq : (fun y => eikW T M t (patchOpt x (some y) d)) =
          fun y => if y ∈ Aset then eikG T t (r + 1) else eikF T M t (r + 1) := by
        funext y; unfold eikW
        by_cases hy : y ∈ Aset
        · rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inr hy)), hdb_some y, if_pos (by omega), if_pos hy]
        · have hnot : ¬ has2Coll (patchOpt x (some y) d) := by rw [has2Coll_patchOpt_some]; tauto
          rw [if_neg hnot, hdb_some y, if_pos (by omega), if_neg hy]
      have hd'_eq : (fun y => eikW T M (t + 1) (patchOpt x (some y) d)) =
          fun y => if y ∈ Aset then eikG T (t + 1) (r + 1) else eikF T M (t + 1) (r + 1) := by
        funext y; unfold eikW
        by_cases hy : y ∈ Aset
        · rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inr hy)), hdb_some y, if_pos (by omega), if_pos hy]
        · have hnot : ¬ has2Coll (patchOpt x (some y) d) := by rw [has2Coll_patchOpt_some]; tauto
          rw [if_neg hnot, hdb_some y, if_pos (by omega), if_neg hy]
      rw [hb_eq, hb'_eq, hd_eq, hd'_eq]
      have hschur := eik_rational_schur_step hT hM16 hcurve ht hctx hA_le_r
      rcases hχ_bal c with htriv | hbal
      · have hcu : (fun y => χ c y * u y) = (fun y => 1 * u y) := by funext y; rw [htriv y]
        rw [hcu]
        have hF_bb' : eikF T M (t + 1) r ≤ eikF T M t r := by
          unfold eikF
          have hcoeff : 0 ≤ eikA T / ((T : ℝ) * M) := div_nonneg (le_of_lt hA_pos) (mul_nonneg (le_of_lt hT_pos) (le_of_lt hM_pos))
          have hV_bb' : eikV T (t + 1) r ≤ eikV T t r := by
            have : eikV T t r - eikV T (t + 1) r = (eikV T t (r + 1) - eikV T (t + 1) (r + 1)) - 1 := by
              unfold eikV; push_cast; field_simp [ne_of_gt hT_pos]; ring
            have h1 : 1 ≤ eikV T t (r + 1) - eikV T (t + 1) (r + 1) := by
              rw [hdiffs.2.2.1]
              have hT_ge : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
              have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
              have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
              rw [le_div_iff₀ (by linarith only [hT_pos])]
              have hTm : 6 * (T : ℝ) * ((T : ℝ) - (t : ℝ) - 1) ≥ 0 := mul_nonneg (by linarith only [hT_pos]) (by linarith only [hT_ge])
              nlinarith only [hTm, hT_pos, hT_ge, hr_nn, ht_nn]
            linarith
          exact mul_le_mul_of_nonneg_left hV_bb' hcoeff
        exact singleSlotPotReal_c0_fixed Aset
          (eikF T M t r) (eikF T M t (r + 1)) (eikG T t (r + 1))
          (eikF T M (t + 1) r) (eikF T M (t + 1) (r + 1)) (eikG T (t + 1) (r + 1))
          hF_bb' hschur.1 hschur.2.1 u
      · have h2A_lt : 2 * Aset.card < Fintype.card Y := by omega
        exact physical_one_query_fixed_of_rational_schur Aset (χ c) (hχ_sq c) hbal h2A_lt
          hschur.1 hschur.2.1 hschur.2.2.1 hschur.2.2.2.1 hschur.2.2.2.2 u
  have hind := end_to_end_fixed_time_T_query_bound_supported χ U_init hU_init U hU v₀ hv₀ (eikW T M) T hstep_all
  have hinit_eq : eikW T M 0 (fun _ : X => (none : Option Y)) =
      (4 / 9 : ℝ) * (T : ℝ) ^ 3 / M + (4 / 3 : ℝ) * (T : ℝ) ^ 2 / M := by
    have hno_coll : ¬ has2Coll (fun _ : X => (none : Option Y)) := by
      rintro ⟨_, _, _, _, h1, _⟩; simp at h1
    have hdb0 : dbSize (fun _ : X => (none : Option Y)) = 0 := by simp [dbSize]
    unfold eikW
    rw [if_neg hno_coll, hdb0, if_pos (by omega)]
    unfold eikF eikA eikV
    push_cast
    field_simp [ne_of_gt hT_pos, ne_of_gt hM_pos]
    ring
  rw [hinit_eq] at hind
  exact le_trans hmono_term hind

/-- Unconditional all-`n`, all-`T` standard bitstring XOR-QROM `(4/9) T^3 / 2^n` curve theorem.
    For every output bit length `n : Nat`, every query count `T : Nat`, every finite ancilla `A`,
    every finite domain `X`, every unitary algorithm `(U_init, U)`, every normalized initial state
    `v₀`, and every output extraction map `out : A → X × X`:
      `stdCollisionFindProb out (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T)`
      `  ≤ (√((4/9) * T^3 / 2^n + (4/3) * T^2 / 2^n) + √(12 / 2^n))^2`.
    Depends only on `[propext, Classical.choice, Quot.sound]` (zero `Lean.ofReduceBool`, zero `sorry`). -/
theorem unconditional_std_bitstring_xor_qrom_4_9_curve
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (n : Nat)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1)
    (T : Nat) (out : A → X × X) :
    stdCollisionFindProb out
        (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      (Real.sqrt ((4 / 9 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) +
                  (4 / 3 : ℝ) * (T : ℝ) ^ 2 / ((2 ^ n : Nat) : ℝ)) +
        Real.sqrt (12 / ((2 ^ n : Nat) : ℝ))) ^ 2 := by
  let ψ_std := execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T
  have hnorm_std : ∑ a : A, ∑ x : X, ∑ y : Fin n → Bool, ∑ H : X → (Fin n → Bool),
      ‖ψ_std ⟨a, x, y, H⟩‖ ^ 2 = 1 :=
    execStdBitstringXorQROM_norm_sq n U_init hU_init U hU v₀ hv₀ T
  have hprob_le_one : stdCollisionFindProb out ψ_std ≤ 1 := by
    rw [← hnorm_std]; unfold stdCollisionFindProb
    apply Finset.sum_le_sum; intro a _
    apply Finset.sum_le_sum; intro x _
    apply Finset.sum_le_sum; intro y _
    apply Finset.sum_le_sum; intro H _
    split_ifs <;> simp [sq_nonneg]
  have hprob_nn : 0 ≤ stdCollisionFindProb out ψ_std := by
    unfold stdCollisionFindProb
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> simp [sq_nonneg]))))
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = ((2 ^ n : Nat) : ℝ) := by simp
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  by_cases hn4 : n < 4
  · have h2n_le : ((2 ^ n : Nat) : ℝ) ≤ 8 := by
      have : 2 ^ n ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast this
    have h12 : (1 : ℝ) ≤ 12 / ((2 ^ n : Nat) : ℝ) := (one_le_div h2n_pos).mpr (by linarith)
    have hsq : (1 : ℝ) ≤ Real.sqrt (12 / ((2 ^ n : Nat) : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h12
    have hrhs_ge : (1 : ℝ) ≤ (Real.sqrt ((4 / 9 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) +
        (4 / 3 : ℝ) * (T : ℝ) ^ 2 / ((2 ^ n : Nat) : ℝ)) + Real.sqrt (12 / ((2 ^ n : Nat) : ℝ))) ^ 2 := by
      nlinarith [Real.sqrt_nonneg ((4 / 9 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) +
        (4 / 3 : ℝ) * (T : ℝ) ^ 2 / ((2 ^ n : Nat) : ℝ))]
    linarith
  · push_neg at hn4
    have hM16 : (16 : ℝ) ≤ (Fintype.card (Fin n → Bool) : ℝ) := by
      rw [hcard]
      have : 16 ≤ 2 ^ n := le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) hn4)
      exact_mod_cast this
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
      rw [Real.sq_sqrt hprob_nn] at hsq
      simpa using hsq
    · have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT0
      by_cases hcurve : (4 / 9 : ℝ) * (T : ℝ) ^ 3 + (4 / 3 : ℝ) * (T : ℝ) ^ 2 < ((2 ^ n : Nat) : ℝ)
      · let Hmat := hadamardAlg (A := A) (X := X) n
        let ψ_ph := applyAlgUnitary Hmat ψ_std
        have hH_unit : Hmatᴴ * Hmat = 1 := hadamardAlg_unitary n
        have hU_init' : (Hmat * U_init)ᴴ * (Hmat * U_init) = 1 := by
          rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hmatᴴ, hH_unit, Matrix.one_mul, hU_init]
        have hU' : ∀ t, (Hmat * U t * Hmat)ᴴ * (Hmat * U t * Hmat) = 1 := by
          intro t
          calc (Hmat * U t * Hmat)ᴴ * (Hmat * U t * Hmat)
              = Hmatᴴ * ((U t)ᴴ * ((Hmatᴴ * Hmat) * (U t * Hmat))) := by
                  simp only [conjTranspose_mul, Matrix.mul_assoc]
            _ = Hmatᴴ * (((U t)ᴴ * U t) * Hmat) := by
                  rw [hH_unit, Matrix.one_mul, Matrix.mul_assoc (U t)ᴴ]
            _ = 1 := by rw [hU t, Matrix.one_mul, hH_unit]
        have hψ_eq : ψ_ph = execFixedQROM (bitstringXorChar n) (fun t => Hmat * U t * Hmat)
            (applyAlgUnitary (Hmat * U_init) (uniformInitState v₀)) T :=
          hadamardAlg_conj_execStdBitstringXorQROM n U_init U v₀ T
        have hcurve' : (4 / 9 : ℝ) * (T : ℝ) ^ 3 + (4 / 3 : ℝ) * (T : ℝ) ^ 2 < (Fintype.card (Fin n → Bool) : ℝ) := by
          rw [hcard]; exact hcurve
        have hcomp_le : compCollisionProb ψ_ph ≤
            (4 / 9 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) + (4 / 3 : ℝ) * (T : ℝ) ^ 2 / ((2 ^ n : Nat) : ℝ) := by
          rw [hψ_eq, ← hcard]
          exact unconditional_comp_4_9_curve hM16 (bitstringXorChar n)
            (bitstringXorChar_sq n) (bitstringXorChar_balanced n)
            (Hmat * U_init) hU_init' (fun t => Hmat * U t * Hmat) hU' v₀ hv₀ T hT1 hcurve'
        have hnorm_ph : ∑ a : A, ∑ x : X, ∑ c : Fin n → Bool, ∑ H : X → (Fin n → Bool),
            ‖ψ_ph ⟨a, x, c, H⟩‖ ^ 2 = 1 := by
          have hnested : ∀ φ : GlobalState A X (Fin n → Bool),
              ∑ a : A, ∑ x : X, ∑ c : Fin n → Bool, ∑ H : X → (Fin n → Bool), ‖φ ⟨a, x, c, H⟩‖ ^ 2 =
                ∑ s : A × X × (Fin n → Bool) × (X → Fin n → Bool), ‖φ s‖ ^ 2 := fun φ => by
            rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro a _
            rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro x _
            rw [Fintype.sum_prod_type]
          rw [hnested, applyAlgUnitary_norm_sq Hmat hH_unit, ← hnested]
          exact hnorm_std
        have hread := stdCollisionFindProb_sqrt_le out ψ_ph hnorm_ph
        rw [hcard] at hread
        have hprob_eq : stdCollisionFindProb out ψ_std = stdCollisionFindProb out ψ_ph :=
          (stdCollisionFindProb_hadamardAlg_inv n out ψ_std).symm
        have hsqrt_le : Real.sqrt (stdCollisionFindProb out ψ_std) ≤
            Real.sqrt ((4 / 9 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) +
                       (4 / 3 : ℝ) * (T : ℝ) ^ 2 / ((2 ^ n : Nat) : ℝ)) +
              Real.sqrt (12 / ((2 ^ n : Nat) : ℝ)) := by
          rw [hprob_eq]
          exact le_trans hread (add_le_add_right (Real.sqrt_le_sqrt hcomp_le) _)
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
        rwa [Real.sq_sqrt hprob_nn] at hsq
      · push_neg at hcurve
        have hge1 : (1 : ℝ) ≤ (4 / 9 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) +
            (4 / 3 : ℝ) * (T : ℝ) ^ 2 / ((2 ^ n : Nat) : ℝ) := by
          rw [← add_div, one_le_div h2n_pos]; exact hcurve
        have hsq1 : (1 : ℝ) ≤ Real.sqrt ((4 / 9 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) +
            (4 / 3 : ℝ) * (T : ℝ) ^ 2 / ((2 ^ n : Nat) : ℝ)) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hge1
        have hrhs_ge : (1 : ℝ) ≤ (Real.sqrt ((4 / 9 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) +
            (4 / 3 : ℝ) * (T : ℝ) ^ 2 / ((2 ^ n : Nat) : ℝ)) + Real.sqrt (12 / ((2 ^ n : Nat) : ℝ))) ^ 2 := by
          have hnn := Real.sqrt_nonneg (12 / ((2 ^ n : Nat) : ℝ))
          nlinarith only [hsq1, hnn]
        linarith only [hprob_le_one, hrhs_ge]

/-- Concrete 256-bit cryptographic-security corollary (`n = 256`, `T ≤ 2^64`):
    every `2^64`-query quantum algorithm in the 256-bit bitstring XOR-QROM finds a collision with
    probability at most `2^-65` (pure standard axioms, zero `Lean.ofReduceBool`). -/
theorem concrete_256bit_qrom_2pow64_security
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (U_init : Matrix (AlgIdx A X (Fin 256 → Bool)) (AlgIdx A X (Fin 256 → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin 256 → Bool)) (AlgIdx A X (Fin 256 → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin 256 → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin 256 → Bool), ‖v₀ p‖ ^ 2 = 1)
    (T : Nat) (hT : T ≤ 2 ^ 64) (out : A → X × X) :
    stdCollisionFindProb out
        (execStdBitstringXorQROM 256 U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      (1 : ℝ) / ((2 ^ 65 : Nat) : ℝ) := by
  have hmain := unconditional_std_bitstring_xor_qrom_4_9_curve 256 U_init hU_init U hU v₀ hv₀ T out
  have hTr : (T : ℝ) ≤ ((2 ^ 64 : Nat) : ℝ) := by exact_mod_cast hT
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have h256_pos : (0 : ℝ) < ((2 ^ 256 : Nat) : ℝ) := by positivity
  have hT3 : (T : ℝ) ^ 3 ≤ ((2 ^ 64 : Nat) : ℝ) ^ 3 := pow_le_pow_left₀ hT_nn hTr 3
  have hT2 : (T : ℝ) ^ 2 ≤ ((2 ^ 64 : Nat) : ℝ) ^ 2 := pow_le_pow_left₀ hT_nn hTr 2
  have hnum_le : (4 / 9 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ) +
      (4 / 3 : ℝ) * (T : ℝ) ^ 2 / ((2 ^ 256 : Nat) : ℝ) ≤ (45 / 100 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := by
    have h1 : (4 / 9 : ℝ) * (T : ℝ) ^ 3 + (4 / 3 : ℝ) * (T : ℝ) ^ 2 ≤
        (4 / 9 : ℝ) * ((2 ^ 64 : Nat) : ℝ) ^ 3 + (4 / 3 : ℝ) * ((2 ^ 64 : Nat) : ℝ) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hT3 (by norm_num)) (mul_le_mul_of_nonneg_left hT2 (by norm_num))
    rw [← add_div, div_le_div_iff₀ h256_pos (by positivity)]
    have h2 : ((4 / 9 : ℝ) * ((2 ^ 64 : Nat) : ℝ) ^ 3 + (4 / 3 : ℝ) * ((2 ^ 64 : Nat) : ℝ) ^ 2) *
        ((2 ^ 64 : Nat) : ℝ) ≤ (45 / 100 : ℝ) * ((2 ^ 256 : Nat) : ℝ) := by norm_num
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ((2 ^ 64 : Nat) : ℝ))
    linarith only [h3, h2]
  have hsq_a : Real.sqrt ((4 / 9 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ) +
      (4 / 3 : ℝ) * (T : ℝ) ^ 2 / ((2 ^ 256 : Nat) : ℝ)) ≤
      Real.sqrt ((45 / 100 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) := Real.sqrt_le_sqrt hnum_le
  have hsq_b : Real.sqrt (12 / ((2 ^ 256 : Nat) : ℝ)) ≤ Real.sqrt ((1 / 10000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) := by
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ h256_pos (by positivity)]; norm_num
  have hsum_sq : (Real.sqrt ((45 / 100 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) +
      Real.sqrt ((1 / 10000 : ℝ) / ((2 ^ 64 : Nat) : ℝ))) ^ 2 ≤ (1 : ℝ) / ((2 ^ 65 : Nat) : ℝ) := by
    have h1 : Real.sqrt ((45 / 100 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) ^ 2 = (45 / 100 : ℝ) / ((2 ^ 64 : Nat) : ℝ) :=
      Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt ((1 / 10000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) ^ 2 = (1 / 10000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) :=
      Real.sq_sqrt (by positivity)
    have h12 : Real.sqrt ((45 / 100 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) *
        Real.sqrt ((1 / 10000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) ≤ (1 / 100 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      calc Real.sqrt (((45 / 100 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) * ((1 / 10000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)))
          ≤ Real.sqrt (((1 / 100 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) ^ 2) := by
            apply Real.sqrt_le_sqrt; ring_nf; norm_num
        _ = (1 / 100 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := Real.sqrt_sq (by positivity)
    have h65 : (1 : ℝ) / ((2 ^ 65 : Nat) : ℝ) = (50 / 100 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := by norm_num
    rw [h65]; nlinarith
  have hsq_le : (Real.sqrt ((4 / 9 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ) +
        (4 / 3 : ℝ) * (T : ℝ) ^ 2 / ((2 ^ 256 : Nat) : ℝ)) +
      Real.sqrt (12 / ((2 ^ 256 : Nat) : ℝ))) ^ 2 ≤
      (Real.sqrt ((45 / 100 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) +
        Real.sqrt ((1 / 10000 : ℝ) / ((2 ^ 64 : Nat) : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (add_le_add hsq_a hsq_b) 2
  exact le_trans hmain (le_trans hsq_le hsum_sq)

end QROMExactConstants.ExactSmallEpsCurveBound
