/-
ExactSevenTwentiethsCurveBound.lean
Round 15 Pillar 2A — Unconditional `(7/20) * T^3 / 2^n` (`0.350000`) Universal Upper Bound
for the Standard Bitstring XOR-QROM (Strictly Below Round 13's `3/8 = 0.375`, With ZERO `+O(T^2)` Term!).

Proved exclusively in pure standard axioms (`[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `Lean.ofReduceBool`, zero `native_decide`).

Key mathematical breakthroughs formalized here:
  1. **Generalized Asymmetric Finite-`M` Riccati-Schur Identity (`riccati_exact_identity_asym`,
     `riccati_schur_step_asym`):**
     For ANY `a, b > 0` and ANY `β₁, β₂ ≥ 0` with `β₁ + β₂ = (b - a) / (a * b)`,
       `1 - β₁ * a = (a / b) * (1 + β₂ * b) > 0` and
       `β₁ * a^2 / (1 - β₁ * a) + β₂ * b^2 / (1 + β₂ * b) = b - a` identically!
     This extends Round 13's symmetric Riccati-Schur identity to truly 2D `(t, r)`-dependent
     non-collision potentials (`b ≠ f`) with ZERO finite-`M` overhead, requiring only `0 ≤ f ≤ g`,
     `0 ≤ f' ≤ g'`, and `(r/M)/(b - f') + (r/M)/(f - b') ≤ v - v'`.
  2. **Closed-Form Degree-3 Homogeneous 2D Potential (`qPhi720`, `qF720`):**
     In characteristic light-cone coordinates `U = T - t + r`, `W = T - t - r`:
       `qPhi720 U W = (U + W) / 4 - (13 / 60) * W^2 / U + (1 / 15) * W^3 / U^2`  (for `W > 0`),
       `qPhi720 U W = (U + W) / 4`                                              (for `W ≤ 0`).
     At `(t, r) = (0, 0)`, `qPhi720 T T = (7 / 20) * T`, so `qF720 T M ε 0 0 = (1 + ε) * (7/20) * T^3 / M`
     with ZERO `+O(T^2)` term! Satisfies ALL monotonicity and asymmetric Riccati-Schur inequalities
     via exact polynomial positivity + a 3-square SOS identity on the degree-7 slice.
  3. **Headline Unconditional Standard-Model Theorem (`unconditional_std_bitstring_xor_qrom_7_20_curve`):**
     For EVERY `n, T : Nat`, EVERY finite `A, X`, EVERY unitary algorithm `(U_init, U)`,
     EVERY normalized `v₀`, and EVERY deterministic output map `out : A → X × X`:
       `stdCollisionFindProb out (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T)`
       `  ≤ (√((7 / 20) * T^3 / 2^n) + √(12 / 2^n))^2`.
  4. **Sharpened 256-Bit Cryptographic Corollary (`concrete_256bit_qrom_2pow64_security_7_20`):**
     At `n = 256, T ≤ 2^64`, proves `stdCollisionFindProb ≤ (352 / 1000) / 2^64`
     (strictly improving Round 13's `(38 / 100) / 2^64` and Round 12's `(50 / 100) / 2^64`).
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import QROMExactConstants.ExactThreeEighthsCurveBound

namespace QROMExactConstants.ExactSevenTwentiethsCurveBound

open Matrix BigOperators Real Complex
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.ConcreteMultiSlotQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.ExactPhysical4x4Block
  QROMExactConstants.HypothesisFreeCollisionBound
  QROMExactConstants.StandardOracleCollisionFinding
  QROMExactConstants.ExactSmallEpsCurveBound
  QROMExactConstants.ExactThreeEighthsCurveBound

/-! ### Part 1: Generalized Asymmetric Finite-`M` Riccati-Schur Identity -/

/-- Exact 1-line asymmetric Riccati-Schur identity: whenever `a, b > 0`, `0 ≤ β₂`, and
    `(β₁ + β₂) * a * b = b - a`, we have `1 - β₁ * a = (a / b) * (1 + β₂ * b) > 0`,
    `1 + β₂ * b > 0`, and
      `β₁ * (a^2 / (1 - β₁ * a)) + β₂ * (b^2 / (1 + β₂ * b)) = b - a` identically! -/
private lemma riccati_exact_identity_asym {a b β₁ β₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hβ₂_nn : 0 ≤ β₂) (hsum : (β₁ + β₂) * a * b = b - a) :
    0 < 1 - β₁ * a ∧ 0 < 1 + β₂ * b ∧
      β₁ * (a ^ 2 / (1 - β₁ * a)) + β₂ * (b ^ 2 / (1 + β₂ * b)) = b - a := by
  have hden2 : 0 < 1 + β₂ * b := by
    have : 0 ≤ β₂ * b := mul_nonneg hβ₂_nn (le_of_lt hb)
    linarith
  have h1m : 1 - β₁ * a = (a / b) * (1 + β₂ * b) := by
    have hb_ne : b ≠ 0 := ne_of_gt hb
    rw [div_mul_eq_mul_div, eq_div_iff hb_ne]
    linarith only [hsum]
  have hden1 : 0 < 1 - β₁ * a := by
    rw [h1m]
    exact mul_pos (div_pos ha hb) hden2
  refine ⟨hden1, hden2, ?_⟩
  rw [h1m]
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hd2_ne : 1 + β₂ * b ≠ 0 := ne_of_gt hden2
  have hsimp1 : β₁ * (a ^ 2 / ((a / b) * (1 + β₂ * b))) = (β₁ * a * b) / (1 + β₂ * b) := by
    field_simp [ha_ne, hb_ne, hd2_ne]; ring
  have hsimp2 : β₂ * (b ^ 2 / (1 + β₂ * b)) = (β₂ * b ^ 2) / (1 + β₂ * b) := by ring
  rw [hsimp1, hsimp2, ← add_div, div_eq_iff hd2_ne]
  have hβ1ab : β₁ * a * b = b - a - β₂ * a * b := by linarith only [hsum]
  rw [hβ1ab]; ring

/-- **Generalized Asymmetric Monotone Riccati-Schur Step (`b ≠ f`):**
    Whenever `0 ≤ f ≤ g = 1 / (1 - v)`, `0 ≤ f' ≤ g' = 1 / (1 - v')`, `0 < b - f'`, `0 < f - b'`,
    and `(r / M) / (b - f') + (r / M) / (f - b') ≤ v - v'`, ALL rational Schur hypotheses
    of `physical_one_query_fixed_of_rational_schur` hold with ZERO finite-`M` loss! -/
theorem riccati_schur_step_asym {M r b f b' f' v v' : ℝ}
    (hM_pos : 0 < M) (hr_nn : 0 ≤ r)
    (hf_nn : 0 ≤ f) (hf'_nn : 0 ≤ f')
    (hdp_pos : 0 < b - f') (hdm_pos : 0 < f - b')
    (hv'_nn : 0 ≤ v') (hv'_le_v : v' ≤ v) (hv_lt_one : v < 1)
    (hf_le_g : f ≤ 1 / (1 - v)) (hf'_le_g' : f' ≤ 1 / (1 - v'))
    (hrate : (r / M) / (b - f') + (r / M) / (f - b') ≤ v - v') :
    let g : ℝ := 1 / (1 - v)
    let g' : ℝ := 1 / (1 - v')
    g' ≤ g ∧
      0 < (b - f') - (r / M) * (g' - f') ∧
      0 < (f - b') + (r / M) * (g - f) ∧
      (r / M) * ((g' - f') ^ 2 / ((b - f') - (r / M) * (g' - f')) +
                 (g - f) ^ 2 / ((f - b') + (r / M) * (g - f))) ≤ g - g' := by
  dsimp only
  set dp : ℝ := b - f'
  set dm : ℝ := f - b'
  set g : ℝ := 1 / (1 - v)
  set g' : ℝ := 1 / (1 - v')
  have h1mv_pos : 0 < 1 - v := by linarith
  have h1mv'_pos : 0 < 1 - v' := by linarith
  have hg_ge_one : 1 ≤ g := by simp only [g]; rw [one_le_div h1mv_pos]; linarith
  have hg'_ge_one : 1 ≤ g' := by simp only [g']; rw [one_le_div h1mv'_pos]; linarith
  have hg_pos : 0 < g := by linarith
  have hg'_pos : 0 < g' := by linarith
  have hg'_le_g : g' ≤ g := by
    simp only [g, g']; exact one_div_le_one_div_of_le h1mv_pos (by linarith)
  have hgg'_eq : g - g' = (v - v') * g' * g := by
    simp only [g, g']
    rw [div_sub_div _ _ (ne_of_gt h1mv_pos) (ne_of_gt h1mv'_pos), div_eq_mul_inv, mul_inv]
    ring
  set α₁ : ℝ := (r / M) / dp
  set α₂ : ℝ := (r / M) / dm
  set β₁ : ℝ := α₁
  set β₂ : ℝ := (v - v') - α₁
  have hrM_nn : 0 ≤ r / M := div_nonneg hr_nn (le_of_lt hM_pos)
  have hα₁_nn : 0 ≤ α₁ := div_nonneg hrM_nn (le_of_lt hdp_pos)
  have hα₂_nn : 0 ≤ α₂ := div_nonneg hrM_nn (le_of_lt hdm_pos)
  have hα₂_le_β₂ : α₂ ≤ β₂ := by simp only [β₂, α₁, α₂]; linarith only [hrate]
  have hβ₂_nn : 0 ≤ β₂ := le_trans hα₂_nn hα₂_le_β₂
  have hsum_β : (β₁ + β₂) * g' * g = g - g' := by
    rw [hgg'_eq]; simp only [β₁, β₂]; ring
  have hid := riccati_exact_identity_asym hg'_pos hg_pos hβ₂_nn hsum_β
  have hrM_dp : r / M = α₁ * dp := by simp only [α₁]; rw [div_mul_cancel₀ _ (ne_of_gt hdp_pos)]
  have hrM_dm : r / M = α₂ * dm := by simp only [α₂]; rw [div_mul_cancel₀ _ (ne_of_gt hdm_pos)]
  have h00_ge : dp * (1 - β₁ * g') ≤ dp - (r / M) * (g' - f') := by
    rw [hrM_dp]
    have hnn : 0 ≤ α₁ * dp * f' := mul_nonneg (mul_nonneg hα₁_nn (le_of_lt hdp_pos)) hf'_nn
    change dp * (1 - α₁ * g') ≤ dp - (α₁ * dp) * (g' - f')
    linarith only [hnn]
  have h00_pos : 0 < dp - (r / M) * (g' - f') := lt_of_lt_of_le (mul_pos hdp_pos hid.1) h00_ge
  have h11_ge : dm ≤ dm + (r / M) * (g - f) := by
    have hnn : 0 ≤ (r / M) * (g - f) := mul_nonneg hrM_nn (by linarith only [hf_le_g])
    linarith only [hnn]
  have h11_pos : 0 < dm + (r / M) * (g - f) := lt_of_lt_of_le hdm_pos h11_ge
  refine ⟨hg'_le_g, h00_pos, h11_pos, ?_⟩
  have hnum1 : (g' - f') ^ 2 ≤ g' ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hf'_le_g']) (by linarith only [hf'_nn]) 2
  have hterm1 : (r / M) * ((g' - f') ^ 2 / (dp - (r / M) * (g' - f'))) ≤
      β₁ * (g' ^ 2 / (1 - β₁ * g')) := by
    have hstep1 : (g' - f') ^ 2 / (dp - (r / M) * (g' - f')) ≤ g' ^ 2 / (dp * (1 - β₁ * g')) :=
      div_le_div₀ (sq_nonneg g') hnum1 (mul_pos hdp_pos hid.1) h00_ge
    have hstep2 : (r / M) * (g' ^ 2 / (dp * (1 - β₁ * g'))) = β₁ * (g' ^ 2 / (1 - β₁ * g')) := by
      rw [hrM_dp]; change (β₁ * dp) * (g' ^ 2 / (dp * (1 - β₁ * g'))) = _
      field_simp [ne_of_gt hdp_pos, ne_of_gt hid.1]; ring
    exact le_trans (mul_le_mul_of_nonneg_left hstep1 hrM_nn) (le_of_eq hstep2)
  have hterm2 : (r / M) * ((g - f) ^ 2 / (dm + (r / M) * (g - f))) ≤
      β₂ * (g ^ 2 / (1 + β₂ * g)) := by
    have h1a2g_pos : 0 < 1 + α₂ * g := by
      have : 0 ≤ α₂ * g := mul_nonneg hα₂_nn (le_of_lt hg_pos)
      linarith
    have hd1 : 0 < dm + (r / M) * g :=
      add_pos_of_pos_of_nonneg hdm_pos (mul_nonneg hrM_nn (le_of_lt hg_pos))
    have hmono_x : (g - f) ^ 2 / (dm + (r / M) * (g - f)) ≤ g ^ 2 / (dm + (r / M) * g) := by
      rw [div_le_div_iff₀ h11_pos hd1]
      have hgf_nn : 0 ≤ g - f := by linarith only [hf_le_g]
      have halg : g ^ 2 * (dm + (r / M) * (g - f)) - (g - f) ^ 2 * (dm + (r / M) * g) =
          f * (dm * (2 * g - f) + (r / M) * g * (g - f)) := by ring
      have h2gf : 0 ≤ 2 * g - f := by linarith only [hf_le_g, hg_pos]
      have hrhs_nn : 0 ≤ f * (dm * (2 * g - f) + (r / M) * g * (g - f)) :=
        mul_nonneg hf_nn (add_nonneg (mul_nonneg (le_of_lt hdm_pos) h2gf)
          (mul_nonneg (mul_nonneg hrM_nn (le_of_lt hg_pos)) hgf_nn))
      linarith only [halg, hrhs_nn]
    have hstep1 : (r / M) * ((g - f) ^ 2 / (dm + (r / M) * (g - f))) ≤
        (r / M) * (g ^ 2 / (dm + (r / M) * g)) := mul_le_mul_of_nonneg_left hmono_x hrM_nn
    have hstep2 : (r / M) * (g ^ 2 / (dm + (r / M) * g)) = α₂ * (g ^ 2 / (1 + α₂ * g)) := by
      rw [hrM_dm]; field_simp [ne_of_gt hdm_pos, ne_of_gt h1a2g_pos]; ring
    have hstep3 : α₂ * (g ^ 2 / (1 + α₂ * g)) ≤ β₂ * (g ^ 2 / (1 + β₂ * g)) := by
      have h1 : α₂ * (g ^ 2 / (1 + α₂ * g)) = (α₂ / (1 + α₂ * g)) * g ^ 2 := by ring
      have h2 : β₂ * (g ^ 2 / (1 + β₂ * g)) = (β₂ / (1 + β₂ * g)) * g ^ 2 := by ring
      rw [h1, h2]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg g)
      rw [div_le_div_iff₀ h1a2g_pos hid.2.1]
      have hdiff : β₂ * (1 + α₂ * g) - α₂ * (1 + β₂ * g) = β₂ - α₂ := by ring
      linarith only [hdiff, hα₂_le_β₂]
    exact le_trans hstep1 (hstep2 ▸ hstep3)
  calc (r / M) * ((g' - f') ^ 2 / (dp - (r / M) * (g' - f')) +
                  (g - f) ^ 2 / (dm + (r / M) * (g - f)))
      = (r / M) * ((g' - f') ^ 2 / (dp - (r / M) * (g' - f'))) +
        (r / M) * ((g - f) ^ 2 / (dm + (r / M) * (g - f))) := by ring
    _ ≤ β₁ * (g' ^ 2 / (1 - β₁ * g')) + β₂ * (g ^ 2 / (1 + β₂ * g)) :=
        add_le_add hterm1 hterm2
    _ = g - g' := hid.2.2

/-! ### Part 2: Closed-Form Degree-3 2D Non-Collision Potential `qPhi720` (`7/20 = 0.35`) -/

/-- Closed-form degree-3 homogeneous potential in characteristic coordinates `(U, W)`
    (`U = T - t + r`, `W = T - t - r`):
    - For `W ≤ 0`: `(U + W) / 4 = (T - t) / 2`.
    - For `W > 0`: `(U + W) / 4 - (13 / 60) * W^2 / U + (1 / 15) * W^3 / U^2`.
    At `(T, T)`, `qPhi720 T T = (7 / 20) * T`! -/
noncomputable def qPhi720 (U W : ℝ) : ℝ :=
  if W ≤ 0 then (U + W) / 4
  else (U + W) / 4 - (13 / 60 : ℝ) * W ^ 2 / U + (1 / 15 : ℝ) * W ^ 3 / U ^ 2

/-- Scaled 2D non-collision potential `qF720 T M ε t r`. -/
noncomputable def qF720 (T : Nat) (M ε : ℝ) (t r : Nat) : ℝ :=
  (1 + ε) * ((T : ℝ) ^ 2 / M) * qPhi720 ((T : ℝ) - (t : ℝ) + (r : ℝ)) ((T : ℝ) - (t : ℝ) - (r : ℝ))

/-- Full compressed-database potential `qW720 T M ε t D` achieving exact `(7 / 20) * T^3 / M`. -/
noncomputable def qW720 {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
    (T : Nat) (M ε : ℝ) (t : Nat) (D : X → Option Y) : ℝ :=
  letI : DecidablePred (has2Coll (X := X) (Y := Y)) := Classical.decPred _
  if has2Coll D then
    if dbSize D ≤ t + 1 then qG T ε t (dbSize D - 1) else 1
  else
    qF720 T M ε t (dbSize D)

private lemma qPhi720_zero_eq (U : ℝ) : qPhi720 U 0 = U / 4 := by
  unfold qPhi720; rw [if_pos (le_refl 0)]; ring

private lemma qPhi720_eq_formula_of_nonneg {U W : ℝ} (hW : 0 ≤ W) :
    qPhi720 U W = (U + W) / 4 - (13 / 60 : ℝ) * W ^ 2 / U + (1 / 15 : ℝ) * W ^ 3 / U ^ 2 := by
  unfold qPhi720
  split_ifs with hle
  · have hW0 : W = 0 := le_antisymm hle hW
    subst hW0; ring
  · rfl

private lemma qPhi720_bounds {U W : ℝ} (hUW : W ≤ U) (hsum : 0 ≤ U + W) :
    0 ≤ qPhi720 U W ∧ qPhi720 U W ≤ (U + W) / 4 := by
  unfold qPhi720
  split_ifs with hW
  · constructor <;> linarith
  · push_neg at hW
    have hU_pos : 0 < U := lt_of_lt_of_le hW hUW
    have hU2_pos : 0 < U ^ 2 := sq_pos_of_pos hU_pos
    have hU_ne : U ≠ 0 := ne_of_gt hU_pos
    constructor
    · have hid : (U + W) / 4 - (13 / 60 : ℝ) * W ^ 2 / U + (1 / 15 : ℝ) * W ^ 3 / U ^ 2 =
          (15 * U ^ 3 + 15 * U ^ 2 * W - 13 * U * W ^ 2 + 4 * W ^ 3) / (60 * U ^ 2) := by
        field_simp [hU_ne]; ring
      rw [hid]
      apply div_nonneg _ (by positivity)
      have h1 : 13 * U * W ^ 2 ≤ 15 * U ^ 2 * W := by
        have hdiff : 15 * U ^ 2 * W - 13 * U * W ^ 2 = U * W * (15 * U - 13 * W) := by ring
        have hnn : 0 ≤ U * W * (15 * U - 13 * W) :=
          mul_nonneg (mul_nonneg (le_of_lt hU_pos) (le_of_lt hW)) (by linarith)
        linarith only [hdiff, hnn]
      have h2 : 0 ≤ 15 * U ^ 3 := by positivity
      have h3 : 0 ≤ 4 * W ^ 3 := by positivity
      linarith
    · have hid : (U + W) / 4 - ((U + W) / 4 - (13 / 60 : ℝ) * W ^ 2 / U + (1 / 15 : ℝ) * W ^ 3 / U ^ 2) =
          W ^ 2 * (13 * U - 4 * W) / (60 * U ^ 2) := by
        field_simp [hU_ne]; ring
      have hnn : 0 ≤ W ^ 2 * (13 * U - 4 * W) / (60 * U ^ 2) :=
        div_nonneg (mul_nonneg (sq_nonneg W) (by linarith)) (by positivity)
      linarith

private lemma qPhi720_init {T : ℝ} (hT : 0 < T) : qPhi720 T T = (7 / 20 : ℝ) * T := by
  unfold qPhi720
  rw [if_neg (not_le_of_gt hT)]
  have hT_ne : T ≠ 0 := ne_of_gt hT
  field_simp [hT_ne]; ring

/-! ### Part 3: Pure-Algebraic Positivity Certificates for `qPhi720` (Monotonicity, `dp`, `dm`, and 3-Region Schur) -/

/-- Exact vertical monotonicity `qPhi720 (U - 1) (W - 1) ≤ qPhi720 U W` on integer lattice
    (`U = U_z`, `W = W_z` with `W_z ≤ U_z` and `2 ≤ U_z + W_z`). -/
private lemma qPhi720_vert_mono {Uz Wz : ℤ} (hUW : Wz ≤ Uz) :
    qPhi720 ((Uz : ℝ) - 1) ((Wz : ℝ) - 1) ≤ qPhi720 (Uz : ℝ) (Wz : ℝ) := by
  by_cases hW0 : Wz ≤ 0
  · have hWr : (Wz : ℝ) ≤ 0 := by exact_mod_cast hW0
    unfold qPhi720
    rw [if_pos (by linarith), if_pos hWr]; linarith
  · by_cases hW1 : Wz = 1
    · subst hW1
      have hU1 : (1 : ℝ) ≤ (Uz : ℝ) := by exact_mod_cast hUW
      set a : ℝ := (Uz : ℝ) - 1
      have ha : 0 ≤ a := by simp only [a]; linarith
      have hU_eq : (Uz : ℝ) = a + 1 := by simp only [a]; ring
      have hU_pos : (0 : ℝ) < (Uz : ℝ) := by linarith
      rw [show qPhi720 ((Uz : ℝ) - 1) (((1 : ℤ) : ℝ) - 1) = ((Uz : ℝ) - 1) / 4 by
            simp [qPhi720]]
      unfold qPhi720
      rw [if_neg (by norm_num : ¬ (((1 : ℤ) : ℝ) ≤ 0))]
      rw [← sub_nonneg]
      have hid : ((Uz : ℝ) + ((1 : ℤ) : ℝ)) / 4 - (13 / 60 : ℝ) * ((1 : ℤ) : ℝ) ^ 2 / (Uz : ℝ) +
          (1 / 15 : ℝ) * ((1 : ℤ) : ℝ) ^ 3 / (Uz : ℝ) ^ 2 - ((Uz : ℝ) - 1) / 4 =
          (30 * a ^ 2 + 47 * a + 21) / (60 * (Uz : ℝ) ^ 2) := by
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
      rw [qPhi720_eq_formula_of_nonneg (by linarith), qPhi720_eq_formula_of_nonneg (by linarith), ← sub_nonneg]
      have hid :
          ((Uz : ℝ) + (Wz : ℝ)) / 4 - (13 / 60 : ℝ) * (Wz : ℝ) ^ 2 / (Uz : ℝ) +
            (1 / 15 : ℝ) * (Wz : ℝ) ^ 3 / (Uz : ℝ) ^ 2 -
          (((Uz : ℝ) - 1 + ((Wz : ℝ) - 1)) / 4 - (13 / 60 : ℝ) * ((Wz : ℝ) - 1) ^ 2 / ((Uz : ℝ) - 1) +
            (1 / 15 : ℝ) * ((Wz : ℝ) - 1) ^ 3 / ((Uz : ℝ) - 1) ^ 2) =
          (30 * a ^ 4 + 94 * a ^ 3 * b + 141 * a ^ 3 + 127 * a ^ 2 * b ^ 2 + 381 * a ^ 2 * b +
            275 * a ^ 2 + 84 * a * b ^ 3 + 378 * a * b ^ 2 + 546 * a * b + 252 * a +
            21 * b ^ 4 + 126 * b ^ 3 + 273 * b ^ 2 + 252 * b + 84) /
          (60 * (Uz : ℝ) ^ 2 * ((Uz : ℝ) - 1) ^ 2) := by
        field_simp [ne_of_gt hU_pos, ne_of_gt hUm1_pos]; rw [hU_eq, hW_eq]; ring
      rw [hid]; positivity

/-- Strict positivity of forward drop `dp = qPhi720 U W - qPhi720 U (W - 2) > 0` for all `Wz ≤ Uz`. -/
private lemma qPhi720_dp_pos {Uz Wz : ℤ} (hUW : Wz ≤ Uz) :
    0 < qPhi720 (Uz : ℝ) (Wz : ℝ) - qPhi720 (Uz : ℝ) ((Wz : ℝ) - 2) := by
  by_cases hW0 : Wz ≤ 0
  · have hWr : (Wz : ℝ) ≤ 0 := by exact_mod_cast hW0
    unfold qPhi720; rw [if_pos hWr, if_pos (by linarith)]; linarith
  · by_cases hW1 : Wz = 1
    · subst hW1
      have hU1 : (1 : ℝ) ≤ (Uz : ℝ) := by exact_mod_cast hUW
      set a : ℝ := (Uz : ℝ) - 1
      have ha : 0 ≤ a := by simp only [a]; linarith
      have hU_eq : (Uz : ℝ) = a + 1 := by simp only [a]; ring
      have hU_pos : (0 : ℝ) < (Uz : ℝ) := by linarith
      rw [qPhi720_eq_formula_of_nonneg (by norm_num),
          show qPhi720 (Uz : ℝ) (((1 : ℤ) : ℝ) - 2) = ((Uz : ℝ) + (((1 : ℤ) : ℝ) - 2)) / 4 by
            unfold qPhi720; rw [if_pos (by norm_num)]]
      have hid : ((Uz : ℝ) + ((1 : ℤ) : ℝ)) / 4 - (13 / 60 : ℝ) * ((1 : ℤ) : ℝ) ^ 2 / (Uz : ℝ) +
          (1 / 15 : ℝ) * ((1 : ℤ) : ℝ) ^ 3 / (Uz : ℝ) ^ 2 -
          ((Uz : ℝ) + (((1 : ℤ) : ℝ) - 2)) / 4 =
          (30 * a ^ 2 + 47 * a + 21) / (60 * (Uz : ℝ) ^ 2) := by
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
      rw [qPhi720_eq_formula_of_nonneg (by linarith), qPhi720_eq_formula_of_nonneg (by linarith)]
      have hid :
          ((Uz : ℝ) + (Wz : ℝ)) / 4 - (13 / 60 : ℝ) * (Wz : ℝ) ^ 2 / (Uz : ℝ) +
            (1 / 15 : ℝ) * (Wz : ℝ) ^ 3 / (Uz : ℝ) ^ 2 -
          (((Uz : ℝ) + ((Wz : ℝ) - 2)) / 4 - (13 / 60 : ℝ) * ((Wz : ℝ) - 2) ^ 2 / (Uz : ℝ) +
            (1 / 15 : ℝ) * ((Wz : ℝ) - 2) ^ 3 / (Uz : ℝ) ^ 2) =
          (30 * a ^ 2 + 8 * a * b + 68 * a + 2 * b ^ 2 + 12 * b + 48) / (60 * (Uz : ℝ) ^ 2) := by
        field_simp [ne_of_gt hU_pos]; rw [hU_eq, hW_eq]; ring
      rw [hid]; positivity

/-- Strict positivity of backward drop `dm = qPhi720 (U + 1) (W - 1) - qPhi720 (U - 1) (W - 1) > 0`
    for all `Wz ≤ Uz`. -/
private lemma qPhi720_dm_pos {Uz Wz : ℤ} (hUW : Wz ≤ Uz) :
    0 < qPhi720 ((Uz : ℝ) + 1) ((Wz : ℝ) - 1) - qPhi720 ((Uz : ℝ) - 1) ((Wz : ℝ) - 1) := by
  by_cases hW1 : Wz ≤ 1
  · have hWr : (Wz : ℝ) ≤ 1 := by exact_mod_cast hW1
    unfold qPhi720; rw [if_pos (by linarith), if_pos (by linarith)]; linarith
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
    rw [qPhi720_eq_formula_of_nonneg (by linarith), qPhi720_eq_formula_of_nonneg (by linarith)]
    have hid :
        (((Uz : ℝ) + 1) + ((Wz : ℝ) - 1)) / 4 - (13 / 60 : ℝ) * ((Wz : ℝ) - 1) ^ 2 / ((Uz : ℝ) + 1) +
          (1 / 15 : ℝ) * ((Wz : ℝ) - 1) ^ 3 / ((Uz : ℝ) + 1) ^ 2 -
        ((((Uz : ℝ) - 1) + ((Wz : ℝ) - 1)) / 4 - (13 / 60 : ℝ) * ((Wz : ℝ) - 1) ^ 2 / ((Uz : ℝ) - 1) +
          (1 / 15 : ℝ) * ((Wz : ℝ) - 1) ^ 3 / ((Uz : ℝ) - 1) ^ 2) =
        (30 * a ^ 4 + 120 * a ^ 3 * b + 240 * a ^ 3 + 206 * a ^ 2 * b ^ 2 + 772 * a ^ 2 * b +
          686 * a ^ 2 + 156 * a * b ^ 3 + 880 * a * b ^ 2 + 1532 * a * b + 808 * a +
          40 * b ^ 4 + 316 * b ^ 3 + 828 * b ^ 2 + 868 * b + 316) /
        (60 * ((Uz : ℝ) + 1) ^ 2 * ((Uz : ℝ) - 1) ^ 2) := by
      field_simp [ne_of_gt hUp1_pos, ne_of_gt hUm1_pos]; rw [hU_eq, hW_eq]; ring
    rw [hid]; positivity

/-- Fast standalone 2-variable positivity helper for Region 1 (splits by degree in `a`, <0.2s in Lean). -/
private lemma region1_poly_core_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let U : ℝ := a + b + 4
    let W : ℝ := b + 2
    let Np : ℝ := 30 * U ^ 2 - 52 * U * (W - 1) + 4 * (W ^ 3 - (W - 2) ^ 3)
    let Nm : ℝ := 30 * (U + 1) ^ 2 * (U - 1) ^ 2 + 26 * (W - 1) ^ 2 * (U + 1) * (U - 1) -
      16 * U * (W - 1) ^ 3
    let Dp : ℝ := 60 * U ^ 2
    let Dm : ℝ := 60 * (U + 1) ^ 2 * (U - 1) ^ 2
    0 ≤ (2 * U - 1) * Np * Nm - ((U - W) / 2) * (Np * Dm + Nm * Dp) := by
  dsimp only
  set p2 : ℝ := 30
  set p1 : ℝ := 8 * b + 188
  set p0 : ℝ := 2 * b ^ 2 + 28 * b + 304
  set q4 : ℝ := 30
  set q3 : ℝ := 120 * b + 480
  set q2 : ℝ := 206 * b ^ 2 + 1492 * b + 2846
  set q1 : ℝ := 156 * b ^ 3 + 1704 * b ^ 2 + 6060 * b + 7392
  set q0 : ℝ := 40 * b ^ 4 + 628 * b ^ 3 + 3412 * b ^ 2 + 7980 * b + 7076
  set d2 : ℝ := 60
  set d1 : ℝ := 120 * b + 480
  set d0 : ℝ := 60 * b ^ 2 + 480 * b + 960
  set e4 : ℝ := 60
  set e3 : ℝ := 240 * b + 960
  set e2 : ℝ := 360 * b ^ 2 + 2880 * b + 5640
  set e1 : ℝ := 240 * b ^ 3 + 2880 * b ^ 2 + 11280 * b + 14400
  set e0 : ℝ := 60 * b ^ 4 + 960 * b ^ 3 + 5640 * b ^ 2 + 14400 * b + 13500
  have hNp : 30 * (a + b + 4) ^ 2 - 52 * (a + b + 4) * (b + 2 - 1) + 4 * ((b + 2) ^ 3 - (b + 2 - 2) ^ 3) =
      p2 * a ^ 2 + p1 * a + p0 := by simp only [p2, p1, p0]; ring
  have hNm : 30 * (a + b + 4 + 1) ^ 2 * (a + b + 4 - 1) ^ 2 +
      26 * (b + 2 - 1) ^ 2 * (a + b + 4 + 1) * (a + b + 4 - 1) - 16 * (a + b + 4) * (b + 2 - 1) ^ 3 =
      q4 * a ^ 4 + q3 * a ^ 3 + q2 * a ^ 2 + q1 * a + q0 := by simp only [q4, q3, q2, q1, q0]; ring
  have hDp : 60 * (a + b + 4) ^ 2 = d2 * a ^ 2 + d1 * a + d0 := by simp only [d2, d1, d0]; ring
  have hDm : 60 * (a + b + 4 + 1) ^ 2 * (a + b + 4 - 1) ^ 2 =
      e4 * a ^ 4 + e3 * a ^ 3 + e2 * a ^ 2 + e1 * a + e0 := by simp only [e4, e3, e2, e1, e0]; ring
  have h2U : 2 * (a + b + 4) - 1 = 2 * a + (2 * b + 7) := by ring
  have hUW : (a + b + 4 - (b + 2)) / 2 = (1 / 2 : ℝ) * a + 1 := by ring
  rw [hNp, hNm, hDp, hDm, h2U, hUW]
  set u0 : ℝ := 2 * b + 7
  have hcollect :
      (2 * a + u0) * (p2 * a ^ 2 + p1 * a + p0) * (q4 * a ^ 4 + q3 * a ^ 3 + q2 * a ^ 2 + q1 * a + q0) -
      ((1 / 2 : ℝ) * a + 1) * ((p2 * a ^ 2 + p1 * a + p0) * (e4 * a ^ 4 + e3 * a ^ 3 + e2 * a ^ 2 + e1 * a + e0) +
        (q4 * a ^ 4 + q3 * a ^ 3 + q2 * a ^ 2 + q1 * a + q0) * (d2 * a ^ 2 + d1 * a + d0)) =
      (2 * p2 * q4 - (1 / 2) * (p2 * e4 + q4 * d2)) * a ^ 7 +
      (2 * (p2 * q3 + p1 * q4) + u0 * (p2 * q4) -
        (1 / 2) * (p2 * e3 + p1 * e4 + q4 * d1 + q3 * d2) - (p2 * e4 + q4 * d2)) * a ^ 6 +
      (2 * (p2 * q2 + p1 * q3 + p0 * q4) + u0 * (p2 * q3 + p1 * q4) -
        (1 / 2) * (p2 * e2 + p1 * e3 + p0 * e4 + q4 * d0 + q3 * d1 + q2 * d2) -
        (p2 * e3 + p1 * e4 + q4 * d1 + q3 * d2)) * a ^ 5 +
      (2 * (p2 * q1 + p1 * q2 + p0 * q3) + u0 * (p2 * q2 + p1 * q3 + p0 * q4) -
        (1 / 2) * (p2 * e1 + p1 * e2 + p0 * e3 + q3 * d0 + q2 * d1 + q1 * d2) -
        (p2 * e2 + p1 * e3 + p0 * e4 + q4 * d0 + q3 * d1 + q2 * d2)) * a ^ 4 +
      (2 * (p2 * q0 + p1 * q1 + p0 * q2) + u0 * (p2 * q1 + p1 * q2 + p0 * q3) -
        (1 / 2) * (p2 * e0 + p1 * e1 + p0 * e2 + q2 * d0 + q1 * d1 + q0 * d2) -
        (p2 * e1 + p1 * e2 + p0 * e3 + q3 * d0 + q2 * d1 + q1 * d2)) * a ^ 3 +
      (2 * (p1 * q0 + p0 * q1) + u0 * (p2 * q0 + p1 * q1 + p0 * q2) -
        (1 / 2) * (p1 * e0 + p0 * e1 + q1 * d0 + q0 * d1) -
        (p2 * e0 + p1 * e1 + p0 * e2 + q2 * d0 + q1 * d1 + q0 * d2)) * a ^ 2 +
      (2 * (p0 * q0) + u0 * (p1 * q0 + p0 * q1) -
        (1 / 2) * (p0 * e0 + q0 * d0) - (p1 * e0 + p0 * e1 + q1 * d0 + q0 * d1)) * a +
      (u0 * (p0 * q0) - (p0 * e0 + q0 * d0)) := by ring
  rw [hcollect]
  have hc7 : 2 * p2 * q4 - (1 / 2 : ℝ) * (p2 * e4 + q4 * d2) = 0 := by simp only [p2, q4, e4, d2]; ring
  have hc6 : 2 * (p2 * q3 + p1 * q4) + u0 * (p2 * q4) -
      (1 / 2) * (p2 * e3 + p1 * e4 + q4 * d1 + q3 * d2) - (p2 * e4 + q4 * d2) = 240 * b + 1140 := by
    simp only [u0, p2, p1, q4, q3, d2, d1, e4, e3]; ring
  have hc5 : 2 * (p2 * q2 + p1 * q3 + p0 * q4) + u0 * (p2 * q3 + p1 * q4) -
      (1 / 2) * (p2 * e2 + p1 * e3 + p0 * e4 + q4 * d0 + q3 * d1 + q2 * d2) -
      (p2 * e3 + p1 * e4 + q4 * d1 + q3 * d2) = 1380 * b ^ 2 + 12480 * b + 27540 := by
    simp only [u0, p2, p1, p0, q4, q3, q2, d2, d1, d0, e4, e3, e2]; ring
  have hc4 : 2 * (p2 * q1 + p1 * q2 + p0 * q3) + u0 * (p2 * q2 + p1 * q3 + p0 * q4) -
      (1 / 2) * (p2 * e1 + p1 * e2 + p0 * e3 + q3 * d0 + q2 * d1 + q1 * d2) -
      (p2 * e2 + p1 * e3 + p0 * e4 + q4 * d0 + q3 * d1 + q2 * d2) =
      1616 * b ^ 3 + 39048 * b ^ 2 + 187608 * b + 273476 := by
    simp only [u0, p2, p1, p0, q4, q3, q2, q1, d2, d1, d0, e4, e3, e2, e1]; ring
  have hc3 : 2 * (p2 * q0 + p1 * q1 + p0 * q2) + u0 * (p2 * q1 + p1 * q2 + p0 * q3) -
      (1 / 2) * (p2 * e0 + p1 * e1 + p0 * e2 + q2 * d0 + q1 * d1 + q0 * d2) -
      (p2 * e1 + p1 * e2 + p0 * e3 + q3 * d0 + q2 * d1 + q1 * d2) =
      -104 * b ^ 4 + 38328 * b ^ 3 + 404564 * b ^ 2 + 1313648 * b + 1433036 := by
    simp only [u0, p2, p1, p0, q3, q2, q1, q0, d2, d1, d0, e3, e2, e1, e0]; ring
  have hc2 : 2 * (p1 * q0 + p0 * q1) + u0 * (p2 * q0 + p1 * q1 + p0 * q2) -
      (1 / 2) * (p1 * e0 + p0 * e1 + q1 * d0 + q0 * d1) -
      (p2 * e0 + p1 * e1 + p0 * e2 + q2 * d0 + q1 * d1 + q0 * d2) =
      -576 * b ^ 5 + 12284 * b ^ 4 + 321464 * b ^ 3 + 2000324 * b ^ 2 + 4823232 * b + 4189192 := by
    simp only [u0, p2, p1, p0, q2, q1, q0, d2, d1, d0, e2, e1, e0]; ring
  have hc1 : 2 * (p0 * q0) + u0 * (p1 * q0 + p0 * q1) -
      (1 / 2) * (p0 * e0 + q0 * d0) - (p1 * e0 + p0 * e1 + q1 * d0 + q0 * d1) =
      164 * b ^ 6 + 4456 * b ^ 5 + 117008 * b ^ 4 + 1145760 * b ^ 3 + 4799420 * b ^ 2 + 9046216 * b + 6487520 := by
    simp only [u0, p1, p0, q1, q0, d1, d0, e1, e0]; ring
  have hc0 : u0 * (p0 * q0) - (p0 * e0 + q0 * d0) =
      160 * b ^ 7 + 2792 * b ^ 6 + 29288 * b ^ 5 + 259832 * b ^ 4 + 1468536 * b ^ 3 + 4496736 * b ^ 2 + 6857664 * b + 4160768 := by
    simp only [u0, p0, q0, d0, e0]; ring
  rw [hc7, hc6, hc5, hc4, hc3, hc2, hc1, hc0]
  have hsos :
      240 * b * a ^ 6 + 1380 * b ^ 2 * a ^ 5 + 1616 * b ^ 3 * a ^ 4 - 104 * b ^ 4 * a ^ 3 -
        576 * b ^ 5 * a ^ 2 + 164 * b ^ 6 * a + 160 * b ^ 7 =
      4 * b * (a + b) ^ 2 *
        (60 * a ^ 4 + 25 * a * b * (3 * a - b) ^ 2 + 4 * b ^ 2 * (3 * a - 2 * b) ^ 2 +
          8 * b ^ 2 * (a - b) ^ 2 + 16 * b ^ 4) := by ring
  have h1 : 0 ≤ 4 * b * (a + b) ^ 2 *
      (60 * a ^ 4 + 25 * a * b * (3 * a - b) ^ 2 + 4 * b ^ 2 * (3 * a - 2 * b) ^ 2 +
        8 * b ^ 2 * (a - b) ^ 2 + 16 * b ^ 4) := by positivity
  have hrem : 0 ≤
      1140 * a ^ 6 + (12480 * b + 27540) * a ^ 5 +
      (39048 * b ^ 2 + 187608 * b + 273476) * a ^ 4 +
      (38328 * b ^ 3 + 404564 * b ^ 2 + 1313648 * b + 1433036) * a ^ 3 +
      (12284 * b ^ 4 + 321464 * b ^ 3 + 2000324 * b ^ 2 + 4823232 * b + 4189192) * a ^ 2 +
      (4456 * b ^ 5 + 117008 * b ^ 4 + 1145760 * b ^ 3 + 4799420 * b ^ 2 + 9046216 * b + 6487520) * a +
      (2792 * b ^ 6 + 29288 * b ^ 5 + 259832 * b ^ 4 + 1468536 * b ^ 3 + 4496736 * b ^ 2 + 6857664 * b + 4160768) := by
    have hb5 : 0 ≤ 12480 * b + 27540 := by positivity
    have hb4 : 0 ≤ 39048 * b ^ 2 + 187608 * b + 273476 := by positivity
    have hb3 : 0 ≤ 38328 * b ^ 3 + 404564 * b ^ 2 + 1313648 * b + 1433036 := by positivity
    have hb2 : 0 ≤ 12284 * b ^ 4 + 321464 * b ^ 3 + 2000324 * b ^ 2 + 4823232 * b + 4189192 := by positivity
    have hb1 : 0 ≤ 4456 * b ^ 5 + 117008 * b ^ 4 + 1145760 * b ^ 3 + 4799420 * b ^ 2 + 9046216 * b + 6487520 := by positivity
    have hb0 : 0 ≤ 2792 * b ^ 6 + 29288 * b ^ 5 + 259832 * b ^ 4 + 1468536 * b ^ 3 + 4496736 * b ^ 2 + 6857664 * b + 4160768 := by positivity
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (by positivity) (mul_nonneg hb5 (pow_nonneg ha 5)))
      (mul_nonneg hb4 (pow_nonneg ha 4)))
      (mul_nonneg hb3 (pow_nonneg ha 3)))
      (mul_nonneg hb2 (pow_nonneg ha 2)))
      (mul_nonneg hb1 ha)) hb0
  have hsplit :
      0 * a ^ 7 + (240 * b + 1140) * a ^ 6 + (1380 * b ^ 2 + 12480 * b + 27540) * a ^ 5 +
      (1616 * b ^ 3 + 39048 * b ^ 2 + 187608 * b + 273476) * a ^ 4 +
      (-104 * b ^ 4 + 38328 * b ^ 3 + 404564 * b ^ 2 + 1313648 * b + 1433036) * a ^ 3 +
      (-576 * b ^ 5 + 12284 * b ^ 4 + 321464 * b ^ 3 + 2000324 * b ^ 2 + 4823232 * b + 4189192) * a ^ 2 +
      (164 * b ^ 6 + 4456 * b ^ 5 + 117008 * b ^ 4 + 1145760 * b ^ 3 + 4799420 * b ^ 2 + 9046216 * b + 6487520) * a +
      (160 * b ^ 7 + 2792 * b ^ 6 + 29288 * b ^ 5 + 259832 * b ^ 4 + 1468536 * b ^ 3 + 4496736 * b ^ 2 + 6857664 * b + 4160768) =
      (240 * b * a ^ 6 + 1380 * b ^ 2 * a ^ 5 + 1616 * b ^ 3 * a ^ 4 - 104 * b ^ 4 * a ^ 3 -
        576 * b ^ 5 * a ^ 2 + 164 * b ^ 6 * a + 160 * b ^ 7) +
      (1140 * a ^ 6 + (12480 * b + 27540) * a ^ 5 +
      (39048 * b ^ 2 + 187608 * b + 273476) * a ^ 4 +
      (38328 * b ^ 3 + 404564 * b ^ 2 + 1313648 * b + 1433036) * a ^ 3 +
      (12284 * b ^ 4 + 321464 * b ^ 3 + 2000324 * b ^ 2 + 4823232 * b + 4189192) * a ^ 2 +
      (4456 * b ^ 5 + 117008 * b ^ 4 + 1145760 * b ^ 3 + 4799420 * b ^ 2 + 9046216 * b + 6487520) * a +
      (2792 * b ^ 6 + 29288 * b ^ 5 + 259832 * b ^ 4 + 1468536 * b ^ 3 + 4496736 * b ^ 2 + 6857664 * b + 4160768)) := by ring
  rw [hsplit, hsos]
  exact add_nonneg h1 hrem

/-- Region 1 (`Wz ≥ 2`, `Uz ≥ Wz + 2`) exact discrete Schur rate inequality:
    `((U - W) / 2) * (1 / dp + 1 / dm) ≤ 2 * U - 1`! -/
private lemma qPhi720_region1_schur {Uz Wz : ℤ} (hW2 : 2 ≤ Wz) (hgap : Wz + 2 ≤ Uz) :
    let U : ℝ := (Uz : ℝ)
    let W : ℝ := (Wz : ℝ)
    let dp : ℝ := qPhi720 U W - qPhi720 U (W - 2)
    let dm : ℝ := qPhi720 (U + 1) (W - 1) - qPhi720 (U - 1) (W - 1)
    ((U - W) / 2) * (1 / dp + 1 / dm) ≤ 2 * U - 1 := by
  dsimp only
  set U : ℝ := (Uz : ℝ)
  set W : ℝ := (Wz : ℝ)
  set dp : ℝ := qPhi720 U W - qPhi720 U (W - 2)
  set dm : ℝ := qPhi720 (U + 1) (W - 1) - qPhi720 (U - 1) (W - 1)
  have hdp_pos : 0 < dp := qPhi720_dp_pos (by omega : Wz ≤ Uz)
  have hdm_pos : 0 < dm := qPhi720_dm_pos (by omega : Wz ≤ Uz)
  have hW_ge2 : 2 ≤ W := by simp only [W]; exact_mod_cast hW2
  have hU_ge : W + 2 ≤ U := by simp only [U, W]; exact_mod_cast hgap
  set a : ℝ := U - W - 2
  set b : ℝ := W - 2
  have ha : 0 ≤ a := by simp only [a]; linarith
  have hb : 0 ≤ b := by simp only [b]; linarith
  have hU_eq : U = a + b + 4 := by simp only [a, b]; ring
  have hW_eq : W = b + 2 := by simp only [b]; ring
  have hU_pos : 0 < U := by linarith
  have hUm1_pos : 0 < U - 1 := by linarith
  have hUp1_pos : 0 < U + 1 := by linarith
  have hiff : ((U - W) / 2) * (1 / dp + 1 / dm) ≤ 2 * U - 1 ↔
      0 ≤ (2 * U - 1) * dp * dm - ((U - W) / 2) * (dp + dm) := by
    have hmul : ((U - W) / 2) * (1 / dp + 1 / dm) * (dp * dm) = ((U - W) / 2) * (dp + dm) := by
      field_simp [ne_of_gt hdp_pos, ne_of_gt hdm_pos]; ring
    constructor
    · intro h
      have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (mul_pos hdp_pos hdm_pos))
      rw [hmul] at h1; linarith
    · intro h
      have h1 : ((U - W) / 2) * (1 / dp + 1 / dm) * (dp * dm) ≤ (2 * U - 1) * (dp * dm) := by
        rw [hmul]; linarith
      exact le_of_mul_le_mul_right h1 (mul_pos hdp_pos hdm_pos)
  rw [hiff]
  set Np : ℝ := 30 * U ^ 2 - 52 * U * (W - 1) + 4 * (W ^ 3 - (W - 2) ^ 3)
  set Nm : ℝ := 30 * (U + 1) ^ 2 * (U - 1) ^ 2 + 26 * (W - 1) ^ 2 * (U + 1) * (U - 1) -
    16 * U * (W - 1) ^ 3
  set Dp : ℝ := 60 * U ^ 2
  set Dm : ℝ := 60 * (U + 1) ^ 2 * (U - 1) ^ 2
  have hDp_pos : 0 < Dp := by simp only [Dp]; positivity
  have hDm_pos : 0 < Dm := by simp only [Dm]; positivity
  have hdp_frac : dp = Np / Dp := by
    simp only [dp, Np, Dp, qPhi720_eq_formula_of_nonneg (by linarith : 0 ≤ W),
      qPhi720_eq_formula_of_nonneg (by linarith : 0 ≤ W - 2)]
    rw [eq_div_iff (by positivity : (60 * U ^ 2 : ℝ) ≠ 0)]
    field_simp [ne_of_gt hU_pos]; ring
  have hdm_frac : dm = Nm / Dm := by
    simp only [dm, Nm, Dm, qPhi720_eq_formula_of_nonneg (by linarith : 0 ≤ W - 1)]
    rw [eq_div_iff (by positivity : (60 * (U + 1) ^ 2 * (U - 1) ^ 2 : ℝ) ≠ 0)]
    field_simp [ne_of_gt hUp1_pos, ne_of_gt hUm1_pos]; ring
  rw [hdp_frac, hdm_frac]
  have hcomb : (2 * U - 1) * (Np / Dp) * (Nm / Dm) - ((U - W) / 2) * (Np / Dp + Nm / Dm) =
      ((2 * U - 1) * Np * Nm - ((U - W) / 2) * (Np * Dm + Nm * Dp)) / (Dp * Dm) := by
    have hDp_ne : Dp ≠ 0 := ne_of_gt hDp_pos
    have hDm_ne : Dm ≠ 0 := ne_of_gt hDm_pos
    rw [eq_div_iff (mul_ne_zero hDp_ne hDm_ne)]
    calc ((2 * U - 1) * (Np / Dp) * (Nm / Dm) - ((U - W) / 2) * (Np / Dp + Nm / Dm)) * (Dp * Dm)
        = (2 * U - 1) * ((Np / Dp) * Dp) * ((Nm / Dm) * Dm) -
          ((U - W) / 2) * (((Np / Dp) * Dp) * Dm + ((Nm / Dm) * Dm) * Dp) := by ring
      _ = (2 * U - 1) * Np * Nm - ((U - W) / 2) * (Np * Dm + Nm * Dp) := by
          rw [div_mul_cancel₀ _ hDp_ne, div_mul_cancel₀ _ hDm_ne]
  rw [hcomb]
  apply div_nonneg _ (le_of_lt (mul_pos hDp_pos hDm_pos))
  have hcore := region1_poly_core_nonneg ha hb
  dsimp only at hcore
  simpa only [Np, Nm, Dp, Dm, hU_eq, hW_eq] using hcore

/-- Seam `W = 1` (`Uz ≥ 3`) exact discrete Schur rate inequality! -/
private lemma qPhi720_seam1_schur {Uz : ℤ} (hU3 : 3 ≤ Uz) :
    let U : ℝ := (Uz : ℝ)
    let dp : ℝ := qPhi720 U 1 - qPhi720 U (-1)
    let dm : ℝ := qPhi720 (U + 1) 0 - qPhi720 (U - 1) 0
    ((U - 1) / 2) * (1 / dp + 1 / dm) ≤ 2 * U - 1 := by
  dsimp only
  set U : ℝ := (Uz : ℝ)
  set dp : ℝ := qPhi720 U 1 - qPhi720 U (-1)
  set dm : ℝ := qPhi720 (U + 1) 0 - qPhi720 (U - 1) 0
  have hU_ge3 : 3 ≤ U := by simp only [U]; exact_mod_cast hU3
  set a : ℝ := U - 3
  have ha : 0 ≤ a := by simp only [a]; linarith
  have hU_eq : U = a + 3 := by simp only [a]; ring
  have hU_pos : 0 < U := by linarith
  have hdp_pos : 0 < dp := by
    have h := qPhi720_dp_pos (Uz := Uz) (Wz := 1) (by omega)
    have hrew : qPhi720 U 1 - qPhi720 U (-1) = qPhi720 (Uz : ℝ) ((1 : ℤ) : ℝ) - qPhi720 (Uz : ℝ) (((1 : ℤ) : ℝ) - 2) := by
      simp only [U, Int.cast_one]; norm_num
    rw [show dp = qPhi720 U 1 - qPhi720 U (-1) from rfl, hrew]
    exact h
  have hdm_eq : dm = 1 / 2 := by
    simp only [dm, qPhi720_zero_eq]; ring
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
  have hdp_eq : dp = (U + 1) / 4 - (13 / 60 : ℝ) / U + (1 / 15 : ℝ) / U ^ 2 - (U - 1) / 4 := by
    simp only [dp]
    rw [qPhi720_eq_formula_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    have hm1 : qPhi720 U (-1) = (U + (-1)) / 4 := by unfold qPhi720; rw [if_pos (by norm_num)]
    rw [hm1]; ring
  rw [hdp_eq]
  have hid : (2 * U - 1) * ((U + 1) / 4 - (13 / 60 : ℝ) / U + (1 / 15 : ℝ) / U ^ 2 - (U - 1) / 4) * (1 / 2) -
      ((U - 1) / 2) * (((U + 1) / 4 - (13 / 60 : ℝ) / U + (1 / 15 : ℝ) / U ^ 2 - (U - 1) / 4) + 1 / 2) =
      (17 * a ^ 2 + 106 * a + 165) / (120 * U ^ 2) := by
    field_simp [ne_of_gt hU_pos]; rw [hU_eq]; ring
  rw [hid]; positivity

/-- Unified asymmetric Riccati-Schur rate condition for `qF720` and `qV` across ALL 3 regions
    (`W ≥ 2`, `W = 1`, and `W ≤ 0`), for EVERY `1 ≤ r ≤ t < T`, `M > 0`, `ε > 0`! -/
private lemma qF720_riccati_rate {T t r : Nat} {M ε : ℝ}
    (hT : 1 ≤ T) (_ht : t < T) (hr1 : 1 ≤ r) (_hr : r ≤ t) (hM_pos : 0 < M) (hε_pos : 0 < ε) :
    ((r : ℝ) / M) / (qF720 T M ε t r - qF720 T M ε (t + 1) (r + 1)) +
    ((r : ℝ) / M) / (qF720 T M ε t (r + 1) - qF720 T M ε (t + 1) r) ≤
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
  set dp : ℝ := qPhi720 U W - qPhi720 U (W - 2)
  set dm : ℝ := qPhi720 (U + 1) (W - 1) - qPhi720 (U - 1) (W - 1)
  have hdp_pos : 0 < dp := qPhi720_dp_pos (by omega : Wz ≤ Uz)
  have hdm_pos : 0 < dm := qPhi720_dm_pos (by omega : Wz ≤ Uz)
  have hdp_F : qF720 T M ε t r - qF720 T M ε (t + 1) (r + 1) = (1 + ε) * ((T : ℝ) ^ 2 / M) * dp := by
    unfold qF720
    have h1 : (T : ℝ) - ((t + 1 : Nat) : ℝ) + ((r + 1 : Nat) : ℝ) = U := by rw [← hU_cast]; push_cast; ring
    have h2 : (T : ℝ) - ((t + 1 : Nat) : ℝ) - ((r + 1 : Nat) : ℝ) = W - 2 := by rw [← hW_cast]; push_cast; ring
    rw [hU_cast, hW_cast, h1, h2]; simp only [dp]; ring
  have hdm_F : qF720 T M ε t (r + 1) - qF720 T M ε (t + 1) r = (1 + ε) * ((T : ℝ) ^ 2 / M) * dm := by
    unfold qF720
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
  -- Split into the 3 exact integer regions of `Wz = T - t - r`: `Wz ≤ 0`, `Wz = 1`, `Wz ≥ 2`!
  by_cases hW0 : Wz ≤ 0
  · -- Region 3 & Seam `W = 0`: `t + r ≥ T`, `dp = 1/2`, `dm = 1/2`, `qV(t, r) - qV(t+1, r) = 4*r / T^2`!
    have hWr : W ≤ 0 := by simp only [W]; exact_mod_cast hW0
    have hdp_half : dp = 1 / 2 := by
      simp only [dp]; unfold qPhi720; rw [if_pos hWr, if_pos (by linarith)]; ring
    have hdm_half : dm = 1 / 2 := by
      simp only [dm]; unfold qPhi720; rw [if_pos (by linarith), if_pos (by linarith)]; ring
    have hdv_eq : qV T t r - qV T (t + 1) r = 4 * (r : ℝ) / (T : ℝ) ^ 2 := by
      unfold qV
      by_cases hteq : t + r = T
      · rw [if_pos (by omega), if_neg (by omega)]
        have hTtr : (T : ℝ) = (t : ℝ) + (r : ℝ) := by exact_mod_cast hteq.symm
        rw [← sub_div, hTtr]; push_cast; ring
      · rw [if_neg (by omega), if_neg (by omega), ← sub_div]; push_cast; ring
    rw [hdp_half, hdm_half, hdv_eq]
    apply le_of_eq; ring
  · -- Both `(t, r)` and `(t + 1, r)` lie in Branch 1 (`t + 1 + r ≤ T`), so `qV diff = (2*U - 1) / T^2`!
    have hbr1 : t + r ≤ T := by omega
    have hbr2 : t + 1 + r ≤ T := by omega
    have hdv_eq : qV T t r - qV T (t + 1) r = (2 * U - 1) / (T : ℝ) ^ 2 := by
      unfold qV; rw [if_pos hbr1, if_pos hbr2, ← sub_div, ← hU_cast]; push_cast; ring
    rw [hdv_eq, div_le_div_iff_of_pos_right hT2_pos, hr_eq]
    by_cases hW1 : Wz = 1
    · have hWr : W = 1 := by simp only [W]; exact_mod_cast hW1
      have hU3 : 3 ≤ Uz := by omega
      have hseam := qPhi720_seam1_schur hU3
      have hdp_s : dp = qPhi720 U 1 - qPhi720 U (-1) := by simp only [dp, hWr]; norm_num
      have hdm_s : dm = qPhi720 (U + 1) 0 - qPhi720 (U - 1) 0 := by simp only [dm, hWr]; norm_num
      rw [hWr, hdp_s, hdm_s]; exact hseam
    · exact qPhi720_region1_schur (by omega) (by omega)

/-! ### Part 4: Local Helpers (`qV` Bounds & `f ≤ g` Uniform Bound) -/

private lemma qV_bounds_720 {T t r : Nat} (hT : 1 ≤ T) (ht : t ≤ T) (hr : r ≤ t) :
    0 ≤ qV T t r ∧ qV T t r ≤ 1 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT2_pos : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
  have htr : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr
  have htT : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  unfold qV
  split_ifs with hbr
  · exact ⟨by positivity, (div_le_one hT2_pos).mpr (by nlinarith)⟩
  · refine ⟨div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr_nn) (by linarith)) (le_of_lt hT2_pos), ?_⟩
    rw [div_le_one hT2_pos]
    have h1 : 4 * (r : ℝ) * ((T : ℝ) - (t : ℝ)) ≤ 4 * (t : ℝ) * ((T : ℝ) - (t : ℝ)) := by nlinarith
    have h2 : 4 * (t : ℝ) * ((T : ℝ) - (t : ℝ)) ≤ (T : ℝ) ^ 2 := by nlinarith [sq_nonneg ((T : ℝ) - 2 * (t : ℝ))]
    linarith

private lemma qV_terminal_720 {T r : Nat} : qV T T r = 0 := by
  unfold qV; split_ifs with hbr
  · have hr0 : r = 0 := by omega
    subst hr0; simp
  · simp

private lemma qV_lightcone_720 {T t r : Nat} (hT : 1 ≤ T) (ht : t < T) (hr1 : 1 ≤ r) (hr : r ≤ t) :
    qV T (t + 1) r ≤ qV T t (r - 1) ∧
    qV T (t + 1) (r - 1) ≤ qV T t r ∧
    qV T (t + 1) (r - 1) ≤ qV T t (r - 1) ∧
    qV T (t + 1) r ≤ qV T t r := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT2_pos : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
  have hrm1 : ((r - 1 : Nat) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hr_le_t : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr
  have ht1_le_T : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have hvert : ∀ s : Nat, s ≤ t → qV T (t + 1) s ≤ qV T t s := by
    intro s hs
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have hs_le_t : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hs
    unfold qV; split_ifs with h1 h2 h2
    · rw [div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
    · omega
    · have heq : (t : ℝ) + (s : ℝ) = (T : ℝ) := by exact_mod_cast (by omega : t + s = T)
      rw [div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
    · rw [div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
  have hmon_r : ∀ t' s : Nat, t' ≤ T → s < t' → qV T t' s ≤ qV T t' (s + 1) := by
    intro t' s ht' hs
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have ht'_le : (t' : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht'
    unfold qV; split_ifs with h1 h2 h2
    · rw [div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
    · have heq : (t' : ℝ) + (s : ℝ) = (T : ℝ) := by exact_mod_cast (by omega : t' + s = T)
      rw [div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
    · omega
    · rw [div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
  have h3 : qV T (t + 1) (r - 1) ≤ qV T t (r - 1) := hvert (r - 1) (by omega)
  have h4 : qV T (t + 1) r ≤ qV T t r := hvert r hr
  have h2 : qV T (t + 1) (r - 1) ≤ qV T t r := by
    have hstep := hmon_r t (r - 1) (by omega) (by omega)
    rw [show r - 1 + 1 = r by omega] at hstep
    exact le_trans h3 hstep
  have h1 : qV T (t + 1) r ≤ qV T t (r - 1) := by
    unfold qV; split_ifs with ha hb hb
    · rw [hrm1, div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
    · omega
    · rw [div_le_div_iff_of_pos_right hT2_pos, hrm1]; push_cast
      nlinarith [sq_nonneg ((T : ℝ) - ((t : ℝ) + 1) - (r : ℝ))]
    · have htr_gt : (T : ℝ) + 1 ≤ (t : ℝ) + (r : ℝ) := by exact_mod_cast (by omega : T + 1 ≤ t + r)
      rw [hrm1, div_le_div_iff_of_pos_right hT2_pos]; push_cast
      nlinarith only [htr_gt, hr_ge1, hr_le_t, ht1_le_T]
  exact ⟨h1, h2, h3, h4⟩

/-- Clean uniform bound `qF720 T M ε t (r + 1) ≤ qG T ε t r` whenever `(1 + ε) * (7 / 20) * T^3 / M ≤ 1`
    and `0 < ε ≤ 1 / 10` (for ALL `0 ≤ r ≤ t ≤ T`)! -/
private lemma qF720_le_qG {T t r : Nat} {M ε : ℝ}
    (hT : 1 ≤ T) (ht : t ≤ T) (hr : r ≤ t) (hM_pos : 0 < M)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10)
    (hB_le : (1 + ε) * ((7 / 20 : ℝ) * (T : ℝ) ^ 3 / M) ≤ 1) :
    qF720 T M ε t (r + 1) ≤ qG T ε t r := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have htT : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
  have h1e_pos : (0 : ℝ) < 1 + ε := by linarith
  have hvb := qV_bounds_720 hT ht hr
  have hden_pos : 0 < 1 - qV T t r / (1 + ε) := by
    have : qV T t r / (1 + ε) < 1 := (div_lt_one h1e_pos).mpr (by linarith)
    linarith
  -- Step 1: `qF720 T M ε t (r + 1) ≤ (10 / 7) * ((T - t) / T)`!
  set s : ℝ := ((T : ℝ) - (t : ℝ)) / (T : ℝ)
  have hs_nn : 0 ≤ s := div_nonneg (by linarith only [htT]) (le_of_lt hT_pos)
  have hs_le1 : s ≤ 1 := by
    simp only [s]; rw [div_le_one hT_pos]; linarith [Nat.cast_nonneg (α := ℝ) t]
  have hF_le : qF720 T M ε t (r + 1) ≤ (10 / 7 : ℝ) * s := by
    unfold qF720
    have hphi_le : qPhi720 ((T : ℝ) - (t : ℝ) + ((r + 1 : Nat) : ℝ))
        ((T : ℝ) - (t : ℝ) - ((r + 1 : Nat) : ℝ)) ≤ ((T : ℝ) - (t : ℝ)) / 2 := by
      have hb := qPhi720_bounds
        (U := (T : ℝ) - (t : ℝ) + ((r + 1 : Nat) : ℝ))
        (W := (T : ℝ) - (t : ℝ) - ((r + 1 : Nat) : ℝ))
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r])
        (by linarith only [htT])
      linarith [hb.2]
    have hcoeff_nn : 0 ≤ (1 + ε) * ((T : ℝ) ^ 2 / M) := by positivity
    calc (1 + ε) * ((T : ℝ) ^ 2 / M) *
          qPhi720 ((T : ℝ) - (t : ℝ) + ((r + 1 : Nat) : ℝ)) ((T : ℝ) - (t : ℝ) - ((r + 1 : Nat) : ℝ))
        ≤ (1 + ε) * ((T : ℝ) ^ 2 / M) * (((T : ℝ) - (t : ℝ)) / 2) :=
          mul_le_mul_of_nonneg_left hphi_le hcoeff_nn
      _ = ((1 + ε) * ((7 / 20 : ℝ) * (T : ℝ) ^ 3 / M)) * ((10 / 7 : ℝ) * s) := by
          simp only [s]; field_simp [ne_of_gt hT_pos, ne_of_gt hM_pos]; ring
      _ ≤ 1 * ((10 / 7 : ℝ) * s) := mul_le_mul_of_nonneg_right hB_le (by positivity)
      _ = (10 / 7 : ℝ) * s := one_mul _
  -- Step 2: `(10 / 7) * s ≤ qG T ε t r = 1 / (1 - qV T t r / (1 + ε))` in BOTH branches of `qV`!
  refine le_trans hF_le ?_
  unfold qG
  rw [le_div_iff₀ hden_pos]
  by_cases hbr : t + r ≤ T
  · -- Branch 1: `qV T t r = ((T - t + r) / T)^2 ≥ s^2`, and `1 + ε ≤ 11 / 10`!
    have hqV_ge : s ^ 2 ≤ qV T t r := by
      unfold qV; rw [if_pos hbr]
      simp only [s]; rw [div_pow, div_le_div_iff_of_pos_right (sq_pos_of_pos hT_pos)]
      have htT : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      nlinarith
    have hqV_div : (10 / 11 : ℝ) * s ^ 2 ≤ qV T t r / (1 + ε) := by
      rw [le_div_iff₀ h1e_pos]
      have h1 : (10 / 11 : ℝ) * s ^ 2 * (1 + ε) ≤ s ^ 2 := by nlinarith [sq_nonneg s]
      linarith
    have hcubic : (10 / 7 : ℝ) * s * (1 - (10 / 11 : ℝ) * s ^ 2) ≤ 1 := by
      have hid : 77 - 110 * s + 100 * s ^ 3 =
          100 * s * (s - 3 / 5) ^ 2 + 120 * (s - 3 / 5) ^ 2 + 2 * (1 - s) + 159 / 5 := by ring
      have hpos : 0 ≤ 77 - 110 * s + 100 * s ^ 3 := by
        rw [hid]
        have h1 : 0 ≤ 100 * s * (s - 3 / 5) ^ 2 := by positivity
        have h2 : 0 ≤ 120 * (s - 3 / 5) ^ 2 := by positivity
        have h3 : 0 ≤ 2 * (1 - s) := by linarith
        linarith
      linarith
    nlinarith only [hs_nn, hqV_div, hcubic]
  · -- Branch 2: `t + r > T`, and `r ≤ t` ⇒ `2 * t > T` ⇒ `s < 1 / 2` ⇒ `(10 / 7) * s ≤ 5 / 7 < 1`!
    have h2t : (T : ℝ) < 2 * (t : ℝ) := by exact_mod_cast (by omega : T < 2 * t)
    have hs_half : s ≤ 1 / 2 := by
      simp only [s]; rw [div_le_iff₀ hT_pos]; linarith
    have hden_le1 : 1 - qV T t r / (1 + ε) ≤ 1 := by
      have : 0 ≤ qV T t r / (1 + ε) := div_nonneg hvb.1 (le_of_lt h1e_pos)
      linarith
    nlinarith only [hs_nn, hs_half, hden_pos, hden_le1]

private lemma two_le_ctxSize_of_has2CollCtx_720 {X Y : Type*} [Fintype X] [DecidableEq X]
    {x : X} {d : CompCtx X Y x} (hc : has2CollCtx d) : 2 ≤ ctxSize d := by
  rcases hc with ⟨x₁, x₂, hne, y, h1, h2⟩
  unfold ctxSize
  have hsub : ({x₁, x₂} : Finset {z : X // z ≠ x}) ⊆
      Finset.univ.filter (fun z : {z : X // z ≠ x} => (d z).isSome) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hz with rfl | rfl
    · simp [h1]
    · simp [h2]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hcard
  exact hcard

private lemma const_slot_contraction_720 {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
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

/-! ### Part 5: Unconditional Compressed-Oracle & Standard Bitstring XOR-QROM `(7/20) T^3 / 2^n` Theorems -/

/-- **Unconditional `(7 / 20) * T^3 / |Y|` Compressed-Database Collision Probability Bound:**
    For EVERY finite alphabet `Y` (`[Nonempty Y]`), EVERY `T ≥ 1`, and EVERY balanced `±1` character
    family `χ` (with ZERO `+O(T^2)` term!). Pure standard axioms. -/
theorem unconditional_comp_7_20_curve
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
      (7 / 20 : ℝ) * (T : ℝ) ^ 3 / (Fintype.card Y : ℝ) := by
  classical
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  set B : ℝ := (7 / 20 : ℝ) * (T : ℝ) ^ 3 / M
  have hB_pos : 0 < B := by positivity
  by_cases hB1 : 1 ≤ B
  · -- Trivial regime `1 ≤ B`: `compCollisionProb ≤ 1 ≤ B`!
    have hle1 : compCollisionProb (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤ 1 := by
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
        exact const_slot_contraction_720 (χ c) (hχ_sq c) (hχ_bal c) (le_refl 1) (le_refl 1) (le_refl 1) (le_refl 1) u
      exact le_trans h1 (end_to_end_fixed_time_T_query_bound_supported χ U_init hU_init U hU v₀ hv₀
        (fun _ _ => (1 : ℝ)) T hconst_step)
    exact le_trans hle1 hB1
  · -- Main regime `B < 1`: automatically `2 * (T - 1) < Fintype.card Y`!
    push_neg at hB1
    have h2Tm1_lt : 2 * (T - 1) < Fintype.card Y := by
      have hreal : ((2 * (T - 1) : Nat) : ℝ) < M := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hT, Nat.cast_one]
        have hBM : (7 / 20 : ℝ) * (T : ℝ) ^ 3 < M := (div_lt_one hM_pos).mp hB1
        by_cases hT1 : T = 1
        · subst hT1; simp; exact hM_pos
        · by_cases hT2 : T = 2
          · subst hT2; norm_num at hBM ⊢; linarith
          · have hT3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 3 ≤ T)
            have hT2_ge : 9 ≤ (T : ℝ) ^ 2 := by nlinarith
            nlinarith
      simp only [M] at hreal
      exact_mod_cast hreal
    -- Prove `compCollisionProb ≤ B + δ` for EVERY `δ > 0` by taking `ε = min (1 / 10) (min (δ / B) ((1 - B) / (2 * B)))`!
    apply le_of_forall_pos_le_add
    intro δ hδ_pos
    set ε : ℝ := min (1 / 10 : ℝ) (min (δ / B) ((1 - B) / (2 * B)))
    have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (div_pos hδ_pos hB_pos) (div_pos (by linarith) (by positivity)))
    have hε_le10 : ε ≤ 1 / 10 := min_le_left _ _
    have h1e_pos : 0 < 1 + ε := by linarith
    have hB_le1 : (1 + ε) * B ≤ 1 := by
      have hε_b : ε ≤ (1 - B) / (2 * B) := le_trans (min_le_right _ _) (min_le_right _ _)
      have hmul : ε * (2 * B) ≤ 1 - B := (le_div_iff₀ (by positivity)).mp hε_b
      linarith
    have hinit_le_Bd : (1 + ε) * B ≤ B + δ := by
      have hε_d : ε ≤ δ / B := le_trans (min_le_right _ _) (min_le_left _ _)
      have hmul : ε * B ≤ δ := (le_div_iff₀ hB_pos).mp hε_d
      linarith
    -- Terminal domination: `if has2Coll D then 1 else 0 ≤ qW720 T M ε T D`!
    have hterm : ∀ D : X → Option Y,
        (letI : DecidablePred (has2Coll (X := X) (Y := Y)) := Classical.decPred _
         if has2Coll D then (1 : ℝ) else 0) ≤ qW720 T M ε T D := by
      intro D; unfold qW720
      split_ifs with hcoll hsz
      · unfold qG; rw [qV_terminal_720]; norm_num
      · exact le_refl 1
      · unfold qF720 qPhi720
        have hw_le : (T : ℝ) - (T : ℝ) - (dbSize D : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (dbSize D)]
        rw [if_pos hw_le]; ring_nf; exact le_refl 0
    have hmono_term : compCollisionProb (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
        globalExp (globalCompPot (qW720 T M ε T))
          (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) := by
      unfold compCollisionProb globalExp globalCompPot
      apply Finset.sum_le_sum; intro a _
      apply Finset.sum_le_sum; intro x _
      apply Finset.sum_le_sum; intro c _
      apply Finset.sum_le_sum; intro D _
      exact mul_le_mul_of_nonneg_right (hterm D) (sq_nonneg _)
    -- Local 1-query monotonicity on EVERY block `(x, c, d)` with `ctxSize d ≤ t < T`!
    have hstep_all : ∀ t < T, ∀ (x : X) (c : Y) (d : CompCtx X Y x), ctxSize d ≤ t →
        ∀ u : Y → ℝ,
          singleSlotPotReal (fun y => qW720 T M ε (t + 1) (patchOpt x (some y) d))
            (qW720 T M ε (t + 1) (patchOpt x none d)) (fun y => χ c y * u y) ≤
          singleSlotPotReal (fun y => qW720 T M ε t (patchOpt x (some y) d))
            (qW720 T M ε t (patchOpt x none d)) u := by
      intro t ht x c d hctx u
      set r : Nat := ctxSize d
      have hdb_none : dbSize (patchOpt x none d) = r := dbSize_patchOpt_none x d
      have hdb_some : ∀ y : Y, dbSize (patchOpt x (some y) d) = r + 1 := fun y => dbSize_patchOpt_some x y d
      have hG_mono : ∀ {t1 r1 t2 r2 : Nat}, t1 ≤ T → r1 ≤ t1 → t2 ≤ T → r2 ≤ t2 →
          qV T t2 r2 ≤ qV T t1 r1 → qG T ε t2 r2 ≤ qG T ε t1 r1 := by
        intro t1 r1 t2 r2 ht1 hr1 ht2 hr2 hle
        unfold qG
        have hb1 := qV_bounds_720 hT ht1 hr1
        have hden1 : 0 < 1 - qV T t1 r1 / (1 + ε) := by
          have : qV T t1 r1 / (1 + ε) < 1 := (div_lt_one h1e_pos).mpr (by linarith)
          linarith
        exact one_div_le_one_div_of_le hden1 (by
          have : qV T t2 r2 / (1 + ε) ≤ qV T t1 r1 / (1 + ε) := div_le_div_of_nonneg_right hle (le_of_lt h1e_pos)
          linarith)
      by_cases hcoll_ctx : has2CollCtx d
      · -- Case A: Context `d` already contains a collision (`2 ≤ r ≤ t`)!
        have hr2 : 2 ≤ r := two_le_ctxSize_of_has2CollCtx_720 hcoll_ctx
        have hb_eq : qW720 T M ε t (patchOpt x none d) = qG T ε t (r - 1) := by
          unfold qW720; rw [if_pos ((has2Coll_patchOpt_none x d).mpr hcoll_ctx), hdb_none, if_pos (by omega)]
        have hb'_eq : qW720 T M ε (t + 1) (patchOpt x none d) = qG T ε (t + 1) (r - 1) := by
          unfold qW720; rw [if_pos ((has2Coll_patchOpt_none x d).mpr hcoll_ctx), hdb_none, if_pos (by omega)]
        have hd_eq : (fun y => qW720 T M ε t (patchOpt x (some y) d)) = fun _ => qG T ε t r := by
          funext y; unfold qW720
          rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inl hcoll_ctx)), hdb_some y, if_pos (by omega), Nat.add_sub_cancel]
        have hd'_eq : (fun y => qW720 T M ε (t + 1) (patchOpt x (some y) d)) = fun _ => qG T ε (t + 1) r := by
          funext y; unfold qW720
          rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inl hcoll_ctx)), hdb_some y, if_pos (by omega), Nat.add_sub_cancel]
        rw [hb_eq, hb'_eq, hd_eq, hd'_eq]
        have hlc := qV_lightcone_720 hT ht (by omega : 1 ≤ r) hctx
        exact const_slot_contraction_720 (χ c) (hχ_sq c) (hχ_bal c)
          (hG_mono (by omega) (by omega) (by omega) (by omega) hlc.1)
          (hG_mono (by omega) (by omega) (by omega) (by omega) hlc.2.1)
          (hG_mono (by omega) (by omega) (by omega) (by omega) hlc.2.2.1)
          (hG_mono (by omega) (by omega) (by omega) (by omega) hlc.2.2.2) u
      · -- Case B: Collision-free context `d` (`¬has2CollCtx d`, `Aset.card ≤ r ≤ t`)!
        let Aset : Finset Y := ctxValues d
        have hA_le_r : Aset.card ≤ r := ctxValues_card_le d
        have hb_eq : qW720 T M ε t (patchOpt x none d) = qF720 T M ε t r := by
          unfold qW720; rw [if_neg (mt (has2Coll_patchOpt_none x d).mp hcoll_ctx), hdb_none]
        have hb'_eq : qW720 T M ε (t + 1) (patchOpt x none d) = qF720 T M ε (t + 1) r := by
          unfold qW720; rw [if_neg (mt (has2Coll_patchOpt_none x d).mp hcoll_ctx), hdb_none]
        have hd_eq : (fun y => qW720 T M ε t (patchOpt x (some y) d)) =
            fun y => if y ∈ Aset then qG T ε t r else qF720 T M ε t (r + 1) := by
          funext y; unfold qW720
          by_cases hy : y ∈ Aset
          · rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inr hy)), hdb_some y, if_pos (by omega), if_pos hy, Nat.add_sub_cancel]
          · have hnot : ¬ has2Coll (patchOpt x (some y) d) := by rw [has2Coll_patchOpt_some]; tauto
            rw [if_neg hnot, if_neg hy, hdb_some y]
        have hd'_eq : (fun y => qW720 T M ε (t + 1) (patchOpt x (some y) d)) =
            fun y => if y ∈ Aset then qG T ε (t + 1) r else qF720 T M ε (t + 1) (r + 1) := by
          funext y; unfold qW720
          by_cases hy : y ∈ Aset
          · rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inr hy)), hdb_some y, if_pos (by omega), if_pos hy, Nat.add_sub_cancel]
          · have hnot : ¬ has2Coll (patchOpt x (some y) d) := by rw [has2Coll_patchOpt_some]; tauto
            rw [if_neg hnot, if_neg hy, hdb_some y]
        rw [hb_eq, hb'_eq, hd_eq, hd'_eq]
        have hcoeff_pos : 0 < (1 + ε) * ((T : ℝ) ^ 2 / M) := by positivity
        -- Monotonicities `b' ≤ b`, `f' ≤ f`, `0 ≤ f`, `0 ≤ f'`, `0 < dp`, `0 < dm`:
        have hvb_mono : qF720 T M ε (t + 1) r ≤ qF720 T M ε t r := by
          unfold qF720; apply mul_le_mul_of_nonneg_left _ (le_of_lt hcoeff_pos)
          have h := qPhi720_vert_mono (Uz := (T : ℤ) - t + r) (Wz := (T : ℤ) - t - r) (by omega)
          convert h using 2 <;> (push_cast; ring)
        have hvf_mono : qF720 T M ε (t + 1) (r + 1) ≤ qF720 T M ε t (r + 1) := by
          unfold qF720; apply mul_le_mul_of_nonneg_left _ (le_of_lt hcoeff_pos)
          have h := qPhi720_vert_mono (Uz := (T : ℤ) - t + (r + 1)) (Wz := (T : ℤ) - t - (r + 1)) (by omega)
          convert h using 2 <;> (push_cast; ring)
        have hf_nn : 0 ≤ qF720 T M ε t (r + 1) := by
          unfold qF720
          have htT : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : t ≤ T)
          apply mul_nonneg (le_of_lt hcoeff_pos)
          exact (qPhi720_bounds (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]) (by linarith only [htT])).1
        have hf'_nn : 0 ≤ qF720 T M ε (t + 1) (r + 1) := by
          unfold qF720
          have ht1T : ((t + 1 : Nat) : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
          apply mul_nonneg (le_of_lt hcoeff_pos)
          exact (qPhi720_bounds (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]) (by linarith only [ht1T])).1
        have hdp_pos : 0 < qF720 T M ε t r - qF720 T M ε (t + 1) (r + 1) := by
          unfold qF720; rw [← mul_sub]; apply mul_pos hcoeff_pos
          have h := qPhi720_dp_pos (Uz := (T : ℤ) - t + r) (Wz := (T : ℤ) - t - r) (by omega)
          convert h using 2 <;> (push_cast; ring)
        have hdm_pos : 0 < qF720 T M ε t (r + 1) - qF720 T M ε (t + 1) r := by
          unfold qF720; rw [← mul_sub]; apply mul_pos hcoeff_pos
          have h := qPhi720_dm_pos (Uz := (T : ℤ) - t + r) (Wz := (T : ℤ) - t - r) (by omega)
          convert h using 2 <;> (push_cast; ring)
        have hvb := qV_bounds_720 hT (by omega : t ≤ T) hctx
        have hv1b := qV_bounds_720 hT (by omega : t + 1 ≤ T) (by omega : r ≤ t + 1)
        have hv1_nn : 0 ≤ qV T (t + 1) r / (1 + ε) := div_nonneg hv1b.1 (le_of_lt h1e_pos)
        have hv_lt1 : qV T t r / (1 + ε) < 1 := (div_lt_one h1e_pos).mpr (by linarith [hvb.2])
        have hv_mono : qV T (t + 1) r ≤ qV T t r := by
          by_cases hr0 : r = 0
          · rw [hr0]; unfold qV; rw [if_pos (by omega), if_pos (by omega)]
            rw [div_le_div_iff_of_pos_right (sq_pos_of_pos hT_pos)]
            have ht1_le : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
            push_cast; nlinarith only [ht1_le]
          · exact (qV_lightcone_720 hT ht (by omega) hctx).2.2.2
        have hv_div_mono : qV T (t + 1) r / (1 + ε) ≤ qV T t r / (1 + ε) :=
          div_le_div_of_nonneg_right hv_mono (le_of_lt h1e_pos)
        have hf_le_g : qF720 T M ε t (r + 1) ≤ qG T ε t r :=
          qF720_le_qG hT (by omega) hctx hM_pos hε_pos hε_le10 hB_le1
        have hf'_le_g' : qF720 T M ε (t + 1) (r + 1) ≤ qG T ε (t + 1) r :=
          qF720_le_qG hT (by omega) (by omega) hM_pos hε_pos hε_le10 hB_le1
        have hrate :
            ((Aset.card : ℝ) / M) / (qF720 T M ε t r - qF720 T M ε (t + 1) (r + 1)) +
            ((Aset.card : ℝ) / M) / (qF720 T M ε t (r + 1) - qF720 T M ε (t + 1) r) ≤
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
            exact le_trans hmono_A (qF720_riccati_rate hT ht (by omega) hctx hM_pos hε_pos)
        have hric := riccati_schur_step_asym hM_pos (Nat.cast_nonneg Aset.card) hf_nn hf'_nn
          hdp_pos hdm_pos hv1_nn hv_div_mono hv_lt1 hf_le_g hf'_le_g' hrate
        rcases hχ_bal c with htriv | hbal
        · have hcu : (fun y => χ c y * u y) = (fun y => 1 * u y) := by funext y; rw [htriv y]
          rw [hcu]
          exact singleSlotPotReal_c0_fixed Aset
            (qF720 T M ε t r) (qF720 T M ε t (r + 1)) (qG T ε t r)
            (qF720 T M ε (t + 1) r) (qF720 T M ε (t + 1) (r + 1)) (qG T ε (t + 1) r)
            hvb_mono hvf_mono hric.1 u
        · have h2A_lt : 2 * Aset.card < Fintype.card Y := by omega
          exact physical_one_query_fixed_of_rational_schur Aset (χ c) (hχ_sq c) hbal h2A_lt
            hvf_mono hric.1 hric.2.1 hric.2.2.1 hric.2.2.2 u
    have hind := end_to_end_fixed_time_T_query_bound_supported χ U_init hU_init U hU v₀ hv₀ (qW720 T M ε) T hstep_all
    have hinit_eq : qW720 T M ε 0 (fun _ : X => (none : Option Y)) = (1 + ε) * B := by
      have hno_coll : ¬ has2Coll (fun _ : X => (none : Option Y)) := by
        rintro ⟨_, _, _, _, h1, _⟩; simp at h1
      have hsz0 : dbSize (fun _ : X => (none : Option Y)) = 0 := by unfold dbSize; simp
      unfold qW720; rw [if_neg hno_coll, hsz0]
      unfold qF720; simp only [Nat.cast_zero, sub_zero, add_zero]
      rw [qPhi720_init hT_pos]; simp only [B]; ring
    rw [hinit_eq] at hind
    exact le_trans hmono_term (le_trans hind hinit_le_Bd)

/-- **HEADLINE UNCONDITIONAL `(7 / 20) * T^3 / 2^n` STANDARD BITSTRING XOR-QROM CURVE THEOREM:**
    For EVERY output bit length `n : Nat`, EVERY query count `T : Nat`, EVERY finite ancilla `A`,
    EVERY finite domain `X`, EVERY unitary algorithm `(U_init, U)`, EVERY normalized `v₀`, and
    EVERY deterministic output map `out : A → X × X`:
      `stdCollisionFindProb out (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T)`
      `  ≤ (√((7 / 20) * T^3 / 2^n) + √(12 / 2^n))^2`.
    Strictly beats Round 13's `3/8 = 0.375` (`7/20 = 0.350`, `-6.67%` tighter) with ZERO `+O(T^2)` term!
    Pure standard axioms (`[propext, Classical.choice, Quot.sound]`). -/
theorem unconditional_std_bitstring_xor_qrom_7_20_curve
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (n : Nat)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1)
    (T : Nat) (out : A → X × X) :
    stdCollisionFindProb out
        (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      (Real.sqrt ((7 / 20 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ)) +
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
    rw [Real.sq_sqrt hprob_nn] at hsq
    simpa using hsq
  · have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT0
    let Hmat := hadamardAlg (A := A) (X := X) n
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
    have hcomp_le : compCollisionProb ψ_ph ≤ (7 / 20 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) := by
      rw [hψ_eq, ← hcard]
      exact unconditional_comp_7_20_curve (bitstringXorChar n)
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
      rw [hnested, applyAlgUnitary_norm_sq Hmat hH_unit, ← hnested]
      exact hnorm_std
    have hread := stdCollisionFindProb_sqrt_le out ψ_ph hnorm_ph
    rw [hcard] at hread
    have hprob_eq : stdCollisionFindProb out ψ_std = stdCollisionFindProb out ψ_ph :=
      (stdCollisionFindProb_hadamardAlg_inv n out ψ_std).symm
    have hsqrt_le : Real.sqrt (stdCollisionFindProb out ψ_std) ≤
        Real.sqrt ((7 / 20 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ)) +
          Real.sqrt (12 / ((2 ^ n : Nat) : ℝ)) := by
      rw [hprob_eq]
      exact le_trans hread (add_le_add_right (Real.sqrt_le_sqrt hcomp_le) _)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt hprob_nn] at hsq

/-- **Sharpened Concrete 256-Bit Cryptographic-Security Corollary (`n = 256`, `T ≤ 2^64`):**
    Every `2^64`-query quantum algorithm in the 256-bit bitstring XOR-QROM finds a collision with
    probability at most `(352 / 1000) / 2^64` (strictly improving Round 13's `(380 / 1000) / 2^64`
    and Round 12's `(500 / 1000) / 2^64`). Pure standard axioms. -/
theorem concrete_256bit_qrom_2pow64_security_7_20
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (U_init : Matrix (AlgIdx A X (Fin 256 → Bool)) (AlgIdx A X (Fin 256 → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin 256 → Bool)) (AlgIdx A X (Fin 256 → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin 256 → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin 256 → Bool), ‖v₀ p‖ ^ 2 = 1)
    (T : Nat) (hT : T ≤ 2 ^ 64) (out : A → X × X) :
    stdCollisionFindProb out
        (execStdBitstringXorQROM 256 U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      (352 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := by
  have hmain := unconditional_std_bitstring_xor_qrom_7_20_curve 256 U_init hU_init U hU v₀ hv₀ T out
  have hTr : (T : ℝ) ≤ ((2 ^ 64 : Nat) : ℝ) := by exact_mod_cast hT
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have h256_pos : (0 : ℝ) < ((2 ^ 256 : Nat) : ℝ) := by positivity
  have hT3 : (T : ℝ) ^ 3 ≤ ((2 ^ 64 : Nat) : ℝ) ^ 3 := pow_le_pow_left₀ hT_nn hTr 3
  have hnum_le : (7 / 20 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ) ≤
      (350 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := by
    rw [div_le_div_iff₀ h256_pos (by positivity)]
    have h1 : (7 / 20 : ℝ) * (T : ℝ) ^ 3 ≤ (7 / 20 : ℝ) * ((2 ^ 64 : Nat) : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hT3 (by norm_num)
    have h2 : (7 / 20 : ℝ) * ((2 ^ 64 : Nat) : ℝ) ^ 3 * ((2 ^ 64 : Nat) : ℝ) ≤
        (350 / 1000 : ℝ) * ((2 ^ 256 : Nat) : ℝ) := by norm_num
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ((2 ^ 64 : Nat) : ℝ))
    linarith only [h3, h2]
  have hsq_a : Real.sqrt ((7 / 20 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ)) ≤
      Real.sqrt ((350 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) := Real.sqrt_le_sqrt hnum_le
  have hsq_b : Real.sqrt (12 / ((2 ^ 256 : Nat) : ℝ)) ≤ Real.sqrt ((1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) := by
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ h256_pos (by positivity)]; norm_num
  have hsum_sq : (Real.sqrt ((350 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) +
      Real.sqrt ((1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ))) ^ 2 ≤ (352 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := by
    have h1 : Real.sqrt ((350 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) ^ 2 = (350 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) :=
      Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt ((1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) ^ 2 = (1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) :=
      Real.sq_sqrt (by positivity)
    have h12 : Real.sqrt ((350 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) *
        Real.sqrt ((1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) ≤ (6 / 10000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      calc Real.sqrt (((350 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) * ((1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)))
          ≤ Real.sqrt (((6 / 10000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) ^ 2) := by
            apply Real.sqrt_le_sqrt; ring_nf; norm_num
        _ = (6 / 10000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := Real.sqrt_sq (by positivity)
    nlinarith
  have hsq_le : (Real.sqrt ((7 / 20 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ)) +
        Real.sqrt (12 / ((2 ^ 256 : Nat) : ℝ))) ^ 2 ≤
      (Real.sqrt ((350 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) +
        Real.sqrt ((1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (add_le_add hsq_a hsq_b) 2
  exact le_trans hmain (le_trans hsq_le hsum_sq)

end QROMExactConstants.ExactSevenTwentiethsCurveBound
