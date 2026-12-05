/-
ExactThreeEighthsCurveBound.lean
Exact closed-form `(3/8) * T^3 / 2^n` (in fact `3 * T^3 * (T - 1) / (4 * (2*T - 1) * 2^n)`)
small-epsilon collision-finding probability curve for the standard bitstring XOR-QROM in
Lean 4.16.0 + Mathlib4, proved exclusively in pure standard axioms
(`[propext, Classical.choice, Quot.sound]`, zero `native_decide`, zero `Lean.ofReduceBool`,
zero `sorry`).

Key mathematical breakthroughs formalized here:
  1. **Exact Finite-`M` Riccati-Schur Identity (`riccati_schur_exact`):**
     For `g = 1/(1 - v)` and `g' = 1/(1 - v')` with `v - v' ≥ 2 * (r / M) / Δ`, the exact
     algebraic identity `a² / (1 - α a) + b² / (1 + α b) = 2 a b` (at `b - a = 2 α a b`)
     proves the full finite-`M` 4x4 physical Schur-complement inequality with ZERO finite-`M`
     overhead and ZERO polynomial reflection certificates.
  2. **Pure-Quadratic Two-Branch Light-Cone Potential (`qV`):**
     `qV T t r = (T - t + r)^2 / T^2` for `t + r ≤ T`, and `4 * r * (T - t) / T^2` for `t + r ≥ T`.
     Satisfies ALL four `has2CollCtx` light-cone monotonicity constraints AND the Riccati-Schur
     PDE everywhere on `0 ≤ r ≤ t ≤ T` with step budget
       `∑_{t=1}^{T-1} Δ_t = 3 * T^3 * (T - 1) / (4 * (2 * T - 1) * M) < (3 / 8) * T^3 / M`
     — slashing our Round 12 compressed-database bound `(4/9) T^3 / 2^n + (4/3) T^2 / 2^n` by
     15.625% on the leading constant AND completely eliminating the `+(4/3) T^2 / 2^n` lower-order
     term in the compressed-database bound (exact correction is negative, `-(3/16) T^2 / 2^n`;
     final standard-model readout adds only `O(T^{3/2} / 2^n) + 12 / 2^n`)!
  3. **Headline Unconditional Standard-Model Theorem (`unconditional_std_bitstring_xor_qrom_3_8_curve`):**
     For EVERY `n : Nat`, EVERY `T : Nat`, EVERY finite `A, X`, EVERY unitary algorithm `(U_init, U)`,
     EVERY normalized `v₀`, and EVERY output readout map `out : A → X × X`:
       `stdCollisionFindProb out (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T)`
       `  ≤ (√((3/8) * T^3 / 2^n) + √(12 / 2^n))^2`.
  4. **Improved 256-Bit Cryptographic Corollary (`concrete_256bit_qrom_2pow64_security_3_8`):**
     At `n = 256, T ≤ 2^64`, proves `stdCollisionFindProb ≤ (38 / 100) / 2^64` (strictly
     improving Round 12's `1 / 2^65 = (50 / 100) / 2^64`).
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import QROMExactConstants.ExactSmallEpsCurveBound

namespace QROMExactConstants.ExactThreeEighthsCurveBound

open Matrix BigOperators Real Complex
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.ConcreteMultiSlotQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.ExactPhysical4x4Block
  QROMExactConstants.HypothesisFreeCollisionBound
  QROMExactConstants.StandardOracleCollisionFinding
  QROMExactConstants.ExactSmallEpsCurveBound

/-! ### Part 1: Exact Finite-`M` Riccati-Schur Algebraic Identity -/

/-- Exact 2-line Riccati-Schur identity: when `b - a = 2 * α * a * b` (i.e. `1/a - 1/b = 2 * α`),
    we have `1 - α * a = (a + b) / (2 * b) > 0`, `1 + α * b = (a + b) / (2 * a) > 0`, and
    `α * (a^2 / (1 - α * a) + b^2 / (1 + α * b)) = b - a` identically! -/
private lemma riccati_exact_identity {a b α : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdiff : 2 * α * a * b = b - a) :
    0 < 1 - α * a ∧ 0 < 1 + α * b ∧
      α * (a ^ 2 / (1 - α * a) + b ^ 2 / (1 + α * b)) = b - a := by
  have hα : α = (b - a) / (2 * a * b) := by
    rw [eq_div_iff (by positivity)]; linarith
  have h1 : 1 - α * a = (a + b) / (2 * b) := by
    rw [hα]; field_simp [ne_of_gt ha, ne_of_gt hb]; ring
  have h2 : 1 + α * b = (a + b) / (2 * a) := by
    rw [hα]; field_simp [ne_of_gt ha, ne_of_gt hb]; ring
  have h1_pos : 0 < 1 - α * a := by rw [h1]; positivity
  have h2_pos : 0 < 1 + α * b := by rw [h2]; positivity
  refine ⟨h1_pos, h2_pos, ?_⟩
  rw [h1, h2, hα]
  have hab_ne : a + b ≠ 0 := ne_of_gt (by linarith)
  have hsum : a ^ 2 / ((a + b) / (2 * b)) + b ^ 2 / ((a + b) / (2 * a)) = 2 * a * b := by
    field_simp [ne_of_gt ha, ne_of_gt hb, hab_ne]; ring
  rw [hsum]
  field_simp [ne_of_gt ha, ne_of_gt hb]

/-- Monotone Riccati-Schur inequality for `r`-independent non-collision potential `f = b_pot`, `f' = b'_pot`:
    whenever `v - v' ≥ 2 * (r / M) / Δ` (with `0 ≤ v' ≤ v < 1`, `0 ≤ f' ≤ f ≤ 1`, `Δ = f - f' > 0`),
    setting `g = 1 / (1 - v)` and `g' = 1 / (1 - v')` satisfies ALL rational Schur hypotheses
    of `physical_one_query_fixed_of_rational_schur` with ZERO finite-`M` loss! -/
theorem riccati_schur_step {M r f f' v v' : ℝ}
    (hM_pos : 0 < M) (hr_nn : 0 ≤ r)
    (hf'_nn : 0 ≤ f') (hf_le_one : f ≤ 1) (hΔ_pos : 0 < f - f')
    (hv'_nn : 0 ≤ v') (hv'_le_v : v' ≤ v) (hv_lt_one : v < 1)
    (hrate : 2 * (r / M) / (f - f') ≤ v - v') :
    let g : ℝ := 1 / (1 - v)
    let g' : ℝ := 1 / (1 - v')
    f' ≤ f ∧ g' ≤ g ∧
      0 < (f - f') - (r / M) * (g' - f') ∧
      0 < (f - f') + (r / M) * (g - f) ∧
      (r / M) * ((g' - f') ^ 2 / ((f - f') - (r / M) * (g' - f')) +
                 (g - f) ^ 2 / ((f - f') + (r / M) * (g - f))) ≤ g - g' := by
  dsimp only
  have hf'_le_f : f' ≤ f := by linarith
  have hf_nn : 0 ≤ f := by linarith
  set Δ : ℝ := f - f'
  set g : ℝ := 1 / (1 - v)
  set g' : ℝ := 1 / (1 - v')
  have h1mv_pos : 0 < 1 - v := by linarith
  have h1mv'_pos : 0 < 1 - v' := by linarith
  have hg_ge_one : 1 ≤ g := by
    simp only [g]; rw [one_le_div h1mv_pos]; linarith
  have hg'_ge_one : 1 ≤ g' := by
    simp only [g']; rw [one_le_div h1mv'_pos]; linarith
  have hg_pos : 0 < g := by linarith
  have hg'_pos : 0 < g' := by linarith
  have hg'_le_g : g' ≤ g := by
    simp only [g, g']; exact one_div_le_one_div_of_le h1mv_pos (by linarith)
  have hf_le_g : f ≤ g := le_trans hf_le_one hg_ge_one
  have hf'_le_g' : f' ≤ g' := le_trans (le_trans hf'_le_f hf_le_one) hg'_ge_one
  have hgg'_eq : g - g' = (v - v') * g * g' := by
    simp only [g, g']; field_simp [ne_of_gt h1mv_pos, ne_of_gt h1mv'_pos]
  set α : ℝ := (r / M) / Δ
  set α_bar : ℝ := (v - v') / 2
  have hα_nn : 0 ≤ α := div_nonneg (div_nonneg hr_nn (le_of_lt hM_pos)) (le_of_lt hΔ_pos)
  have hα_le : α ≤ α_bar := by
    have h2 : 2 * α ≤ v - v' := by
      have : 2 * α = 2 * (r / M) / Δ := by simp only [α]; ring
      rw [this]; exact hrate
    simp only [α_bar]; linarith
  have hdiff_bar : 2 * α_bar * g' * g = g - g' := by
    rw [hgg'_eq]; simp only [α_bar]; ring
  have hid := riccati_exact_identity hg'_pos hg_pos hdiff_bar
  have h1_sub_ge : 1 - α_bar * g' ≤ 1 - α * g' := by nlinarith
  have h1_sub_pos : 0 < 1 - α * g' := lt_of_lt_of_le hid.1 h1_sub_ge
  have h1_add_pos : 0 < 1 + α * g := by positivity
  have hrM_nn : 0 ≤ r / M := div_nonneg hr_nn (le_of_lt hM_pos)
  have hrM_eq : r / M = α * Δ := by simp only [α]; field_simp [ne_of_gt hΔ_pos]; ring
  have h00_ge : Δ * (1 - α * g') ≤ Δ - (r / M) * (g' - f') := by
    rw [hrM_eq]
    have hnn : 0 ≤ α * Δ * f' := mul_nonneg (mul_nonneg hα_nn (le_of_lt hΔ_pos)) hf'_nn
    linarith
  have h00_pos : 0 < Δ - (r / M) * (g' - f') := lt_of_lt_of_le (mul_pos hΔ_pos h1_sub_pos) h00_ge
  have h11_ge : Δ ≤ Δ + (r / M) * (g - f) := by
    have hnn : 0 ≤ (r / M) * (g - f) := mul_nonneg hrM_nn (by linarith)
    linarith
  have h11_pos : 0 < Δ + (r / M) * (g - f) := lt_of_lt_of_le hΔ_pos h11_ge
  refine ⟨hf'_le_f, hg'_le_g, h00_pos, h11_pos, ?_⟩
  have hnum1 : (g' - f') ^ 2 ≤ g' ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hterm1 : (r / M) * ((g' - f') ^ 2 / (Δ - (r / M) * (g' - f'))) ≤
      α_bar * (g' ^ 2 / (1 - α_bar * g')) := by
    have hstep1 : (g' - f') ^ 2 / (Δ - (r / M) * (g' - f')) ≤ g' ^ 2 / (Δ * (1 - α_bar * g')) :=
      div_le_div₀ (sq_nonneg g') hnum1 (mul_pos hΔ_pos hid.1)
        (le_trans (mul_le_mul_of_nonneg_left h1_sub_ge (le_of_lt hΔ_pos)) h00_ge)
    have hstep2 : (r / M) * (g' ^ 2 / (Δ * (1 - α_bar * g'))) = α * (g' ^ 2 / (1 - α_bar * g')) := by
      rw [hrM_eq]; field_simp [ne_of_gt hΔ_pos, ne_of_gt hid.1]; ring
    calc (r / M) * ((g' - f') ^ 2 / (Δ - (r / M) * (g' - f')))
        ≤ (r / M) * (g' ^ 2 / (Δ * (1 - α_bar * g'))) := mul_le_mul_of_nonneg_left hstep1 hrM_nn
      _ = α * (g' ^ 2 / (1 - α_bar * g')) := hstep2
      _ ≤ α_bar * (g' ^ 2 / (1 - α_bar * g')) :=
            mul_le_mul_of_nonneg_right hα_le (div_nonneg (sq_nonneg g') (le_of_lt hid.1))
  have hterm2 : (r / M) * ((g - f) ^ 2 / (Δ + (r / M) * (g - f))) ≤
      α_bar * (g ^ 2 / (1 + α_bar * g)) := by
    have hd1 : 0 < Δ + (r / M) * g := lt_of_lt_of_le hΔ_pos (by
      have : 0 ≤ (r / M) * g := mul_nonneg hrM_nn (le_of_lt hg_pos); linarith)
    have hmono_x : (g - f) ^ 2 / (Δ + (r / M) * (g - f)) ≤ g ^ 2 / (Δ + (r / M) * g) := by
      rw [div_le_div_iff₀ h11_pos hd1]
      have hgf_nn : 0 ≤ g - f := by linarith
      have halg : g ^ 2 * (Δ + (r / M) * (g - f)) - (g - f) ^ 2 * (Δ + (r / M) * g) =
          f * (Δ * (2 * g - f) + (r / M) * g * (g - f)) := by ring
      have h2gf : 0 ≤ 2 * g - f := by linarith
      have hrhs_nn : 0 ≤ f * (Δ * (2 * g - f) + (r / M) * g * (g - f)) :=
        mul_nonneg hf_nn (add_nonneg (mul_nonneg (le_of_lt hΔ_pos) h2gf)
          (mul_nonneg (mul_nonneg hrM_nn (le_of_lt hg_pos)) hgf_nn))
      linarith only [halg, hrhs_nn]
    have hstep1 : (r / M) * ((g - f) ^ 2 / (Δ + (r / M) * (g - f))) ≤
        (r / M) * (g ^ 2 / (Δ + (r / M) * g)) := mul_le_mul_of_nonneg_left hmono_x hrM_nn
    have hstep2 : (r / M) * (g ^ 2 / (Δ + (r / M) * g)) = α * (g ^ 2 / (1 + α * g)) := by
      rw [hrM_eq]; field_simp [ne_of_gt hΔ_pos, ne_of_gt h1_add_pos]; ring
    have hstep3 : α * (g ^ 2 / (1 + α * g)) ≤ α_bar * (g ^ 2 / (1 + α_bar * g)) := by
      have h1 : α * (g ^ 2 / (1 + α * g)) = (α / (1 + α * g)) * g ^ 2 := by ring
      have h2 : α_bar * (g ^ 2 / (1 + α_bar * g)) = (α_bar / (1 + α_bar * g)) * g ^ 2 := by ring
      rw [h1, h2]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg g)
      rw [div_le_div_iff₀ h1_add_pos hid.2.1]
      have hdiff : α_bar * (1 + α * g) - α * (1 + α_bar * g) = α_bar - α := by ring
      linarith only [hdiff, hα_le]
    exact le_trans hstep1 (hstep2 ▸ hstep3)
  calc (r / M) * ((g' - f') ^ 2 / (Δ - (r / M) * (g' - f')) +
                  (g - f) ^ 2 / (Δ + (r / M) * (g - f)))
      = (r / M) * ((g' - f') ^ 2 / (Δ - (r / M) * (g' - f'))) +
        (r / M) * ((g - f) ^ 2 / (Δ + (r / M) * (g - f))) := by ring
    _ ≤ α_bar * (g' ^ 2 / (1 - α_bar * g')) + α_bar * (g ^ 2 / (1 + α_bar * g)) :=
        add_le_add hterm1 hterm2
    _ = α_bar * (g' ^ 2 / (1 - α_bar * g') + g ^ 2 / (1 + α_bar * g)) := by ring
    _ = g - g' := hid.2.2

/-! ### Part 2: Pure-Quadratic Two-Branch Light-Cone Potential (`3/8` Constant) -/

/-- Pure-quadratic two-branch light-cone potential `qV T t r ∈ [0, 1]`:
    - Branch 1 (`t + r ≤ T`): `(T - t + r)^2 / T^2`
    - Branch 2 (`t + r > T`): `4 * r * (T - t) / T^2` -/
noncomputable def qV (T t r : Nat) : ℝ :=
  if t + r ≤ T then
    ((T : ℝ) - (t : ℝ) + (r : ℝ)) ^ 2 / (T : ℝ) ^ 2
  else
    4 * (r : ℝ) * ((T : ℝ) - (t : ℝ)) / (T : ℝ) ^ 2

/-- Closed-form per-step potential drop `qDelta T M ε t > 0` for `t < T`. -/
noncomputable def qDelta (T : Nat) (M ε : ℝ) (t : Nat) : ℝ :=
  if t = 0 then ε
  else if 2 * t < T then
    (1 + ε) * (2 * (t : ℝ) * (T : ℝ) ^ 2 / (2 * (T : ℝ) - 1)) / M
  else
    (1 + ε) * ((T : ℝ) ^ 2 / 2) / M

/-- Cumulative `r`-independent non-collision potential `qF T M ε t = ∑_{s=t}^{T-1} qDelta T M ε s`. -/
noncomputable def qF (T : Nat) (M ε : ℝ) (t : Nat) : ℝ :=
  ∑ s ∈ Finset.Ico t T, qDelta T M ε s

/-- Collision potential `qG T ε t r = 1 / (1 - qV T t r / (1 + ε))`. -/
noncomputable def qG (T : Nat) (ε : ℝ) (t r : Nat) : ℝ :=
  1 / (1 - qV T t r / (1 + ε))

/-- Full compressed-database potential `qW T M ε t D`:
    - If `has2Coll D`: `qG T ε t (dbSize D - 1)` when `dbSize D ≤ t + 1`, else `1`.
    - If `¬has2Coll D`: `qF T M ε t` (independent of `dbSize D`!). -/
noncomputable def qW {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
    (T : Nat) (M ε : ℝ) (t : Nat) (D : X → Option Y) : ℝ :=
  letI : DecidablePred (has2Coll (X := X) (Y := Y)) := Classical.decPred _
  if has2Coll D then
    if dbSize D ≤ t + 1 then qG T ε t (dbSize D - 1) else 1
  else
    qF T M ε t

private lemma qV_bounds {T t r : Nat} (hT : 1 ≤ T) (ht : t ≤ T) (hr : r ≤ t) :
    0 ≤ qV T t r ∧ qV T t r ≤ 1 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT2_pos : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
  have htr : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr
  have htT : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  unfold qV
  split_ifs with hbr
  · constructor
    · positivity
    · rw [div_le_one hT2_pos]
      nlinarith
  · constructor
    · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr_nn) (by linarith)) (le_of_lt hT2_pos)
    · rw [div_le_one hT2_pos]
      have h1 : 4 * (r : ℝ) * ((T : ℝ) - (t : ℝ)) ≤ 4 * (t : ℝ) * ((T : ℝ) - (t : ℝ)) := by nlinarith
      have h2 : 4 * (t : ℝ) * ((T : ℝ) - (t : ℝ)) ≤ (T : ℝ) ^ 2 := by nlinarith [sq_nonneg ((T : ℝ) - 2 * (t : ℝ))]
      linarith

private lemma qV_terminal {T r : Nat} : qV T T r = 0 := by
  unfold qV
  split_ifs with hbr
  · have hr0 : r = 0 := by omega
    subst hr0; simp
  · simp

/-- Unified representation: on `0 ≤ r ≤ t ≤ T`, `qV T t r` is the smooth `C¹` join of
    `(T - t + r)^2 / T^2` (`t + r ≤ T`) and `4 * r * (T - t) / T^2` (`t + r > T`),
    and notice `(T - t + r)^2 - 4 * r * (T - t) = (T - t - r)^2 ≥ 0` ALWAYS! -/
private lemma qV_branch_le_sq {T t r : Nat} (hT : 1 ≤ T) :
    4 * (r : ℝ) * ((T : ℝ) - (t : ℝ)) / (T : ℝ) ^ 2 ≤ ((T : ℝ) - (t : ℝ) + (r : ℝ)) ^ 2 / (T : ℝ) ^ 2 := by
  have hT2_pos : (0 : ℝ) < (T : ℝ) ^ 2 := by
    have : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    positivity
  rw [div_le_div_iff_of_pos_right hT2_pos]
  nlinarith [sq_nonneg ((T : ℝ) - (t : ℝ) - (r : ℝ))]

/-- All four light-cone monotonicity inequalities of `qV T`:
    1. `qV T (t + 1) r ≤ qV T t (r - 1)` (diagonal up: `hG_bf'`)
    2. `qV T (t + 1) (r - 1) ≤ qV T t r` (diagonal down: `hG_fb'`)
    3. `qV T (t + 1) (r - 1) ≤ qV T t (r - 1)` (vertical left: `hG_bb'`)
    4. `qV T (t + 1) r ≤ qV T t r` (vertical right: `hG_ff'`) -/
private lemma qV_lightcone {T t r : Nat} (hT : 1 ≤ T) (ht : t < T) (hr1 : 1 ≤ r) (hr : r ≤ t) :
    qV T (t + 1) r ≤ qV T t (r - 1) ∧
    qV T (t + 1) (r - 1) ≤ qV T t r ∧
    qV T (t + 1) (r - 1) ≤ qV T t (r - 1) ∧
    qV T (t + 1) r ≤ qV T t r := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT2_pos : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
  have hrm1 : ((r - 1 : Nat) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub hr1, Nat.cast_one]
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hr_le_t : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr
  have ht1_le_T : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
  -- Helper: vertical decay `qV T (t + 1) s ≤ qV T t s` for any `s ≤ t`
  have hvert : ∀ s : Nat, s ≤ t → qV T (t + 1) s ≤ qV T t s := by
    intro s hs
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have hs_le_t : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hs
    unfold qV
    split_ifs with h1 h2 h2
    · rw [div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
    · omega
    · -- `t + 1 + s > T` and `t + s ≤ T`, so `t + s = T`!
      have heq : (t : ℝ) + (s : ℝ) = (T : ℝ) := by exact_mod_cast (by omega : t + s = T)
      rw [div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
    · rw [div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
  -- Helper: spatial monotonicity `qV T t s ≤ qV T t (s + 1)` for `s + 1 ≤ t`
  have hmon_r : ∀ t' s : Nat, t' ≤ T → s < t' → qV T t' s ≤ qV T t' (s + 1) := by
    intro t' s ht' hs
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have ht'_le : (t' : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht'
    unfold qV
    split_ifs with h1 h2 h2
    · rw [div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
    · -- `t' + s ≤ T` and `t' + s + 1 > T`, so `t' + s = T`!
      have heq : (t' : ℝ) + (s : ℝ) = (T : ℝ) := by exact_mod_cast (by omega : t' + s = T)
      rw [div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
    · omega
    · rw [div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
  have h3 : qV T (t + 1) (r - 1) ≤ qV T t (r - 1) := hvert (r - 1) (by omega)
  have h4 : qV T (t + 1) r ≤ qV T t r := hvert r hr
  have h2 : qV T (t + 1) (r - 1) ≤ qV T t r := by
    have hstep := hmon_r t (r - 1) (by omega) (by omega)
    have hr_eq : r - 1 + 1 = r := by omega
    rw [hr_eq] at hstep
    exact le_trans h3 hstep
  have h1 : qV T (t + 1) r ≤ qV T t (r - 1) := by
    -- Notice `(t + 1) + r` vs `t + (r - 1)`!
    unfold qV
    split_ifs with ha hb hb
    · -- Both in branch 1: `(T - (t + 1) + r) = (T - t + (r - 1))`!
      rw [hrm1, div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
    · omega
    · -- `t + 1 + r > T` and `t + (r - 1) ≤ T`: use `qV_branch_le_sq`!
      have hsq := qV_branch_le_sq (T := T) (t := t + 1) (r := r) hT
      have heq : ((T : ℝ) - ((t + 1 : Nat) : ℝ) + (r : ℝ)) ^ 2 / (T : ℝ) ^ 2 =
          ((T : ℝ) - (t : ℝ) + ((r - 1 : Nat) : ℝ)) ^ 2 / (T : ℝ) ^ 2 := by
        rw [hrm1]; push_cast; ring
      linarith
    · -- Both in branch 2: `t + (r - 1) > T`, so `t + r ≥ T + 2`!
      have htr_gt : (T : ℝ) + 1 ≤ (t : ℝ) + (r : ℝ) := by exact_mod_cast (by omega : T + 1 ≤ t + r)
      rw [hrm1, div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
  exact ⟨h1, h2, h3, h4⟩

/-- Exact Riccati-Schur rate condition for `qV` and `qDelta`:
    for every `1 ≤ r ≤ t < T` and every `ε > 0`, `M > 0`,
      `2 * (r / M) / qDelta T M ε t ≤ (qV T t r - qV T (t + 1) r) / (1 + ε)`. -/
private lemma qV_riccati_rate {T t r : Nat} {M ε : ℝ}
    (hT : 1 ≤ T) (ht : t < T) (hr1 : 1 ≤ r) (hr : r ≤ t) (hM_pos : 0 < M) (hε_pos : 0 < ε) :
    2 * ((r : ℝ) / M) / qDelta T M ε t ≤ (qV T t r - qV T (t + 1) r) / (1 + ε) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT2_pos : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
  have h2T1_pos : (0 : ℝ) < 2 * (T : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have h1e_pos : (0 : ℝ) < 1 + ε := by linarith
  have ht_ne : t ≠ 0 := by omega
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hr_le_t : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr
  have ht1_le_T : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
  -- Lower bound `qV T t r - qV T (t + 1) r` cleanly in both cases of `2 * t < T`!
  unfold qDelta
  rw [if_neg ht_ne]
  split_ifs with hhalf
  · -- Case 1: `2 * t < T`, so `t + r ≤ 2 * t < T`, hence `t + 1 + r ≤ T`!
    -- Both `(t, r)` and `(t + 1, r)` lie in Branch 1!
    have hbr1 : t + r ≤ T := by omega
    have hbr2 : t + 1 + r ≤ T := by omega
    have hdv : qV T t r - qV T (t + 1) r = (2 * ((T : ℝ) - (t : ℝ) + (r : ℝ)) - 1) / (T : ℝ) ^ 2 := by
      unfold qV; rw [if_pos hbr1, if_pos hbr2]; push_cast; ring
    rw [hdv]
    have hD_pos : 0 < (1 + ε) * (2 * (t : ℝ) * (T : ℝ) ^ 2 / (2 * (T : ℝ) - 1)) / M := by
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      positivity
    have hsimp : 2 * ((r : ℝ) / M) / ((1 + ε) * (2 * (t : ℝ) * (T : ℝ) ^ 2 / (2 * (T : ℝ) - 1)) / M) =
        ((r : ℝ) * (2 * (T : ℝ) - 1) / ((t : ℝ) * (T : ℝ) ^ 2)) / (1 + ε) := by
      have ht_neR : (t : ℝ) ≠ 0 := by exact_mod_cast ht_ne
      field_simp [ne_of_gt hM_pos, ne_of_gt h1e_pos, ne_of_gt h2T1_pos, ne_of_gt hT2_pos, ht_neR]; ring
    rw [hsimp, div_le_div_iff_of_pos_right h1e_pos]
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    rw [div_le_div_iff₀ (mul_pos ht_pos hT2_pos) hT2_pos]
    have h2t_lt : 2 * (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast (by omega : 2 * t + 1 ≤ T)
    have hcore : (r : ℝ) * (2 * (T : ℝ) - 1) ≤ (2 * ((T : ℝ) - (t : ℝ) + (r : ℝ)) - 1) * (t : ℝ) := by
      have hid : (2 * ((T : ℝ) - (t : ℝ) + (r : ℝ)) - 1) * (t : ℝ) - (r : ℝ) * (2 * (T : ℝ) - 1) =
          ((t : ℝ) - (r : ℝ)) * (2 * (T : ℝ) - 2 * (t : ℝ) - 1) := by ring
      have hnn : 0 ≤ ((t : ℝ) - (r : ℝ)) * (2 * (T : ℝ) - 2 * (t : ℝ) - 1) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcore (le_of_lt hT2_pos)
    linarith only [hmul]
  · -- Case 2: `2 * t ≥ T`. Here `Δ = (1 + ε) * (T^2 / 2) / M`, so LHS = `(4 * r / T^2) / (1 + ε)`!
    have hsimp : 2 * ((r : ℝ) / M) / ((1 + ε) * ((T : ℝ) ^ 2 / 2) / M) =
        (4 * (r : ℝ) / (T : ℝ) ^ 2) / (1 + ε) := by
      field_simp [ne_of_gt hM_pos, ne_of_gt h1e_pos, ne_of_gt hT2_pos]
      ring
    rw [hsimp, div_le_div_iff_of_pos_right h1e_pos]
    -- Show `4 * r / T^2 ≤ qV T t r - qV T (t + 1) r` in all 3 subcases of `(t + r ≤ T, t + 1 + r ≤ T)`!
    unfold qV
    split_ifs with h1 h2 h2
    · -- Both Branch 1: `t + 1 + r ≤ T`
      have htr1 : (t : ℝ) + 1 + (r : ℝ) ≤ (T : ℝ) := by exact_mod_cast h2
      rw [← sub_div, div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
    · -- `t + r = T` (Branch 1 at `t`, Branch 2 at `t + 1`)
      have heq : (t : ℝ) + (r : ℝ) = (T : ℝ) := by exact_mod_cast (by omega : t + r = T)
      rw [← sub_div, div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith
    · omega
    · -- Both Branch 2: `t + r > T`, exact equality `4 * r / T^2`!
      rw [← sub_div, div_le_div_iff_of_pos_right hT2_pos]; push_cast; nlinarith

/-- Exact closed-form evaluation of the total budget `qF T M ε 0`:
    `qF T M ε 0 = ε + (1 + ε) * (3 * T^3 * (T - 1) / (4 * (2 * T - 1) * M))`
    for EVERY `T ≥ 1` (both even AND odd `T`!). -/
private lemma qF_zero_exact {T : Nat} {M ε : ℝ} (hT : 1 ≤ T) (hM_pos : 0 < M) :
    qF T M ε 0 = ε + (1 + ε) * (3 * (T : ℝ) ^ 3 * ((T : ℝ) - 1) / (4 * (2 * (T : ℝ) - 1) * M)) := by
  have h2T1_pos : (0 : ℝ) < 2 * (T : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  unfold qF
  -- Peel off `s = 0` from `Finset.Ico 0 T`
  have hIco0 : Finset.Ico 0 T = insert 0 (Finset.Ico 1 T) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco0, Finset.sum_insert (by simp)]
  have h0 : qDelta T M ε 0 = ε := by simp [qDelta]
  rw [h0]
  congr 1
  -- Split `Finset.Ico 1 T` at `m = (T + 1) / 2` (so `2 * s < T ↔ s < m`!)
  set m : Nat := (T + 1) / 2
  have hm_ge1 : 1 ≤ m := by omega
  have hm_leT : m ≤ T := by omega
  have hsplit : Finset.Ico 1 T = Finset.Ico 1 m ∪ Finset.Ico m T := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico 1 m) (Finset.Ico m T) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Ico] at hx1 hx2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hsum1 : ∑ s ∈ Finset.Ico 1 m, qDelta T M ε s =
      (1 + ε) * ((((m - 1 : Nat) : ℝ) * (m : ℝ)) * (T : ℝ) ^ 2 / (2 * (T : ℝ) - 1)) / M := by
    have hpt : ∀ s ∈ Finset.Ico 1 m, qDelta T M ε s =
        (s : ℝ) * ((1 + ε) * (2 * (T : ℝ) ^ 2 / (2 * (T : ℝ) - 1)) / M) := by
      intro s hs; simp only [Finset.mem_Ico] at hs
      unfold qDelta
      rw [if_neg (by omega), if_pos (by omega)]
      ring
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul]
    -- `∑ s ∈ Finset.Ico 1 m, (s : ℝ) = (m - 1) * m / 2`
    have hnat_sum : 2 * ∑ s ∈ Finset.Ico 1 m, s = (m - 1) * m := by
      have h0m : ∑ s ∈ Finset.range m, s = ∑ s ∈ Finset.Ico 1 m, s := by
        have hrg : Finset.range m = insert 0 (Finset.Ico 1 m) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hrg, Finset.sum_insert (by simp), zero_add]
      rw [← h0m]
      have := Finset.sum_range_id_mul_two m
      linarith
    have hreal_sum : ∑ s ∈ Finset.Ico 1 m, (s : ℝ) = ((m - 1 : Nat) : ℝ) * (m : ℝ) / 2 := by
      have hcast : (2 : ℝ) * ∑ s ∈ Finset.Ico 1 m, (s : ℝ) = ((m - 1 : Nat) : ℝ) * (m : ℝ) := by
        have h1 := congrArg (fun k : Nat => (k : ℝ)) hnat_sum
        simpa [Nat.cast_mul, Nat.cast_sum] using h1
      linarith
    rw [hreal_sum]; ring
  have hsum2 : ∑ s ∈ Finset.Ico m T, qDelta T M ε s =
      ((T - m : Nat) : ℝ) * ((1 + ε) * ((T : ℝ) ^ 2 / 2) / M) := by
    have hpt : ∀ s ∈ Finset.Ico m T, qDelta T M ε s = (1 + ε) * ((T : ℝ) ^ 2 / 2) / M := by
      intro s hs; simp only [Finset.mem_Ico] at hs
      unfold qDelta
      rw [if_neg (by omega), if_neg (by omega)]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [hsum1, hsum2]
  have hmm1 : ((m - 1 : Nat) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm_ge1, Nat.cast_one]
  have hTm : ((T - m : Nat) : ℝ) = (T : ℝ) - (m : ℝ) := by rw [Nat.cast_sub hm_leT]
  rw [hmm1, hTm]
  -- Case split on `T` even vs odd: in BOTH cases the sum simplifies identically!
  rcases Nat.even_or_odd T with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm_eq : m = k := by omega
    have hT_R : (T : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : T = 2 * k)
    have hm_R : (m : ℝ) = (k : ℝ) := by exact_mod_cast hm_eq
    rw [hm_R, hT_R]
    field_simp [ne_of_gt hM_pos, show 2 * (2 * (k : ℝ)) - 1 ≠ 0 by rw [← hT_R]; exact ne_of_gt h2T1_pos]
    ring
  · have hm_eq : m = k + 1 := by omega
    have hT_R : (T : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (by omega : T = 2 * k + 1)
    have hm_R : (m : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hm_eq
    rw [hm_R, hT_R]
    field_simp [ne_of_gt hM_pos, show 2 * (2 * (k : ℝ) + 1) - 1 ≠ 0 by rw [← hT_R]; exact ne_of_gt h2T1_pos]
    ring

/-- The exact finite-`T` bound strictly improves `(3/8) * T^3 / M` (negative lower-order term!):
    `3 * T^3 * (T - 1) / (4 * (2 * T - 1) * M) ≤ (3 / 8) * T^3 / M` for ALL `T ≥ 1`, `M > 0`. -/
theorem exact_3_8_budget_le {T : Nat} {M : ℝ} (hT : 1 ≤ T) (hM_pos : 0 < M) :
    3 * (T : ℝ) ^ 3 * ((T : ℝ) - 1) / (4 * (2 * (T : ℝ) - 1) * M) ≤ (3 / 8 : ℝ) * (T : ℝ) ^ 3 / M := by
  have h2T1_pos : (0 : ℝ) < 2 * (T : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hden1 : 0 < 4 * (2 * (T : ℝ) - 1) * M := by positivity
  rw [div_le_div_iff₀ hden1 hM_pos]
  have hT3_nn : 0 ≤ (T : ℝ) ^ 3 := by positivity
  nlinarith

private lemma two_le_ctxSize_of_has2CollCtx {X Y : Type*} [Fintype X] [DecidableEq X]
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

private lemma const_slot_contraction {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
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

/-! ### Part 3: Unconditional Compressed-Oracle & Standard Bitstring XOR-QROM `(3/8) T^3 / 2^n` Theorems -/

/-- Exact `(3/8)` compressed-database collision probability bound (in fact the strictly tighter
    `3 * T^3 * (T - 1) / (4 * (2 * T - 1) * |Y|)`) for EVERY finite alphabet `Y` (`[Nonempty Y]`),
    EVERY `T ≥ 1`, and EVERY balanced `±1` character family `χ`. Pure standard axioms. -/
theorem unconditional_comp_3_8_curve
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
      3 * (T : ℝ) ^ 3 * ((T : ℝ) - 1) / (4 * (2 * (T : ℝ) - 1) * (Fintype.card Y : ℝ)) := by
  classical
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have h2T1_pos : (0 : ℝ) < 2 * (T : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  set B : ℝ := 3 * (T : ℝ) ^ 3 * ((T : ℝ) - 1) / (4 * (2 * (T : ℝ) - 1) * M)
  have hB_nn : 0 ≤ B := by
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hTm1 : 0 ≤ (T : ℝ) - 1 := by linarith
    positivity
  -- Trivial case: `1 ≤ B` (since `compCollisionProb ≤ 1`)!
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
        have h1eq : ∀ v : Y → ℝ, singleSlotPotReal (fun _ => (1 : ℝ)) 1 v = ∑ y : Y, v y ^ 2 := by
          intro v; unfold singleSlotPotReal; dsimp only
          have hexp : ∀ y : Y, 1 * (v y - (1 / M) * ∑ z : Y, v z) ^ 2 =
              v y ^ 2 - 2 * ((1 / M) * ∑ z : Y, v z) * v y + ((1 / M) * ∑ z : Y, v z) ^ 2 := fun y => by ring
          change (∑ y : Y, 1 * (v y - (1 / M) * ∑ z : Y, v z) ^ 2) + 1 * (M * ((1 / M) * ∑ z : Y, v z) ^ 2) = _
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          change (∑ y : Y, v y ^ 2) - 2 * ((1 / M) * ∑ z : Y, v z) * (∑ y : Y, v y) +
              M * ((1 / M) * ∑ z : Y, v z) ^ 2 + 1 * (M * ((1 / M) * ∑ z : Y, v z) ^ 2) = _
          field_simp [ne_of_gt hM_pos]; ring
        rw [h1eq, h1eq]
        apply le_of_eq
        apply Finset.sum_congr rfl; intro y _; rw [mul_pow, hχ_sq c y, one_mul]
      have hind1 := end_to_end_fixed_time_T_query_bound_supported χ U_init hU_init U hU v₀ hv₀
        (fun _ _ => (1 : ℝ)) T hconst_step
      exact le_trans h1 hind1
    exact le_trans hle1 hB1
  · -- Main regime: `B < 1`!
    push_neg at hB1
    -- Automatically `2 * (T - 1) < Fintype.card Y`!
    have h2Tm1_lt : 2 * (T - 1) < Fintype.card Y := by
      have hreal : ((2 * (T - 1) : Nat) : ℝ) < M := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hT, Nat.cast_one]
        by_cases hT1 : T = 1
        · subst hT1; simp; exact hM_pos
        · by_cases hT2 : T = 2
          · subst hT2
            have hB2 : B = 2 / M := by simp only [B]; push_cast; field_simp [ne_of_gt hM_pos]; ring
            rw [hB2, div_lt_one hM_pos] at hB1
            norm_num; linarith
          · have hT3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 3 ≤ T)
            have hBM : 3 * (T : ℝ) ^ 3 * ((T : ℝ) - 1) < 4 * (2 * (T : ℝ) - 1) * M := by
              have hden : 0 < 4 * (2 * (T : ℝ) - 1) * M := by positivity
              exact (div_lt_one hden).mp hB1
            have hT2_ge : 9 ≤ (T : ℝ) ^ 2 := by nlinarith
            have hpoly : 8 * (2 * (T : ℝ) - 1) * ((T : ℝ) - 1) < 3 * (T : ℝ) ^ 3 * ((T : ℝ) - 1) := by
              have h1 : 8 * (2 * (T : ℝ) - 1) < 3 * (T : ℝ) ^ 3 := by nlinarith
              nlinarith
            have : 4 * (2 * (T : ℝ) - 1) * (2 * ((T : ℝ) - 1)) < 4 * (2 * (T : ℝ) - 1) * M := by linarith
            nlinarith
      simp only [M] at hreal
      exact_mod_cast hreal
    -- Prove `compCollisionProb ≤ B + δ` for EVERY `δ > 0` by picking `ε = min(δ / (B + 1), (1 - B) / (2 * (B + 1)))`!
    apply le_of_forall_pos_le_add
    intro δ hδ_pos
    set ε : ℝ := min (δ / (B + 1)) ((1 - B) / (2 * (B + 1)))
    have hε_pos : 0 < ε := by
      simp only [ε]
      exact lt_min (div_pos hδ_pos (by linarith)) (div_pos (by linarith) (by linarith))
    have h1e_pos : 0 < 1 + ε := by linarith
    have hF0_eq : qF T M ε 0 = ε + (1 + ε) * B := qF_zero_exact hT hM_pos
    have hF0_le_one : qF T M ε 0 ≤ 1 := by
      rw [hF0_eq]
      have hε_le : ε ≤ (1 - B) / (2 * (B + 1)) := min_le_right _ _
      have h1 : ε * (B + 1) ≤ (1 - B) / 2 := by
        have hBp : 0 < B + 1 := by linarith
        have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (B + 1))).mp hε_le
        linarith
      linarith
    have hF0_le_Bd : qF T M ε 0 ≤ B + δ := by
      rw [hF0_eq]
      have hε_le : ε ≤ δ / (B + 1) := min_le_left _ _
      have h1 : ε * (B + 1) ≤ δ := (le_div_iff₀ (by linarith : (0 : ℝ) < B + 1)).mp hε_le
      linarith
    -- Helper: `qDelta T M ε s > 0` for all `s < T`
    have hD_pos : ∀ s < T, 0 < qDelta T M ε s := by
      intro s hs; unfold qDelta
      split_ifs with h0 hhalf
      · exact hε_pos
      · have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
        positivity
      · have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
        positivity
    -- Helper: `qF T M ε t - qF T M ε (t + 1) = qDelta T M ε t`
    have hF_step : ∀ t < T, qF T M ε t - qF T M ε (t + 1) = qDelta T M ε t := by
      intro t ht; unfold qF
      have hIco : Finset.Ico t T = insert t (Finset.Ico (t + 1) T) := by
        ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]; ring
    -- Helper: `0 ≤ qF T M ε t ≤ qF T M ε 0 ≤ 1` for all `t ≤ T`
    have hF_bounds : ∀ t ≤ T, 0 ≤ qF T M ε t ∧ qF T M ε t ≤ 1 := by
      intro t ht
      constructor
      · unfold qF; exact Finset.sum_nonneg (fun s hs => le_of_lt (hD_pos s (Finset.mem_Ico.mp hs).2))
      · refine le_trans ?_ hF0_le_one
        unfold qF
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro s hs; simp only [Finset.mem_Ico] at hs ⊢; omega
        · intro s hs _; exact le_of_lt (hD_pos s (Finset.mem_Ico.mp hs).2)
    -- Terminal domination: `if has2Coll D then 1 else 0 ≤ qW T M ε T D`
    have hterm : ∀ D : X → Option Y,
        (letI : DecidablePred (has2Coll (X := X) (Y := Y)) := Classical.decPred _
         if has2Coll D then (1 : ℝ) else 0) ≤ qW T M ε T D := by
      intro D; unfold qW
      split_ifs with hcoll hsz
      · unfold qG; rw [qV_terminal]; norm_num
      · exact le_refl 1
      · unfold qF; simp
    have hmono_term : compCollisionProb (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
        globalExp (globalCompPot (qW T M ε T))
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
          singleSlotPotReal (fun y => qW T M ε (t + 1) (patchOpt x (some y) d))
            (qW T M ε (t + 1) (patchOpt x none d)) (fun y => χ c y * u y) ≤
          singleSlotPotReal (fun y => qW T M ε t (patchOpt x (some y) d))
            (qW T M ε t (patchOpt x none d)) u := by
      intro t ht x c d hctx u
      set r : Nat := ctxSize d
      have hdb_none : dbSize (patchOpt x none d) = r := dbSize_patchOpt_none x d
      have hdb_some : ∀ y : Y, dbSize (patchOpt x (some y) d) = r + 1 := fun y => dbSize_patchOpt_some x y d
      have hG_mono : ∀ {t1 r1 t2 r2 : Nat}, t1 ≤ T → r1 ≤ t1 → t2 ≤ T → r2 ≤ t2 →
          qV T t2 r2 ≤ qV T t1 r1 → qG T ε t2 r2 ≤ qG T ε t1 r1 := by
        intro t1 r1 t2 r2 ht1 hr1 ht2 hr2 hle
        unfold qG
        have hb1 := qV_bounds hT ht1 hr1
        have hden1 : 0 < 1 - qV T t1 r1 / (1 + ε) := by
          have : qV T t1 r1 / (1 + ε) < 1 := (div_lt_one h1e_pos).mpr (by linarith)
          linarith
        exact one_div_le_one_div_of_le hden1 (by
          have : qV T t2 r2 / (1 + ε) ≤ qV T t1 r1 / (1 + ε) := div_le_div_of_nonneg_right hle (le_of_lt h1e_pos)
          linarith)
      by_cases hcoll_ctx : has2CollCtx d
      · -- Case A: Context `d` already contains a collision (`2 ≤ r ≤ t`)!
        have hr2 : 2 ≤ r := two_le_ctxSize_of_has2CollCtx hcoll_ctx
        have hb_eq : qW T M ε t (patchOpt x none d) = qG T ε t (r - 1) := by
          unfold qW; rw [if_pos ((has2Coll_patchOpt_none x d).mpr hcoll_ctx), hdb_none, if_pos (by omega)]
        have hb'_eq : qW T M ε (t + 1) (patchOpt x none d) = qG T ε (t + 1) (r - 1) := by
          unfold qW; rw [if_pos ((has2Coll_patchOpt_none x d).mpr hcoll_ctx), hdb_none, if_pos (by omega)]
        have hd_eq : (fun y => qW T M ε t (patchOpt x (some y) d)) = fun _ => qG T ε t r := by
          funext y; unfold qW
          rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inl hcoll_ctx)), hdb_some y, if_pos (by omega), Nat.add_sub_cancel]
        have hd'_eq : (fun y => qW T M ε (t + 1) (patchOpt x (some y) d)) = fun _ => qG T ε (t + 1) r := by
          funext y; unfold qW
          rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inl hcoll_ctx)), hdb_some y, if_pos (by omega), Nat.add_sub_cancel]
        rw [hb_eq, hb'_eq, hd_eq, hd'_eq]
        have hlc := qV_lightcone hT ht (by omega : 1 ≤ r) hctx
        have hG_bf' : qG T ε (t + 1) r ≤ qG T ε t (r - 1) := hG_mono (by omega) (by omega) (by omega) (by omega) hlc.1
        have hG_fb' : qG T ε (t + 1) (r - 1) ≤ qG T ε t r := hG_mono (by omega) (by omega) (by omega) (by omega) hlc.2.1
        have hG_bb' : qG T ε (t + 1) (r - 1) ≤ qG T ε t (r - 1) := hG_mono (by omega) (by omega) (by omega) (by omega) hlc.2.2.1
        have hG_ff' : qG T ε (t + 1) r ≤ qG T ε t r := hG_mono (by omega) (by omega) (by omega) (by omega) hlc.2.2.2
        exact const_slot_contraction (χ c) (hχ_sq c) (hχ_bal c) hG_bf' hG_fb' hG_bb' hG_ff' u
      · -- Case B: Collision-free context `d` (`¬has2CollCtx d`, `Aset.card ≤ r ≤ t`)!
        let Aset : Finset Y := ctxValues d
        have hA_le_r : Aset.card ≤ r := ctxValues_card_le d
        have hb_eq : qW T M ε t (patchOpt x none d) = qF T M ε t := by
          unfold qW; rw [if_neg (mt (has2Coll_patchOpt_none x d).mp hcoll_ctx)]
        have hb'_eq : qW T M ε (t + 1) (patchOpt x none d) = qF T M ε (t + 1) := by
          unfold qW; rw [if_neg (mt (has2Coll_patchOpt_none x d).mp hcoll_ctx)]
        have hd_eq : (fun y => qW T M ε t (patchOpt x (some y) d)) =
            fun y => if y ∈ Aset then qG T ε t r else qF T M ε t := by
          funext y; unfold qW
          by_cases hy : y ∈ Aset
          · rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inr hy)), hdb_some y, if_pos (by omega), if_pos hy, Nat.add_sub_cancel]
          · have hnot : ¬ has2Coll (patchOpt x (some y) d) := by rw [has2Coll_patchOpt_some]; tauto
            rw [if_neg hnot, if_neg hy]
        have hd'_eq : (fun y => qW T M ε (t + 1) (patchOpt x (some y) d)) =
            fun y => if y ∈ Aset then qG T ε (t + 1) r else qF T M ε (t + 1) := by
          funext y; unfold qW
          by_cases hy : y ∈ Aset
          · rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inr hy)), hdb_some y, if_pos (by omega), if_pos hy, Nat.add_sub_cancel]
          · have hnot : ¬ has2Coll (patchOpt x (some y) d) := by rw [has2Coll_patchOpt_some]; tauto
            rw [if_neg hnot, if_neg hy]
        rw [hb_eq, hb'_eq, hd_eq, hd'_eq]
        -- Verify the exact Riccati-Schur hypotheses for `(Aset.card, qF t, qF (t+1), qV t r / (1+ε), qV (t+1) r / (1+ε))`!
        have hF_t := hF_bounds t (by omega)
        have hF_t1 := hF_bounds (t + 1) (by omega)
        have hΔt_pos : 0 < qF T M ε t - qF T M ε (t + 1) := by rw [hF_step t ht]; exact hD_pos t ht
        have hv_b := qV_bounds hT (by omega : t ≤ T) hctx
        have hv1_b := qV_bounds hT (by omega : t + 1 ≤ T) (by omega : r ≤ t + 1)
        have hv1_nn : 0 ≤ qV T (t + 1) r / (1 + ε) := div_nonneg hv1_b.1 (le_of_lt h1e_pos)
        have hv_lt1 : qV T t r / (1 + ε) < 1 := (div_lt_one h1e_pos).mpr (by linarith [hv_b.2])
        have hv_mono : qV T (t + 1) r ≤ qV T t r := by
          by_cases hr0 : r = 0
          · rw [hr0]; unfold qV
            rw [if_pos (by omega), if_pos (by omega)]
            have hT2_pos : (0 : ℝ) < (T : ℝ) ^ 2 := by
              have : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
              positivity
            rw [div_le_div_iff_of_pos_right hT2_pos]
            have ht1_le : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
            push_cast; nlinarith only [ht1_le]
          · exact (qV_lightcone hT ht (by omega) hctx).2.2.2
        have hv_div_mono : qV T (t + 1) r / (1 + ε) ≤ qV T t r / (1 + ε) :=
          div_le_div_of_nonneg_right hv_mono (le_of_lt h1e_pos)
        have hrate : 2 * ((Aset.card : ℝ) / M) / (qF T M ε t - qF T M ε (t + 1)) ≤
            qV T t r / (1 + ε) - qV T (t + 1) r / (1 + ε) := by
          rw [hF_step t ht, ← sub_div]
          by_cases hr0 : r = 0
          · have hA0 : Aset.card = 0 := by omega
            rw [hA0]; simp; exact div_nonneg (by linarith) (le_of_lt h1e_pos)
          · have hA_le_R : (Aset.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hA_le_r
            have hmono_A : 2 * ((Aset.card : ℝ) / M) / qDelta T M ε t ≤ 2 * ((r : ℝ) / M) / qDelta T M ε t := by
              apply div_le_div_of_nonneg_right _ (le_of_lt (hD_pos t ht))
              apply mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA_le_R (le_of_lt hM_pos)) (by norm_num)
            exact le_trans hmono_A (qV_riccati_rate hT ht (by omega) hctx hM_pos hε_pos)
        have hric := riccati_schur_step hM_pos (Nat.cast_nonneg Aset.card) hF_t1.1 hF_t.2 hΔt_pos
          hv1_nn hv_div_mono hv_lt1 hrate
        rcases hχ_bal c with htriv | hbal
        · have hcu : (fun y => χ c y * u y) = (fun y => 1 * u y) := by funext y; rw [htriv y]
          rw [hcu]
          exact singleSlotPotReal_c0_fixed Aset
            (qF T M ε t) (qF T M ε t) (qG T ε t r)
            (qF T M ε (t + 1)) (qF T M ε (t + 1)) (qG T ε (t + 1) r)
            hric.1 hric.1 hric.2.1 u
        · have h2A_lt : 2 * Aset.card < Fintype.card Y := by omega
          exact physical_one_query_fixed_of_rational_schur Aset (χ c) (hχ_sq c) hbal h2A_lt
            hric.1 hric.2.1 hric.2.2.1 hric.2.2.2.1 hric.2.2.2.2 u
    have hind := end_to_end_fixed_time_T_query_bound_supported χ U_init hU_init U hU v₀ hv₀ (qW T M ε) T hstep_all
    have hinit_eq : qW T M ε 0 (fun _ : X => (none : Option Y)) = qF T M ε 0 := by
      have hno_coll : ¬ has2Coll (fun _ : X => (none : Option Y)) := by
        rintro ⟨_, _, _, _, h1, _⟩; simp at h1
      unfold qW; rw [if_neg hno_coll]
    rw [hinit_eq] at hind
    exact le_trans hmono_term (le_trans hind hF0_le_Bd)

/-- **HEADLINE UNCONDITIONAL `(3/8) T^3 / 2^n` STANDARD BITSTRING XOR-QROM CURVE THEOREM:**
    For EVERY output bit length `n : Nat`, EVERY query count `T : Nat`, EVERY finite ancilla `A`,
    EVERY finite domain `X`, EVERY unitary algorithm `(U_init, U)`, EVERY normalized `v₀`, and
    EVERY deterministic output map `out : A → X × X`:
      `stdCollisionFindProb out (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T)`
      `  ≤ (√((3/8) * T^3 / 2^n) + √(12 / 2^n))^2`.
    (Compressed-database bound has ZERO `+O(T^2 / 2^n)` term; readout adds only `O(T^{3/2} / 2^n) + 12 / 2^n`.)
    Pure standard axioms (`[propext, Classical.choice, Quot.sound]`). -/
theorem unconditional_std_bitstring_xor_qrom_3_8_curve
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (n : Nat)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1)
    (T : Nat) (out : A → X × X) :
    stdCollisionFindProb out
        (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      (Real.sqrt ((3 / 8 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ)) +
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
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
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
    have hcomp_le : compCollisionProb ψ_ph ≤ (3 / 8 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) := by
      rw [hψ_eq, ← hcard]
      have h1 := unconditional_comp_3_8_curve (bitstringXorChar n)
        (bitstringXorChar_sq n) (bitstringXorChar_balanced n)
        (Hmat * U_init) hU_init' (fun t => Hmat * U t * Hmat) hU' v₀ hv₀ T hT1
      have h2 := exact_3_8_budget_le (M := (Fintype.card (Fin n → Bool) : ℝ)) hT1 (by rw [hcard]; exact h2n_pos)
      exact le_trans h1 h2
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
        Real.sqrt ((3 / 8 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ)) +
          Real.sqrt (12 / ((2 ^ n : Nat) : ℝ)) := by
      rw [hprob_eq]
      exact le_trans hread (add_le_add_right (Real.sqrt_le_sqrt hcomp_le) _)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt hprob_nn] at hsq

/-- Improved concrete 256-bit cryptographic-security corollary (`n = 256`, `T ≤ 2^64`):
    every `2^64`-query quantum algorithm in the 256-bit bitstring XOR-QROM finds a collision with
    probability at most `(38 / 100) / 2^64` (strictly improving Round 12's `1 / 2^65 = (50 / 100) / 2^64`,
    i.e., `2^-65.396` security!). Pure standard axioms. -/
theorem concrete_256bit_qrom_2pow64_security_3_8
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (U_init : Matrix (AlgIdx A X (Fin 256 → Bool)) (AlgIdx A X (Fin 256 → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin 256 → Bool)) (AlgIdx A X (Fin 256 → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin 256 → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin 256 → Bool), ‖v₀ p‖ ^ 2 = 1)
    (T : Nat) (hT : T ≤ 2 ^ 64) (out : A → X × X) :
    stdCollisionFindProb out
        (execStdBitstringXorQROM 256 U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      (38 / 100 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := by
  have hmain := unconditional_std_bitstring_xor_qrom_3_8_curve 256 U_init hU_init U hU v₀ hv₀ T out
  have hTr : (T : ℝ) ≤ ((2 ^ 64 : Nat) : ℝ) := by exact_mod_cast hT
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have h256_pos : (0 : ℝ) < ((2 ^ 256 : Nat) : ℝ) := by positivity
  have hT3 : (T : ℝ) ^ 3 ≤ ((2 ^ 64 : Nat) : ℝ) ^ 3 := pow_le_pow_left₀ hT_nn hTr 3
  have hnum_le : (3 / 8 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ) ≤
      (375 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := by
    rw [div_le_div_iff₀ h256_pos (by positivity)]
    have h1 : (3 / 8 : ℝ) * (T : ℝ) ^ 3 ≤ (3 / 8 : ℝ) * ((2 ^ 64 : Nat) : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hT3 (by norm_num)
    have h2 : (3 / 8 : ℝ) * ((2 ^ 64 : Nat) : ℝ) ^ 3 * ((2 ^ 64 : Nat) : ℝ) ≤
        (375 / 1000 : ℝ) * ((2 ^ 256 : Nat) : ℝ) := by norm_num
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ((2 ^ 64 : Nat) : ℝ))
    linarith only [h3, h2]
  have hsq_a : Real.sqrt ((3 / 8 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ)) ≤
      Real.sqrt ((375 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) := Real.sqrt_le_sqrt hnum_le
  have hsq_b : Real.sqrt (12 / ((2 ^ 256 : Nat) : ℝ)) ≤ Real.sqrt ((1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) := by
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ h256_pos (by positivity)]; norm_num
  have hsum_sq : (Real.sqrt ((375 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) +
      Real.sqrt ((1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ))) ^ 2 ≤ (38 / 100 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := by
    have h1 : Real.sqrt ((375 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) ^ 2 = (375 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) :=
      Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt ((1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) ^ 2 = (1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) :=
      Real.sq_sqrt (by positivity)
    have h12 : Real.sqrt ((375 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) *
        Real.sqrt ((1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) ≤ (2 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      calc Real.sqrt (((375 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) * ((1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)))
          ≤ Real.sqrt (((2 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) ^ 2) := by
            apply Real.sqrt_le_sqrt; ring_nf; norm_num
        _ = (2 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := Real.sqrt_sq (by positivity)
    nlinarith
  have hsq_le : (Real.sqrt ((3 / 8 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ)) +
        Real.sqrt (12 / ((2 ^ 256 : Nat) : ℝ))) ^ 2 ≤
      (Real.sqrt ((375 / 1000 : ℝ) / ((2 ^ 64 : Nat) : ℝ)) +
        Real.sqrt ((1 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (add_le_add hsq_a hsq_b) 2
  exact le_trans hmain (le_trans hsq_le hsum_sq)

end QROMExactConstants.ExactThreeEighthsCurveBound
