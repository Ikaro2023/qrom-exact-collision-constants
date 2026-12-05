/-
StandardModelV3BeatingBHT.lean
Round 14 Module 3b (Headline Module) — Unconditional Standard-Model Bitstring XOR-QROM
Dominance Over Brassard–Høyer–Tapp's `4 / 27` Barrier!

Proves the complete end-to-end standard-model lower bound directly inside the literal
bitstring XOR-QROM (`execStdBitstringXorQROM` / `stdCollisionFindProb` from
`StandardOracleCollisionFinding.lean`):
  For EVERY `R ≥ 10000` (`T = 2 * R`), there exists a bit-length threshold `n₀ : Nat`
  (depending on `R`, existential via `v3FiniteM_lin_err_bound`) such that for EVERY output
  bit-length `n ≥ n₀`, there exist a finite domain size `N ≥ 1` (`X = Fin N`, explicitly
  chosen as `⌈20000 / δ²⌉ + ⌈4 M / δ⌉ + 2 T + 1 = Θ(T⁶ · 2^{6n})` for Chebyshev fiber
  balance), finite ancilla `A = V3Anc (2 * R) N n`, H-independent initial unitary `U_init`
  (`U_initᴴ * U_init = 1`), H-independent algorithm unitaries `U t` (`∀ t, (U t)ᴴ * U t = 1`),
  normalized initial vector `v₀` (`∑ ‖v₀‖² = 1`), and deterministic readout map
  `out : A → Fin N × Fin N` (using `Classical.choose` to extract the colliding index from
  the stored table) satisfying:
    `(4 / 27) * (2 * R)^3 / 2^n < stdCollisionFindProb out (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) (2 * R))`
  and quantitatively:
    `(1484 / 10000) * (2 * R)^3 / 2^n ≤ stdCollisionFindProb out (...)`!

Combined with our Round 12–13 upper bound (`3 / 8`), this establishes an unconditional
strict sandwich inside the literal standard bitstring XOR-QROM:
  `(1484 / 10000) * T^3 / 2^n > (4 / 27) * T^3 / 2^n`
  `≤ sup_{A, U_init, U, v₀, out} stdCollisionFindProb out (execStdBitstringXorQROM ... T)`
  `≤ (√((3 / 8) * T^3 / 2^n) + √(12 / 2^n))^2`!

Proved exclusively in pure standard axioms (`[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `Lean.ofReduceBool`, zero `native_decide`).
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import QROMExactConstants.V3OperatorTransfers
import QROMExactConstants.ExactThreeEighthsCurveBound

namespace QROMExactConstants.StandardModelV3BeatingBHT

open Matrix BigOperators Real
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.StandardOracleCollisionFinding
  QROMExactConstants.ExactThreeEighthsCurveBound
  QROMExactConstants.CoherentDynamicTableBHT
  QROMExactConstants.V3CircuitUnitary
  QROMExactConstants.V3BalancedEmbedding
  QROMExactConstants.V3OperatorTransfers

/-! ### Part 1: Pre-Query Ideal `V3State` & `T`-Step `L²` Stability Induction on Any `δ`-Balanced `H` -/

/-- Ideal 5-state `V3State` right BEFORE the `(k + 1)`-th oracle query (`0 ≤ k ≤ T - 1`). -/
noncomputable def preV3State (M T : Nat) (θ : Nat → Nat → ℝ) (k : Nat) : V3State :=
  if k = 0 then v3Init
  else rotV3State θ k (diffV3State (bufV3State (singleSwapEta T) k (v3Run (v3Prob M) θ (singleSwapEta T) k)))

lemma v3Prob_mem_Icc (M : Nat) (r : Nat) : 0 ≤ v3Prob M r ∧ v3Prob M r ≤ 1 := by
  unfold v3Prob
  exact ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩

lemma v3Run_norm_sq_le {T M : Nat} (θ : Nat → Nat → ℝ) {k : Nat} (hk : k ≤ T) :
    v3NormSq T (v3Run (v3Prob M) θ (singleSwapEta T) k) = 1 := by
  induction k with
  | zero =>
    unfold v3Run v3NormSq v3Init; simp
  | succ k ih =>
    unfold v3Run
    rw [v3Step_norm_sq (by omega) (v3Prob_mem_Icc M) θ (singleSwapEta T), ih (by omega)]

lemma preV3State_oracle_eq (M T : Nat) (θ : Nat → Nat → ℝ) (k : Nat) :
    oracleV3State (v3Prob M) (preV3State M T θ k) =
      v3Run (v3Prob M) θ (singleSwapEta T) (k + 1) := by
  unfold preV3State
  by_cases hk : k = 0
  · subst hk; rw [if_pos rfl]; exact (v3Step_zero_eq _ _ _ _).symm
  · rw [if_neg hk]; exact (v3Step_pos_eq _ _ _ (by omega) _).symm

lemma preV3State_norm_sq {T M : Nat} (θ : Nat → Nat → ℝ) {k : Nat} (hk : k ≤ T) :
    v3NormSq T (preV3State M T θ k) = 1 := by
  unfold preV3State
  by_cases hk0 : k = 0
  · subst hk0; rw [if_pos rfl]; unfold v3NormSq v3Init; simp
  · rw [if_neg hk0, algV3State_norm_sq hk, v3Run_norm_sq_le θ hk]

lemma preV3State_zero_vanish {T M : Nat} (hT : 2 ≤ T) (θ : Nat → Nat → ℝ) {k : Nat} (hk : k < T) :
    (preV3State M T θ k).c1 0 = 0 ∧ (preV3State M T θ k).c0 0 = 0 ∧ (preV3State M T θ k).ic 0 = 0 := by
  unfold preV3State
  by_cases hk0 : k = 0
  · subst hk0; rw [if_pos rfl]; exact ⟨rfl, rfl, rfl⟩
  · rw [if_neg hk0]
    have h0 := (v3Run_parity_support (T := T) (M := M) hT θ k (by omega)).2.1
    unfold rotV3State diffV3State bufV3State
    dsimp only
    simp [h0.1, h0.2.1, h0.2.2]

/-- **Inductive `k`-Step `L²` Stability Bound (`0 ≤ k ≤ T - 1`):**
    On ANY `δ`-balanced truth table `H`, the concrete circuit's per-`H` slice `realSlice H k`
    stays within `5 * k * √(12 * T * 2^n * δ)` of the exact finite-`M` embedding `v3Embed H (preV3State k)`! -/
theorem realSlice_dist_le {T N n : Nat} (hT : 2 ≤ T) (hN : 1 ≤ N) (h2TN : 2 * T < N)
    {δ : ℝ} (hδ_pos : 0 < δ) (H : Fin N → (Fin n → Bool)) (hbal : isBalanced H δ)
    (hTM : T < 2 ^ n) (hδM : 12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ ≤ 1)
    (hδN : 4 * ((2 ^ n : Nat) : ℝ) ≤ δ * (N : ℝ))
    (θ : Nat → Nat → ℝ) :
    ∀ k ≤ T - 1,
      vecDist (realSlice T hN n θ H k) (v3Embed T hN n H (preV3State (2 ^ n) T θ k)) ≤
        5 * (k : ℝ) * Real.sqrt (12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ) := by
  set z : ℝ := 12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ
  intro k
  induction k with
  | zero =>
    intro _
    have heq : realSlice T hN n θ H 0 = v3Embed T hN n H (preV3State (2 ^ n) T θ 0) := by
      unfold realSlice preV3State
      rw [if_pos rfl]
      exact v3InitVec_eq_v3Embed (by omega) hN H
    rw [heq, vecDist_self]; simp
  | succ k ih =>
    intro hk1
    have hih := ih (by omega)
    have hkt : k + 1 < T := by omega
    have hU_alg : v3AlgUnitary T hN n θ k =
        v3RotUnitary T hN n θ (k + 1) * v3DiffUnitary T hN n (k + 1) *
        v3BufUnitary T hN n (singleSwapEta T) (k + 1) := by
      unfold v3AlgUnitary; rw [if_pos hkt]
    have hU_unit := v3AlgUnitary_unitary T hN n (by omega) θ k
    set st_pre := preV3State (2 ^ n) T θ k
    set st_run := v3Run (v3Prob (2 ^ n)) θ (singleSwapEta T) (k + 1)
    set st_buf := bufV3State (singleSwapEta T) (k + 1) st_run
    set st_diff := diffV3State st_buf
    set st_next := rotV3State θ (k + 1) st_diff
    have hpre_next : preV3State (2 ^ n) T θ (k + 1) = st_next := by
      unfold preV3State; rw [if_neg (by omega)]
    have hps := v3Run_parity_support (T := T) (M := 2 ^ n) hT θ (k + 1) (by omega)
    rcases hps with ⟨hsupp_r, h0_r, hpar_r⟩
    rcases hpar_r hkt with ⟨hu_r, hv_r, hic_r⟩
    -- 1. Propagate IH error through `U k ∘ xorSlice H`:
    have hd1 : vecDist (realSlice T hN n θ H (k + 1))
        (matMulVec (v3AlgUnitary T hN n θ k) (xorSlice H (v3Embed T hN n H st_pre))) ≤
        5 * (k : ℝ) * Real.sqrt z := by
      unfold realSlice
      rw [vecDist_matMulVec_unitary _ hU_unit, vecDist_xorSlice]
      exact hih
    -- 2. Apply Transfer 1 (`xorSlice H`): error `≤ 3 * √z`:
    have hd2 : vecDist
        (matMulVec (v3AlgUnitary T hN n θ k) (xorSlice H (v3Embed T hN n H st_pre)))
        (matMulVec (v3AlgUnitary T hN n θ k) (v3Embed T hN n H st_run)) ≤
        3 * Real.sqrt z := by
      rw [vecDist_matMulVec_unitary _ hU_unit]
      change vecDist (xorSlice H (v3Embed T hN n H st_pre))
        (v3Embed T hN n H (v3Run (v3Prob (2 ^ n)) θ (singleSwapEta T) (k + 1))) ≤ 3 * Real.sqrt z
      rw [← preV3State_oracle_eq (2 ^ n) T θ k]
      exact xorSlice_v3Embed_dist_le hT hN h2TN hδ_pos H hbal hTM hδM hδN st_pre
        (preV3State_zero_vanish hT θ (by omega)) (by rw [preV3State_norm_sq θ (by omega)])
    -- 3. Apply Transfers 2 (`v3Buf`), 3 (`v3Diff`), 4 (`v3Rot`): error `≤ 2 * √z`:
    have hbuf_eq : matMulVec (v3BufUnitary T hN n (singleSwapEta T) (k + 1)) (v3Embed T hN n H st_run) =
        v3Embed T hN n H st_buf :=
      v3BufUnitary_v3Embed_eq hT hN h2TN hδ_pos H hbal hTM hδM hδN (by omega) hkt (singleSwapEta T) st_run
        (fun r hr => (hsupp_r r).2 (by omega) hr) h0_r hu_r hv_r hic_r
    have hv_buf : ∀ r, r % 2 = (k + 1) % 2 → st_buf.v r = 0 ∧ st_buf.c1 r = 0 ∧ st_buf.ic r = 0 := by
      intro r hr; unfold st_buf bufV3State; dsimp only
      refine ⟨(hv_r r hr).1, ?_, ?_⟩
      · split_ifs <;> simp [st_run, (hv_r r hr).2, hic_r r]
      · split_ifs <;> simp [st_run, (hv_r r hr).2, hic_r r]
    have hdiff_eq : matMulVec (v3DiffUnitary T hN n (k + 1)) (v3Embed T hN n H st_buf) =
        v3Embed T hN n H st_diff :=
      v3DiffUnitary_v3Embed_eq hT hN h2TN hδ_pos H hbal hTM hδM hδN (k + 1) st_buf
        h0_r.2.1 hu_r hv_buf
    have hu_diff : ∀ r, r % 2 ≠ (k + 1) % 2 → st_diff.u r = 0 ∧ st_diff.c0 r = 0 := by
      intro r hr; unfold st_diff diffV3State st_buf bufV3State; dsimp only
      exact ⟨(hu_r r hr).1, by rw [(hu_r r hr).2]; ring⟩
    have hv_diff : ∀ r, r % 2 = (k + 1) % 2 → st_diff.v r = 0 ∧ st_diff.c1 r = 0 ∧ st_diff.ic r = 0 :=
      hv_buf
    have hnorm_diff : v3NormSq T st_diff ≤ 1 := by
      have h1 := algV3State_norm_sq (T := T) (t_alg := k + 1) (by omega) (fun _ _ => 0) (singleSwapEta T) st_run
      have h2 : v3NormSq T (rotV3State (fun _ _ => 0) (k + 1) st_diff) = v3NormSq T st_diff := by
        unfold v3NormSq rotV3State; apply Finset.sum_congr rfl; intro r _
        simp [Real.sin_zero, Real.cos_zero]
      have h3 := v3Run_norm_sq_le (T := T) (M := 2 ^ n) θ (k := k + 1) (by omega)
      linarith only [h1, h2, h3]
    have hnorm_next : v3NormSq T st_next ≤ 1 := by
      have h1 := algV3State_norm_sq (T := T) (t_alg := k + 1) (by omega) θ (singleSwapEta T) st_run
      have h2 := v3Run_norm_sq_le (T := T) (M := 2 ^ n) θ (k := k + 1) (by omega)
      linarith only [h1, h2]
    have hd3 : vecDist
        (matMulVec (v3AlgUnitary T hN n θ k) (v3Embed T hN n H st_run))
        (v3Embed T hN n H st_next) ≤ 2 * Real.sqrt z := by
      rw [hU_alg, matMulVec_mul, matMulVec_mul, hbuf_eq, hdiff_eq]
      exact v3RotUnitary_v3Embed_dist_le hT hN h2TN hδ_pos H hbal hTM hδM hδN (by omega) hkt θ st_diff
        (by unfold st_diff diffV3State st_buf bufV3State; simp [st_run, h0_r.2.1])
        hnorm_diff hnorm_next hu_diff hv_diff
    -- Combine via triangle inequality:
    rw [hpre_next]
    have htri1 := vecDist_triangle (realSlice T hN n θ H (k + 1))
      (matMulVec (v3AlgUnitary T hN n θ k) (xorSlice H (v3Embed T hN n H st_pre)))
      (v3Embed T hN n H st_next)
    have htri2 := vecDist_triangle
      (matMulVec (v3AlgUnitary T hN n θ k) (xorSlice H (v3Embed T hN n H st_pre)))
      (matMulVec (v3AlgUnitary T hN n θ k) (v3Embed T hN n H st_run))
      (v3Embed T hN n H st_next)
    have hcast : 5 * ((k + 1 : Nat) : ℝ) * Real.sqrt z =
        5 * (k : ℝ) * Real.sqrt z + 3 * Real.sqrt z + 2 * Real.sqrt z := by
      push_cast; ring
    linarith only [htri1, htri2, hd1, hd2, hd3, hcast]

/-- Final `T`-step `L²` distance bound after `U (T - 1) = v3ReadoutUnitary` (`≤ 5 * T * √(12 T M δ)`). -/
theorem realSlice_T_dist_le {T N n : Nat} (hT : 2 ≤ T) (hN : 1 ≤ N) (h2TN : 2 * T < N)
    {δ : ℝ} (hδ_pos : 0 < δ) (H : Fin N → (Fin n → Bool)) (hbal : isBalanced H δ)
    (hTM : T < 2 ^ n) (hδM : 12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ ≤ 1)
    (hδN : 4 * ((2 ^ n : Nat) : ℝ) ≤ δ * (N : ℝ))
    (θ : Nat → Nat → ℝ) :
    vecDist (realSlice T hN n θ H T)
        (matMulVec (v3ReadoutUnitary T hN n)
          (v3Embed T hN n H (v3Run (v3Prob (2 ^ n)) θ (singleSwapEta T) T))) ≤
      5 * (T : ℝ) * Real.sqrt (12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ) := by
  set z : ℝ := 12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ
  have hT_eq : T = (T - 1) + 1 := by omega
  have hU_ro : v3AlgUnitary T hN n θ (T - 1) = v3ReadoutUnitary T hN n := by
    unfold v3AlgUnitary
    rw [if_neg (by omega), if_pos (by omega)]
  have hU_unit := v3ReadoutUnitary_unitary T hN n
  have hrealT : realSlice T hN n θ H T =
      matMulVec (v3ReadoutUnitary T hN n) (xorSlice H (realSlice T hN n θ H (T - 1))) := by
    conv_lhs => arg 6; rw [hT_eq]
    change matMulVec (v3AlgUnitary T hN n θ (T - 1)) (xorSlice H (realSlice T hN n θ H (T - 1))) = _
    rw [hU_ro]
  set st_pre := preV3State (2 ^ n) T θ (T - 1)
  have hor_eq : oracleV3State (v3Prob (2 ^ n)) st_pre = v3Run (v3Prob (2 ^ n)) θ (singleSwapEta T) T := by
    rw [preV3State_oracle_eq, ← hT_eq]
  have hd1 : vecDist (realSlice T hN n θ H T)
      (matMulVec (v3ReadoutUnitary T hN n) (xorSlice H (v3Embed T hN n H st_pre))) ≤
      5 * ((T - 1 : Nat) : ℝ) * Real.sqrt z := by
    rw [hrealT, vecDist_matMulVec_unitary _ hU_unit, vecDist_xorSlice]
    exact realSlice_dist_le hT hN h2TN hδ_pos H hbal hTM hδM hδN θ (T - 1) (le_refl _)
  have hd2 : vecDist
      (matMulVec (v3ReadoutUnitary T hN n) (xorSlice H (v3Embed T hN n H st_pre)))
      (matMulVec (v3ReadoutUnitary T hN n) (v3Embed T hN n H (v3Run (v3Prob (2 ^ n)) θ (singleSwapEta T) T))) ≤
      3 * Real.sqrt z := by
    rw [vecDist_matMulVec_unitary _ hU_unit, ← hor_eq]
    exact xorSlice_v3Embed_dist_le hT hN h2TN hδ_pos H hbal hTM hδM hδN st_pre
      (preV3State_zero_vanish hT θ (by omega)) (by rw [preV3State_norm_sq θ (by omega)])
  have htri := vecDist_triangle (realSlice T hN n θ H T)
    (matMulVec (v3ReadoutUnitary T hN n) (xorSlice H (v3Embed T hN n H st_pre)))
    (matMulVec (v3ReadoutUnitary T hN n) (v3Embed T hN n H (v3Run (v3Prob (2 ^ n)) θ (singleSwapEta T) T)))
  have hcast : ((T - 1 : Nat) : ℝ) = (T : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hd1
  have hsz_nn : 0 ≤ Real.sqrt z := Real.sqrt_nonneg _
  linarith only [htri, hd1, hd2, hsz_nn]

/-- Per-`H` collision-probability lower bound on ANY `δ`-balanced truth table `H`:
    `v3FiniteMCollProb (2^n) T θ - 10 * T * √(12 T 2^n δ) ≤ sliceCollProb H (realSlice H T)`! -/
theorem balanced_sliceCollProb_ge {T N n : Nat} (hT : 2 ≤ T) (hN : 1 ≤ N) (h2TN : 2 * T < N)
    {δ : ℝ} (hδ_pos : 0 < δ) (H : Fin N → (Fin n → Bool)) (hbal : isBalanced H δ)
    (hTM : T < 2 ^ n) (hδM : 12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ ≤ 1)
    (hδN : 4 * ((2 ^ n : Nat) : ℝ) ≤ δ * (N : ℝ))
    (θ : Nat → Nat → ℝ) :
    v3FiniteMCollProb (2 ^ n) T θ -
        10 * (T : ℝ) * Real.sqrt (12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ) ≤
      sliceCollProb hN H (realSlice T hN n θ H T) := by
  set E : ℝ := 5 * (T : ℝ) * Real.sqrt (12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ)
  set P_ideal : ℝ := v3FiniteMCollProb (2 ^ n) T θ
  set P_real : ℝ := sliceCollProb hN H (realSlice T hN n θ H T)
  set v_ideal := matMulVec (v3ReadoutUnitary T hN n)
    (v3Embed T hN n H (v3Run (v3Prob (2 ^ n)) θ (singleSwapEta T) T))
  have hE_nn : 0 ≤ E := by positivity
  have hPid_nn : 0 ≤ P_ideal := by
    unfold P_ideal v3FiniteMCollProb; exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hPid_le1 : P_ideal ≤ 1 := by
    have hnorm := v3Run_norm_sq_le (T := T) (M := 2 ^ n) θ (k := T) (le_refl T)
    have hsub : P_ideal ≤ v3NormSq T (v3Run (v3Prob (2 ^ n)) θ (singleSwapEta T) T) := by
      unfold P_ideal v3FiniteMCollProb v3NormSq
      have hinc : Finset.Ico 1 T ⊆ Finset.range (T + 1) := by
        intro r hr; simp only [Finset.mem_Ico] at hr; simp only [Finset.mem_range]; omega
      calc ∑ r ∈ Finset.Ico 1 T, ((v3Run (v3Prob (2 ^ n)) θ (singleSwapEta T) T).c1 r ^ 2 +
              (v3Run (v3Prob (2 ^ n)) θ (singleSwapEta T) T).ic r ^ 2)
          ≤ ∑ r ∈ Finset.Ico 1 T, ((v3Run (v3Prob (2 ^ n)) θ (singleSwapEta T) T).u r ^ 2 +
              (v3Run (v3Prob (2 ^ n)) θ (singleSwapEta T) T).v r ^ 2 +
              (v3Run (v3Prob (2 ^ n)) θ (singleSwapEta T) T).c1 r ^ 2 +
              (v3Run (v3Prob (2 ^ n)) θ (singleSwapEta T) T).c0 r ^ 2 +
              (v3Run (v3Prob (2 ^ n)) θ (singleSwapEta T) T).ic r ^ 2) :=
            Finset.sum_le_sum fun r _ => by
              linarith only [sq_nonneg ((v3Run (v3Prob (2 ^ n)) θ (singleSwapEta T) T).u r),
                sq_nonneg ((v3Run (v3Prob (2 ^ n)) θ (singleSwapEta T) T).v r),
                sq_nonneg ((v3Run (v3Prob (2 ^ n)) θ (singleSwapEta T) T).c0 r)]
        _ ≤ ∑ r ∈ Finset.range (T + 1), _ := Finset.sum_le_sum_of_subset_of_nonneg hinc (fun _ _ _ => by positivity)
    linarith only [hsub, hnorm]
  have hsq_le1 : Real.sqrt P_ideal ≤ 1 := by
    calc Real.sqrt P_ideal ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hPid_le1
      _ = 1 := Real.sqrt_one
  have hrev := sliceCollProb_sqrt_sub_dist_le hN H (realSlice T hN n θ H T) v_ideal
  have hdist := realSlice_T_dist_le hT hN h2TN hδ_pos H hbal hTM hδM hδN θ
  have hcoll := v3ReadoutUnitary_v3Embed_coll_ge hT hN h2TN hδ_pos H hbal hTM hδM hδN θ
  have hsqrt_lb : Real.sqrt P_ideal - E ≤ Real.sqrt P_real := by
    have h1 : Real.sqrt P_ideal ≤ Real.sqrt (sliceCollProb hN H v_ideal) := Real.sqrt_le_sqrt hcoll
    change vecDist (realSlice T hN n θ H T) v_ideal ≤ E at hdist
    change Real.sqrt (sliceCollProb hN H v_ideal) - vecDist (realSlice T hN n θ H T) v_ideal ≤ Real.sqrt P_real at hrev
    linarith only [hrev, hdist, h1]
  by_cases hle : E ≤ Real.sqrt P_ideal
  · have hsq := pow_le_pow_left₀ (by linarith only [hle]) hsqrt_lb 2
    rw [Real.sq_sqrt (sliceCollProb_nonneg hN H _), sub_sq, Real.sq_sqrt hPid_nn] at hsq
    have h2e : 2 * Real.sqrt P_ideal * E ≤ 2 * E := by nlinarith only [hsq_le1, hE_nn]
    have h2E_eq : 2 * E = 10 * (T : ℝ) * Real.sqrt (12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ) := by
      simp only [E]; ring
    nlinarith only [hsq, h2e, h2E_eq, sq_nonneg E]
  · push_neg at hle
    have hP_le : P_ideal ≤ E := by
      have h1 : Real.sqrt P_ideal * Real.sqrt P_ideal ≤ E * 1 :=
        mul_le_mul (le_of_lt hle) hsq_le1 (Real.sqrt_nonneg _) hE_nn
      rwa [Real.mul_self_sqrt hPid_nn, mul_one] at h1
    have h2E_eq : 2 * E = 10 * (T : ℝ) * Real.sqrt (12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ) := by
      simp only [E]; ring
    linarith only [hP_le, hE_nn, h2E_eq, sliceCollProb_nonneg hN H (realSlice T hN n θ H T)]

/-! ### Part 2: HEADLINE STANDARD-MODEL BITSTRING XOR-QROM DOMINANCE THEOREM -/

/-- **UNCONDITIONAL STANDARD-MODEL BITSTRING XOR-QROM DOMINANCE OVER BHT'S `4 / 27` BARRIER
    (Pure Standard Axioms `[propext, Classical.choice, Quot.sound]`):**

    For EVERY `R ≥ 10000` (`T = 2 * R`), there exists a bit-length threshold `n₀ : Nat`
    (existential in `R`) such that for EVERY output bit-length `n ≥ n₀`, there exists a
    concrete H-independent quantum collision-finding circuit `(N, U_init, U, v₀, out)` directly
    inside the literal standard `n`-bit bitstring XOR-QROM (`execStdBitstringXorQROM` /
    `stdCollisionFindProb`) with finite domain `X = Fin N` (`N = Θ(T⁶ · 2^{6n})`), finite
    ancilla `A = V3Anc (2 * R) N n`, exact unitarity `U_initᴴ * U_init = 1` and
    `∀ t, (U t)ᴴ * U t = 1`, exact normalization `∑ ‖v₀‖² = 1`, and deterministic readout
    `out : A → Fin N × Fin N`, achieving:
      `stdCollisionFindProb out (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) (2 * R))`
      `  ≥ (1484 / 10000) * (2 * R)^3 / 2^n > (4 / 27) * (2 * R)^3 / 2^n`! -/
theorem unconditional_std_bitstring_xor_qrom_beats_BHT_4_27 (R : Nat) (hR : 10000 ≤ R) :
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      ∃ (N : Nat) (_hN : 1 ≤ N)
        (U_init : Matrix (AlgIdx (V3Anc (2 * R) N n) (Fin N) (Fin n → Bool))
                         (AlgIdx (V3Anc (2 * R) N n) (Fin N) (Fin n → Bool)) ℂ)
        (U : Nat → Matrix (AlgIdx (V3Anc (2 * R) N n) (Fin N) (Fin n → Bool))
                          (AlgIdx (V3Anc (2 * R) N n) (Fin N) (Fin n → Bool)) ℂ)
        (v₀ : AlgIdx (V3Anc (2 * R) N n) (Fin N) (Fin n → Bool) → ℂ)
        (out : V3Anc (2 * R) N n → Fin N × Fin N),
        U_initᴴ * U_init = 1 ∧
        (∀ t, (U t)ᴴ * U t = 1) ∧
        (∑ p, ‖v₀ p‖ ^ 2 = 1) ∧
        (4 / 27 : ℝ) * ((2 * R : Nat) : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) <
          stdCollisionFindProb out
            (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) (2 * R)) ∧
        (1484 / 10000 : ℝ) * ((2 * R : Nat) : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) ≤
          stdCollisionFindProb out
            (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) (2 * R)) := by
  classical
  set T : Nat := 2 * R
  have hT : 2 ≤ T := by omega
  rcases stagCDF_finiteM_strictly_beats_BHT_4_27 R hR with ⟨θ, M₀, hM₀⟩
  refine ⟨max M₀ (T + 1), fun n hn => ?_⟩
  set M : Nat := 2 ^ n
  have hn_lt_M : n < M := Nat.lt_two_pow_self
  have hM₀_le : M₀ ≤ M := le_trans (le_trans (le_max_left _ _) hn) (le_of_lt hn_lt_M)
  have hTM : T < M := lt_of_le_of_lt (le_trans (le_trans (Nat.le_succ T) (le_max_right _ _)) hn) hn_lt_M
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  -- Choose explicit fiber-balance tolerance `δ` and domain size `N`:
  set δ : ℝ := 1 / (10 ^ 13 * (T : ℝ) ^ 3 * (M : ℝ) ^ 3)
  have hδ_pos : 0 < δ := by positivity
  set N : Nat := Nat.ceil (20000 / δ ^ 2) + Nat.ceil (4 * (M : ℝ) / δ) + 2 * T + 1
  have hN : 1 ≤ N := by omega
  have h2TN : 2 * T < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hδM : 12 * (T : ℝ) * (M : ℝ) * δ ≤ 1 := by
    have hrew : 12 * (T : ℝ) * (M : ℝ) * δ = 12 / (10 ^ 13 * (T : ℝ) ^ 2 * (M : ℝ) ^ 2) := by
      simp only [δ]; field_simp [ne_of_gt hT_pos, ne_of_gt hM_pos]; ring
    rw [hrew, div_le_one (by positivity)]
    have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith only [hT_ge1]
    have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_ge1]
    nlinarith only [hT2, hM2]
  have hδN : 4 * (M : ℝ) ≤ δ * (N : ℝ) := by
    have h1 : 4 * (M : ℝ) / δ ≤ (Nat.ceil (4 * (M : ℝ) / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 * (M : ℝ) / δ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (4 * (M : ℝ) / δ) ≤ N)
    have h3 : 4 * (M : ℝ) / δ ≤ (N : ℝ) := le_trans h1 h2
    rw [div_le_iff₀ hδ_pos] at h3
    linarith only [h3]
  -- Instantiate the concrete H-independent circuit `(N, 1, v3AlgUnitary, v3InitVec, v3Out)`!
  refine ⟨N, hN, 1, v3AlgUnitary T hN n θ, v3InitVec T hN n, v3Out hN,
    by simp, v3AlgUnitary_unitary T hN n (by omega) θ, v3InitVec_norm_sq T hN n, ?_⟩
  -- Error budget 1: `10 * T * √(12 * T * M * δ) ≤ (1 / 20000) * (T^3 / M)`:
  have herr_le : 10 * (T : ℝ) * Real.sqrt (12 * (T : ℝ) * (M : ℝ) * δ) ≤
      (1 / 20000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ) := by
    have h1 : (10 * (T : ℝ) * Real.sqrt (12 * (T : ℝ) * (M : ℝ) * δ)) ^ 2 ≤ (1 / (20000 * (M : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow, one_pow]
      have hlhs : 10 ^ 2 * (T : ℝ) ^ 2 * (12 * (T : ℝ) * (M : ℝ) * δ) =
          1200 / (10 ^ 13 * (M : ℝ) ^ 2) := by
        simp only [δ]; field_simp [ne_of_gt hT_pos, ne_of_gt hM_pos]; ring
      rw [hlhs, div_le_div_iff₀ (by positivity) (by positivity)]
      have hM2_nn : (0 : ℝ) ≤ (M : ℝ) ^ 2 := sq_nonneg _
      nlinarith only [hM2_nn]
    have h2 : 10 * (T : ℝ) * Real.sqrt (12 * (T : ℝ) * (M : ℝ) * δ) ≤ 1 / (20000 * (M : ℝ)) := by
      calc 10 * (T : ℝ) * Real.sqrt (12 * (T : ℝ) * (M : ℝ) * δ)
          = Real.sqrt ((10 * (T : ℝ) * Real.sqrt (12 * (T : ℝ) * (M : ℝ) * δ)) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((1 / (20000 * (M : ℝ))) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 1 / (20000 * (M : ℝ)) := Real.sqrt_sq (by positivity)
    have hT3_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ 3 := one_le_pow₀ hT_ge1
    have h3 : 1 / (20000 * (M : ℝ)) ≤ (1 / 20000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ) := by
      rw [show (1 / 20000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ) = (T : ℝ) ^ 3 / (20000 * (M : ℝ)) by ring]
      exact div_le_div_of_nonneg_right hT3_ge1 (by positivity)
    exact le_trans h2 h3
  -- Error budget 2: `1 - 1 / (δ^2 * N) ≥ 19999 / 20000`:
  have hfrac_ge : (19999 / 20000 : ℝ) ≤ 1 - 1 / (δ ^ 2 * (N : ℝ)) := by
    have h1 : 20000 / δ ^ 2 ≤ (Nat.ceil (20000 / δ ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (20000 / δ ^ 2) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (20000 / δ ^ 2) ≤ N)
    have h3 : 20000 ≤ δ ^ 2 * (N : ℝ) := by
      have := (div_le_iff₀ (by positivity : 0 < δ ^ 2)).mp (le_trans h1 h2)
      linarith only [this]
    have h4 : 1 / (δ ^ 2 * (N : ℝ)) ≤ 1 / 20000 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) h3
    linarith only [h4]
  -- Combine per-`H` lower bound on balanced `H` with Chebyshev counting `card_balanced_truth_tables_ge`!
  have hideal_ge : (1485 / 10000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ) ≤ v3FiniteMCollProb M T θ :=
    (hM₀ M hM₀_le).2
  have hbal_prob : ∀ H : Fin N → (Fin n → Bool), isBalanced H δ →
      (2969 / 20000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ) ≤ sliceCollProb hN H (realSlice T hN n θ H T) := by
    intro H hbal
    have h1 := balanced_sliceCollProb_ge hT hN h2TN hδ_pos H hbal hTM hδM hδN θ
    have h2 : (2969 / 20000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ) =
        (1485 / 10000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ) - (1 / 20000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ) := by ring
    linarith only [h1, hideal_ge, herr_le, h2]
  have havg := stdCollisionFindProb_eq_avg_realSlice T hN n θ T
  have hcheb := card_balanced_truth_tables_ge (N := N) (n := n) hN hδ_pos
  have hMN_pos : (0 : ℝ) < ((M ^ N : Nat) : ℝ) := by positivity
  have hsum_ge :
      ((Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => isBalanced H δ)).card : ℝ) *
        ((2969 / 20000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ)) ≤
      ∑ H : Fin N → (Fin n → Bool), sliceCollProb hN H (realSlice T hN n θ H T) := by
    calc ((Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => isBalanced H δ)).card : ℝ) *
            ((2969 / 20000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ))
        = ∑ _H ∈ Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => isBalanced H δ),
            ((2969 / 20000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ H ∈ Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => isBalanced H δ),
            sliceCollProb hN H (realSlice T hN n θ H T) :=
          Finset.sum_le_sum (fun H hH => hbal_prob H (Finset.mem_filter.mp hH).2)
      _ ≤ ∑ H : Fin N → (Fin n → Bool), sliceCollProb hN H (realSlice T hN n θ H T) :=
          Finset.sum_le_univ_sum_of_nonneg (fun H => sliceCollProb_nonneg hN H _)
  have h1484 : (1484 / 10000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ) ≤
      stdCollisionFindProb (v3Out hN)
        (execStdBitstringXorQROM n (v3AlgUnitary T hN n θ)
          (applyAlgUnitary 1 (uniformInitState (v3InitVec T hN n))) T) := by
    rw [havg]
    have hcoeff_nn : (0 : ℝ) ≤ (2969 / 20000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ) := by positivity
    have hmul1 : (1 - 1 / (δ ^ 2 * (N : ℝ))) * ((2969 / 20000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ)) ≤
        (1 / ((M ^ N : Nat) : ℝ)) *
          ∑ H : Fin N → (Fin n → Bool), sliceCollProb hN H (realSlice T hN n θ H T) := by
      have h1 := mul_le_mul_of_nonneg_right hcheb hcoeff_nn
      have h2 := le_trans h1 hsum_ge
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / ((M ^ N : Nat) : ℝ))
      have hcancel : (1 / ((M ^ N : Nat) : ℝ)) *
          ((1 - 1 / (δ ^ 2 * (N : ℝ))) * ((M ^ N : Nat) : ℝ) * ((2969 / 20000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ))) =
          (1 - 1 / (δ ^ 2 * (N : ℝ))) * ((2969 / 20000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ)) := by
        calc (1 / ((M ^ N : Nat) : ℝ)) *
              ((1 - 1 / (δ ^ 2 * (N : ℝ))) * ((M ^ N : Nat) : ℝ) * ((2969 / 20000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ)))
            = (1 / ((M ^ N : Nat) : ℝ) * ((M ^ N : Nat) : ℝ)) *
              ((1 - 1 / (δ ^ 2 * (N : ℝ))) * ((2969 / 20000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ))) := by ring
          _ = (1 - 1 / (δ ^ 2 * (N : ℝ))) * ((2969 / 20000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ)) := by
              rw [one_div_mul_cancel (ne_of_gt hMN_pos), one_mul]
      linarith only [h3, hcancel]
    have hmul2 : (19999 / 20000 : ℝ) * ((2969 / 20000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ)) ≤
        (1 - 1 / (δ ^ 2 * (N : ℝ))) * ((2969 / 20000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hfrac_ge hcoeff_nn
    have hnum : (1484 / 10000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ) ≤
        (19999 / 20000 : ℝ) * ((2969 / 20000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ)) := by
      have hT3M_nn : (0 : ℝ) ≤ (T : ℝ) ^ 3 / (M : ℝ) := by positivity
      have hconst : (1484 / 10000 : ℝ) ≤ (19999 / 20000 : ℝ) * (2969 / 20000 : ℝ) := by norm_num
      have hm := mul_le_mul_of_nonneg_right hconst hT3M_nn
      linarith only [hm, show (1484 / 10000 : ℝ) * ((T : ℝ) ^ 3 / (M : ℝ)) = (1484 / 10000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ) by ring,
        show (19999 / 20000 : ℝ) * (2969 / 20000 : ℝ) * ((T : ℝ) ^ 3 / (M : ℝ)) =
          (19999 / 20000 : ℝ) * ((2969 / 20000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ)) by ring]
    exact le_trans (le_trans hnum hmul2) hmul1
  have hstrict : (4 / 27 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ) < (1484 / 10000 : ℝ) * (T : ℝ) ^ 3 / (M : ℝ) := by
    apply div_lt_div_of_pos_right _ hM_pos
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  exact ⟨lt_of_lt_of_le hstrict h1484, h1484⟩

/-- **UNCONDITIONAL STANDARD-MODEL BITSTRING XOR-QROM SANDWICH THEOREM (`4/27 < 1484/10000 ≤ c* ≤ 3/8`):**
    Combines our Round 14 explicit standard-model V3 circuit dominance theorem with our Round 13
    universal `3/8` upper bound in one single headline statement directly on the literal standard
    bitstring XOR-QROM (`execStdBitstringXorQROM` / `stdCollisionFindProb`). Pure standard axioms. -/
theorem unconditional_std_bitstring_xor_qrom_sandwich_4_27_to_3_8 (R : Nat) (hR : 10000 ≤ R) :
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      (∃ (N : Nat) (_hN : 1 ≤ N)
        (U_init : Matrix (AlgIdx (V3Anc (2 * R) N n) (Fin N) (Fin n → Bool))
                         (AlgIdx (V3Anc (2 * R) N n) (Fin N) (Fin n → Bool)) ℂ)
        (U : Nat → Matrix (AlgIdx (V3Anc (2 * R) N n) (Fin N) (Fin n → Bool))
                          (AlgIdx (V3Anc (2 * R) N n) (Fin N) (Fin n → Bool)) ℂ)
        (v₀ : AlgIdx (V3Anc (2 * R) N n) (Fin N) (Fin n → Bool) → ℂ)
        (out : V3Anc (2 * R) N n → Fin N × Fin N),
        U_initᴴ * U_init = 1 ∧
        (∀ t, (U t)ᴴ * U t = 1) ∧
        (∑ p, ‖v₀ p‖ ^ 2 = 1) ∧
        (4 / 27 : ℝ) * ((2 * R : Nat) : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) <
          stdCollisionFindProb out
            (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) (2 * R)) ∧
        (1484 / 10000 : ℝ) * ((2 * R : Nat) : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) ≤
          stdCollisionFindProb out
            (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) (2 * R))) ∧
      (∀ {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
        (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ)
        (_hU_init : U_initᴴ * U_init = 1)
        (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ)
        (_hU : ∀ t, (U t)ᴴ * U t = 1)
        (v₀ : AlgIdx A X (Fin n → Bool) → ℂ)
        (_hv₀ : ∑ p, ‖v₀ p‖ ^ 2 = 1)
        (out : A → X × X),
        stdCollisionFindProb out
            (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) (2 * R)) ≤
          (Real.sqrt ((3 / 8 : ℝ) * ((2 * R : Nat) : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ)) +
            Real.sqrt (12 / ((2 ^ n : Nat) : ℝ))) ^ 2) := by
  rcases unconditional_std_bitstring_xor_qrom_beats_BHT_4_27 R hR with ⟨n₀, hn₀⟩
  exact ⟨n₀, fun n hn => ⟨hn₀ n hn, fun U_init hU_init U hU v₀ hv₀ out =>
    unconditional_std_bitstring_xor_qrom_3_8_curve n U_init hU_init U hU v₀ hv₀ (2 * R) out⟩⟩

end QROMExactConstants.StandardModelV3BeatingBHT
