/-
V3GlobalBasisExactBridge.lean
Round 15 Pillars 1 & 3 — Exact Global Orthonormal Basis Bridge on Literal Cryptographic Hash
Domains `N = 2^n` (`X = Fin (2^n)`), Completely Eliminating Round 14's `N = Θ(T^6 · 2^{6n})`
Chebyshev Domain Blowup and Extending to Arbitrary Parity-Respecting DDRA Multi-Swap Schedules `η`
and the Constant-Probability High-Query Regime `T = c · 2^{n/3}`!

Proved exclusively in pure standard axioms (`[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `Lean.ofReduceBool`, zero `native_decide`).

Key mathematical breakthroughs formalized here:
  1. **Exact Falling-Factorial Global Orthonormal Basis (`gEu, gEv, gEc1, gEc0, gEic`):**
     Defined directly on the full QROM Hilbert space `GlobalState (V3Anc T N n) (Fin N) (Fin n → Bool)`
     for EVERY `N > T` and EVERY `2^n > T` (including LITERAL `N = 2^n`!).
  2. **3 of 5 Circuit Steps Are EXACT (`= 0` Error):**
     - `uniformInitState (v3InitVec T hN n) = gV3Embed T hN n v3Init` (`= 0`)
     - `stdBitstringXorOracle n (gV3Embed st) = gV3Embed (oracleV3State (v3Prob (2^n)) st)` (`= 0`)
     - `applyAlgUnitary (v3BufUnitary ... η t_alg) (gV3Embed st) = gV3Embed (bufV3State η t_alg st)` (`= 0`,
       for EVERY parity-respecting DDRA multi-swap schedule `η`!)
     - `v3ReadoutUnitary_gV3Embed_coll_ge`: exact lower bound `≥ v3RunCollProb`.
  3. **BOTH `v3DiffUnitary` AND `v3RotUnitary` Have Error Bounded by Exact Binomial Variance (`= 1 / (N - r)`):**
     Using `sum_proj_gEc0_sq` (`∑_{τ, H} projEc0² = 1 / (N - r)`), BOTH `v3DiffUnitary` AND
     `v3RotUnitary` satisfy exact error `≤ (2 / √(N - T)) * √(∑_{r=1}^{T-1} st.c0 r ^ 2)`
     (total per-step error `≤ (4 / √(N - T)) * √(∑_{r=1}^{T-1} st.c0 r ^ 2)`).
  4. **Exact `T`-Query Stability Bounds on Literal `N = 2^n` (Small-ε AND Constant-Prob Regimes!):**
     - **Small-ε regime:** Using `v3Run_coll_norm_le` (`√(∑ c0^2) ≤ t * √(T / 2^n)`), total `L²`
       deviation over `T` queries is `≤ (2 * (T - 1) / √(2^n - T)) * √(T^3 / 2^n) = O(T^{5/2} / 2^n)`!
     - **Constant-probability / high-query regime (`T = c · 2^{n/3}`):** Using `√(∑ c0^2) ≤ 1`,
       total `L²` deviation over `T` queries is `≤ 4 * (T - 1) / √(2^n - T) = O(2^{-n/6}) → 0`!
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import QROMExactConstants.V3OperatorTransfers

namespace QROMExactConstants.V3GlobalBasisExactBridge

open Matrix BigOperators Real
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.StandardOracleCollisionFinding
  QROMExactConstants.CoherentDynamicTableBHT
  QROMExactConstants.V3CircuitUnitary
  QROMExactConstants.V3BalancedEmbedding
  QROMExactConstants.V3OperatorTransfers

/-! ### Part 1: Generalized Parity/Support & Collision-Sector Norm Bound for Arbitrary DDRA `η` -/

/-- A collision-buffer schedule `η : Nat → Nat → ℝ` is parity-respecting iff `η t r = 0`
    whenever `r % 2 = t % 2` (i.e., it only acts on the active queried parity `r % 2 ≠ t % 2`).
    Covers BOTH `singleSwapEta T` AND full multi-step DDRA Ice-Floe schedules! -/
def isParityEta (η : Nat → Nat → ℝ) : Prop :=
  ∀ t r : Nat, r % 2 = t % 2 → η t r = 0

lemma singleSwapEta_isParityEta {T : Nat} (hT : 1 ≤ T) : isParityEta (singleSwapEta T) := by
  intro t r hpar
  unfold singleSwapEta
  rw [if_neg]
  intro h
  omega

/-- General collision probability of `v3Run (v3Prob M) θ η T` for arbitrary `η`. -/
noncomputable def v3RunCollProb (M T : Nat) (θ η : Nat → Nat → ℝ) : ℝ :=
  let st := v3Run (v3Prob M) θ η T
  ∑ r ∈ Finset.Ico 1 T, (st.c1 r ^ 2 + st.ic r ^ 2)

lemma v3RunCollProb_singleSwap (M T : Nat) (θ : Nat → Nat → ℝ) :
    v3RunCollProb M T θ (singleSwapEta T) = v3FiniteMCollProb M T θ := rfl

lemma v3RunCollProb_nonneg (M T : Nat) (θ η : Nat → Nat → ℝ) :
    0 ≤ v3RunCollProb M T θ η :=
  Finset.sum_nonneg (fun _ _ => by positivity)

/-- Generalized parity, support, and zero-level vanishing invariant of `v3Run (v3Prob M) θ η t`
    for EVERY parity-respecting DDRA schedule `η` and EVERY `t ≤ T`! -/
theorem v3Run_parity_support_gen {T M : Nat} (_hT : 2 ≤ T) (θ η : Nat → Nat → ℝ)
    (hη : isParityEta η) :
    let p := v3Prob M
    ∀ t ≤ T,
      let st := v3Run p θ η t
      (∀ r, (t = 0 → 1 ≤ r → st.u r = 0 ∧ st.v r = 0 ∧ st.c1 r = 0 ∧ st.c0 r = 0 ∧ st.ic r = 0) ∧
            (1 ≤ t → t ≤ r → st.u r = 0 ∧ st.v r = 0 ∧ st.c1 r = 0 ∧ st.c0 r = 0 ∧ st.ic r = 0)) ∧
      (st.c1 0 = 0 ∧ st.c0 0 = 0 ∧ st.ic 0 = 0) ∧
      (∀ r, r % 2 ≠ t % 2 → st.u r = 0 ∧ st.c0 r = 0) ∧
      (∀ r, r % 2 = t % 2 → st.v r = 0 ∧ st.c1 r = 0) := by
  dsimp only
  have hp0 : v3Prob M 0 = 0 := by unfold v3Prob; simp
  intro t
  induction t with
  | zero =>
    intro _
    unfold v3Run v3Init; dsimp only
    refine ⟨fun r => ⟨fun _ hr => ?_, fun h => by omega⟩, ⟨rfl, rfl, rfl⟩,
      fun r hr => ?_, fun _ _ => ⟨rfl, rfl⟩⟩
    · simp [show r ≠ 0 by omega]
    · simp [show r ≠ 0 by omega]
  | succ t ih =>
    intro ht1
    rcases ih (by omega) with ⟨hsupp_ih, h0_ih, hu_par, hv_par⟩
    set st := v3Run (v3Prob M) θ η t
    have hst_next : v3Run (v3Prob M) θ η (t + 1) = v3Step (v3Prob M) θ η t st := rfl
    rw [hst_next]
    let u1 : Nat → ℝ := fun r =>
      if t = 0 then st.u r
      else if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * st.v (r - 1) + Real.cos (θ t r) * st.u r
      else st.u r
    let v1 : Nat → ℝ := fun r =>
      if t = 0 then st.v r
      else if r < t then Real.cos (θ t (r + 1)) * st.v r - Real.sin (θ t (r + 1)) * st.u (r + 1)
      else st.v r
    let c0_1 : Nat → ℝ := fun r => if t = 0 then st.c0 r else -st.c0 r
    let c1_1 : Nat → ℝ := fun r =>
      if t = 0 then st.c1 r
      else if 1 ≤ r ∧ r ≤ t then -Real.cos (η t r) * st.c1 r + Real.sin (η t r) * st.ic r
      else st.c1 r
    let ic_1 : Nat → ℝ := fun r =>
      if t = 0 then st.ic r
      else if 1 ≤ r ∧ r ≤ t then Real.sin (η t r) * st.c1 r + Real.cos (η t r) * st.ic r
      else st.ic r
    have hsupp1 : ∀ r, t + 1 ≤ r → u1 r = 0 ∧ v1 r = 0 ∧ c1_1 r = 0 ∧ c0_1 r = 0 ∧ ic_1 r = 0 := by
      intro r hr
      have hst_r : st.u r = 0 ∧ st.v r = 0 ∧ st.c1 r = 0 ∧ st.c0 r = 0 ∧ st.ic r = 0 := by
        by_cases ht0 : t = 0
        · exact (hsupp_ih r).1 ht0 (by omega)
        · exact (hsupp_ih r).2 (by omega) (by omega)
      simp only [u1, v1, c0_1, c1_1, ic_1]
      by_cases ht0 : t = 0
      · simp [ht0, hst_r.1, hst_r.2.1, hst_r.2.2.1, hst_r.2.2.2.1, hst_r.2.2.2.2]
      · simp [ht0, show ¬(1 ≤ r ∧ r ≤ t) by omega, show ¬(r < t) by omega,
              hst_r.1, hst_r.2.1, hst_r.2.2.1, hst_r.2.2.2.1, hst_r.2.2.2.2]
    have hzero1 : c1_1 0 = 0 ∧ c0_1 0 = 0 ∧ ic_1 0 = 0 := by
      simp only [c1_1, c0_1, ic_1]
      split_ifs <;> simp [h0_ih.1, h0_ih.2.1, h0_ih.2.2]
    have hu1_par : ∀ r, r % 2 ≠ t % 2 → u1 r = 0 := by
      intro r hr; simp only [u1]
      split_ifs with ht0 hrange
      · exact (hu_par r hr).1
      · rw [(hv_par (r - 1) (by omega)).1, (hu_par r hr).1]; ring
      · exact (hu_par r hr).1
    have hv1_par : ∀ r, r % 2 = t % 2 → v1 r = 0 := by
      intro r hr; simp only [v1]
      split_ifs with ht0 hlt
      · exact (hv_par r hr).1
      · rw [(hv_par r hr).1, (hu_par (r + 1) (by omega)).1]; ring
      · exact (hv_par r hr).1
    have hc0_1_par : ∀ r, r % 2 ≠ t % 2 → c0_1 r = 0 := by
      intro r hr; simp only [c0_1]; split_ifs <;> simp [(hu_par r hr).2]
    have hc1_1_par : ∀ r, r % 2 = t % 2 → c1_1 r = 0 := by
      intro r hr; simp only [c1_1]; split_ifs
      · exact (hv_par r hr).2
      · rw [hη t r hr, Real.sin_zero, (hv_par r hr).2]; ring
      · exact (hv_par r hr).2
    refine ⟨fun r => ⟨fun h => by omega, fun _ hr => ?_⟩, ?_, fun r hr => ?_, fun r hr => ?_⟩
    · rcases hsupp1 r hr with ⟨h1, h2, h3, h4, h5⟩
      unfold v3Step; dsimp only
      change Real.sqrt (1 - v3Prob M r) * v1 r + Real.sqrt (v3Prob M r) * c1_1 r = 0 ∧
             Real.sqrt (1 - v3Prob M r) * u1 r + Real.sqrt (v3Prob M r) * c0_1 r = 0 ∧
             Real.sqrt (v3Prob M r) * u1 r - Real.sqrt (1 - v3Prob M r) * c0_1 r = 0 ∧
             Real.sqrt (v3Prob M r) * v1 r - Real.sqrt (1 - v3Prob M r) * c1_1 r = 0 ∧
             ic_1 r = 0
      rw [h1, h2, h3, h4, h5]; simp
    · unfold v3Step; dsimp only
      change (Real.sqrt (v3Prob M 0) * u1 0 - Real.sqrt (1 - v3Prob M 0) * c0_1 0 = 0) ∧
             (Real.sqrt (v3Prob M 0) * v1 0 - Real.sqrt (1 - v3Prob M 0) * c1_1 0 = 0) ∧
             ic_1 0 = 0
      rw [hp0, Real.sqrt_zero, hzero1.1, hzero1.2.1, hzero1.2.2]; simp
    · unfold v3Step; dsimp only
      change (Real.sqrt (1 - v3Prob M r) * v1 r + Real.sqrt (v3Prob M r) * c1_1 r = 0) ∧
             (Real.sqrt (v3Prob M r) * v1 r - Real.sqrt (1 - v3Prob M r) * c1_1 r = 0)
      rw [hv1_par r (by omega), hc1_1_par r (by omega)]; simp
    · unfold v3Step; dsimp only
      change (Real.sqrt (1 - v3Prob M r) * u1 r + Real.sqrt (v3Prob M r) * c0_1 r = 0) ∧
             (Real.sqrt (v3Prob M r) * u1 r - Real.sqrt (1 - v3Prob M r) * c0_1 r = 0)
      rw [hu1_par r (by omega), hc0_1_par r (by omega)]; simp

/-- Elementary Euclidean triangle inequality on finite real sums (`Finset`). -/
private lemma sqrt_sum_add_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have ha_nn : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb_nn : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hcross : ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
    by_cases hnn : 0 ≤ ∑ i ∈ s, a i * b i
    · have hsq : (∑ i ∈ s, a i * b i) ^ 2 ≤ (Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]; exact hcs
      calc ∑ i ∈ s, a i * b i
          = Real.sqrt ((∑ i ∈ s, a i * b i) ^ 2) := (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt ((Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) :=
            Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · exact le_trans (le_of_not_ge hnn) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hexp : ∑ i ∈ s, (a i + b i) ^ 2 =
      (∑ i ∈ s, a i ^ 2) + 2 * (∑ i ∈ s, a i * b i) + (∑ i ∈ s, b i ^ 2) := by
    have hpt : ∀ i, (a i + b i) ^ 2 = a i ^ 2 + 2 * (a i * b i) + b i ^ 2 := fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq_le : ∑ i ∈ s, (a i + b i) ^ 2 ≤ (Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]; linarith only [hcross]
  calc Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Exact `L²` collision-sector norm bound for `v3Run (v3Prob M) θ η t` (`t ≤ T ≤ M`):
    after `t` queries, the collision sector `(c1, c0, ic)` has `L²` norm at most `t * √(T / M)`
    (and trivially at most `1` by exact unitarity)! -/
theorem v3Run_coll_norm_le {T M : Nat} (hT : 1 ≤ T) (hTM : T ≤ M) (θ η : Nat → Nat → ℝ) :
    ∀ t ≤ T,
      let st := v3Run (v3Prob M) θ η t
      Real.sqrt (∑ r ∈ Finset.range (T + 1), (st.c1 r ^ 2 + st.c0 r ^ 2 + st.ic r ^ 2)) ≤
        (t : ℝ) * Real.sqrt ((T : ℝ) / (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hp_mem : ∀ r, 0 ≤ v3Prob M r ∧ v3Prob M r ≤ 1 := fun r => by
    unfold v3Prob; exact ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hp_le : ∀ r ≤ T, v3Prob M r ≤ (T : ℝ) / (M : ℝ) := fun r hr => by
    unfold v3Prob
    exact le_trans (min_le_left _ _) (div_le_div_of_nonneg_right (by exact_mod_cast hr) (le_of_lt hM_pos))
  intro t
  induction t with
  | zero =>
    intro _; unfold v3Run v3Init; simp
  | succ t ih =>
    intro ht1
    have hih := ih (by omega)
    set st := v3Run (v3Prob M) θ η t
    -- Exact unitarity of `st` and `alg`:
    have hnorm_st : v3NormSq T st = 1 := by
      have hgen : ∀ k ≤ T, v3NormSq T (v3Run (v3Prob M) θ η k) = 1 := by
        intro k; induction k with
        | zero => intro _; unfold v3Run v3NormSq v3Init; simp
        | succ k ihk => intro hk; unfold v3Run; rw [v3Step_norm_sq (by omega) hp_mem θ η, ihk (by omega)]
      exact hgen t (by omega)
    let u1 : Nat → ℝ := fun r =>
      if t = 0 then st.u r
      else if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * st.v (r - 1) + Real.cos (θ t r) * st.u r else st.u r
    let v1 : Nat → ℝ := fun r =>
      if t = 0 then st.v r
      else if r < t then Real.cos (θ t (r + 1)) * st.v r - Real.sin (θ t (r + 1)) * st.u (r + 1) else st.v r
    let c0_1 : Nat → ℝ := fun r => if t = 0 then st.c0 r else -st.c0 r
    let c1_1 : Nat → ℝ := fun r =>
      if t = 0 then st.c1 r
      else if 1 ≤ r ∧ r ≤ t then -Real.cos (η t r) * st.c1 r + Real.sin (η t r) * st.ic r else st.c1 r
    let ic_1 : Nat → ℝ := fun r =>
      if t = 0 then st.ic r
      else if 1 ≤ r ∧ r ≤ t then Real.sin (η t r) * st.c1 r + Real.cos (η t r) * st.ic r else st.ic r
    -- Collision-sector norm is preserved by `(c0_1, c1_1, ic_1)`:
    have hci_eq : ∑ r ∈ Finset.range (T + 1), (c1_1 r ^ 2 + c0_1 r ^ 2 + ic_1 r ^ 2) =
        ∑ r ∈ Finset.range (T + 1), (st.c1 r ^ 2 + st.c0 r ^ 2 + st.ic r ^ 2) := by
      apply Finset.sum_congr rfl; intro r _
      dsimp only [c1_1, c0_1, ic_1]
      split_ifs
      · rfl
      · have hrf := refl2x2_norm_sq (η t r) (st.c1 r) (st.ic r); linarith [neg_sq (st.c0 r)]
      · linarith [neg_sq (st.c0 r)]
    -- Non-collision norm `∑ (u1^2 + v1^2) ≤ 1`:
    have huv_le1 : ∑ r ∈ Finset.range (T + 1), (u1 r ^ 2 + v1 r ^ 2) ≤ 1 := by
      have htot : ∑ r ∈ Finset.range (T + 1), (u1 r ^ 2 + v1 r ^ 2 + c1_1 r ^ 2 + c0_1 r ^ 2 + ic_1 r ^ 2) = 1 := by
        have hstep := v3Step_norm_sq (K := T) (t := t) (by omega) hp_mem θ η st
        rw [hnorm_st] at hstep
        rw [← hstep]; unfold v3NormSq v3Step; dsimp only
        apply Finset.sum_congr rfl; intro r _
        have h4 := oracle4x4_norm_sq (hp_mem r).1 (hp_mem r).2 (u1 r) (v1 r) (c1_1 r) (c0_1 r)
        dsimp only at h4; linarith only [h4]
      have hci_nn : 0 ≤ ∑ r ∈ Finset.range (T + 1), (c1_1 r ^ 2 + c0_1 r ^ 2 + ic_1 r ^ 2) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      have hsplit : ∑ r ∈ Finset.range (T + 1), (u1 r ^ 2 + v1 r ^ 2 + c1_1 r ^ 2 + c0_1 r ^ 2 + ic_1 r ^ 2) =
          (∑ r ∈ Finset.range (T + 1), (u1 r ^ 2 + v1 r ^ 2)) +
          (∑ r ∈ Finset.range (T + 1), (c1_1 r ^ 2 + c0_1 r ^ 2 + ic_1 r ^ 2)) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _; ring
      linarith only [htot, hsplit, hci_nn]
    -- Apply Minkowski on `Finset.range (T + 1) × Fin 3`!
    let A : Nat × Fin 3 → ℝ := fun q => match q.2 with
      | ⟨0, _⟩ => Real.sqrt (v3Prob M q.1) * u1 q.1
      | ⟨1, _⟩ => Real.sqrt (v3Prob M q.1) * v1 q.1
      | ⟨2, _⟩ => 0
    let B : Nat × Fin 3 → ℝ := fun q => match q.2 with
      | ⟨0, _⟩ => -Real.sqrt (1 - v3Prob M q.1) * c0_1 q.1
      | ⟨1, _⟩ => -Real.sqrt (1 - v3Prob M q.1) * c1_1 q.1
      | ⟨2, _⟩ => ic_1 q.1
    let S : Finset (Nat × Fin 3) := (Finset.range (T + 1)) ×ˢ (Finset.univ : Finset (Fin 3))
    have hAB_sum : ∑ r ∈ Finset.range (T + 1),
        ((v3Run (v3Prob M) θ η (t + 1)).c1 r ^ 2 + (v3Run (v3Prob M) θ η (t + 1)).c0 r ^ 2 +
         (v3Run (v3Prob M) θ η (t + 1)).ic r ^ 2) = ∑ q ∈ S, (A q + B q) ^ 2 := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro r _
      rw [Fin.sum_univ_three]
      change (Real.sqrt (v3Prob M r) * u1 r - Real.sqrt (1 - v3Prob M r) * c0_1 r) ^ 2 +
             (Real.sqrt (v3Prob M r) * v1 r - Real.sqrt (1 - v3Prob M r) * c1_1 r) ^ 2 +
             ic_1 r ^ 2 = _
      dsimp only [A, B]; ring
    have hA_sq : ∑ q ∈ S, A q ^ 2 ≤ (T : ℝ) / (M : ℝ) := by
      rw [Finset.sum_product]
      calc ∑ r ∈ Finset.range (T + 1), ∑ j : Fin 3, A (r, j) ^ 2
          = ∑ r ∈ Finset.range (T + 1), (v3Prob M r * (u1 r ^ 2 + v1 r ^ 2)) := by
            apply Finset.sum_congr rfl; intro r _
            rw [Fin.sum_univ_three]; dsimp only [A]
            rw [mul_pow, mul_pow, Real.sq_sqrt (hp_mem r).1]; ring
        _ ≤ ∑ r ∈ Finset.range (T + 1), (((T : ℝ) / (M : ℝ)) * (u1 r ^ 2 + v1 r ^ 2)) := by
            apply Finset.sum_le_sum; intro r hr
            have hrT : r ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            exact mul_le_mul_of_nonneg_right (hp_le r hrT) (by positivity)
        _ = ((T : ℝ) / (M : ℝ)) * ∑ r ∈ Finset.range (T + 1), (u1 r ^ 2 + v1 r ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ ((T : ℝ) / (M : ℝ)) * 1 := mul_le_mul_of_nonneg_left huv_le1 (by positivity)
        _ = (T : ℝ) / (M : ℝ) := mul_one _
    have hB_sq : ∑ q ∈ S, B q ^ 2 ≤ ∑ r ∈ Finset.range (T + 1), (st.c1 r ^ 2 + st.c0 r ^ 2 + st.ic r ^ 2) := by
      rw [Finset.sum_product, ← hci_eq]
      apply Finset.sum_le_sum; intro r _
      rw [Fin.sum_univ_three]; dsimp only [B]
      rw [mul_pow, mul_pow, neg_sq, Real.sq_sqrt (by linarith [(hp_mem r).2])]
      have h1 : (1 - v3Prob M r) * c0_1 r ^ 2 ≤ 1 * c0_1 r ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [(hp_mem r).1]) (sq_nonneg _)
      have h2 : (1 - v3Prob M r) * c1_1 r ^ 2 ≤ 1 * c1_1 r ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [(hp_mem r).1]) (sq_nonneg _)
      linarith only [h1, h2]
    have htri := sqrt_sum_add_sq_le S A B
    have hA_le : Real.sqrt (∑ q ∈ S, A q ^ 2) ≤ Real.sqrt ((T : ℝ) / (M : ℝ)) := Real.sqrt_le_sqrt hA_sq
    have hB_le : Real.sqrt (∑ q ∈ S, B q ^ 2) ≤ (t : ℝ) * Real.sqrt ((T : ℝ) / (M : ℝ)) :=
      le_trans (Real.sqrt_le_sqrt hB_sq) hih
    dsimp only
    rw [hAB_sum]
    have hcast : ((t + 1 : Nat) : ℝ) * Real.sqrt ((T : ℝ) / (M : ℝ)) =
        Real.sqrt ((T : ℝ) / (M : ℝ)) + (t : ℝ) * Real.sqrt ((T : ℝ) / (M : ℝ)) := by push_cast; ring
    linarith only [htri, hA_le, hB_le, hcast]

/-! ### Part 2: Exact Falling-Factorial Table & Oracle Combinatorics (Zero Chebyshev!) -/

/-- All syntactically valid collision-free ordered tables of size `r` (`r ≤ T`). -/
noncomputable def validTabs (T : Nat) {N : Nat} (hN : 1 ≤ N) (n r : Nat) : Finset (RawTab T N n) :=
  Finset.univ.filter (fun τ => validTab hN τ ∧ τ.r.val = r)

/-- Truth table `H` is consistent with ordered table `τ`. -/
def consistentH {T N n : Nat} (τ : RawTab T N n) (H : Fin N → (Fin n → Bool)) : Prop :=
  ∀ i : Fin T, i.val < τ.r.val → τ.ys i = H (τ.xs i)

instance instDecidableConsistentH {T N n : Nat} (τ : RawTab T N n) (H : Fin N → (Fin n → Bool)) :
    Decidable (consistentH τ H) := by
  unfold consistentH; infer_instance

lemma card_queriedY_eq {T N n : Nat} {hN : 1 ≤ N} {τ : RawTab T N n} (hv : validTab hN τ) :
    (Finset.univ.filter (fun y : Fin n → Bool => memTabY τ y)).card = τ.r.val := by
  have hbij : Finset.univ.filter (fun y : Fin n → Bool => memTabY τ y) =
      (Finset.univ.filter (fun i : Fin T => i.val < τ.r.val)).image τ.ys := by
    ext y; simp [memTabY]
  rw [hbij, Finset.card_image_of_injOn]
  · have heq : (Finset.univ.filter (fun i : Fin T => i.val < τ.r.val)).card = (Finset.range τ.r.val).card := by
      apply Finset.card_bij (fun i _ => i.val)
      · intro i hi; simp at hi ⊢; exact hi
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro m hm; simp at hm; exact ⟨⟨m, by have := τ.r.isLt; omega⟩, by simp [hm], rfl⟩
    rw [heq, Finset.card_range]
  · intro i hi j hj hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hne
    exact hv.2.2 i j hi hj hne hxy

lemma card_unqueriedY_eq {T N n : Nat} {hN : 1 ≤ N} {τ : RawTab T N n} (hv : validTab hN τ) :
    (Finset.univ.filter (fun y : Fin n → Bool => ¬ memTabY τ y)).card = 2 ^ n - τ.r.val := by
  have hcomp := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin n → Bool)))
    (p := fun y => memTabY τ y)
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
  rw [hcard, card_queriedY_eq hv] at hcomp
  omega

/-- Exact count of valid ordered collision-free `r`-tables:
    `|validTabs T hN n r| = N.descFactorial r * (2^n).descFactorial r`! -/
lemma card_validTabs_eq {T N n : Nat} (hN : 1 ≤ N) :
    ∀ r ≤ T, (validTabs T hN n r).card = Nat.descFactorial N r * Nat.descFactorial (2 ^ n) r := by
  intro r
  induction r with
  | zero =>
    intro _
    have hsing : validTabs T hN n 0 = {emptyTab T hN n} := by
      ext τ; simp only [validTabs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hr0⟩
        cases τ with | mk rr xs ys =>
        dsimp only [validTab] at hv
        dsimp only at hr0
        unfold emptyTab
        congr 1
        · exact Fin.ext hr0
        · funext i; exact (hv.1 i (by simp [hr0])).1
        · funext i; exact (hv.1 i (by simp [hr0])).2
      · intro h; subst h; exact ⟨validTab_emptyTab T hN n, rfl⟩
    rw [hsing, Finset.card_singleton]; simp
  | succ r ih =>
    intro hrT
    have hih := ih (by omega)
    let S : Finset ((_ : RawTab T N n) × (_ : Fin N) × (Fin n → Bool)) :=
      (validTabs T hN n r).sigma fun τ =>
        (Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x)).sigma fun _ =>
          Finset.univ.filter (fun y : Fin n → Bool => ¬ memTabY τ y)
    have hcard_S : S.card = (validTabs T hN n r).card * (N - r) * (2 ^ n - r) := by
      simp only [S, Finset.card_sigma]
      have hinner : ∀ τ ∈ validTabs T hN n r,
          ∑ _x ∈ Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x),
            (Finset.univ.filter (fun y : Fin n → Bool => ¬ memTabY τ y)).card = (N - r) * (2 ^ n - r) := by
        intro τ hτ
        rcases (Finset.mem_filter.mp hτ).2 with ⟨hv, hreq⟩
        rw [Finset.sum_const, smul_eq_mul, card_unqueried_eq hv, card_unqueriedY_eq hv, hreq]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]; ring
    have hbij : (validTabs T hN n (r + 1)).card = S.card := by
      symm
      apply Finset.card_bij (fun q hq =>
        extTab q.1 (by
          have h1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).1).2.2
          omega) q.2.1 q.2.2)
      · intro q hq
        rcases Finset.mem_sigma.mp hq with ⟨hτ, hxy⟩
        rcases Finset.mem_sigma.mp hxy with ⟨hx, hy⟩
        rcases (Finset.mem_filter.mp hτ).2 with ⟨hv, hreq⟩
        simp only [validTabs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨validTab_extTab hv _ (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2, by simp [extTab, hreq]⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        have hv₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq₁).1).2.1
        have hv₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq₂).1).2.1
        have hr₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq₁).1).2.2
        have hr₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq₂).1).2.2
        have hpop : q₁.1 = q₂.1 := by
          have h := congrArg (fun τ : RawTab T N n => if h1 : 1 ≤ τ.r.val then popTab hN τ h1 else emptyTab T hN n) heq
          dsimp only at h
          rw [dif_pos (by simp [extTab]), dif_pos (by simp [extTab]),
              popTab_extTab hv₁, popTab_extTab hv₂] at h
          exact h
        have hx : q₁.2.1 = q₂.2.1 := by
          have h := congrArg (fun τ : RawTab T N n => τ.xs ⟨r, by omega⟩) heq
          dsimp only [extTab] at h
          have h1 : (⟨r, by omega⟩ : Fin T) = ⟨q₁.1.r.val, by omega⟩ := Fin.ext hr₁.symm
          have h2 : (⟨r, by omega⟩ : Fin T) = ⟨q₂.1.r.val, by omega⟩ := Fin.ext hr₂.symm
          rw [h1, Function.update_self] at h
          rw [← h1, h2, Function.update_self] at h
          exact h
        have hy : q₁.2.2 = q₂.2.2 := by
          have h := congrArg (fun τ : RawTab T N n => τ.ys ⟨r, by omega⟩) heq
          dsimp only [extTab] at h
          have h1 : (⟨r, by omega⟩ : Fin T) = ⟨q₁.1.r.val, by omega⟩ := Fin.ext hr₁.symm
          have h2 : (⟨r, by omega⟩ : Fin T) = ⟨q₂.1.r.val, by omega⟩ := Fin.ext hr₂.symm
          rw [h1, Function.update_self] at h
          rw [← h1, h2, Function.update_self] at h
          exact h
        cases q₁ with | mk t1 p1 => cases p1 with | mk x1 y1 =>
        cases q₂ with | mk t2 p2 => cases p2 with | mk x2 y2 =>
        dsimp only at hpop hx hy; subst hpop; subst hx; subst hy; rfl
      · intro τ' hτ'
        rcases (Finset.mem_filter.mp hτ').2 with ⟨hv', hr'⟩
        have hge1 : 1 ≤ τ'.r.val := by omega
        rcases validTab_popTab hv' hge1 with ⟨hvp, hnx, hny⟩
        let idx : Fin T := ⟨τ'.r.val - 1, by omega⟩
        refine ⟨⟨popTab hN τ' hge1, τ'.xs idx, τ'.ys idx⟩, ?_, extTab_popTab hge1⟩
        refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_sigma.mpr ⟨?_, ?_⟩⟩
        · simp only [validTabs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hvp, by simp [popTab, hr']⟩
        · simp [hnx, idx]
        · simp [hny, idx]
    rw [hbij, hcard_S, hih, Nat.descFactorial_succ, Nat.descFactorial_succ]; ring

/-- Exact count of truth tables `H` consistent with a valid table `τ`: `(2^n)^(N - τ.r.val)`. -/
lemma card_consistentH_eq {T N n : Nat} {hN : 1 ≤ N} {τ : RawTab T N n} (hv : validTab hN τ) :
    (Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => consistentH τ H)).card =
      (2 ^ n) ^ (N - τ.r.val) := by
  classical
  let e : {H : Fin N → (Fin n → Bool) // consistentH τ H} ≃
      ({x : Fin N // ¬ memTabX τ x} → (Fin n → Bool)) :=
    { toFun := fun ⟨H, _⟩ x => H x.val
      invFun := fun g =>
        ⟨fun x => if hx : memTabX τ x then τ.ys (Classical.choose hx) else g ⟨x, hx⟩, by
          intro i hi
          have hx : memTabX τ (τ.xs i) := ⟨i, hi, rfl⟩
          dsimp only
          rw [dif_pos hx]
          have hspec := Classical.choose_spec hx
          have heq : Classical.choose hx = i := by
            by_contra hne
            exact hv.2.1 _ _ hspec.1 hi hne hspec.2
          rw [heq]⟩
      left_inv := fun ⟨H, hH⟩ => by
        apply Subtype.ext; funext x; dsimp only
        by_cases hx : memTabX τ x
        · rw [dif_pos hx]
          have hspec := Classical.choose_spec hx
          rw [hH _ hspec.1, hspec.2]
        · rw [dif_neg hx]
      right_inv := fun g => by funext ⟨x, hx⟩; dsimp only; rw [dif_neg hx] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun]
  have hcard_dom : Fintype.card {x : Fin N // ¬ memTabX τ x} = N - τ.r.val := by
    rw [Fintype.card_subtype]; exact card_unqueried_eq hv
  rw [hcard_dom]; simp

/-- Exact count of `H` consistent with `τ` and satisfying `H x = y` (`¬ memTabX τ x`): `(2^n)^(N - τ.r.val - 1)`. -/
lemma card_consistentH_eval_eq {T N n : Nat} {hN : 1 ≤ N} {τ : RawTab T N n} (hv : validTab hN τ)
    {x : Fin N} (hx : ¬ memTabX τ x) (y : Fin n → Bool) :
    (Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => consistentH τ H ∧ H x = y)).card =
      (2 ^ n) ^ (N - τ.r.val - 1) := by
  classical
  let e : {H : Fin N → (Fin n → Bool) // consistentH τ H ∧ H x = y} ≃
      ({z : Fin N // ¬ memTabX τ z ∧ z ≠ x} → (Fin n → Bool)) :=
    { toFun := fun ⟨H, _⟩ z => H z.val
      invFun := fun g =>
        ⟨fun z => if hz : memTabX τ z then τ.ys (Classical.choose hz)
                  else if hzx : z = x then y else g ⟨z, ⟨hz, hzx⟩⟩,
         ⟨by intro i hi
             have hm : memTabX τ (τ.xs i) := ⟨i, hi, rfl⟩
             dsimp only; rw [dif_pos hm]
             have hspec := Classical.choose_spec hm
             have heq : Classical.choose hm = i := by
               by_contra hne; exact hv.2.1 _ _ hspec.1 hi hne hspec.2
             rw [heq],
          by dsimp only; rw [dif_neg hx, dif_pos rfl]⟩⟩
      left_inv := fun ⟨H, hH, hHx⟩ => by
        apply Subtype.ext; funext z; dsimp only
        by_cases hz : memTabX τ z
        · rw [dif_pos hz]; have hspec := Classical.choose_spec hz; rw [hH _ hspec.1, hspec.2]
        · rw [dif_neg hz]
          by_cases hzx : z = x
          · subst hzx; rw [dif_pos rfl, hHx]
          · rw [dif_neg hzx]
      right_inv := fun g => by funext ⟨z, hz1, hz2⟩; dsimp only; rw [dif_neg hz1, dif_neg hz2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun]
  have hcard_dom : Fintype.card {z : Fin N // ¬ memTabX τ z ∧ z ≠ x} = N - τ.r.val - 1 := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun z : Fin N => ¬ memTabX τ z ∧ z ≠ x) =
        (Finset.univ.filter (fun z : Fin N => ¬ memTabX τ z)).erase x := by
      ext z; simp [Finset.mem_erase, and_comm]
    have hx_mem : x ∈ Finset.univ.filter (fun z : Fin N => ¬ memTabX τ z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    rw [hfilt, Finset.card_erase_of_mem hx_mem, card_unqueried_eq hv]
  rw [hcard_dom]; simp

/-- Exact count of `H` consistent with `τ` and satisfying `H x₁ = y₁ ∧ H x₂ = y₂` (`x₁ ≠ x₂`, both `∉ τ`):
    `(2^n)^(N - τ.r.val - 2)`. -/
lemma card_consistentH_eval2_eq {T N n : Nat} {hN : 1 ≤ N} {τ : RawTab T N n} (hv : validTab hN τ)
    {x₁ x₂ : Fin N} (hx₁ : ¬ memTabX τ x₁) (hx₂ : ¬ memTabX τ x₂) (hne : x₁ ≠ x₂)
    (y₁ y₂ : Fin n → Bool) :
    (Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => consistentH τ H ∧ H x₁ = y₁ ∧ H x₂ = y₂)).card =
      (2 ^ n) ^ (N - τ.r.val - 2) := by
  classical
  let e : {H : Fin N → (Fin n → Bool) // consistentH τ H ∧ H x₁ = y₁ ∧ H x₂ = y₂} ≃
      ({z : Fin N // ¬ memTabX τ z ∧ z ≠ x₁ ∧ z ≠ x₂} → (Fin n → Bool)) :=
    { toFun := fun ⟨H, _⟩ z => H z.val
      invFun := fun g =>
        ⟨fun z => if hz : memTabX τ z then τ.ys (Classical.choose hz)
                  else if hz1 : z = x₁ then y₁
                  else if hz2 : z = x₂ then y₂
                  else g ⟨z, ⟨hz, hz1, hz2⟩⟩,
         ⟨by intro i hi
             have hm : memTabX τ (τ.xs i) := ⟨i, hi, rfl⟩
             dsimp only; rw [dif_pos hm]
             have hspec := Classical.choose_spec hm
             have heq : Classical.choose hm = i := by
               by_contra hne'; exact hv.2.1 _ _ hspec.1 hi hne' hspec.2
             rw [heq],
          by dsimp only; rw [dif_neg hx₁, dif_pos rfl],
          by dsimp only; rw [dif_neg hx₂, dif_neg hne.symm, dif_pos rfl]⟩⟩
      left_inv := fun ⟨H, hH, h1, h2⟩ => by
        apply Subtype.ext; funext z; dsimp only
        by_cases hz : memTabX τ z
        · rw [dif_pos hz]; have hspec := Classical.choose_spec hz; rw [hH _ hspec.1, hspec.2]
        · rw [dif_neg hz]
          by_cases hz1 : z = x₁
          · subst hz1; rw [dif_pos rfl, h1]
          · rw [dif_neg hz1]
            by_cases hz2 : z = x₂
            · subst hz2; rw [dif_pos rfl, h2]
            · rw [dif_neg hz2]
      right_inv := fun g => by funext ⟨z, hz0, hz1, hz2⟩; dsimp only; rw [dif_neg hz0, dif_neg hz1, dif_neg hz2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun]
  have hcard_dom : Fintype.card {z : Fin N // ¬ memTabX τ z ∧ z ≠ x₁ ∧ z ≠ x₂} = N - τ.r.val - 2 := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun z : Fin N => ¬ memTabX τ z ∧ z ≠ x₁ ∧ z ≠ x₂) =
        ((Finset.univ.filter (fun z : Fin N => ¬ memTabX τ z)).erase x₁).erase x₂ := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
    have hx₁_mem : x₁ ∈ Finset.univ.filter (fun z : Fin N => ¬ memTabX τ z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁⟩
    have hx₂_mem : x₂ ∈ (Finset.univ.filter (fun z : Fin N => ¬ memTabX τ z)).erase x₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₂⟩⟩
    rw [hfilt, Finset.card_erase_of_mem hx₂_mem, Finset.card_erase_of_mem hx₁_mem, card_unqueried_eq hv]
    omega
  rw [hcard_dom]; simp

/-- Exact binomial variance identity for the colliding count among unqueried inputs `x ∉ τ`
    averaged over all `H` consistent with a valid table `τ` (`r < N`, `r ≤ 2^n`). -/
lemma sum_consistentH_coll_var {T N n : Nat} {hN : 1 ≤ N} {τ : RawTab T N n}
    (hv : validTab hN τ) (hrN : τ.r.val < N) (hrM : τ.r.val ≤ 2 ^ n) :
    let M : Nat := 2 ^ n
    let p : ℝ := (τ.r.val : ℝ) / (M : ℝ)
    ∑ H ∈ Finset.univ.filter (consistentH τ),
      (∑ x ∈ Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x),
        ((if memTabY τ (H x) then (1 : ℝ) else 0) - p)) ^ 2 =
      ((M ^ (N - τ.r.val) : Nat) : ℝ) * ((N - τ.r.val : Nat) : ℝ) * p * (1 - p) := by
  dsimp only
  classical
  set M : Nat := 2 ^ n
  set p : ℝ := (τ.r.val : ℝ) / (M : ℝ)
  set U : Finset (Fin N) := Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x)
  set C : Finset (Fin N → (Fin n → Bool)) := Finset.univ.filter (consistentH τ)
  let f : (Fin n → Bool) → ℝ := fun y => (if memTabY τ y then (1 : ℝ) else 0) - p
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsum_f : ∑ y : Fin n → Bool, f y = 0 := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : ∑ y : Fin n → Bool, (if memTabY τ y then (1 : ℝ) else 0) = (τ.r.val : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_queriedY_eq hv]
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (M : ℝ) := by simp [M]
    rw [h1, hcard]; simp only [p]; field_simp [ne_of_gt hM_pos]
  have hsum_f2 : ∑ y : Fin n → Bool, f y ^ 2 = (M : ℝ) * p * (1 - p) := by
    have hpt : ∀ y : Fin n → Bool, f y ^ 2 = (if memTabY τ y then (1 - p) ^ 2 else p ^ 2) := fun y => by
      simp only [f]; split_ifs <;> ring
    simp_rw [hpt]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Bool)) (fun y => memTabY τ y)]
    have h1 : ∑ y ∈ Finset.univ.filter (fun y => memTabY τ y), (if memTabY τ y then (1 - p) ^ 2 else p ^ 2) =
        (τ.r.val : ℝ) * (1 - p) ^ 2 := by
      have : ∀ y ∈ Finset.univ.filter (fun y => memTabY τ y),
          (if memTabY τ y then (1 - p) ^ 2 else p ^ 2) = (1 - p) ^ 2 := fun y hy => if_pos (Finset.mem_filter.mp hy).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, card_queriedY_eq hv]
    have h2 : ∑ y ∈ Finset.univ.filter (fun y => ¬ memTabY τ y), (if memTabY τ y then (1 - p) ^ 2 else p ^ 2) =
        ((M - τ.r.val : Nat) : ℝ) * p ^ 2 := by
      have : ∀ y ∈ Finset.univ.filter (fun y => ¬ memTabY τ y),
          (if memTabY τ y then (1 - p) ^ 2 else p ^ 2) = p ^ 2 := fun y hy => if_neg (Finset.mem_filter.mp hy).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, card_unqueriedY_eq hv]
    rw [h1, h2, Nat.cast_sub hrM]
    simp only [p]; field_simp [ne_of_gt hM_pos]; ring
  -- Expand `(∑_{x ∈ U} f (H x))^2 = ∑_{x₁ ∈ U} ∑_{x₂ ∈ U} f (H x₁) * f (H x₂)` and swap sums!
  have hexp : ∑ H ∈ C, (∑ x ∈ U, f (H x)) ^ 2 =
      ∑ x₁ ∈ U, ∑ x₂ ∈ U, ∑ H ∈ C, f (H x₁) * f (H x₂) := by
    have hpt : ∀ H ∈ C, (∑ x ∈ U, f (H x)) ^ 2 = ∑ x₁ ∈ U, ∑ x₂ ∈ U, f (H x₁) * f (H x₂) := fun H _ => by
      rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro x₁ _; rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x₁ _; exact Finset.sum_comm
  rw [hexp]
  -- Evaluate inner sum for `x₁ = x₂` vs `x₁ ≠ x₂`!
  have hinner : ∀ x₁ ∈ U, ∀ x₂ ∈ U,
      ∑ H ∈ C, f (H x₁) * f (H x₂) =
      if x₁ = x₂ then ((M ^ (N - τ.r.val) : Nat) : ℝ) * p * (1 - p) else 0 := by
    intro x₁ hx₁ x₂ hx₂
    have hnx₁ : ¬ memTabX τ x₁ := (Finset.mem_filter.mp hx₁).2
    have hnx₂ : ¬ memTabX τ x₂ := (Finset.mem_filter.mp hx₂).2
    by_cases heq : x₁ = x₂
    · subst heq; rw [if_pos rfl]
      -- Group `H ∈ C` by `y = H x₁`!
      have hgrp : ∑ H ∈ C, f (H x₁) * f (H x₁) =
          ∑ y : Fin n → Bool, ∑ H ∈ C.filter (fun H => H x₁ = y), f y ^ 2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun H => H x₁) (t := (Finset.univ : Finset (Fin n → Bool)))
              (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro y _
        apply Finset.sum_congr rfl; intro H hH
        rw [(Finset.mem_filter.mp hH).2, sq]
      rw [hgrp]
      have hcard_f : ∀ y : Fin n → Bool,
          (C.filter (fun H => H x₁ = y)).card = M ^ (N - τ.r.val - 1) := fun y => by
        have hfeq : C.filter (fun H => H x₁ = y) =
            Finset.univ.filter (fun H => consistentH τ H ∧ H x₁ = y) := by
          ext H; simp [C]
        rw [hfeq]; exact card_consistentH_eval_eq hv hnx₁ y
      simp_rw [Finset.sum_const, nsmul_eq_mul, hcard_f, ← Finset.mul_sum, hsum_f2]
      have hpow : M ^ (N - τ.r.val) = M ^ (N - τ.r.val - 1) * M := by
        have : N - τ.r.val = (N - τ.r.val - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      rw [hpow, Nat.cast_mul]; ring
    · rw [if_neg heq]
      -- Group `H ∈ C` by `(H x₁, H x₂)`!
      have hgrp : ∑ H ∈ C, f (H x₁) * f (H x₂) =
          ∑ y : (Fin n → Bool) × (Fin n → Bool),
            ∑ H ∈ C.filter (fun H => (H x₁, H x₂) = y), f y.1 * f y.2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun H => (H x₁, H x₂))
              (t := (Finset.univ : Finset ((Fin n → Bool) × (Fin n → Bool))))
              (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro y _
        apply Finset.sum_congr rfl; intro H hH
        have hpair := (Finset.mem_filter.mp hH).2
        rw [← congrArg Prod.fst hpair, ← congrArg Prod.snd hpair]
      rw [hgrp]
      have hcard_f : ∀ y : (Fin n → Bool) × (Fin n → Bool),
          (C.filter (fun H => (H x₁, H x₂) = y)).card = M ^ (N - τ.r.val - 2) := fun ⟨y₁, y₂⟩ => by
        have hfeq : C.filter (fun H => (H x₁, H x₂) = (y₁, y₂)) =
            Finset.univ.filter (fun H => consistentH τ H ∧ H x₁ = y₁ ∧ H x₂ = y₂) := by
          ext H; simp [C, Prod.mk.injEq]
        rw [hfeq]; exact card_consistentH_eval2_eq hv hnx₁ hnx₂ heq y₁ y₂
      simp_rw [Finset.sum_const, nsmul_eq_mul, hcard_f, ← Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hsum_f, mul_zero, Finset.sum_const_zero, mul_zero]
  have hsum2 : ∀ x₁ ∈ U, ∑ x₂ ∈ U, ∑ H ∈ C, f (H x₁) * f (H x₂) =
      ((M ^ (N - τ.r.val) : Nat) : ℝ) * p * (1 - p) := by
    intro x₁ hx₁
    rw [Finset.sum_congr rfl (fun x₂ hx₂ => hinner x₁ hx₁ x₂ hx₂)]
    simp [hx₁]
  rw [Finset.sum_congr rfl hsum2, Finset.sum_const, nsmul_eq_mul, card_unqueried_eq hv]
  ring

/-! ### Part 3: Global Orthonormal Basis (`gEu, gEv, gEc1, gEc0, gEic`), `gV3Embed`, and Generalized Circuit -/

section GlobalBasis

/-- Generalized `T`-query H-independent algorithm unitary sequence `v3AlgUnitaryGen` supporting
    ANY collision-buffer schedule `η` (both `singleSwapEta T` and full DDRA multi-swap `η`). -/
noncomputable def v3AlgUnitaryGen (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat)
    (θ η : Nat → Nat → ℝ) (t : Nat) : Matrix (V3Idx T N n) (V3Idx T N n) ℂ :=
  if t + 1 < T then
    v3RotUnitary T hN n θ (t + 1) * v3DiffUnitary T hN n (t + 1) * v3BufUnitary T hN n η (t + 1)
  else if t + 1 = T then
    v3ReadoutUnitary T hN n
  else 1

lemma v3AlgUnitaryGen_singleSwap (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat) (θ : Nat → Nat → ℝ) :
    v3AlgUnitaryGen T hN n θ (singleSwapEta T) = v3AlgUnitary T hN n θ := rfl

theorem v3AlgUnitaryGen_unitary (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat) (hTN : T < N)
    (θ η : Nat → Nat → ℝ) (t : Nat) :
    (v3AlgUnitaryGen T hN n θ η t)ᴴ * v3AlgUnitaryGen T hN n θ η t = 1 := by
  unfold v3AlgUnitaryGen
  split_ifs
  · set U1 := v3RotUnitary T hN n θ (t + 1)
    set U2 := v3DiffUnitary T hN n (t + 1)
    set U3 := v3BufUnitary T hN n η (t + 1)
    have h1 : U1ᴴ * U1 = 1 := v3RotUnitary_unitary T hN n hTN θ (t + 1)
    have h2 : U2ᴴ * U2 = 1 := v3DiffUnitary_unitary T hN n hTN (t + 1)
    have h3 : U3ᴴ * U3 = 1 := v3BufUnitary_unitary T hN n η (t + 1)
    calc (U1 * U2 * U3)ᴴ * (U1 * U2 * U3)
        = U3ᴴ * (U2ᴴ * ((U1ᴴ * U1) * (U2 * U3))) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = U3ᴴ * ((U2ᴴ * U2) * U3) := by rw [h1, Matrix.one_mul, Matrix.mul_assoc U2ᴴ]
      _ = 1 := by rw [h2, Matrix.one_mul, h3]
  · exact v3ReadoutUnitary_unitary T hN n
  · simp

/-- Exact normalization denominators for the 4 uniform sectors of the global orthonormal basis. -/
noncomputable def gDenU (N M r : Nat) : ℝ :=
  ((Nat.descFactorial N r : Nat) : ℝ) * ((Nat.descFactorial M r : Nat) : ℝ) *
    ((N - r : Nat) : ℝ) * ((M ^ (N - r) : Nat) : ℝ)

noncomputable def gDenV (N M r : Nat) : ℝ :=
  ((Nat.descFactorial N (r + 1) : Nat) : ℝ) * ((Nat.descFactorial M (r + 1) : Nat) : ℝ) *
    ((M ^ (N - r - 1) : Nat) : ℝ)

noncomputable def gDenC1 (N M r : Nat) : ℝ :=
  ((Nat.descFactorial N r : Nat) : ℝ) * ((Nat.descFactorial M r : Nat) : ℝ) *
    ((N - r : Nat) : ℝ) * (r : ℝ) * ((M ^ (N - r - 1) : Nat) : ℝ)

noncomputable def gDenIC (N M r : Nat) : ℝ :=
  ((Nat.descFactorial N r : Nat) : ℝ) * ((Nat.descFactorial M r : Nat) : ℝ) *
    ((N - r : Nat) : ℝ) * (r : ℝ) * ((M ^ (N - r) : Nat) : ℝ)

noncomputable def gAmpU  (N M r : Nat) : ℝ := 1 / Real.sqrt (gDenU N M r)
noncomputable def gAmpV  (N M r : Nat) : ℝ := 1 / Real.sqrt (gDenV N M r)
noncomputable def gAmpC1 (N M r : Nat) : ℝ := 1 / Real.sqrt (gDenC1 N M r)
noncomputable def gAmpIC (N M r : Nat) : ℝ := 1 / Real.sqrt (gDenIC N M r)

private lemma descFactorial_pos_real {K r : Nat} (hr : r ≤ K) :
    (0 : ℝ) < ((Nat.descFactorial K r : Nat) : ℝ) := by
  have hnat : ∀ m ≤ K, 0 < Nat.descFactorial K m := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih => intro hm; rw [Nat.descFactorial_succ]; exact Nat.mul_pos (by omega) (ih (by omega))
  exact_mod_cast hnat r hr

private lemma gDen_pos {N M r : Nat} (hrN : r < N) (hrM : r < M) :
    0 < gDenU N M r ∧ 0 < gDenV N M r ∧
    (1 ≤ r → 0 < gDenC1 N M r ∧ 0 < gDenIC N M r) := by
  have hM_pos : 0 < M := by omega
  have hdN := descFactorial_pos_real (K := N) (r := r) (by omega)
  have hdM := descFactorial_pos_real (K := M) (r := r) (by omega)
  have hdN1 := descFactorial_pos_real (K := N) (r := r + 1) (by omega)
  have hdM1 := descFactorial_pos_real (K := M) (r := r + 1) (by omega)
  have hNr : (0 : ℝ) < ((N - r : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < N - r)
  have hMp1 : (0 : ℝ) < ((M ^ (N - r) : Nat) : ℝ) := by exact_mod_cast Nat.pow_pos hM_pos
  have hMp2 : (0 : ℝ) < ((M ^ (N - r - 1) : Nat) : ℝ) := by exact_mod_cast Nat.pow_pos hM_pos
  refine ⟨by unfold gDenU; positivity, by unfold gDenV; positivity, fun hr1 => ?_⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  exact ⟨by unfold gDenC1; positivity, by unfold gDenIC; positivity⟩

/-- Exact algebraic ratios between the 4 global basis amplitudes! -/
private lemma gAmp_ratios {N M r : Nat} (hrN : r < N) (hrM : r < M) :
    gAmpU N M r = Real.sqrt (1 - v3Prob M r) * gAmpV N M r ∧
    (1 ≤ r → gAmpU N M r = Real.sqrt (v3Prob M r) * gAmpC1 N M r) ∧
    (1 ≤ r → gAmpC1 N M r = Real.sqrt (M : ℝ) * gAmpIC N M r) ∧
    (r + 1 < N → gAmpU N M (r + 1) = gAmpV N M r / Real.sqrt ((N - (r + 1) : Nat) : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hp_eq : v3Prob M r = (r : ℝ) / (M : ℝ) := v3Prob_eq_div (by omega) (by omega)
  have h1mp_eq : 1 - v3Prob M r = ((M - r : Nat) : ℝ) / (M : ℝ) := by
    rw [hp_eq, Nat.cast_sub (by omega : r ≤ M)]; field_simp [ne_of_gt hM_pos]
  have hpow : ((M ^ (N - r) : Nat) : ℝ) = ((M ^ (N - r - 1) : Nat) : ℝ) * (M : ℝ) := by
    have : N - r = (N - r - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, Nat.cast_mul]
  have hdenV : gDenV N M r = (1 - v3Prob M r) * gDenU N M r := by
    unfold gDenV gDenU
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, h1mp_eq, hpow]
    field_simp [ne_of_gt hM_pos]; ring
  have hdenC1 : gDenC1 N M r = v3Prob M r * gDenU N M r := by
    unfold gDenC1 gDenU
    rw [hp_eq, hpow]
    field_simp [ne_of_gt hM_pos]; ring
  have hdenIC : gDenIC N M r = (M : ℝ) * gDenC1 N M r := by
    unfold gDenIC gDenC1; rw [hpow]; ring
  have hpos := gDen_pos hrN hrM
  refine ⟨?_, fun hr1 => ?_, fun hr1 => ?_, fun hr1N => ?_⟩
  · unfold gAmpU gAmpV
    rw [hdenV, Real.sqrt_mul (by rw [h1mp_eq]; positivity)]
    have h1 : 0 < Real.sqrt (1 - v3Prob M r) := Real.sqrt_pos.mpr (by
      rw [h1mp_eq]; exact div_pos (by exact_mod_cast (by omega : 0 < M - r)) hM_pos)
    have h2 : 0 < Real.sqrt (gDenU N M r) := Real.sqrt_pos.mpr hpos.1
    field_simp [ne_of_gt h1, ne_of_gt h2]
  · unfold gAmpU gAmpC1
    rw [hdenC1, Real.sqrt_mul (by rw [hp_eq]; positivity)]
    have h1 : 0 < Real.sqrt (v3Prob M r) := Real.sqrt_pos.mpr (by
      rw [hp_eq]; exact div_pos (by exact_mod_cast hr1) hM_pos)
    have h2 : 0 < Real.sqrt (gDenU N M r) := Real.sqrt_pos.mpr hpos.1
    field_simp [ne_of_gt h1, ne_of_gt h2]
  · unfold gAmpC1 gAmpIC
    rw [hdenIC, Real.sqrt_mul (le_of_lt hM_pos)]
    have h1 : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    have h2 : 0 < Real.sqrt (gDenC1 N M r) := Real.sqrt_pos.mpr (hpos.2.2 hr1).1
    field_simp [ne_of_gt h1, ne_of_gt h2]
  · unfold gAmpU gAmpV
    have hdenU1 : gDenU N M (r + 1) = ((N - (r + 1) : Nat) : ℝ) * gDenV N M r := by
      unfold gDenU gDenV
      have hsub : N - (r + 1) = N - r - 1 := by omega
      rw [hsub]; ring
    rw [hdenU1, Real.sqrt_mul (Nat.cast_nonneg _)]
    have h1 : 0 < Real.sqrt ((N - (r + 1) : Nat) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N - (r + 1)))
    have h2 : 0 < Real.sqrt (gDenV N M r) := Real.sqrt_pos.mpr hpos.2.1
    field_simp [ne_of_gt h1, ne_of_gt h2]; ring

abbrev GStateV3 (T N n : Nat) := GlobalState (V3Anc T N n) (Fin N) (Fin n → Bool)

/-- Real global basis vector `|gE_u(r)⟩` (`r < T`). -/
noncomputable def gEuR (T : Nat) {N : Nat} (hN : 1 ≤ N) (n r : Nat) :
    V3Anc T N n × Fin N × (Fin n → Bool) × (Fin N → (Fin n → Bool)) → ℝ :=
  fun ⟨a, x, y, H⟩ =>
    if a.mode = V3Mode.active ∧ validTab hN a.tab ∧ a.tab.r.val = r ∧
       consistentH a.tab H ∧ ¬ memTabX a.tab x ∧ y = zeroY n then
      gAmpU N (2 ^ n) r
    else 0

/-- Real global basis vector `|gE_v(r)⟩` (`r < T`). -/
noncomputable def gEvR (T : Nat) {N : Nat} (hN : 1 ≤ N) (n r : Nat) :
    V3Anc T N n × Fin N × (Fin n → Bool) × (Fin N → (Fin n → Bool)) → ℝ :=
  fun ⟨a, x, y, H⟩ =>
    if a.mode = V3Mode.active ∧ validTab hN a.tab ∧ a.tab.r.val = r ∧
       consistentH a.tab H ∧ ¬ memTabX a.tab x ∧ ¬ memTabY a.tab (H x) ∧ y = H x then
      gAmpV N (2 ^ n) r
    else 0

/-- Real global basis vector `|gE_{c1}(r)⟩` (`1 ≤ r < T`). -/
noncomputable def gEc1R (T : Nat) {N : Nat} (hN : 1 ≤ N) (n r : Nat) :
    V3Anc T N n × Fin N × (Fin n → Bool) × (Fin N → (Fin n → Bool)) → ℝ :=
  fun ⟨a, x, y, H⟩ =>
    if a.mode = V3Mode.active ∧ validTab hN a.tab ∧ a.tab.r.val = r ∧
       consistentH a.tab H ∧ ¬ memTabX a.tab x ∧ memTabY a.tab (H x) ∧ y = H x then
      gAmpC1 N (2 ^ n) r
    else 0

/-- Real global basis vector `|gE_{c0}(r)⟩` (`1 ≤ r < T`). -/
noncomputable def gEc0R (T : Nat) {N : Nat} (hN : 1 ≤ N) (n r : Nat) :
    V3Anc T N n × Fin N × (Fin n → Bool) × (Fin N → (Fin n → Bool)) → ℝ :=
  fun ⟨a, x, y, H⟩ =>
    if a.mode = V3Mode.active ∧ validTab hN a.tab ∧ a.tab.r.val = r ∧
       consistentH a.tab H ∧ ¬ memTabX a.tab x ∧ y = zeroY n then
      if ¬ memTabY a.tab (H x) then
        Real.sqrt (v3Prob (2 ^ n) r) * gAmpV N (2 ^ n) r
      else
        -Real.sqrt (1 - v3Prob (2 ^ n) r) * gAmpC1 N (2 ^ n) r
    else 0

/-- Real global basis vector `|gE_{ic}(r)⟩` (`1 ≤ r < T`, parked in `|+^n⟩` idle buffer!). -/
noncomputable def gEicR (T : Nat) {N : Nat} (hN : 1 ≤ N) (n r : Nat) :
    V3Anc T N n × Fin N × (Fin n → Bool) × (Fin N → (Fin n → Bool)) → ℝ :=
  fun ⟨a, x, _, H⟩ =>
    match a.mode with
    | V3Mode.idle x_star y_star =>
      if validTab hN a.tab ∧ a.tab.r.val = r ∧ consistentH a.tab H ∧
         ¬ memTabX a.tab x_star ∧ memTabY a.tab y_star ∧ y_star = H x_star ∧ x = zeroX hN then
        gAmpIC N (2 ^ n) r
      else 0
    | _ => 0

/-- Global embedding `gV3Embed T hN n st : GStateV3 T N n` of any 5-state `V3State`.
    Notice each coordinate `⟨a, x, y, H⟩` is uniquely determined by `r = a.tab.r.val`! -/
noncomputable def gV3EmbedR (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat) (st : V3State) :
    V3Anc T N n × Fin N × (Fin n → Bool) × (Fin N → (Fin n → Bool)) → ℝ :=
  fun s =>
    let r := s.1.tab.r.val
    if r < T then
      st.u r * gEuR T hN n r s + st.v r * gEvR T hN n r s +
      st.c1 r * gEc1R T hN n r s + st.c0 r * gEc0R T hN n r s +
      st.ic r * gEicR T hN n r s
    else 0

noncomputable def gV3Embed (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat) (st : V3State) : GStateV3 T N n :=
  fun s => ((gV3EmbedR T hN n st s : ℝ) : ℂ)

/-- Exact initial state identity (`= 0` error): `uniformInitState (v3InitVec T hN n) = gV3Embed T hN n v3Init`! -/
theorem uniformInitState_v3InitVec_eq_gV3Embed {T N n : Nat} (hT : 1 ≤ T) (hN : 1 ≤ N) :
    uniformInitState (v3InitVec T hN n) = gV3Embed T hN n v3Init := by
  funext ⟨a, x, y, H⟩
  unfold uniformInitState v3InitVec gV3Embed gV3EmbedR v3Init
  dsimp only
  have hM_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  by_cases ha : a = ⟨emptyTab T hN n, V3Mode.active⟩
  · subst ha
    have hr0 : (emptyTab T hN n).r.val = 0 := rfl
    rw [if_pos (by omega : (emptyTab T hN n).r.val < T), hr0]
    simp only [↓reduceIte, one_mul, zero_mul, add_zero]
    by_cases hy : y = zeroY n
    · rw [if_pos ⟨trivial, hy⟩]
      unfold gEuR; dsimp only
      have hcond : (V3Mode.active : V3Mode N n) = V3Mode.active ∧ validTab hN (emptyTab T hN n) ∧
          (emptyTab T hN n).r.val = 0 ∧ consistentH (emptyTab T hN n) H ∧
          ¬ memTabX (emptyTab T hN n) x ∧ y = zeroY n := by
        refine ⟨rfl, validTab_emptyTab T hN n, rfl, ?_, ?_, hy⟩
        · intro i hi; simp [emptyTab] at hi
        · rintro ⟨i, hi, _⟩; simp [emptyTab] at hi
      rw [if_pos hcond]
      -- Compare `(∏_{k : Fin N} (1 / √(card Y))) * (1 / √N)` vs `gAmpU N (2^n) 0`!
      have hprod : (∏ _k : Fin N, (1 / Real.sqrt (Fintype.card (Fin n → Bool)) : ℝ)) =
          1 / Real.sqrt (((2 ^ n : Nat) ^ N : Nat) : ℝ) := by
        have hcard : (Fintype.card (Fin n → Bool) : ℝ) = ((2 ^ n : Nat) : ℝ) := by simp
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcard, one_div_pow]
        congr 1
        rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) N), ← pow_mul, mul_comm, pow_mul,
            Real.sq_sqrt (le_of_lt hM_pos)]; push_cast; rfl
      rw [← Complex.ofReal_mul]; congr 1
      rw [hprod]
      unfold gAmpU gDenU
      simp only [Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero]
      rw [Real.sqrt_mul (le_of_lt hN_pos)]
      have h1 : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      have h2 : 0 < Real.sqrt (((2 ^ n : Nat) ^ N : Nat) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      field_simp [ne_of_gt h1, ne_of_gt h2]
    · rw [if_neg (by tauto), zero_mul]
      unfold gEuR; dsimp only; rw [if_neg (by tauto)]; simp
  · rw [if_neg (by tauto), zero_mul]
    by_cases hlt : a.tab.r.val < T
    · rw [if_pos hlt]; simp only [zero_mul, add_zero]
      by_cases hr0 : a.tab.r.val = 0
      · rw [if_pos hr0, one_mul]
        unfold gEuR; dsimp only
        rw [if_neg (by
          rintro ⟨hmode, hv, _, _, _, _⟩
          apply ha
          cases a with | mk tab mode =>
          dsimp only at hmode hv hr0
          subst hmode
          congr 1
          cases tab with | mk rr xs ys =>
          dsimp only [validTab] at hv
          dsimp only at hr0
          unfold emptyTab
          congr 1
          · exact Fin.ext hr0
          · funext i; exact (hv.1 i (by simp [hr0])).1
          · funext i; exact (hv.1 i (by simp [hr0])).2)]
        simp
      · rw [if_neg hr0, zero_mul]; simp
    · rw [if_neg hlt]; simp

/-! ### Part 4: Exact (`= 0` Error) Transfers for `O_XOR`, `v3BufUnitary`, `v3RotUnitary`, and `v3ReadoutUnitary` -/

/-- **EXACT TRANSFER 1 (`= 0` Error):** Literal standard bitstring XOR oracle `stdBitstringXorOracle n`
    maps `gV3Embed st` IDENTICALLY to `gV3Embed (oracleV3State (v3Prob (2^n)) st)`! -/
theorem stdBitstringXorOracle_gV3Embed_eq {T N n : Nat} (hN : 1 ≤ N) (hTN : T < N) (hTM : T < 2 ^ n)
    (st : V3State) (_h0 : st.c1 0 = 0 ∧ st.c0 0 = 0 ∧ st.ic 0 = 0) :
    stdBitstringXorOracle n (gV3Embed T hN n st) =
      gV3Embed T hN n (oracleV3State (v3Prob (2 ^ n)) st) := by
  funext ⟨a, x, y, H⟩
  unfold stdBitstringXorOracle gV3Embed
  dsimp only
  congr 1
  unfold gV3EmbedR oracleV3State
  dsimp only
  set r := a.tab.r.val
  have hr_def : a.tab.r.val = r := rfl
  by_cases hrT : r < T
  · rw [if_pos hrT, if_pos hrT]
    have hxor_zero : (fun k => xor (y k) (H x k)) = zeroY n ↔ y = H x := by
      constructor
      · intro h; funext k
        have hk := congrFun h k; unfold zeroY at hk
        cases hyk : y k <;> cases hxk : H x k <;> simp [hyk, hxk] at hk ⊢
      · intro h; subst h; funext k; unfold zeroY; cases H x k <;> rfl
    have hxor_H : (fun k => xor (y k) (H x k)) = H x ↔ y = zeroY n := by
      constructor
      · intro h; funext k
        have hk := congrFun h k; unfold zeroY
        cases hyk : y k <;> cases hxk : H x k <;> simp [hyk, hxk] at hk ⊢
      · intro h; subst h; funext k; unfold zeroY; cases H x k <;> rfl
    have hratios := gAmp_ratios (N := N) (M := 2 ^ n) (r := r) (by omega) (by omega)
    have hp_mem : 0 ≤ v3Prob (2 ^ n) r ∧ v3Prob (2 ^ n) r ≤ 1 := by
      unfold v3Prob; exact ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
    have hc2 : Real.sqrt (1 - v3Prob (2 ^ n) r) ^ 2 = 1 - v3Prob (2 ^ n) r :=
      Real.sq_sqrt (by linarith [hp_mem.2])
    have hs2 : Real.sqrt (v3Prob (2 ^ n) r) ^ 2 = v3Prob (2 ^ n) r := Real.sq_sqrt hp_mem.1
    cases hm : a.mode with
    | idle x_s y_s =>
      simp only [gEuR, gEvR, gEc1R, gEc0R, gEicR, hm, reduceCtorEq, false_and, ↓reduceIte, mul_zero, zero_add]
    | readout x_s y_s =>
      simp only [gEuR, gEvR, gEc1R, gEc0R, gEicR, hm, reduceCtorEq, false_and, ↓reduceIte, mul_zero, zero_add]
    | active =>
      simp only [gEicR, hm, mul_zero, add_zero]
      by_cases hbase : validTab hN a.tab ∧ consistentH a.tab H ∧ ¬ memTabX a.tab x
      · rcases hbase with ⟨hv, hH, hnx⟩
        by_cases hy0 : y = zeroY n
        · -- `y = 0^n`, so `y ⊕ H x = H x`!
          have hyH : (fun k => xor (y k) (H x k)) = H x := hxor_H.mpr hy0
          by_cases hH0 : H x = zeroY n
          · -- Special overlap `H x = 0^n = y`! Both `y = 0^n` and `y = H x` hold!
            have hyH0 : (fun k => xor (y k) (H x k)) = zeroY n := by rw [hyH, hH0]
            have h00 : (fun k => xor (zeroY n k) (zeroY n k)) = zeroY n := by funext k; rfl
            by_cases hmy : memTabY a.tab (H x)
            · have hr1 : 1 ≤ r := by
                rcases hmy with ⟨i, hi, _⟩; exact Nat.pos_of_ne_zero (by omega)
              have hmy0 : memTabY a.tab (zeroY n) := hH0 ▸ hmy
              simp only [gEuR, gEvR, gEc1R, gEc0R, hm, hv, hr_def, hH, hnx, hy0, hyH, hyH0, hH0, h00, hmy, hmy0,
                not_true_eq_false, not_false_eq_true, true_and, and_true, ↓reduceIte, and_self, and_false, false_and,
                mul_zero, add_zero, zero_add]
              rw [hratios.2.1 hr1]
              linear_combination -gAmpC1 N (2 ^ n) r * st.c1 r * (hc2 + hs2)
            · have hnmy0 : ¬ memTabY a.tab (zeroY n) := hH0 ▸ hmy
              simp only [gEuR, gEvR, gEc1R, gEc0R, hm, hv, hr_def, hH, hnx, hy0, hyH, hyH0, hH0, h00, hmy, hnmy0,
                not_false_eq_true, not_true_eq_false, true_and, and_true, ↓reduceIte, and_self, and_false, false_and,
                mul_zero, add_zero, zero_add]
              rw [hratios.1]
              linear_combination -gAmpV N (2 ^ n) r * st.v r * (hc2 + hs2)
          · -- Standard case `y = 0^n`, `H x ≠ 0^n`: `y ⊕ H x = H x ≠ 0^n`!
            have hne1 : (fun k => xor (y k) (H x k)) ≠ zeroY n := by rw [hyH]; exact hH0
            have hne2 : y ≠ H x := by rw [hy0]; exact Ne.symm hH0
            have h0neH : zeroY n ≠ H x := Ne.symm hH0
            have h0H : (fun k => xor (zeroY n k) (H x k)) = H x := by funext k; unfold zeroY; cases H x k <;> rfl
            have h0H_ne0 : (fun k => xor (zeroY n k) (H x k)) ≠ zeroY n := by rw [h0H]; exact hH0
            by_cases hmy : memTabY a.tab (H x)
            · have hr1 : 1 ≤ r := by rcases hmy with ⟨i, hi, _⟩; omega
              simp only [gEuR, gEvR, gEc1R, gEc0R, hm, hv, hr_def, hH, hnx, hy0, hyH, hH0, hne1, hne2, h0neH, h0H, h0H_ne0, hmy,
                not_true_eq_false, not_false_eq_true, true_and, and_true, ↓reduceIte, and_self, and_false, false_and,
                mul_zero, add_zero, zero_add]
              rw [hratios.2.1 hr1]
              linear_combination -gAmpC1 N (2 ^ n) r * st.c1 r * (hc2 + hs2)
            · simp only [gEuR, gEvR, gEc1R, gEc0R, hm, hv, hr_def, hH, hnx, hy0, hyH, hH0, hne1, hne2, h0neH, h0H, h0H_ne0, hmy,
                not_false_eq_true, not_true_eq_false, true_and, and_true, ↓reduceIte, and_self, and_false, false_and,
                mul_zero, add_zero, zero_add]
              rw [hratios.1]
              linear_combination -gAmpV N (2 ^ n) r * st.v r * (hc2 + hs2)
        · by_cases hyH : y = H x
          · -- `y = H x ≠ 0^n`, so `y ⊕ H x = 0^n ≠ H x`!
            have hxy0 : (fun k => xor (y k) (H x k)) = zeroY n := hxor_zero.mpr hyH
            have hne1 : (fun k => xor (y k) (H x k)) ≠ H x := by rw [hxy0, ← hyH]; exact Ne.symm hy0
            have hHne0 : H x ≠ zeroY n := by rw [← hyH]; exact hy0
            have h0neH : zeroY n ≠ H x := Ne.symm hHne0
            have hxx0 : (fun k => xor (H x k) (H x k)) = zeroY n := by funext k; unfold zeroY; cases H x k <;> rfl
            have hxxneH : (fun k => xor (H x k) (H x k)) ≠ H x := by rw [hxx0]; exact Ne.symm hHne0
            by_cases hmy : memTabY a.tab (H x)
            · have hr1 : 1 ≤ r := by rcases hmy with ⟨i, hi, _⟩; omega
              simp only [gEuR, gEvR, gEc1R, gEc0R, hm, hv, hr_def, hH, hnx, hy0, hyH, hxy0, hne1, hHne0, h0neH, hxx0, hxxneH, hmy,
                not_true_eq_false, not_false_eq_true, true_and, and_true, ↓reduceIte, and_self, and_false, false_and,
                mul_zero, add_zero, zero_add]
              rw [hratios.2.1 hr1]; ring
            · simp only [gEuR, gEvR, gEc1R, gEc0R, hm, hv, hr_def, hH, hnx, hy0, hyH, hxy0, hne1, hHne0, h0neH, hxx0, hxxneH, hmy,
                not_false_eq_true, not_true_eq_false, true_and, and_true, ↓reduceIte, and_self, and_false, false_and,
                mul_zero, add_zero, zero_add]
              rw [hratios.1]; ring
          · -- `y ≠ 0^n` and `y ≠ H x`: BOTH sides are 0!
            have hne0 : (fun k => xor (y k) (H x k)) ≠ zeroY n := mt hxor_zero.mp hyH
            have hneH : (fun k => xor (y k) (H x k)) ≠ H x := mt hxor_H.mp hy0
            simp only [gEuR, gEvR, gEc1R, gEc0R, hm, hv, hH, hnx, hy0, hyH, hne0, hneH,
              ↓reduceIte, and_false, mul_zero, add_zero]
      · -- `¬ (validTab ∧ consistentH ∧ ¬ memTabX)`: BOTH sides are 0!
        have hnot : ∀ P : Prop, ¬ (True ∧ validTab hN a.tab ∧
            a.tab.r.val = r ∧ consistentH a.tab H ∧ ¬ memTabX a.tab x ∧ P) := by
          intro P h; exact hbase ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
        simp only [gEuR, gEvR, gEc1R, gEc0R, hm]
        rw [if_neg (hnot _), if_neg (hnot _), if_neg (hnot _), if_neg (hnot _),
            if_neg (hnot _), if_neg (hnot _), if_neg (hnot _), if_neg (hnot _)]
        ring
  · rw [if_neg hrT, if_neg hrT]

/-- Helper: `applyAlgUnitary U ψ ⟨a, x, y, H⟩` is literally `matMulVec U (fun p => ψ ⟨p.1, p.2.1, p.2.2, H⟩) (a, x, y)`! -/
private lemma applyAlgUnitary_eq_matMulVec {T N n : Nat}
    (U : Matrix (V3Idx T N n) (V3Idx T N n) ℂ) (ψ : GStateV3 T N n)
    (a : V3Anc T N n) (x : Fin N) (y : Fin n → Bool) (H : Fin N → (Fin n → Bool)) :
    applyAlgUnitary U ψ ⟨a, x, y, H⟩ =
      matMulVec U (fun p => ψ ⟨p.1, p.2.1, p.2.2, H⟩) (a, x, y) := by
  unfold applyAlgUnitary matMulVec
  rfl

/-- **EXACT TRANSFER 2 (`= 0` Error):** Collision-buffer unitary `v3BufUnitary T hN n η t_alg`
    maps `gV3Embed st` IDENTICALLY to `gV3Embed (bufV3State η t_alg st)` for EVERY parity-respecting
    DDRA multi-swap schedule `η`! -/
theorem v3BufUnitary_gV3Embed_eq {T N n : Nat} (hN : 1 ≤ N) (hTN : T < N) (hTM : T < 2 ^ n)
    {t_alg : Nat} (_ht_ge1 : 1 ≤ t_alg) (ht_lt : t_alg < T)
    (η : Nat → Nat → ℝ) (hη : isParityEta η) (st : V3State)
    (h0 : st.c1 0 = 0 ∧ st.c0 0 = 0 ∧ st.ic 0 = 0)
    (hu_par : ∀ r, r % 2 ≠ t_alg % 2 → st.u r = 0 ∧ st.c0 r = 0)
    (hv_par : ∀ r, r % 2 = t_alg % 2 → st.v r = 0 ∧ st.c1 r = 0) :
    applyAlgUnitary (v3BufUnitary T hN n η t_alg) (gV3Embed T hN n st) =
      gV3Embed T hN n (bufV3State η t_alg st) := by
  funext ⟨a, x, y, H⟩
  rw [applyAlgUnitary_eq_matMulVec]
  unfold matMulVec v3BufUnitary
  rw [ortho2DMat_mulVec]
  -- Compute exact inner products `⟨bufVecA k, ψ_H⟩` and `⟨bufVecB k, ψ_H⟩` for EVERY `k : BufKey`!
  let ψH : V3Idx T N n → ℂ := fun p => gV3Embed T hN n st ⟨p.1, p.2.1, p.2.2, H⟩
  have hdotA : ∀ k : BufKey T N n hN t_alg,
      ∑ q : V3Idx T N n, (bufVecA hN t_alg k q : ℂ) * ψH q =
        if consistentH k.val.1 H ∧ k.val.2.2 = H k.val.2.1 then
          ((st.c1 k.val.1.r.val * gAmpC1 N (2 ^ n) k.val.1.r.val : ℝ) : ℂ)
        else 0 := by
    intro k
    rcases k with ⟨⟨τ, x_s, y_s⟩, hv, hr1, hrt, hpar, hnx, hmy⟩
    dsimp only at hv hr1 hrt hpar hnx hmy
    have hsingle : ∑ q : V3Idx T N n, (bufVecA hN t_alg ⟨⟨τ, x_s, y_s⟩, hv, hr1, hrt, hpar, hnx, hmy⟩ q : ℂ) * ψH q =
        ψH (⟨τ, V3Mode.active⟩, x_s, y_s) := by
      rw [Finset.sum_eq_single (⟨τ, V3Mode.active⟩, x_s, y_s)]
      · unfold bufVecA; simp
      · intro q _ hq; unfold bufVecA; rw [if_neg hq]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle]; dsimp only [ψH]; unfold gV3Embed gV3EmbedR; dsimp only
    rw [if_pos (by omega : τ.r.val < T)]
    have hu0 := (hu_par τ.r.val hpar).1
    have hc00 := (hu_par τ.r.val hpar).2
    rw [hu0, hc00]; simp only [zero_mul, zero_add, add_zero]
    have hic0 : gEicR T hN n τ.r.val (⟨τ, V3Mode.active⟩, x_s, y_s, H) = 0 := rfl
    rw [hic0, mul_zero, add_zero]
    by_cases hcond : consistentH τ H ∧ y_s = H x_s
    · rw [if_pos hcond]
      have hmyH : memTabY τ (H x_s) := hcond.2 ▸ hmy
      have hv0 : gEvR T hN n τ.r.val (⟨τ, V3Mode.active⟩, x_s, y_s, H) = 0 := by
        unfold gEvR; dsimp only; rw [if_neg (by tauto)]
      have hc1 : gEc1R T hN n τ.r.val (⟨τ, V3Mode.active⟩, x_s, y_s, H) = gAmpC1 N (2 ^ n) τ.r.val := by
        unfold gEc1R; dsimp only; rw [if_pos ⟨rfl, hv, rfl, hcond.1, hnx, hmyH, hcond.2⟩]
      rw [hv0, hc1]; simp
    · rw [if_neg hcond]
      have hv0 : gEvR T hN n τ.r.val (⟨τ, V3Mode.active⟩, x_s, y_s, H) = 0 := by
        unfold gEvR; dsimp only; rw [if_neg]; rintro ⟨_, _, _, hH, _, hnmy, hyH⟩
        exact hcond ⟨hH, hyH⟩
      have hc1 : gEc1R T hN n τ.r.val (⟨τ, V3Mode.active⟩, x_s, y_s, H) = 0 := by
        unfold gEc1R; dsimp only; rw [if_neg]; rintro ⟨_, _, _, hH, _, _, hyH⟩
        exact hcond ⟨hH, hyH⟩
      rw [hv0, hc1]; simp
  have hdotB : ∀ k : BufKey T N n hN t_alg,
      ∑ q : V3Idx T N n, (bufVecB hN t_alg k q : ℂ) * ψH q =
        if consistentH k.val.1 H ∧ k.val.2.2 = H k.val.2.1 then
          ((st.ic k.val.1.r.val * gAmpC1 N (2 ^ n) k.val.1.r.val : ℝ) : ℂ)
        else 0 := by
    intro k
    rcases k with ⟨⟨τ, x_s, y_s⟩, hv, hr1, hrt, hpar, hnx, hmy⟩
    dsimp only at hv hr1 hrt hpar hnx hmy
    have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (⟨τ, V3Mode.idle x_s y_s⟩ : V3Anc T N n)]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (zeroX hN)]
      · have hpt : ∀ y' : Fin n → Bool,
            (bufVecB hN t_alg ⟨⟨τ, x_s, y_s⟩, hv, hr1, hrt, hpar, hnx, hmy⟩ (⟨τ, V3Mode.idle x_s y_s⟩, zeroX hN, y') : ℂ) *
              ψH (⟨τ, V3Mode.idle x_s y_s⟩, zeroX hN, y') =
            if consistentH τ H ∧ y_s = H x_s then
              (((1 / Real.sqrt ((2 ^ n : Nat) : ℝ)) * (st.ic τ.r.val * gAmpIC N (2 ^ n) τ.r.val) : ℝ) : ℂ)
            else 0 := by
          intro y'
          unfold bufVecB; dsimp only [ψH]; rw [if_pos ⟨rfl, rfl⟩]
          unfold gV3Embed gV3EmbedR; dsimp only; rw [if_pos (by omega : τ.r.val < T)]
          simp only [gEuR, gEvR, gEc1R, gEc0R, gEicR, reduceCtorEq, false_and, ↓reduceIte, mul_zero, zero_add]
          by_cases hcond : consistentH τ H ∧ y_s = H x_s
          · rw [if_pos ⟨hv, trivial, hcond.1, hnx, hmy, hcond.2, trivial⟩, if_pos hcond, ← Complex.ofReal_mul]
          · rw [if_neg (by tauto), if_neg hcond, mul_zero]; simp
        simp_rw [hpt]
        by_cases hcond : consistentH τ H ∧ y_s = H x_s
        · simp only [if_pos hcond, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard : (Fintype.card (Fin n → Bool) : ℂ) = (((2 ^ n : Nat) : ℝ) : ℂ) := by simp
          rw [hcard, ← Complex.ofReal_mul]; congr 1
          have hrat := (gAmp_ratios (N := N) (M := 2 ^ n) (r := τ.r.val) (by omega) (by omega)).2.2.1 hr1
          rw [hrat]
          have hs : Real.sqrt ((2 ^ n : Nat) : ℝ) * Real.sqrt ((2 ^ n : Nat) : ℝ) = (2 : ℝ) ^ n := by
            rw [Real.mul_self_sqrt (le_of_lt h2n_pos)]; push_cast; rfl
          have hsp : 0 < Real.sqrt ((2 ^ n : Nat) : ℝ) := Real.sqrt_pos.mpr h2n_pos
          field_simp [ne_of_gt hsp]
          push_cast at hs ⊢
          linear_combination -(st.ic τ.r.val * gAmpIC N (2 ^ n) τ.r.val) * hs
        · simp [hcond]
      · intro x' _ hx'; apply Finset.sum_eq_zero; intro y' _; unfold bufVecB; dsimp only; rw [if_neg (by tauto)]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a' _ ha'; rw [Fintype.sum_prod_type]; apply Finset.sum_eq_zero; intro x' _
      apply Finset.sum_eq_zero; intro y' _; unfold bufVecB; dsimp only; rw [if_neg (by tauto)]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  dsimp only [ψH] at hdotA hdotB
  simp_rw [hdotA, hdotB]
  -- Evaluate at `p = (a, x, y)` by splitting on `a.mode`!
  cases hm : a.mode with
  | readout x_s y_s =>
    trans (ψH (a, x, y) + 0)
    · congr 1; apply Finset.sum_eq_zero; intro k _
      have ha0 : bufVecA hN t_alg k (a, x, y) = 0 := by
        unfold bufVecA; rw [if_neg]; intro h; have := congrArg (fun p => p.1.mode) h; dsimp only at this; rw [hm] at this; cases this
      have hb0 : bufVecB hN t_alg k (a, x, y) = 0 := by
        unfold bufVecB; rw [if_neg]; rintro ⟨h, _⟩; have := congrArg V3Anc.mode h; rw [hm] at this; cases this
      simp [ha0, hb0]
    · rw [add_zero]
      dsimp only [ψH]; unfold gV3Embed gV3EmbedR; dsimp only; split_ifs <;>
        simp [gEuR, gEvR, gEc1R, gEc0R, gEicR, hm]
  | active =>
    -- Only `k = (a.tab, x, y)` can have `bufVecA k (a, x, y) ≠ 0`, and `bufVecB k (a, x, y) = 0`!
    have hb0 : ∀ k : BufKey T N n hN t_alg, bufVecB hN t_alg k (a, x, y) = 0 := fun k => by
      unfold bufVecB; rw [if_neg]; rintro ⟨h, _⟩; have := congrArg V3Anc.mode h; rw [hm] at this; cases this
    by_cases hk_ok : validTab hN a.tab ∧ 1 ≤ a.tab.r.val ∧ a.tab.r.val ≤ t_alg ∧
        a.tab.r.val % 2 ≠ t_alg % 2 ∧ ¬ memTabX a.tab x ∧ memTabY a.tab y
    · let k₀ : BufKey T N n hN t_alg := ⟨(a.tab, x, y), hk_ok⟩
      have hsum : ∑ k : BufKey T N n hN t_alg,
          (((((-Real.cos (η t_alg k.val.1.r.val) - 1 : ℝ) : ℂ) *
              (if consistentH k.val.1 H ∧ k.val.2.2 = H k.val.2.1 then ((st.c1 k.val.1.r.val * gAmpC1 N (2 ^ n) k.val.1.r.val : ℝ) : ℂ) else 0) +
            ((Real.sin (η t_alg k.val.1.r.val) : ℝ) : ℂ) *
              (if consistentH k.val.1 H ∧ k.val.2.2 = H k.val.2.1 then ((st.ic k.val.1.r.val * gAmpC1 N (2 ^ n) k.val.1.r.val : ℝ) : ℂ) else 0)) *
            (bufVecA hN t_alg k (a, x, y) : ℂ)) +
           ((((Real.sin (η t_alg k.val.1.r.val) : ℝ) : ℂ) *
              (if consistentH k.val.1 H ∧ k.val.2.2 = H k.val.2.1 then ((st.c1 k.val.1.r.val * gAmpC1 N (2 ^ n) k.val.1.r.val : ℝ) : ℂ) else 0) +
            ((Real.cos (η t_alg k.val.1.r.val) - 1 : ℝ) : ℂ) *
              (if consistentH k.val.1 H ∧ k.val.2.2 = H k.val.2.1 then ((st.ic k.val.1.r.val * gAmpC1 N (2 ^ n) k.val.1.r.val : ℝ) : ℂ) else 0)) *
            (bufVecB hN t_alg k (a, x, y) : ℂ))) =
          (((-Real.cos (η t_alg a.tab.r.val) - 1 : ℝ) : ℂ) *
              (if consistentH a.tab H ∧ y = H x then ((st.c1 a.tab.r.val * gAmpC1 N (2 ^ n) a.tab.r.val : ℝ) : ℂ) else 0) +
            ((Real.sin (η t_alg a.tab.r.val) : ℝ) : ℂ) *
              (if consistentH a.tab H ∧ y = H x then ((st.ic a.tab.r.val * gAmpC1 N (2 ^ n) a.tab.r.val : ℝ) : ℂ) else 0)) := by
        rw [Finset.sum_eq_single k₀]
        · have ha1 : bufVecA hN t_alg k₀ (a, x, y) = 1 := by
            unfold bufVecA; dsimp only [k₀]; rw [if_pos]; cases a; simp_all
          rw [ha1, hb0 k₀]; simp [k₀]
        · intro k _ hne
          have ha0 : bufVecA hN t_alg k (a, x, y) = 0 := by
            unfold bufVecA; rw [if_neg]; intro h; apply hne; apply Subtype.ext
            rcases k with ⟨⟨tk, xk, yk⟩, _⟩; simp only [Prod.mk.injEq] at h
            have htab : a.tab = tk := congrArg V3Anc.tab h.1
            dsimp only [k₀]; simp [htab, h.2.1, h.2.2]
          rw [ha0, hb0 k]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      have hrT : a.tab.r.val < T := by omega
      have hu0 := (hu_par a.tab.r.val hk_ok.2.2.2.1).1
      have hc00 := (hu_par a.tab.r.val hk_ok.2.2.2.1).2
      unfold gV3Embed gV3EmbedR bufV3State; dsimp only
      rw [if_pos hrT, if_pos hrT, hu0, hc00]
      simp only [gEicR, hm, zero_mul, zero_add, mul_zero, add_zero]
      by_cases hcond : consistentH a.tab H ∧ y = H x
      · have hmyH : memTabY a.tab (H x) := hcond.2 ▸ hk_ok.2.2.2.2.2
        have hv0 : gEvR T hN n a.tab.r.val (a, x, y, H) = 0 := by unfold gEvR; dsimp only; rw [if_neg (by tauto)]
        have hc1 : gEc1R T hN n a.tab.r.val (a, x, y, H) = gAmpC1 N (2 ^ n) a.tab.r.val := by
          unfold gEc1R; dsimp only; rw [if_pos ⟨hm, hk_ok.1, rfl, hcond.1, hk_ok.2.2.2.2.1, hmyH, hcond.2⟩]
        rw [if_pos hcond, if_pos hcond, if_pos ⟨hk_ok.2.1, hk_ok.2.2.1⟩, hv0, hc1]; push_cast; ring
      · have hv0 : gEvR T hN n a.tab.r.val (a, x, y, H) = 0 := by
          unfold gEvR; dsimp only; rw [if_neg]; rintro ⟨_, _, _, hH, _, _, hyH⟩; exact hcond ⟨hH, hyH⟩
        have hc1 : gEc1R T hN n a.tab.r.val (a, x, y, H) = 0 := by
          unfold gEc1R; dsimp only; rw [if_neg]; rintro ⟨_, _, _, hH, _, _, hyH⟩; exact hcond ⟨hH, hyH⟩
        rw [if_neg hcond, if_neg hcond, if_pos ⟨hk_ok.2.1, hk_ok.2.2.1⟩, hv0, hc1]; simp
    · -- Not in `BufKey`: sum is 0, and `bufV3State` agrees with `st` here!
      trans (ψH (a, x, y) + 0)
      · congr 1; apply Finset.sum_eq_zero; intro k _
        have ha0 : bufVecA hN t_alg k (a, x, y) = 0 := by
          unfold bufVecA; rw [if_neg]; intro h; apply hk_ok
          rcases k with ⟨⟨tk, xk, yk⟩, hk⟩; simp only [Prod.mk.injEq] at h
          have htab : a.tab = tk := congrArg V3Anc.tab h.1
          rw [htab, h.2.1, h.2.2]; exact hk
        rw [ha0, hb0 k]; simp
      · rw [add_zero]
        dsimp only [ψH]; unfold gV3Embed gV3EmbedR bufV3State; dsimp only
        by_cases hrT : a.tab.r.val < T
        · rw [if_pos hrT, if_pos hrT]; congr 1
          simp only [gEicR, hm, mul_zero, add_zero]
          by_cases hrange : 1 ≤ a.tab.r.val ∧ a.tab.r.val ≤ t_alg
          · rw [if_pos hrange]
            by_cases hpar : a.tab.r.val % 2 = t_alg % 2
            · rw [hη t_alg a.tab.r.val hpar, Real.sin_zero, (hv_par a.tab.r.val hpar).2]; ring
            · -- Must fail one of `validTab`, `¬memTabX`, `memTabY` ⇒ `gEc1R = 0`!
              have hc10 : gEc1R T hN n a.tab.r.val (a, x, y, H) = 0 := by
                unfold gEc1R; dsimp only; rw [if_neg]; rintro ⟨_, hv, _, _, hnx, hmy, hyH⟩
                exact hk_ok ⟨hv, hrange.1, hrange.2, hpar, hnx, hyH.symm ▸ hmy⟩
              rw [hc10]; ring
          · rw [if_neg hrange]
        · rw [if_neg hrT, if_neg hrT]
  | idle x_s y_s =>
    -- Only `k = (a.tab, x_s, y_s)` can have `bufVecB k (a, x, y) ≠ 0`, and `bufVecA k (a, x, y) = 0`!
    have ha0 : ∀ k : BufKey T N n hN t_alg, bufVecA hN t_alg k (a, x, y) = 0 := fun k => by
      unfold bufVecA; rw [if_neg]; intro h; have := congrArg (fun p : V3Idx T N n => p.1.mode) h; dsimp only at this; rw [hm] at this; cases this
    by_cases hk_ok : validTab hN a.tab ∧ 1 ≤ a.tab.r.val ∧ a.tab.r.val ≤ t_alg ∧
        a.tab.r.val % 2 ≠ t_alg % 2 ∧ ¬ memTabX a.tab x_s ∧ memTabY a.tab y_s
    · let k₀ : BufKey T N n hN t_alg := ⟨(a.tab, x_s, y_s), hk_ok⟩
      have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
      have hrat := (gAmp_ratios (N := N) (M := 2 ^ n) (r := a.tab.r.val) (by omega) (by omega)).2.2.1 hk_ok.2.1
      have hamp_div : gAmpC1 N (2 ^ n) a.tab.r.val * (1 / Real.sqrt ((2 ^ n : Nat) : ℝ)) =
          gAmpIC N (2 ^ n) a.tab.r.val := by
        rw [hrat]; have hsp : 0 < Real.sqrt ((2 ^ n : Nat) : ℝ) := Real.sqrt_pos.mpr h2n_pos
        field_simp [ne_of_gt hsp]
      by_cases hx0 : x = zeroX hN
      · have hsum : ∑ k : BufKey T N n hN t_alg,
            (((((-Real.cos (η t_alg k.val.1.r.val) - 1 : ℝ) : ℂ) *
                (if consistentH k.val.1 H ∧ k.val.2.2 = H k.val.2.1 then ((st.c1 k.val.1.r.val * gAmpC1 N (2 ^ n) k.val.1.r.val : ℝ) : ℂ) else 0) +
              ((Real.sin (η t_alg k.val.1.r.val) : ℝ) : ℂ) *
                (if consistentH k.val.1 H ∧ k.val.2.2 = H k.val.2.1 then ((st.ic k.val.1.r.val * gAmpC1 N (2 ^ n) k.val.1.r.val : ℝ) : ℂ) else 0)) *
              (bufVecA hN t_alg k (a, x, y) : ℂ)) +
             ((((Real.sin (η t_alg k.val.1.r.val) : ℝ) : ℂ) *
                (if consistentH k.val.1 H ∧ k.val.2.2 = H k.val.2.1 then ((st.c1 k.val.1.r.val * gAmpC1 N (2 ^ n) k.val.1.r.val : ℝ) : ℂ) else 0) +
              ((Real.cos (η t_alg k.val.1.r.val) - 1 : ℝ) : ℂ) *
                (if consistentH k.val.1 H ∧ k.val.2.2 = H k.val.2.1 then ((st.ic k.val.1.r.val * gAmpC1 N (2 ^ n) k.val.1.r.val : ℝ) : ℂ) else 0)) *
              (bufVecB hN t_alg k (a, x, y) : ℂ))) =
            ((((Real.sin (η t_alg a.tab.r.val) : ℝ) : ℂ) *
                (if consistentH a.tab H ∧ y_s = H x_s then ((st.c1 a.tab.r.val * gAmpC1 N (2 ^ n) a.tab.r.val : ℝ) : ℂ) else 0) +
              ((Real.cos (η t_alg a.tab.r.val) - 1 : ℝ) : ℂ) *
                (if consistentH a.tab H ∧ y_s = H x_s then ((st.ic a.tab.r.val * gAmpC1 N (2 ^ n) a.tab.r.val : ℝ) : ℂ) else 0)) *
              ((1 / Real.sqrt ((2 ^ n : Nat) : ℝ) : ℝ) : ℂ)) := by
          rw [Finset.sum_eq_single k₀]
          · have hb1 : bufVecB hN t_alg k₀ (a, x, y) = 1 / Real.sqrt ((2 ^ n : Nat) : ℝ) := by
              unfold bufVecB; dsimp only [k₀]; rw [if_pos]; exact ⟨by cases a; simp_all, hx0⟩
            rw [ha0 k₀, hb1]; simp [k₀]
          · intro k _ hne
            have hb0 : bufVecB hN t_alg k (a, x, y) = 0 := by
              unfold bufVecB; rw [if_neg]; rintro ⟨h1, _⟩; apply hne; apply Subtype.ext
              rcases k with ⟨⟨tk, xk, yk⟩, _⟩
              have htab : a.tab = tk := congrArg V3Anc.tab h1
              have hmd : a.mode = V3Mode.idle xk yk := congrArg V3Anc.mode h1
              rw [hm] at hmd; injection hmd with hx' hy'
              dsimp only [k₀]; simp [htab, hx', hy']
            rw [ha0 k, hb0]; simp
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum]
        unfold gV3Embed gV3EmbedR bufV3State; dsimp only
        rw [if_pos (by omega : a.tab.r.val < T), if_pos (by omega : a.tab.r.val < T)]
        simp only [gEuR, gEvR, gEc1R, gEc0R, gEicR, hm, reduceCtorEq, false_and, ↓reduceIte, mul_zero, zero_add]
        by_cases hcond : consistentH a.tab H ∧ y_s = H x_s
        · have hic_cond : validTab hN a.tab ∧ True ∧ consistentH a.tab H ∧ ¬ memTabX a.tab x_s ∧
              memTabY a.tab y_s ∧ y_s = H x_s ∧ x = zeroX hN :=
            ⟨hk_ok.1, trivial, hcond.1, hk_ok.2.2.2.2.1, hk_ok.2.2.2.2.2, hcond.2, hx0⟩
          rw [if_pos hcond, if_pos hcond, if_pos hic_cond, if_pos ⟨hk_ok.2.1, hk_ok.2.2.1⟩]
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_add]
          congr 1; linear_combination (Real.sin (η t_alg a.tab.r.val) * st.c1 a.tab.r.val +
            (Real.cos (η t_alg a.tab.r.val) - 1) * st.ic a.tab.r.val) * hamp_div
        · have hic_neg : ¬ (validTab hN a.tab ∧ True ∧ consistentH a.tab H ∧ ¬ memTabX a.tab x_s ∧
              memTabY a.tab y_s ∧ y_s = H x_s ∧ x = zeroX hN) := by
            rintro ⟨_, _, h1, _, _, h2, _⟩; exact hcond ⟨h1, h2⟩
          rw [if_neg hcond, if_neg hcond, if_neg hic_neg, if_pos ⟨hk_ok.2.1, hk_ok.2.2.1⟩]; simp
      · trans (ψH (a, x, y) + 0)
        · congr 1; apply Finset.sum_eq_zero; intro k _
          have hb0 : bufVecB hN t_alg k (a, x, y) = 0 := by unfold bufVecB; rw [if_neg (by tauto)]
          rw [ha0 k, hb0]; simp
        · rw [add_zero]
          dsimp only [ψH]; unfold gV3Embed gV3EmbedR; dsimp only
          split_ifs <;> simp [gEuR, gEvR, gEc1R, gEc0R, gEicR, hm, hx0]
    · trans (ψH (a, x, y) + 0)
      · congr 1; apply Finset.sum_eq_zero; intro k _
        have hb0 : bufVecB hN t_alg k (a, x, y) = 0 := by
          unfold bufVecB; rw [if_neg]; rintro ⟨h1, _⟩; apply hk_ok
          rcases k with ⟨⟨tk, xk, yk⟩, hk⟩
          have htab : a.tab = tk := congrArg V3Anc.tab h1
          have hmd : a.mode = V3Mode.idle xk yk := congrArg V3Anc.mode h1
          rw [hm] at hmd; injection hmd with hx' hy'
          rw [htab, hx', hy']; exact hk
        rw [ha0 k, hb0]; simp
      · rw [add_zero]
        dsimp only [ψH]; unfold gV3Embed gV3EmbedR bufV3State; dsimp only
        by_cases hrT : a.tab.r.val < T
        · rw [if_pos hrT, if_pos hrT]; congr 1
          simp only [gEuR, gEvR, gEc1R, gEc0R, gEicR, hm, reduceCtorEq, false_and, ↓reduceIte, mul_zero, zero_add]
          by_cases hrange : 1 ≤ a.tab.r.val ∧ a.tab.r.val ≤ t_alg
          · rw [if_pos hrange]
            by_cases hpar : a.tab.r.val % 2 = t_alg % 2
            · rw [hη t_alg a.tab.r.val hpar, Real.sin_zero, Real.cos_zero]; ring
            · rw [if_neg (by intro hc; exact hk_ok ⟨hc.1, hrange.1, hrange.2, hpar, hc.2.2.2.1, hc.2.2.2.2.1⟩)]; ring
          · rw [if_neg hrange]
        · rw [if_neg hrT, if_neg hrT]

/-- Projection of `gEc0R r` onto `|u(τ)⟩` for fixed `(τ, H)`. -/
noncomputable def projEc0 (T : Nat) {N : Nat} (hN : 1 ≤ N) (n r : Nat)
    (τ : RawTab T N n) (H : Fin N → (Fin n → Bool)) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x),
    (1 / Real.sqrt ((N - r : Nat) : ℝ)) * gEc0R T hN n r (⟨τ, V3Mode.active⟩, x, zeroY n, H)

/-- **EXACT GLOBAL PROJECTION VARIANCE IDENTITY:**
    Summing `projEc0 T hN n r τ H ^ 2` over all valid `r`-tables `τ` and all `τ`-consistent
    truth tables `H` equals `1 / (N - r)` identically (zero Chebyshev, works for ANY `N > T`, `2^n > T`)! -/
private lemma sum_proj_gEc0_sq {T N n r : Nat} (hN : 1 ≤ N) (hTN : T < N) (hTM : T < 2 ^ n)
    (hr1 : 1 ≤ r) (hrT : r < T) :
    ∑ τ ∈ validTabs T hN n r, ∑ H ∈ Finset.univ.filter (consistentH τ),
      projEc0 T hN n r τ H ^ 2 = 1 / ((N - r : Nat) : ℝ) := by
  classical
  set M : Nat := 2 ^ n
  set p : ℝ := (r : ℝ) / (M : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hNr_pos : (0 : ℝ) < ((N - r : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < N - r)
  have hMr_pos : (0 : ℝ) < ((M - r : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < M - r)
  have hp_eq : v3Prob M r = p := v3Prob_eq_div (by omega) (by omega)
  have hp_pos : 0 < p := div_pos hr_pos hM_pos
  have h1mp_eq : 1 - p = ((M - r : Nat) : ℝ) / (M : ℝ) := by
    simp only [p]; rw [Nat.cast_sub (by omega : r ≤ M)]; field_simp [ne_of_gt hM_pos]
  have h1mp_pos : 0 < 1 - p := by rw [h1mp_eq]; exact div_pos hMr_pos hM_pos
  have hrat := gAmp_ratios (N := N) (M := M) (r := r) (by omega) (by omega)
  have hpos := gDen_pos (N := N) (M := M) (r := r) (by omega) (by omega)
  have hsp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hs1mp_pos : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr h1mp_pos
  -- Pointwise rewrite of `gEc0R` in terms of `gAmpU` and `(1_{H x ∈ τ} - p)`:
  have hpt_ec0 : ∀ τ ∈ validTabs T hN n r, ∀ H ∈ Finset.univ.filter (consistentH τ),
      ∀ x ∈ Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x),
      gEc0R T hN n r (⟨τ, V3Mode.active⟩, x, zeroY n, H) =
        -(gAmpU N M r / Real.sqrt (p * (1 - p))) * ((if memTabY τ (H x) then (1 : ℝ) else 0) - p) := by
    intro τ hτ H hH x hx
    rcases (Finset.mem_filter.mp hτ).2 with ⟨hv, hreq⟩
    have hcons : consistentH τ H := (Finset.mem_filter.mp hH).2
    have hnx : ¬ memTabX τ x := (Finset.mem_filter.mp hx).2
    unfold gEc0R; dsimp only
    rw [if_pos ⟨rfl, hv, hreq, hcons, hnx, rfl⟩, hp_eq]
    have hsq_prod : Real.sqrt (p * (1 - p)) = Real.sqrt p * Real.sqrt (1 - p) :=
      Real.sqrt_mul (le_of_lt hp_pos) (1 - p)
    have hsp2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt (le_of_lt hp_pos)
    have hs12 : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt (le_of_lt h1mp_pos)
    have hV_eq : gAmpV N M r = gAmpU N M r / Real.sqrt (1 - p) := by
      have h1 := hrat.1; rw [hp_eq] at h1
      rw [eq_div_iff (ne_of_gt hs1mp_pos)]; linarith only [h1]
    have hC_eq : gAmpC1 N M r = gAmpU N M r / Real.sqrt p := by
      have h1 := hrat.2.1 hr1; rw [hp_eq] at h1
      rw [eq_div_iff (ne_of_gt hsp_pos)]; linarith only [h1]
    by_cases hmy : memTabY τ (H x)
    · rw [if_neg (not_not.mpr hmy), if_pos hmy, hC_eq, hsq_prod]
      field_simp [ne_of_gt hsp_pos, ne_of_gt hs1mp_pos]
      linear_combination gAmpU N M r * Real.sqrt p * hs12
    · rw [if_pos hmy, if_neg hmy, hV_eq, hsq_prod]
      field_simp [ne_of_gt hsp_pos, ne_of_gt hs1mp_pos]
      linear_combination gAmpU N M r * Real.sqrt (1 - p) * hsp2
  -- Evaluate inner sum over `H` for each fixed `τ ∈ validTabs T hN n r`!
  have hinner : ∀ τ ∈ validTabs T hN n r,
      ∑ H ∈ Finset.univ.filter (consistentH τ), projEc0 T hN n r τ H ^ 2 =
        gAmpU N M r ^ 2 * ((M ^ (N - r) : Nat) : ℝ) := by
    intro τ hτ
    rcases (Finset.mem_filter.mp hτ).2 with ⟨hv, hreq⟩
    have hproj_sq : ∀ H ∈ Finset.univ.filter (consistentH τ),
        projEc0 T hN n r τ H ^ 2 =
        (gAmpU N M r ^ 2 / (((N - r : Nat) : ℝ) * (p * (1 - p)))) *
          (∑ x ∈ Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x),
            ((if memTabY τ (H x) then (1 : ℝ) else 0) - p)) ^ 2 := by
      intro H hH
      unfold projEc0
      have hcongr : ∑ x ∈ Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x),
          (1 / Real.sqrt ((N - r : Nat) : ℝ)) * gEc0R T hN n r (⟨τ, V3Mode.active⟩, x, zeroY n, H) =
          (-(gAmpU N M r / (Real.sqrt ((N - r : Nat) : ℝ) * Real.sqrt (p * (1 - p))))) *
          ∑ x ∈ Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x),
            ((if memTabY τ (H x) then (1 : ℝ) else 0) - p) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x hx
        rw [hpt_ec0 τ hτ H hH x hx]; ring
      rw [hcongr, mul_pow, neg_sq, div_pow, mul_pow,
          Real.sq_sqrt (le_of_lt hNr_pos), Real.sq_sqrt (mul_nonneg (le_of_lt hp_pos) (le_of_lt h1mp_pos))]
    rw [Finset.sum_congr rfl hproj_sq, ← Finset.mul_sum]
    have hvar := sum_consistentH_coll_var (hN := hN) hv (by omega : τ.r.val < N) (by omega : τ.r.val ≤ 2 ^ n)
    dsimp only at hvar
    rw [hreq] at hvar
    change (gAmpU N M r ^ 2 / (((N - r : Nat) : ℝ) * (p * (1 - p)))) *
        (∑ H ∈ Finset.univ.filter (consistentH τ),
          (∑ x ∈ Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x),
            ((if memTabY τ (H x) then (1 : ℝ) else 0) - p)) ^ 2) = _
    have hvar' : ∑ H ∈ Finset.univ.filter (consistentH τ),
          (∑ x ∈ Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x),
            ((if memTabY τ (H x) then (1 : ℝ) else 0) - p)) ^ 2 =
        ((M ^ (N - r) : Nat) : ℝ) * ((N - r : Nat) : ℝ) * p * (1 - p) := hvar
    rw [hvar']
    have hp1p_ne : p * (1 - p) ≠ 0 := ne_of_gt (mul_pos hp_pos h1mp_pos)
    have hNr_ne : ((N - r : Nat) : ℝ) ≠ 0 := ne_of_gt hNr_pos
    field_simp [hNr_ne, hp1p_ne]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, card_validTabs_eq hN r (by omega),
      Nat.cast_mul]
  unfold gAmpU
  rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos.1)]
  unfold gDenU
  have hdN_ne : ((Nat.descFactorial N r : Nat) : ℝ) ≠ 0 := ne_of_gt (descFactorial_pos_real (by omega))
  have hdM_ne : ((Nat.descFactorial M r : Nat) : ℝ) ≠ 0 := ne_of_gt (descFactorial_pos_real (by omega))
  have hNr_ne : ((N - r : Nat) : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hMp_ne : ((M ^ (N - r) : Nat) : ℝ) ≠ 0 := ne_of_gt (by positivity : (0 : ℝ) < ((M ^ (N - r) : Nat) : ℝ))
  change (((Nat.descFactorial N r : Nat) : ℝ) * ((Nat.descFactorial M r : Nat) : ℝ)) *
      (1 / (((Nat.descFactorial N r : Nat) : ℝ) * ((Nat.descFactorial M r : Nat) : ℝ) *
        ((N - r : Nat) : ℝ) * ((M ^ (N - r) : Nat) : ℝ)) * ((M ^ (N - r) : Nat) : ℝ)) = 1 / ((N - r : Nat) : ℝ)
  field_simp [hdN_ne, hdM_ne, hNr_ne, hMp_ne]; ring

/-- **EXACT TRANSFER 3 (Diffusion Error Bound via Exact Binomial Variance):**
    `vecDist (applyAlgUnitary (v3DiffUnitary T hN n t_alg) (gV3Embed st)) (gV3Embed (diffV3State st))`
    `  ≤ (2 / √(N - T)) * √(∑_{r=1}^{T-1} st.c0 r ^ 2)`
    for EVERY `N > T`, EVERY `2^n > T` (including literal `N = 2^n`!)! -/
theorem v3DiffUnitary_gV3Embed_dist_le {T N n : Nat} (hN : 1 ≤ N) (hTN : T < N) (hTM : T < 2 ^ n)
    (t_alg : Nat) (st : V3State)
    (hc0_0 : st.c0 0 = 0)
    (hu_par : ∀ r, r % 2 ≠ t_alg % 2 → st.u r = 0 ∧ st.c0 r = 0)
    (hv_par : ∀ r, r % 2 = t_alg % 2 → st.v r = 0 ∧ st.c1 r = 0) :
    vecDist (applyAlgUnitary (v3DiffUnitary T hN n t_alg) (gV3Embed T hN n st))
        (gV3Embed T hN n (diffV3State st)) ≤
      (2 / Real.sqrt ((N - T : Nat) : ℝ)) * Real.sqrt (∑ r ∈ Finset.Ico 1 T, st.c0 r ^ 2) := by
  have hNT_pos : (0 : ℝ) < ((N - T : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < N - T)
  -- Pointwise characterization of the difference vector `diff s`!
  let Δ : V3Anc T N n × Fin N × (Fin n → Bool) × (Fin N → (Fin n → Bool)) → ℂ :=
    fun s => applyAlgUnitary (v3DiffUnitary T hN n t_alg) (gV3Embed T hN n st) s -
      gV3Embed T hN n (diffV3State st) s
  have hΔ_pt : ∀ (a : V3Anc T N n) (x : Fin N) (y : Fin n → Bool) (H : Fin N → (Fin n → Bool)),
      Δ ⟨a, x, y, H⟩ =
        if a.mode = V3Mode.active ∧ validTab hN a.tab ∧ 1 ≤ a.tab.r.val ∧ a.tab.r.val < T ∧
           a.tab.r.val % 2 = t_alg % 2 ∧ consistentH a.tab H ∧ ¬ memTabX a.tab x ∧ y = zeroY n then
          (((2 / Real.sqrt ((N - a.tab.r.val : Nat) : ℝ)) * st.c0 a.tab.r.val *
            projEc0 T hN n a.tab.r.val a.tab H : ℝ) : ℂ)
        else 0 := by
    intro a x y H
    dsimp only [Δ]
    rw [applyAlgUnitary_eq_matMulVec]
    unfold matMulVec v3DiffUnitary
    cases hdb : diffBlock T hN n t_alg (a, x, y) with
    | none =>
      rw [blockDiffMat_mulVec_none _ _ _ hdb]
      have hcond_neg : ¬ (a.mode = V3Mode.active ∧ validTab hN a.tab ∧ 1 ≤ a.tab.r.val ∧
          a.tab.r.val < T ∧ a.tab.r.val % 2 = t_alg % 2 ∧ consistentH a.tab H ∧
          ¬ memTabX a.tab x ∧ y = zeroY n) := by
        intro hc
        have hsome : diffBlock T hN n t_alg (a, x, y) = some a.tab := by
          unfold diffBlock; rw [if_pos ⟨hc.1, hc.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2.2, hc.2.2.2.2.2.2.1⟩]
        rw [hsome] at hdb; cases hdb
      rw [if_neg hcond_neg]
      unfold gV3Embed gV3EmbedR diffV3State; dsimp only
      by_cases hrT : a.tab.r.val < T
      · rw [if_pos hrT, if_pos hrT]
        have hc0_term : st.c0 a.tab.r.val * gEc0R T hN n a.tab.r.val (a, x, y, H) = 0 := by
          by_cases hpar : a.tab.r.val % 2 = t_alg % 2
          · by_cases hok : a.mode = V3Mode.active ∧ validTab hN a.tab ∧ ¬ memTabX a.tab x ∧ y = zeroY n
            · exfalso
              have hsome : diffBlock T hN n t_alg (a, x, y) = some a.tab := by
                unfold diffBlock; rw [if_pos ⟨hok.1, hok.2.1, hpar, hok.2.2.2, hok.2.2.1⟩]
              rw [hsome] at hdb; cases hdb
            · unfold gEc0R; dsimp only; rw [if_neg (by tauto)]; ring
          · rw [(hu_par a.tab.r.val hpar).2]; ring
        rw [← Complex.ofReal_sub]; congr 1; linarith only [hc0_term]
      · rw [if_neg hrT, if_neg hrT]; simp
    | some τ =>
      rw [blockDiffMat_mulVec_some _ _ (fun g p hp => by unfold diffVec; rw [if_neg hp]) _ hdb]
      have hcond : a.mode = V3Mode.active ∧ validTab hN a.tab ∧ a.tab.r.val % 2 = t_alg % 2 ∧
          y = zeroY n ∧ ¬ memTabX a.tab x ∧ a.tab = τ := by
        unfold diffBlock at hdb; split_ifs at hdb with hc
        exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, Option.some.inj hdb⟩
      rcases hcond with ⟨hm, hv, hpar, hy0, hnx, htab⟩
      subst htab
      set r := a.tab.r.val
      have hNr_pos : (0 : ℝ) < ((N - r : Nat) : ℝ) := by
        exact_mod_cast (by have := a.tab.r.isLt; omega : 0 < N - r)
      have hv0 := (hv_par r hpar).1
      have hc10 := (hv_par r hpar).2
      -- Compute the inner product `∑ q, diffVec τ q * gV3Embed st (q, H)`:
      have hdot : ∑ q : V3Idx T N n, ((diffVec T hN n t_alg a.tab q : ℝ) : ℂ) *
          gV3Embed T hN n st (q.1, q.2.1, q.2.2, H) =
          if r < T ∧ consistentH a.tab H then
            ((st.u r * (Real.sqrt ((N - r : Nat) : ℝ) * gAmpU N (2 ^ n) r) +
              st.c0 r * projEc0 T hN n r a.tab H : ℝ) : ℂ)
          else 0 := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (⟨a.tab, V3Mode.active⟩ : V3Anc T N n)]
        · rw [Fintype.sum_prod_type]
          have hx_pt : ∀ x' : Fin N,
              ∑ y' : Fin n → Bool, ((diffVec T hN n t_alg a.tab (⟨a.tab, V3Mode.active⟩, x', y') : ℝ) : ℂ) *
                gV3Embed T hN n st (⟨a.tab, V3Mode.active⟩, x', y', H) =
              if ¬ memTabX a.tab x' then
                if r < T ∧ consistentH a.tab H then
                  (((1 / Real.sqrt ((N - r : Nat) : ℝ)) *
                    (st.u r * gAmpU N (2 ^ n) r +
                     st.c0 r * gEc0R T hN n r (⟨a.tab, V3Mode.active⟩, x', zeroY n, H)) : ℝ) : ℂ)
                else 0
              else 0 := by
            intro x'
            rw [Finset.sum_eq_single (zeroY n)]
            · by_cases hnx' : ¬ memTabX a.tab x'
              · rw [if_pos hnx']
                have hdb' : diffBlock T hN n t_alg (⟨a.tab, V3Mode.active⟩, x', zeroY n) = some a.tab := by
                  unfold diffBlock; rw [if_pos ⟨rfl, hv, hpar, rfl, hnx'⟩]
                unfold diffVec; rw [if_pos hdb']
                unfold gV3Embed gV3EmbedR; dsimp only
                have hr_def : a.tab.r.val = r := rfl
                simp only [hr_def]
                by_cases hrc : r < T ∧ consistentH a.tab H
                · rw [if_pos hrc, if_pos hrc.1, hv0, hc10]
                  simp only [gEicR, zero_mul, add_zero, mul_zero]
                  have hu_eq : gEuR T hN n r (⟨a.tab, V3Mode.active⟩, x', zeroY n, H) = gAmpU N (2 ^ n) r := by
                    unfold gEuR; dsimp only; rw [if_pos ⟨rfl, hv, rfl, hrc.2, hnx', rfl⟩]
                  rw [hu_eq, ← Complex.ofReal_mul]
                · rw [if_neg hrc]
                  by_cases hrT : r < T
                  · have hnc : ¬ consistentH a.tab H := by tauto
                    rw [if_pos hrT, hv0, hc10]
                    have hu0 : gEuR T hN n r (⟨a.tab, V3Mode.active⟩, x', zeroY n, H) = 0 := by
                      unfold gEuR; dsimp only; rw [if_neg (by tauto)]
                    have hc00 : gEc0R T hN n r (⟨a.tab, V3Mode.active⟩, x', zeroY n, H) = 0 := by
                      unfold gEc0R; dsimp only; rw [if_neg (by tauto)]
                    simp [hu0, hc00, gEicR]
                  · rw [if_neg hrT]; simp
              · rw [if_neg hnx']
                have hdb' : diffBlock T hN n t_alg (⟨a.tab, V3Mode.active⟩, x', zeroY n) ≠ some a.tab := by
                  unfold diffBlock; rw [if_neg (by tauto)]; simp
                unfold diffVec; rw [if_neg hdb']; simp
            · intro y' _ hy'
              have hdb' : diffBlock T hN n t_alg (⟨a.tab, V3Mode.active⟩, x', y') ≠ some a.tab := by
                unfold diffBlock; rw [if_neg (by tauto)]; simp
              unfold diffVec; rw [if_neg hdb']; simp
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hx_pt]
          rw [← Finset.sum_filter]
          by_cases hrc : r < T ∧ consistentH a.tab H
          · simp only [if_pos hrc, ← Complex.ofReal_sum]
            congr 1
            have hsplit : ∑ x' ∈ Finset.univ.filter (fun x' : Fin N => ¬ memTabX a.tab x'),
                (1 / Real.sqrt ((N - r : Nat) : ℝ)) *
                  (st.u r * gAmpU N (2 ^ n) r + st.c0 r * gEc0R T hN n r (⟨a.tab, V3Mode.active⟩, x', zeroY n, H)) =
                (∑ _x' ∈ Finset.univ.filter (fun x' : Fin N => ¬ memTabX a.tab x'),
                  (1 / Real.sqrt ((N - r : Nat) : ℝ)) * (st.u r * gAmpU N (2 ^ n) r)) +
                st.c0 r * projEc0 T hN n r a.tab H := by
              unfold projEc0
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro x' _; ring
            rw [hsplit, Finset.sum_const, nsmul_eq_mul, card_unqueried_eq hv]
            congr 1
            have hs : Real.sqrt ((N - r : Nat) : ℝ) ^ 2 = ((N - r : Nat) : ℝ) :=
              Real.sq_sqrt (le_of_lt hNr_pos)
            have hsp : 0 < Real.sqrt ((N - r : Nat) : ℝ) := Real.sqrt_pos.mpr hNr_pos
            field_simp [ne_of_gt hsp]; ring_nf; rw [hs]; ring
          · simp [hrc]
        · intro a' _ ha'
          rw [Fintype.sum_prod_type]; apply Finset.sum_eq_zero; intro x' _
          apply Finset.sum_eq_zero; intro y' _
          have hdb' : diffBlock T hN n t_alg (a', x', y') ≠ some a.tab := by
            intro h; unfold diffBlock at h; split_ifs at h with hc
            apply ha'; cases a'; dsimp only at hc h; rw [Option.some.inj h, hc.1]
          unfold diffVec; rw [if_neg hdb']; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdot]
      have hdv : diffVec T hN n t_alg a.tab (a, x, y) = 1 / Real.sqrt ((N - r : Nat) : ℝ) := by
        unfold diffVec; rw [if_pos hdb]
      rw [hdv]
      unfold gV3Embed gV3EmbedR diffV3State; dsimp only
      have hr_def : a.tab.r.val = r := rfl
      simp only [hr_def]
      by_cases hrc : r < T ∧ consistentH a.tab H
      · rw [if_pos hrc, if_pos hrc.1, if_pos hrc.1, hv0, hc10]
        simp only [gEicR, hm, zero_mul, add_zero, mul_zero]
        have hu_eq : gEuR T hN n r (a, x, y, H) = gAmpU N (2 ^ n) r := by
          unfold gEuR; dsimp only; rw [if_pos ⟨hm, hv, rfl, hrc.2, hnx, hy0⟩]
        rw [hu_eq]
        have halg : ((2 * (1 / Real.sqrt ((N - r : Nat) : ℝ)) : ℝ) : ℂ) *
            ((st.u r * (Real.sqrt ((N - r : Nat) : ℝ) * gAmpU N (2 ^ n) r) +
              st.c0 r * projEc0 T hN n r a.tab H : ℝ) : ℂ) -
            ((st.u r * gAmpU N (2 ^ n) r + st.c0 r * gEc0R T hN n r (a, x, y, H) : ℝ) : ℂ) -
            ((st.u r * gAmpU N (2 ^ n) r + -st.c0 r * gEc0R T hN n r (a, x, y, H) : ℝ) : ℂ) =
            (((2 / Real.sqrt ((N - r : Nat) : ℝ)) * st.c0 r * projEc0 T hN n r a.tab H : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sub]
          congr 1
          have hsp : 0 < Real.sqrt ((N - r : Nat) : ℝ) := Real.sqrt_pos.mpr hNr_pos
          field_simp [ne_of_gt hsp]; ring
        rw [halg]
        by_cases hr1 : 1 ≤ r
        · rw [if_pos ⟨trivial, hv, hr1, hrc.1, hpar, hrc.2, hnx, hy0⟩]
        · have hr0 : r = 0 := by omega
          rw [if_neg (by tauto), hr0, hc0_0]; simp
      · rw [if_neg hrc, mul_zero, zero_sub]
        have hrhs_neg : ¬ (a.mode = V3Mode.active ∧ validTab hN a.tab ∧ 1 ≤ r ∧ r < T ∧
            r % 2 = t_alg % 2 ∧ consistentH a.tab H ∧ ¬ memTabX a.tab x ∧ y = zeroY n) := by
          rintro ⟨_, _, _, h1, _, h2, _, _⟩; exact hrc ⟨h1, h2⟩
        by_cases hrT : r < T
        · have hnc : ¬ consistentH a.tab H := by tauto
          rw [if_pos hrT, if_pos hrT, if_neg hrhs_neg, hv0, hc10]
          have hu0 : gEuR T hN n r (a, x, y, H) = 0 := by unfold gEuR; dsimp only; rw [if_neg (by tauto)]
          have hc00 : gEc0R T hN n r (a, x, y, H) = 0 := by unfold gEc0R; dsimp only; rw [if_neg (by tauto)]
          simp [hu0, hc00, gEicR, hm]
        · rw [if_neg hrT, if_neg hrT, if_neg hrhs_neg]; simp
  -- Compute exact `vecNormSq Δ` and bound by `(4 / (N - T)) * ∑_{r ∈ Ico 1 T} st.c0 r ^ 2`!
  have hnorm_sq : vecNormSq Δ ≤ (4 / ((N - T : Nat) : ℝ)) * ∑ r ∈ Finset.Ico 1 T, st.c0 r ^ 2 := by
    unfold vecNormSq
    -- Sum `‖Δ ⟨a, x, y, H⟩‖^2` explicitly over `(a, x, y, H)`!
    rw [Fintype.sum_prod_type]
    have ha_sum : ∀ a : V3Anc T N n,
        ∑ xyH : Fin N × (Fin n → Bool) × (Fin N → (Fin n → Bool)), ‖Δ (a, xyH)‖ ^ 2 =
        if a.mode = V3Mode.active ∧ validTab hN a.tab ∧ 1 ≤ a.tab.r.val ∧ a.tab.r.val < T ∧
           a.tab.r.val % 2 = t_alg % 2 then
          ∑ H ∈ Finset.univ.filter (consistentH a.tab),
            4 * st.c0 a.tab.r.val ^ 2 * projEc0 T hN n a.tab.r.val a.tab H ^ 2
        else 0 := by
      intro a
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      by_cases ha : a.mode = V3Mode.active ∧ validTab hN a.tab ∧ 1 ≤ a.tab.r.val ∧
          a.tab.r.val < T ∧ a.tab.r.val % 2 = t_alg % 2
      · rw [if_pos ha]
        have hNr_pos : (0 : ℝ) < ((N - a.tab.r.val : Nat) : ℝ) := by
          exact_mod_cast (by omega : 0 < N - a.tab.r.val)
        have hpt : ∀ x : Fin N, ∑ y : Fin n → Bool, ∑ H : Fin N → (Fin n → Bool), ‖Δ (a, x, y, H)‖ ^ 2 =
            if ¬ memTabX a.tab x then
              ∑ H ∈ Finset.univ.filter (consistentH a.tab),
                (4 / ((N - a.tab.r.val : Nat) : ℝ)) * st.c0 a.tab.r.val ^ 2 *
                  projEc0 T hN n a.tab.r.val a.tab H ^ 2
            else 0 := by
          intro x
          rw [Finset.sum_eq_single (zeroY n)]
          · by_cases hnx : ¬ memTabX a.tab x
            · rw [if_pos hnx, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro H _
              rw [hΔ_pt a x (zeroY n) H]
              by_cases hH : consistentH a.tab H
              · rw [if_pos ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2, hH, hnx, rfl⟩, if_pos hH,
                    Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, div_pow,
                    Real.sq_sqrt (le_of_lt hNr_pos)]
                norm_num
              · rw [if_neg (by tauto), if_neg hH]; simp
            · rw [if_neg hnx]; apply Finset.sum_eq_zero; intro H _
              rw [hΔ_pt a x (zeroY n) H, if_neg (by tauto)]; simp
          · intro y _ hy; apply Finset.sum_eq_zero; intro H _
            rw [hΔ_pt a x y H, if_neg (by tauto)]; simp
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_unqueried_eq ha.2.1,
                 Finset.mul_sum]
        apply Finset.sum_congr rfl; intro H _
        have hNr_ne : ((N - a.tab.r.val : Nat) : ℝ) ≠ 0 := ne_of_gt hNr_pos
        field_simp [hNr_ne]
      · rw [if_neg ha]
        apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
        apply Finset.sum_eq_zero; intro H _; rw [hΔ_pt a x y H, if_neg (by tauto)]; simp
    simp_rw [ha_sum]
    -- Reindex active `a = ⟨τ, active⟩` by `(r, τ)` with `r ∈ Ico 1 T` and `τ ∈ validTabs r`!
    have hact_sum : ∑ a : V3Anc T N n,
        (if a.mode = V3Mode.active ∧ validTab hN a.tab ∧ 1 ≤ a.tab.r.val ∧ a.tab.r.val < T ∧
            a.tab.r.val % 2 = t_alg % 2 then
          ∑ H ∈ Finset.univ.filter (consistentH a.tab),
            4 * st.c0 a.tab.r.val ^ 2 * projEc0 T hN n a.tab.r.val a.tab H ^ 2 else 0) =
        ∑ r ∈ Finset.Ico 1 T,
          if r % 2 = t_alg % 2 then
            ∑ τ ∈ validTabs T hN n r, ∑ H ∈ Finset.univ.filter (consistentH τ),
              4 * st.c0 r ^ 2 * projEc0 T hN n r τ H ^ 2
          else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_filter,
          ← Finset.sum_sigma ((Finset.Ico 1 T).filter (fun r => r % 2 = t_alg % 2))
            (fun r => validTabs T hN n r)
            (fun q => ∑ H ∈ Finset.univ.filter (consistentH q.2), 4 * st.c0 q.1 ^ 2 * projEc0 T hN n q.1 q.2 H ^ 2)]
      symm
      apply Finset.sum_bij (fun (q : (_ : Nat) × RawTab T N n) _ => (⟨q.2, V3Mode.active⟩ : V3Anc T N n))
      · intro q hq
        rcases Finset.mem_sigma.mp hq with ⟨hr, hτ⟩
        rcases Finset.mem_filter.mp hr with ⟨hIco, hpar⟩
        rcases Finset.mem_Ico.mp hIco with ⟨hr1, hrT⟩
        rcases (Finset.mem_filter.mp hτ).2 with ⟨hv, hreq⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hv, hreq.symm ▸ hr1, hreq.symm ▸ hrT, hreq.symm ▸ hpar⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        have hτ : q₁.2 = q₂.2 := congrArg V3Anc.tab heq
        have hr1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq₁).2).2.2
        have hr2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq₂).2).2.2
        cases q₁ with | mk r1 t1 => cases q₂ with | mk r2 t2 =>
        dsimp only at hτ hr1 hr2
        have hr : r1 = r2 := hr1.symm.trans (congrArg (fun t => t.r.val) hτ |>.trans hr2)
        subst hr; subst hτ; rfl
      · intro a ha
        rcases (Finset.mem_filter.mp ha).2 with ⟨hm, hv, hr1, hrT, hpar⟩
        refine ⟨⟨a.tab.r.val, a.tab⟩, ?_, by cases a; simp_all⟩
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr1, hrT⟩, hpar⟩, ?_⟩
        simp only [validTabs, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hv, trivial⟩
      · intro q hq
        have hreq := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2.2
        simp only [hreq]
    rw [hact_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro r hr
    rcases Finset.mem_Ico.mp hr with ⟨hr1, hrT⟩
    by_cases hpar : r % 2 = t_alg % 2
    · rw [if_pos hpar]
      have hfac : ∑ τ ∈ validTabs T hN n r, ∑ H ∈ Finset.univ.filter (consistentH τ),
            4 * st.c0 r ^ 2 * projEc0 T hN n r τ H ^ 2 =
          (4 * st.c0 r ^ 2) * ∑ τ ∈ validTabs T hN n r, ∑ H ∈ Finset.univ.filter (consistentH τ),
            projEc0 T hN n r τ H ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro τ _; rw [Finset.mul_sum]
      rw [hfac, sum_proj_gEc0_sq hN hTN hTM hr1 hrT]
      have hmono : 1 / ((N - r : Nat) : ℝ) ≤ 1 / ((N - T : Nat) : ℝ) :=
        one_div_le_one_div_of_le hNT_pos (by exact_mod_cast (by omega : N - T ≤ N - r))
      have h1 := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 4 * st.c0 r ^ 2)
      linarith only [h1, show (4 * st.c0 r ^ 2) * (1 / ((N - T : Nat) : ℝ)) =
        (4 / ((N - T : Nat) : ℝ)) * st.c0 r ^ 2 by ring]
    · rw [if_neg hpar]; positivity
  -- Take `√` of `hnorm_sq`!
  change Real.sqrt (vecNormSq Δ) ≤ _
  calc Real.sqrt (vecNormSq Δ)
      ≤ Real.sqrt ((4 / ((N - T : Nat) : ℝ)) * ∑ r ∈ Finset.Ico 1 T, st.c0 r ^ 2) := Real.sqrt_le_sqrt hnorm_sq
    _ = Real.sqrt (4 / ((N - T : Nat) : ℝ)) * Real.sqrt (∑ r ∈ Finset.Ico 1 T, st.c0 r ^ 2) :=
        Real.sqrt_mul (by positivity) _
    _ = (2 / Real.sqrt ((N - T : Nat) : ℝ)) * Real.sqrt (∑ r ∈ Finset.Ico 1 T, st.c0 r ^ 2) := by
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Helper 1 for `v3RotUnitary_gV3Embed_pt`: inner product `⟨rotVecA k, gV3Embed st (·, H)⟩`. -/
private lemma v3RotUnitary_dotA {T N n : Nat} (hN : 1 ≤ N)
    {t_alg : Nat} (_ht_lt : t_alg < T)
    (st : V3State)
    (hu_par : ∀ r, r % 2 ≠ t_alg % 2 → st.u r = 0 ∧ st.c0 r = 0)
    (H : Fin N → (Fin n → Bool)) (k : RotKey T N n hN t_alg) :
    ∑ q : V3Idx T N n, (rotVecA hN t_alg k q : ℂ) * gV3Embed T hN n st (q.1, q.2.1, q.2.2, H) =
      if consistentH k.val H then
        ((st.v (k.val.r.val - 1) * gAmpV N (2 ^ n) (k.val.r.val - 1) : ℝ) : ℂ)
      else 0 := by
  rcases k with ⟨τ, hv, hr1, hrt, hpar⟩
  let idx : Fin T := ⟨τ.r.val - 1, by omega⟩
  let τp : RawTab T N n := popTab hN τ hr1
  let p₀ : V3Idx T N n := (⟨τp, V3Mode.active⟩, τ.xs idx, τ.ys idx)
  have hsingle : ∑ q : V3Idx T N n,
      (rotVecA hN t_alg ⟨τ, hv, hr1, hrt, hpar⟩ q : ℂ) * gV3Embed T hN n st (q.1, q.2.1, q.2.2, H) =
      gV3Embed T hN n st (p₀.1, p₀.2.1, p₀.2.2, H) := by
    rw [Finset.sum_eq_single p₀]
    · unfold rotVecA; simp [p₀, τp, idx]
    · intro q _ hq; unfold rotVecA; rw [if_neg hq]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsingle]; dsimp only [p₀]; unfold gV3Embed gV3EmbedR; dsimp only
  have hrp_val : τp.r.val = τ.r.val - 1 := rfl
  rw [hrp_val, if_pos (by omega : τ.r.val - 1 < T)]
  have hpar_m1 : (τ.r.val - 1) % 2 ≠ t_alg % 2 := by omega
  rw [(hu_par _ hpar_m1).1, (hu_par _ hpar_m1).2]
  simp only [gEicR, zero_mul, zero_add, mul_zero, add_zero]
  rcases validTab_popTab hv hr1 with ⟨hvp, hnxp, hnyp⟩
  have hcons_iff : consistentH τ H ↔ consistentH τp H ∧ τ.ys idx = H (τ.xs idx) := by
    constructor
    · intro hH
      refine ⟨fun i hi => ?_, hH idx (by simp [idx]; omega)⟩
      have hne : i ≠ ⟨τ.r.val - 1, by have := τ.r.isLt; omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      simp only [τp, popTab]; rw [Function.update_of_ne hne, Function.update_of_ne hne]
      exact hH i (by omega)
    · rintro ⟨hHp, hlast⟩ i hi
      by_cases heq : i = idx
      · subst heq; exact hlast
      · have hne_v : i.val ≠ τ.r.val - 1 := fun h => heq (Fin.ext h)
        have hne : i ≠ ⟨τ.r.val - 1, by have := τ.r.isLt; omega⟩ := heq
        have h := hHp i (by simp [τp, popTab]; omega)
        simp only [τp, popTab] at h
        rw [Function.update_of_ne hne, Function.update_of_ne hne] at h
        exact h
  by_cases hH : consistentH τ H
  · rw [if_pos hH]; rcases hcons_iff.mp hH with ⟨hHp, hlast⟩
    have hnyH : ¬ memTabY τp (H (τ.xs idx)) := hlast ▸ hnyp
    have hv_eq : gEvR T hN n (τ.r.val - 1) (⟨τp, V3Mode.active⟩, τ.xs idx, τ.ys idx, H) =
        gAmpV N (2 ^ n) (τ.r.val - 1) := by
      unfold gEvR; dsimp only; rw [if_pos ⟨rfl, hvp, hrp_val, hHp, hnxp, hnyH, hlast⟩]
    have hc1_eq : gEc1R T hN n (τ.r.val - 1) (⟨τp, V3Mode.active⟩, τ.xs idx, τ.ys idx, H) = 0 := by
      unfold gEc1R; dsimp only; rw [if_neg (by tauto)]
    rw [hv_eq, hc1_eq]; simp
  · rw [if_neg hH]
    have hnot : ¬ (consistentH τp H ∧ τ.ys idx = H (τ.xs idx)) := mt hcons_iff.mpr hH
    have hv0 : gEvR T hN n (τ.r.val - 1) (⟨τp, V3Mode.active⟩, τ.xs idx, τ.ys idx, H) = 0 := by
      unfold gEvR; dsimp only; rw [if_neg]; rintro ⟨_, _, _, h1, _, _, h2⟩; exact hnot ⟨h1, h2⟩
    have hc10 : gEc1R T hN n (τ.r.val - 1) (⟨τp, V3Mode.active⟩, τ.xs idx, τ.ys idx, H) = 0 := by
      unfold gEc1R; dsimp only; rw [if_neg]; rintro ⟨_, _, _, h1, _, _, h2⟩; exact hnot ⟨h1, h2⟩
    rw [hv0, hc10]; simp

/-- Helper 2 for `v3RotUnitary_gV3Embed_pt`: inner product `⟨rotVecB k, gV3Embed st (·, H)⟩`. -/
private lemma v3RotUnitary_dotB {T N n : Nat} (hN : 1 ≤ N) (hTN : T < N) (hTM : T < 2 ^ n)
    {t_alg : Nat} (ht_lt : t_alg < T)
    (st : V3State)
    (hv_par : ∀ r, r % 2 = t_alg % 2 → st.v r = 0 ∧ st.c1 r = 0)
    (H : Fin N → (Fin n → Bool)) (k : RotKey T N n hN t_alg) :
    ∑ q : V3Idx T N n, (rotVecB hN t_alg k q : ℂ) * gV3Embed T hN n st (q.1, q.2.1, q.2.2, H) =
      if consistentH k.val H then
        ((st.u k.val.r.val * gAmpV N (2 ^ n) (k.val.r.val - 1) +
          st.c0 k.val.r.val * projEc0 T hN n k.val.r.val k.val H : ℝ) : ℂ)
      else 0 := by
  rcases k with ⟨τ, hv, hr1, hrt, hpar⟩
  set r := τ.r.val
  have hr_lt : r < T := by omega
  have hNr_pos : (0 : ℝ) < ((N - r : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < N - r)
  have hv0 := (hv_par r hpar).1
  have hc10 := (hv_par r hpar).2
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (⟨τ, V3Mode.active⟩ : V3Anc T N n)]
  · rw [Fintype.sum_prod_type]
    have hx_pt : ∀ x' : Fin N,
        ∑ y' : Fin n → Bool,
          (rotVecB hN t_alg ⟨τ, hv, hr1, hrt, hpar⟩ (⟨τ, V3Mode.active⟩, x', y') : ℂ) *
            gV3Embed T hN n st (⟨τ, V3Mode.active⟩, x', y', H) =
        if ¬ memTabX τ x' then
          if consistentH τ H then
            (((1 / Real.sqrt ((N - r : Nat) : ℝ)) *
              (st.u r * gAmpU N (2 ^ n) r +
               st.c0 r * gEc0R T hN n r (⟨τ, V3Mode.active⟩, x', zeroY n, H)) : ℝ) : ℂ)
          else 0
        else 0 := by
      intro x'
      rw [Finset.sum_eq_single (zeroY n)]
      · by_cases hnx' : ¬ memTabX τ x'
        · rw [if_pos hnx']
          unfold rotVecB; dsimp only; rw [if_pos ⟨rfl, hnx', rfl⟩]
          unfold gV3Embed gV3EmbedR; dsimp only
          have hr_def : τ.r.val = r := rfl
          simp only [hr_def]
          rw [if_pos hr_lt, hv0, hc10]
          simp only [gEicR, zero_mul, add_zero, mul_zero]
          by_cases hH : consistentH τ H
          · rw [if_pos hH]
            have hu_eq : gEuR T hN n r (⟨τ, V3Mode.active⟩, x', zeroY n, H) = gAmpU N (2 ^ n) r := by
              unfold gEuR; dsimp only; rw [if_pos ⟨rfl, hv, rfl, hH, hnx', rfl⟩]
            rw [hu_eq, ← Complex.ofReal_mul]
          · rw [if_neg hH]
            have hu0 : gEuR T hN n r (⟨τ, V3Mode.active⟩, x', zeroY n, H) = 0 := by
              unfold gEuR; dsimp only; rw [if_neg (by tauto)]
            have hc00 : gEc0R T hN n r (⟨τ, V3Mode.active⟩, x', zeroY n, H) = 0 := by
              unfold gEc0R; dsimp only; rw [if_neg (by tauto)]
            simp [hu0, hc00]
        · rw [if_neg hnx']; unfold rotVecB; dsimp only; rw [if_neg (by tauto)]; simp
      · intro y' _ hy'; unfold rotVecB; dsimp only; rw [if_neg (by tauto)]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hx_pt]
    rw [← Finset.sum_filter]
    by_cases hH : consistentH τ H
    · simp only [if_pos hH, ← Complex.ofReal_sum]
      congr 1
      have hsplit : ∑ x' ∈ Finset.univ.filter (fun x' : Fin N => ¬ memTabX τ x'),
          (1 / Real.sqrt ((N - r : Nat) : ℝ)) *
            (st.u r * gAmpU N (2 ^ n) r + st.c0 r * gEc0R T hN n r (⟨τ, V3Mode.active⟩, x', zeroY n, H)) =
          (∑ _x' ∈ Finset.univ.filter (fun x' : Fin N => ¬ memTabX τ x'),
            (1 / Real.sqrt ((N - r : Nat) : ℝ)) * (st.u r * gAmpU N (2 ^ n) r)) +
          st.c0 r * projEc0 T hN n r τ H := by
        unfold projEc0
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x' _; ring
      rw [hsplit, Finset.sum_const, nsmul_eq_mul, card_unqueried_eq hv]
      congr 1
      have hrat := (gAmp_ratios (N := N) (M := 2 ^ n) (r := r - 1) (by omega) (by omega)).2.2.2 (by omega)
      have hrm1p1 : r - 1 + 1 = r := by omega
      rw [hrm1p1] at hrat
      rw [hrat]
      have hs : Real.sqrt ((N - r : Nat) : ℝ) * Real.sqrt ((N - r : Nat) : ℝ) = ((N - r : Nat) : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hNr_pos)
      have hsp : 0 < Real.sqrt ((N - r : Nat) : ℝ) := Real.sqrt_pos.mpr hNr_pos
      field_simp [ne_of_gt hsp]
      rw [← hs]; ring
    · simp [hH]
  · intro a' _ ha'; rw [Fintype.sum_prod_type]; apply Finset.sum_eq_zero; intro x' _
    apply Finset.sum_eq_zero; intro y' _; unfold rotVecB; dsimp only; rw [if_neg (by tauto)]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Pointwise residual of `v3RotUnitary` on `gV3Embed`: exact on `u, v`, residual supported ONLY on `c0`! -/
private lemma v3RotUnitary_gV3Embed_pt {T N n : Nat} (hN : 1 ≤ N) (hTN : T < N) (hTM : T < 2 ^ n)
    {t_alg : Nat} (_ht_ge1 : 1 ≤ t_alg) (ht_lt : t_alg < T)
    (θ : Nat → Nat → ℝ) (st : V3State)
    (hu_par : ∀ r, r % 2 ≠ t_alg % 2 → st.u r = 0 ∧ st.c0 r = 0)
    (hv_par : ∀ r, r % 2 = t_alg % 2 → st.v r = 0 ∧ st.c1 r = 0)
    (a : V3Anc T N n) (x : Fin N) (y : Fin n → Bool) (H : Fin N → (Fin n → Bool)) :
    applyAlgUnitary (v3RotUnitary T hN n θ t_alg) (gV3Embed T hN n st) (a, x, y, H) -
      gV3Embed T hN n (rotV3State θ t_alg st) (a, x, y, H) =
        ∑ k : RotKey T N n hN t_alg,
          if consistentH k.val H then
            (((-Real.sin (θ t_alg k.val.r.val) * (st.c0 k.val.r.val * projEc0 T hN n k.val.r.val k.val H) *
                rotVecA hN t_alg k (a, x, y) +
               (Real.cos (θ t_alg k.val.r.val) - 1) * (st.c0 k.val.r.val * projEc0 T hN n k.val.r.val k.val H) *
                rotVecB hN t_alg k (a, x, y)) : ℝ) : ℂ)
          else 0 := by
    rw [applyAlgUnitary_eq_matMulVec]
    unfold matMulVec v3RotUnitary
    rw [ortho2DMat_mulVec]
    let ψH : V3Idx T N n → ℂ := fun p => gV3Embed T hN n st (p.1, p.2.1, p.2.2, H)
    have hdotA := v3RotUnitary_dotA hN ht_lt st hu_par H
    have hdotB := v3RotUnitary_dotB hN hTN hTM ht_lt st hv_par H
    simp_rw [hdotA, hdotB]
    -- Split the sum over `k : RotKey` into the exact `(u, v)` rotation + the `c0` residual!
    have hsplit_k :
        ∑ k : RotKey T N n hN t_alg,
          ((((Real.cos (θ t_alg k.val.r.val) - 1 : ℝ) : ℂ) *
              (if consistentH k.val H then ((st.v (k.val.r.val - 1) * gAmpV N (2 ^ n) (k.val.r.val - 1) : ℝ) : ℂ) else 0) +
            ((-Real.sin (θ t_alg k.val.r.val) : ℝ) : ℂ) *
              (if consistentH k.val H then ((st.u k.val.r.val * gAmpV N (2 ^ n) (k.val.r.val - 1) +
                st.c0 k.val.r.val * projEc0 T hN n k.val.r.val k.val H : ℝ) : ℂ) else 0)) *
            (rotVecA hN t_alg k (a, x, y) : ℂ) +
           (((Real.sin (θ t_alg k.val.r.val) : ℝ) : ℂ) *
              (if consistentH k.val H then ((st.v (k.val.r.val - 1) * gAmpV N (2 ^ n) (k.val.r.val - 1) : ℝ) : ℂ) else 0) +
            ((Real.cos (θ t_alg k.val.r.val) - 1 : ℝ) : ℂ) *
              (if consistentH k.val H then ((st.u k.val.r.val * gAmpV N (2 ^ n) (k.val.r.val - 1) +
                st.c0 k.val.r.val * projEc0 T hN n k.val.r.val k.val H : ℝ) : ℂ) else 0)) *
            (rotVecB hN t_alg k (a, x, y) : ℂ)) =
        (∑ k : RotKey T N n hN t_alg,
          if consistentH k.val H then
            ((((Real.cos (θ t_alg k.val.r.val) - 1) * st.v (k.val.r.val - 1) -
               Real.sin (θ t_alg k.val.r.val) * st.u k.val.r.val) * gAmpV N (2 ^ n) (k.val.r.val - 1) *
                rotVecA hN t_alg k (a, x, y) +
              (Real.sin (θ t_alg k.val.r.val) * st.v (k.val.r.val - 1) +
               (Real.cos (θ t_alg k.val.r.val) - 1) * st.u k.val.r.val) * gAmpV N (2 ^ n) (k.val.r.val - 1) *
                rotVecB hN t_alg k (a, x, y) : ℝ) : ℂ)
          else 0) +
        (∑ k : RotKey T N n hN t_alg,
          if consistentH k.val H then
            (((-Real.sin (θ t_alg k.val.r.val) * (st.c0 k.val.r.val * projEc0 T hN n k.val.r.val k.val H) *
                rotVecA hN t_alg k (a, x, y) +
               (Real.cos (θ t_alg k.val.r.val) - 1) * (st.c0 k.val.r.val * projEc0 T hN n k.val.r.val k.val H) *
                rotVecB hN t_alg k (a, x, y)) : ℝ) : ℂ)
          else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      by_cases hH : consistentH k.val H
      · simp only [if_pos hH]; push_cast; ring
      · simp only [if_neg hH]; simp
    rw [hsplit_k]
    -- Show the exact `(u, v)` rotation matches `gV3Embed (rotV3State θ t_alg st) - ψH`!
    suffices hexact :
        ψH (a, x, y) +
        (∑ k : RotKey T N n hN t_alg,
          if consistentH k.val H then
            ((((Real.cos (θ t_alg k.val.r.val) - 1) * st.v (k.val.r.val - 1) -
               Real.sin (θ t_alg k.val.r.val) * st.u k.val.r.val) * gAmpV N (2 ^ n) (k.val.r.val - 1) *
                rotVecA hN t_alg k (a, x, y) +
              (Real.sin (θ t_alg k.val.r.val) * st.v (k.val.r.val - 1) +
               (Real.cos (θ t_alg k.val.r.val) - 1) * st.u k.val.r.val) * gAmpV N (2 ^ n) (k.val.r.val - 1) *
                rotVecB hN t_alg k (a, x, y) : ℝ) : ℂ)
          else 0) =
        gV3Embed T hN n (rotV3State θ t_alg st) (a, x, y, H) by
      linear_combination hexact
    -- Evaluate at `(a, x, y)` by cases on `a.mode` and parity of `a.tab.r.val`!
    cases hm : a.mode with
    | idle x_s y_s =>
      trans (ψH (a, x, y) + 0)
      · congr 1; apply Finset.sum_eq_zero; intro k _
        have hA0 : rotVecA hN t_alg k (a, x, y) = 0 := by
          unfold rotVecA; rw [if_neg]; intro h; have := congrArg (fun p : V3Idx T N n => p.1.mode) h; dsimp only at this; rw [hm] at this; cases this
        have hB0 : rotVecB hN t_alg k (a, x, y) = 0 := by
          unfold rotVecB; rw [if_neg]; rintro ⟨h, _⟩; have := congrArg V3Anc.mode h; rw [hm] at this; cases this
        split_ifs <;> simp [hA0, hB0]
      · rw [add_zero]; dsimp only [ψH]; unfold gV3Embed gV3EmbedR rotV3State; dsimp only
        split_ifs <;> simp [gEuR, gEvR, gEc1R, gEc0R, hm]
    | readout x_s y_s =>
      trans (ψH (a, x, y) + 0)
      · congr 1; apply Finset.sum_eq_zero; intro k _
        have hA0 : rotVecA hN t_alg k (a, x, y) = 0 := by
          unfold rotVecA; rw [if_neg]; intro h; have := congrArg (fun p : V3Idx T N n => p.1.mode) h; dsimp only at this; rw [hm] at this; cases this
        have hB0 : rotVecB hN t_alg k (a, x, y) = 0 := by
          unfold rotVecB; rw [if_neg]; rintro ⟨h, _⟩; have := congrArg V3Anc.mode h; rw [hm] at this; cases this
        split_ifs <;> simp [hA0, hB0]
      · rw [add_zero]; dsimp only [ψH]; unfold gV3Embed gV3EmbedR rotV3State; dsimp only
        split_ifs <;> simp [gEuR, gEvR, gEc1R, gEc0R, gEicR, hm]
    | active =>
      set r := a.tab.r.val
      by_cases hpar : r % 2 = t_alg % 2
      · -- Active `B` parity (`rotVecA = 0` for ALL `k`; at most `k₀ = a.tab` has `rotVecB ≠ 0`)!
        have hA0 : ∀ k : RotKey T N n hN t_alg, rotVecA hN t_alg k (a, x, y) = 0 := fun k => by
          unfold rotVecA; rw [if_neg]; intro h
          have htab := congrArg (fun p => p.1.tab.r.val) h
          have hk1 := k.property.2.1; have hkp := k.property.2.2.2
          simp only [popTab] at htab; omega
        by_cases hk_ok : validTab hN a.tab ∧ 1 ≤ r ∧ r ≤ t_alg ∧ ¬ memTabX a.tab x ∧ y = zeroY n
        · let k₀ : RotKey T N n hN t_alg := ⟨a.tab, hk_ok.1, hk_ok.2.1, hk_ok.2.2.1, hpar⟩
          have hsum_k : ∑ k : RotKey T N n hN t_alg,
              (if consistentH k.val H then
                ((((Real.cos (θ t_alg k.val.r.val) - 1) * st.v (k.val.r.val - 1) -
                   Real.sin (θ t_alg k.val.r.val) * st.u k.val.r.val) * gAmpV N (2 ^ n) (k.val.r.val - 1) *
                    rotVecA hN t_alg k (a, x, y) +
                  (Real.sin (θ t_alg k.val.r.val) * st.v (k.val.r.val - 1) +
                   (Real.cos (θ t_alg k.val.r.val) - 1) * st.u k.val.r.val) * gAmpV N (2 ^ n) (k.val.r.val - 1) *
                    rotVecB hN t_alg k (a, x, y) : ℝ) : ℂ) else 0) =
              if consistentH a.tab H then
                (((Real.sin (θ t_alg r) * st.v (r - 1) + (Real.cos (θ t_alg r) - 1) * st.u r) *
                  gAmpU N (2 ^ n) r : ℝ) : ℂ)
              else 0 := by
            rw [Finset.sum_eq_single k₀]
            · rw [hA0 k₀]
              have hB1 : rotVecB hN t_alg k₀ (a, x, y) = 1 / Real.sqrt ((N - r : Nat) : ℝ) := by
                unfold rotVecB; dsimp only [k₀]; rw [if_pos ⟨by cases a; simp_all, hk_ok.2.2.2.1, hk_ok.2.2.2.2⟩]
              rw [hB1]
              have hrat := (gAmp_ratios (N := N) (M := 2 ^ n) (r := r - 1) (by omega) (by omega)).2.2.2 (by omega)
              rw [show r - 1 + 1 = r by omega] at hrat
              by_cases hH : consistentH a.tab H
              · rw [if_pos hH, if_pos hH]; congr 1
                have hr_k0 : k₀.val.r.val = r := rfl
                simp only [hr_k0]
                rw [hrat]; ring
              · rw [if_neg hH, if_neg hH]
            · intro k _ hne
              have hB0 : rotVecB hN t_alg k (a, x, y) = 0 := by
                unfold rotVecB; rw [if_neg]; rintro ⟨h1, _⟩; apply hne; apply Subtype.ext
                exact (congrArg V3Anc.tab h1).symm
              rw [hA0 k, hB0]; split_ifs <;> simp
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_k]
          dsimp only [ψH]; unfold gV3Embed gV3EmbedR rotV3State; dsimp only
          have hr_def : a.tab.r.val = r := rfl
          simp only [hr_def]
          have hrT : r < T := by omega
          rw [if_pos hrT, if_pos hrT, (hv_par r hpar).1, (hv_par r hpar).2]
          by_cases hH : consistentH a.tab H
          · rw [if_pos hH, if_pos ⟨hk_ok.2.1, hk_ok.2.2.1⟩]
            have hu_eq : gEuR T hN n r (a, x, y, H) = gAmpU N (2 ^ n) r := by
              unfold gEuR; dsimp only; rw [if_pos ⟨hm, hk_ok.1, rfl, hH, hk_ok.2.2.2.1, hk_ok.2.2.2.2⟩]
            by_cases hlt : r < t_alg
            · rw [if_pos hlt, (hu_par (r + 1) (by omega)).1, hu_eq, ← Complex.ofReal_add]; congr 1; ring
            · rw [if_neg hlt, hu_eq, ← Complex.ofReal_add]; congr 1; ring
          · rw [if_neg hH, if_pos ⟨hk_ok.2.1, hk_ok.2.2.1⟩]
            have hu0 : gEuR T hN n r (a, x, y, H) = 0 := by unfold gEuR; dsimp only; rw [if_neg (by tauto)]
            by_cases hlt : r < t_alg
            · rw [if_pos hlt, (hu_par (r + 1) (by omega)).1, hu0]; simp
            · rw [if_neg hlt, hu0]; simp
        · -- `¬ hk_ok`: sum over `k` is 0, and `rotV3State` agrees with `st` here!
          trans (ψH (a, x, y) + 0)
          · congr 1; apply Finset.sum_eq_zero; intro k _
            have hB0 : rotVecB hN t_alg k (a, x, y) = 0 := by
              unfold rotVecB; rw [if_neg]; rintro ⟨h1, hnx, hy0⟩; apply hk_ok
              have htab : a.tab = k.val := congrArg V3Anc.tab h1
              have hrt : r = k.val.r.val := congrArg (fun t => t.r.val) htab
              rw [htab, hrt]; exact ⟨k.property.1, k.property.2.1, k.property.2.2.1, hnx, hy0⟩
            rw [hA0 k, hB0]; split_ifs <;> simp
          · rw [add_zero]
            dsimp only [ψH]; unfold gV3Embed gV3EmbedR rotV3State; dsimp only
            have hr_def : a.tab.r.val = r := rfl
            simp only [hr_def]
            by_cases hrT : r < T
            · rw [if_pos hrT, if_pos hrT]; congr 1
              have hv0 := (hv_par r hpar).1
              have hu1_0 : (if r < t_alg then Real.cos (θ t_alg (r + 1)) * st.v r - Real.sin (θ t_alg (r + 1)) * st.u (r + 1) else st.v r) = 0 := by
                split_ifs with hlt
                · rw [hv0, (hu_par (r + 1) (by omega)).1]; ring
                · exact hv0
              rw [hu1_0, hv0]
              by_cases hrange : 1 ≤ r ∧ r ≤ t_alg
              · rw [if_pos hrange]
                have hu_eq0 : gEuR T hN n r (a, x, y, H) = 0 := by
                  unfold gEuR; dsimp only; rw [if_neg]; rintro ⟨_, hv, _, _, hnx, hy0⟩
                  exact hk_ok ⟨hv, hrange.1, hrange.2, hnx, hy0⟩
                rw [hu_eq0]; ring
              · rw [if_neg hrange]
            · rw [if_neg hrT, if_neg hrT]
      · -- Active `A` parity (`r % 2 ≠ t_alg % 2`): `rotVecB = 0` for ALL `k`; at most `k₀ = extTab a.tab x y` has `rotVecA ≠ 0`!
        have hB0 : ∀ k : RotKey T N n hN t_alg, rotVecB hN t_alg k (a, x, y) = 0 := fun k => by
          unfold rotVecB; rw [if_neg]; rintro ⟨h1, _⟩
          have htab := congrArg (fun a' : V3Anc T N n => a'.tab.r.val) h1
          dsimp only at htab
          have hkp := k.property.2.2.2; omega
        by_cases hk_ok : validTab hN a.tab ∧ r < t_alg ∧ ¬ memTabX a.tab x ∧ ¬ memTabY a.tab y
        · have hr_ltT : a.tab.r.val < T := by omega
          let τ' : RawTab T N n := extTab a.tab hr_ltT x y
          have hτ'_ok : validTab hN τ' ∧ 1 ≤ τ'.r.val ∧ τ'.r.val ≤ t_alg ∧ τ'.r.val % 2 = t_alg % 2 := by
            refine ⟨validTab_extTab hk_ok.1 hr_ltT hk_ok.2.2.1 hk_ok.2.2.2, ?_, ?_, ?_⟩ <;>
              (simp only [τ', extTab]; omega)
          let k₀ : RotKey T N n hN t_alg := ⟨τ', hτ'_ok⟩
          have hcons_ext : consistentH τ' H ↔ consistentH a.tab H ∧ y = H x := by
            constructor
            · intro hH
              refine ⟨fun i hi => ?_, ?_⟩
              · have hne : i ≠ ⟨a.tab.r.val, hr_ltT⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp only at this; omega
                have h := hH i (by simp only [τ', extTab]; omega)
                simp only [τ', extTab] at h
                rw [Function.update_of_ne hne, Function.update_of_ne hne] at h
                exact h
              · have h := hH ⟨a.tab.r.val, hr_ltT⟩ (by simp only [τ', extTab]; omega)
                simp only [τ', extTab, Function.update_self] at h
                exact h
            · rintro ⟨hH, hyH⟩ i hi
              simp only [τ', extTab] at hi ⊢
              by_cases heq : i = ⟨a.tab.r.val, hr_ltT⟩
              · subst heq; simp only [Function.update_self, hyH]
              · have hne_v : i.val ≠ a.tab.r.val := fun h => heq (Fin.ext h)
                rw [Function.update_of_ne heq, Function.update_of_ne heq]; exact hH i (by omega)
          have hsum_k : ∑ k : RotKey T N n hN t_alg,
              (if consistentH k.val H then
                ((((Real.cos (θ t_alg k.val.r.val) - 1) * st.v (k.val.r.val - 1) -
                   Real.sin (θ t_alg k.val.r.val) * st.u k.val.r.val) * gAmpV N (2 ^ n) (k.val.r.val - 1) *
                    rotVecA hN t_alg k (a, x, y) +
                  (Real.sin (θ t_alg k.val.r.val) * st.v (k.val.r.val - 1) +
                   (Real.cos (θ t_alg k.val.r.val) - 1) * st.u k.val.r.val) * gAmpV N (2 ^ n) (k.val.r.val - 1) *
                    rotVecB hN t_alg k (a, x, y) : ℝ) : ℂ) else 0) =
              if consistentH a.tab H ∧ y = H x then
                ((((Real.cos (θ t_alg (r + 1)) - 1) * st.v r - Real.sin (θ t_alg (r + 1)) * st.u (r + 1)) *
                  gAmpV N (2 ^ n) r : ℝ) : ℂ)
              else 0 := by
            rw [Finset.sum_eq_single k₀]
            · rw [hB0 k₀]
              have hA1 : rotVecA hN t_alg k₀ (a, x, y) = 1 := by
                unfold rotVecA; dsimp only [k₀]; rw [if_pos]
                have hpop : popTab hN τ' hτ'_ok.2.1 = a.tab := popTab_extTab hk_ok.1 hr_ltT x y
                have hidx : (⟨τ'.r.val - 1, by have := τ'.r.isLt; omega⟩ : Fin T) = ⟨a.tab.r.val, hr_ltT⟩ := by
                  apply Fin.ext; simp only [τ', extTab]; omega
                have hxs : τ'.xs ⟨τ'.r.val - 1, by have := τ'.r.isLt; omega⟩ = x := by
                  rw [hidx]; simp only [τ', extTab, Function.update_self]
                have hys : τ'.ys ⟨τ'.r.val - 1, by have := τ'.r.isLt; omega⟩ = y := by
                  rw [hidx]; simp only [τ', extTab, Function.update_self]
                rw [hpop, hxs, hys]; cases a; simp_all
              rw [hA1]
              have hr_val : k₀.val.r.val = r + 1 := rfl
              by_cases hH : consistentH a.tab H ∧ y = H x
              · rw [if_pos (hcons_ext.mpr hH), if_pos hH]; congr 1; simp only [hr_val, Nat.add_sub_cancel]; ring
              · rw [if_neg (mt hcons_ext.mp hH), if_neg hH]
            · intro k _ hne
              have hA0 : rotVecA hN t_alg k (a, x, y) = 0 := by
                unfold rotVecA; rw [if_neg]; intro h; apply hne; apply Subtype.ext
                simp only [Prod.mk.injEq] at h
                have hpop : a.tab = popTab hN k.val k.property.2.1 := congrArg V3Anc.tab h.1
                have hext := extTab_popTab (hN := hN) k.property.2.1
                have hr_eq : k.val.r.val - 1 = r := by
                  have := congrArg (fun t : RawTab T N n => t.r.val) hpop; simpa [popTab] using this.symm
                have h1 : extTab (popTab hN k.val k.property.2.1) (by simp [popTab]; omega)
                    (k.val.xs ⟨k.val.r.val - 1, by have := k.val.r.isLt; omega⟩)
                    (k.val.ys ⟨k.val.r.val - 1, by have := k.val.r.isLt; omega⟩) = τ' := by
                  have hp_eq : (popTab hN k.val k.property.2.1,
                      k.val.xs ⟨k.val.r.val - 1, by have := k.val.r.isLt; omega⟩,
                      k.val.ys ⟨k.val.r.val - 1, by have := k.val.r.isLt; omega⟩) = (a.tab, x, y) :=
                    Prod.ext hpop.symm (Prod.ext h.2.1.symm h.2.2.symm)
                  have hfn := congrArg (fun q : RawTab T N n × Fin N × (Fin n → Bool) =>
                    if hq : q.1.r.val < T then extTab q.1 hq q.2.1 q.2.2 else τ') hp_eq
                  dsimp only at hfn
                  have hq1 : (popTab hN k.val k.property.2.1).r.val < T := by simp [popTab]; omega
                  rw [dif_pos hq1, dif_pos hr_ltT] at hfn
                  exact hfn
                exact hext.symm.trans h1
              rw [hA0, hB0 k]; split_ifs <;> simp
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_k]
          dsimp only [ψH]; unfold gV3Embed gV3EmbedR rotV3State; dsimp only
          have hr_def : a.tab.r.val = r := rfl
          simp only [hr_def]
          have hu_r : (if 1 ≤ r ∧ r ≤ t_alg then Real.sin (θ t_alg r) * st.v (r - 1) + Real.cos (θ t_alg r) * st.u r else st.u r) = 0 := by
            split_ifs with hrg
            · rw [(hv_par (r - 1) (by omega)).1, (hu_par r hpar).1]; ring
            · exact (hu_par r hpar).1
          rw [if_pos hr_ltT, if_pos hr_ltT, hu_r, (hu_par r hpar).1, (hu_par r hpar).2]
          by_cases hH : consistentH a.tab H ∧ y = H x
          · rw [if_pos hH, if_pos hk_ok.2.1]
            have hnyH : ¬ memTabY a.tab (H x) := hH.2 ▸ hk_ok.2.2.2
            have hv_eq : gEvR T hN n r (a, x, y, H) = gAmpV N (2 ^ n) r := by
              unfold gEvR; dsimp only; rw [if_pos ⟨hm, hk_ok.1, rfl, hH.1, hk_ok.2.2.1, hnyH, hH.2⟩]
            rw [hv_eq, ← Complex.ofReal_add]; congr 1; ring
          · rw [if_neg hH, if_pos hk_ok.2.1]
            have hv0 : gEvR T hN n r (a, x, y, H) = 0 := by
              unfold gEvR; dsimp only; rw [if_neg]; rintro ⟨_, _, _, h1, _, _, h2⟩; exact hH ⟨h1, h2⟩
            rw [hv0]; simp
        · -- `¬ hk_ok`: sum over `k` is 0, and `rotV3State` agrees with `st` here!
          trans (ψH (a, x, y) + 0)
          · congr 1; apply Finset.sum_eq_zero; intro k _
            have hA0 : rotVecA hN t_alg k (a, x, y) = 0 := by
              unfold rotVecA; rw [if_neg]; intro h; apply hk_ok
              simp only [Prod.mk.injEq] at h
              have hpop : a.tab = popTab hN k.val k.property.2.1 := congrArg V3Anc.tab h.1
              rcases validTab_popTab k.property.1 k.property.2.1 with ⟨hvp, hnxp, hnyp⟩
              have hr_lt : a.tab.r.val < t_alg := by
                have htab_r := congrArg (fun t : RawTab T N n => t.r.val) hpop
                have hk1 := k.property.2.1; have hkt := k.property.2.2.1
                simp only [popTab] at htab_r; omega
              rw [hpop, h.2.1, h.2.2]
              exact ⟨hvp, hr_lt, hnxp, hnyp⟩
            rw [hA0, hB0 k]; split_ifs <;> simp
          · rw [add_zero]
            dsimp only [ψH]; unfold gV3Embed gV3EmbedR rotV3State; dsimp only
            have hr_def : a.tab.r.val = r := rfl
            simp only [hr_def]
            by_cases hrT : r < T
            · rw [if_pos hrT, if_pos hrT]; congr 1
              have hu0 := (hu_par r hpar).1
              have hu_r : (if 1 ≤ r ∧ r ≤ t_alg then Real.sin (θ t_alg r) * st.v (r - 1) + Real.cos (θ t_alg r) * st.u r else st.u r) = 0 := by
                split_ifs with hrg
                · rw [(hv_par (r - 1) (by omega)).1, hu0]; ring
                · exact hu0
              rw [hu_r, hu0]
              by_cases hlt : r < t_alg
              · rw [if_pos hlt]
                have hv0 : gEvR T hN n r (a, x, y, H) = 0 := by
                  unfold gEvR; dsimp only; rw [if_neg]; rintro ⟨_, hv, _, _, hnx, hny, hyH⟩
                  exact hk_ok ⟨hv, hlt, hnx, hyH.symm ▸ hny⟩
                rw [hv0]; ring
              · rw [if_neg hlt]
            · rw [if_neg hrT, if_neg hrT]

/-- **EXACT TRANSFER 4 (Brickwork Rotation Error Bound via Exact Binomial Variance):**
    `vecDist (applyAlgUnitary (v3RotUnitary T hN n θ t_alg) (gV3Embed st)) (gV3Embed (rotV3State θ t_alg st))`
    `  ≤ (2 / √(N - T)) * √(∑_{r=1}^{T-1} st.c0 r ^ 2)`
    for EVERY `N > T`, EVERY `2^n > T` (zero error on `u` & `v`; ONLY `c0` contributes `≤ 2 / √(N - T)`)! -/
theorem v3RotUnitary_gV3Embed_dist_le {T N n : Nat} (hN : 1 ≤ N) (hTN : T < N) (hTM : T < 2 ^ n)
    {t_alg : Nat} (ht_ge1 : 1 ≤ t_alg) (ht_lt : t_alg < T)
    (θ : Nat → Nat → ℝ) (st : V3State)
    (_hsupp : ∀ r, T ≤ r → st.u r = 0 ∧ st.v r = 0 ∧ st.c1 r = 0 ∧ st.c0 r = 0 ∧ st.ic r = 0)
    (hu_par : ∀ r, r % 2 ≠ t_alg % 2 → st.u r = 0 ∧ st.c0 r = 0)
    (hv_par : ∀ r, r % 2 = t_alg % 2 → st.v r = 0 ∧ st.c1 r = 0) :
    vecDist (applyAlgUnitary (v3RotUnitary T hN n θ t_alg) (gV3Embed T hN n st))
        (gV3Embed T hN n (rotV3State θ t_alg st)) ≤
      (2 / Real.sqrt ((N - T : Nat) : ℝ)) * Real.sqrt (∑ r ∈ Finset.Ico 1 T, st.c0 r ^ 2) := by
  have hNT_pos : (0 : ℝ) < ((N - T : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < N - T)
  let Δ : V3Anc T N n × Fin N × (Fin n → Bool) × (Fin N → (Fin n → Bool)) → ℂ :=
    fun s => applyAlgUnitary (v3RotUnitary T hN n θ t_alg) (gV3Embed T hN n st) s -
      gV3Embed T hN n (rotV3State θ t_alg st) s
  have hΔ_pt := v3RotUnitary_gV3Embed_pt hN hTN hTM ht_ge1 ht_lt θ st hu_par hv_par
  -- Now compute `vecNormSq Δ` using pairwise orthogonality of `{rotVecA k, rotVecB k}`!
  have hnorm_sq : vecNormSq Δ ≤ (4 / ((N - T : Nat) : ℝ)) * ∑ r ∈ Finset.Ico 1 T, st.c0 r ^ 2 := by
    -- Rewrite `vecNormSq Δ = ∑ H, ∑ p : V3Idx, ‖Δ (p.1, p.2.1, p.2.2, H)‖^2`!
    have hswap : vecNormSq Δ = ∑ H : Fin N → (Fin n → Bool), ∑ p : V3Idx T N n, ‖Δ (p.1, p.2.1, p.2.2, H)‖ ^ 2 := by
      unfold vecNormSq
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have h1 : ∀ a : V3Anc T N n,
          (∑ x : Fin N, ∑ y : Fin n → Bool, ∑ H : Fin N → (Fin n → Bool), ‖Δ (a, x, y, H)‖ ^ 2) =
          ∑ H : Fin N → (Fin n → Bool), ∑ x : Fin N, ∑ y : Fin n → Bool, ‖Δ (a, x, y, H)‖ ^ 2 := by
        intro a; trans (∑ x : Fin N, ∑ H : Fin N → (Fin n → Bool), ∑ y : Fin n → Bool, ‖Δ (a, x, y, H)‖ ^ 2)
        · apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
        · exact Finset.sum_comm
      simp_rw [h1]; rw [Finset.sum_comm]
    rw [hswap]
    -- For each fixed `H`, expand `∑ p : V3Idx, (∑ k, α_k * rotVecA k p + β_k * rotVecB k p)^2 = ∑ k, (α_k^2 + β_k^2)`!
    -- Even faster: use exact pairwise orthonormality of `rotVecA, rotVecB` directly from `v3RotUnitary`!
    have hperH : ∀ H : Fin N → (Fin n → Bool),
        ∑ p : V3Idx T N n, ‖Δ (p.1, p.2.1, p.2.2, H)‖ ^ 2 ≤
        ∑ k : RotKey T N n hN t_alg,
          if consistentH k.val H then
            4 * st.c0 k.val.r.val ^ 2 * projEc0 T hN n k.val.r.val k.val H ^ 2
          else 0 := by
      intro H
      let cA : RotKey T N n hN t_alg → ℝ := fun k =>
        if consistentH k.val H then
          -Real.sin (θ t_alg k.val.r.val) * (st.c0 k.val.r.val * projEc0 T hN n k.val.r.val k.val H)
        else 0
      let cB : RotKey T N n hN t_alg → ℝ := fun k =>
        if consistentH k.val H then
          (Real.cos (θ t_alg k.val.r.val) - 1) * (st.c0 k.val.r.val * projEc0 T hN n k.val.r.val k.val H)
        else 0
      -- Exact pointwise identity `‖Δ (p, H)‖^2 = (∑ k, (cA k * rotVecA k p + cB k * rotVecB k p))^2`:
      have hnorm_pt : ∀ p : V3Idx T N n,
          ‖Δ (p.1, p.2.1, p.2.2, H)‖ ^ 2 =
          (∑ k : RotKey T N n hN t_alg, (cA k * rotVecA hN t_alg k p + cB k * rotVecB hN t_alg k p)) ^ 2 := by
        intro ⟨a, x, y⟩
        dsimp only [Δ]
        rw [hΔ_pt a x y H]
        have hrew : (∑ k : RotKey T N n hN t_alg,
            if consistentH k.val H then
              (((-Real.sin (θ t_alg k.val.r.val) * (st.c0 k.val.r.val * projEc0 T hN n k.val.r.val k.val H) *
                  rotVecA hN t_alg k (a, x, y) +
                 (Real.cos (θ t_alg k.val.r.val) - 1) * (st.c0 k.val.r.val * projEc0 T hN n k.val.r.val k.val H) *
                  rotVecB hN t_alg k (a, x, y)) : ℝ) : ℂ)
            else 0) =
            ((∑ k : RotKey T N n hN t_alg, (cA k * rotVecA hN t_alg k (a, x, y) + cB k * rotVecB hN t_alg k (a, x, y)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro k _
          dsimp only [cA, cB]; split_ifs <;> simp
        rw [hrew, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hnorm_pt]
      -- At every `p`, AT MOST ONE `k` has `rotVecA k p ≠ 0` or `rotVecB k p ≠ 0`, and NEVER BOTH!
      -- Therefore `(∑ k, (cA k * A k p + cB k * B k p))^2 = ∑ k, (cA k^2 * A k p^2 + cB k^2 * B k p^2)`!
      have hdisj_p : ∀ p : V3Idx T N n,
          (∑ k : RotKey T N n hN t_alg, (cA k * rotVecA hN t_alg k p + cB k * rotVecB hN t_alg k p)) ^ 2 =
          ∑ k : RotKey T N n hN t_alg, (cA k ^ 2 * rotVecA hN t_alg k p ^ 2 + cB k ^ 2 * rotVecB hN t_alg k p ^ 2) := by
        intro p
        have hcross : ∀ k₁ k₂ : RotKey T N n hN t_alg,
            (cA k₁ * rotVecA hN t_alg k₁ p + cB k₁ * rotVecB hN t_alg k₁ p) *
            (cA k₂ * rotVecA hN t_alg k₂ p + cB k₂ * rotVecB hN t_alg k₂ p) =
            if k₁ = k₂ then cA k₁ ^ 2 * rotVecA hN t_alg k₁ p ^ 2 + cB k₁ ^ 2 * rotVecB hN t_alg k₁ p ^ 2 else 0 := by
          intro k₁ k₂
          have hAB : ∀ j₁ j₂ : RotKey T N n hN t_alg, rotVecA hN t_alg j₁ p * rotVecB hN t_alg j₂ p = 0 := by
            intro j₁ j₂; unfold rotVecA rotVecB; split_ifs with h1 h2
            · exfalso; rw [h1] at h2
              have hr1 := congrArg (fun a' : V3Anc T N n => a'.tab.r.val) h2.1
              have := j₁.property.2.1; have := j₁.property.2.2.2; have := j₂.property.2.2.2
              simp [popTab] at hr1; omega
            · ring
            · ring
            · ring
          have hAA : k₁ ≠ k₂ → rotVecA hN t_alg k₁ p * rotVecA hN t_alg k₂ p = 0 := by
            intro hne; unfold rotVecA; split_ifs with h1 h2
            · exfalso; apply hne; apply Subtype.ext
              rw [h1] at h2; simp only [Prod.mk.injEq, V3Anc.mk.injEq] at h2
              have he1 := extTab_popTab (hN := hN) k₁.property.2.1
              have he2 := extTab_popTab (hN := hN) k₂.property.2.1
              rw [← he1, ← he2]
              have htuple : (popTab hN k₁.val k₁.property.2.1,
                  k₁.val.xs ⟨k₁.val.r.val - 1, by have := k₁.val.r.isLt; omega⟩,
                  k₁.val.ys ⟨k₁.val.r.val - 1, by have := k₁.val.r.isLt; omega⟩) =
                  (popTab hN k₂.val k₂.property.2.1,
                  k₂.val.xs ⟨k₂.val.r.val - 1, by have := k₂.val.r.isLt; omega⟩,
                  k₂.val.ys ⟨k₂.val.r.val - 1, by have := k₂.val.r.isLt; omega⟩) :=
                Prod.ext h2.1.1 (Prod.ext h2.2.1 h2.2.2)
              have := congrArg (fun q : RawTab T N n × Fin N × (Fin n → Bool) =>
                if hq : q.1.r.val < T then extTab q.1 hq q.2.1 q.2.2 else k₁.val) htuple
              simpa [popTab, show k₁.val.r.val - 1 < T by have := k₁.val.r.isLt; omega,
                     show k₂.val.r.val - 1 < T by have := k₂.val.r.isLt; omega] using this
            · ring
            · ring
            · ring
          have hBB : k₁ ≠ k₂ → rotVecB hN t_alg k₁ p * rotVecB hN t_alg k₂ p = 0 := by
            intro hne; unfold rotVecB; split_ifs with h1 h2
            · exfalso; apply hne; apply Subtype.ext
              have := h1.1.symm.trans h2.1; simp only [V3Anc.mk.injEq] at this; exact this.1
            · ring
            · ring
            · ring
          by_cases hk : k₁ = k₂
          · subst hk; rw [if_pos rfl]
            have h0 := hAB k₁ k₁
            linear_combination 2 * cA k₁ * cB k₁ * h0
          · rw [if_neg hk]
            have h1 := hAA hk; have h2 := hBB hk; have h3 := hAB k₁ k₂; have h4 := hAB k₂ k₁
            calc (cA k₁ * rotVecA hN t_alg k₁ p + cB k₁ * rotVecB hN t_alg k₁ p) *
                 (cA k₂ * rotVecA hN t_alg k₂ p + cB k₂ * rotVecB hN t_alg k₂ p)
                = (cA k₁ * cA k₂) * (rotVecA hN t_alg k₁ p * rotVecA hN t_alg k₂ p) +
                  (cA k₁ * cB k₂) * (rotVecA hN t_alg k₁ p * rotVecB hN t_alg k₂ p) +
                  (cB k₁ * cA k₂) * (rotVecA hN t_alg k₂ p * rotVecB hN t_alg k₁ p) +
                  (cB k₁ * cB k₂) * (rotVecB hN t_alg k₁ p * rotVecB hN t_alg k₂ p) := by ring
              _ = 0 := by rw [h1, h2, h3, h4]; ring
        rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k₁ _
        rw [Finset.mul_sum]; simp_rw [hcross k₁]; simp
      simp_rw [hdisj_p]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum; intro k _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      -- Norm squared of `rotVecA k` is `1` and `rotVecB k` is `1`!
      have hAnorm : ∑ p : V3Idx T N n, rotVecA hN t_alg k p ^ 2 = 1 := by
        let idx : Fin T := ⟨k.val.r.val - 1, by have := k.val.r.isLt; omega⟩
        rw [Finset.sum_eq_single (⟨popTab hN k.val k.property.2.1, V3Mode.active⟩, k.val.xs idx, k.val.ys idx)]
        · unfold rotVecA; simp [idx]
        · intro p _ hp; unfold rotVecA; rw [if_neg hp]; ring
        · intro h; exact absurd (Finset.mem_univ _) h
      have hBnorm : ∑ p : V3Idx T N n, rotVecB hN t_alg k p ^ 2 = 1 := by
        have hNr_pos : (0 : ℝ) < ((N - k.val.r.val : Nat) : ℝ) := by
          exact_mod_cast (by have := k.val.r.isLt; omega : 0 < N - k.val.r.val)
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨k.val, V3Mode.active⟩ : V3Anc T N n)]
        · rw [Fintype.sum_prod_type]
          have hx : ∀ x' : Fin N, ∑ y' : Fin n → Bool, rotVecB hN t_alg k (⟨k.val, V3Mode.active⟩, x', y') ^ 2 =
              if ¬ memTabX k.val x' then 1 / ((N - k.val.r.val : Nat) : ℝ) else 0 := by
            intro x'; rw [Finset.sum_eq_single (zeroY n)]
            · unfold rotVecB; dsimp only
              by_cases hnx : ¬ memTabX k.val x'
              · rw [if_pos hnx, if_pos ⟨rfl, hnx, rfl⟩, div_pow, one_pow, Real.sq_sqrt (le_of_lt hNr_pos)]
              · rw [if_neg hnx, if_neg (by tauto)]; ring
            · intro y' _ hy'; unfold rotVecB; dsimp only; rw [if_neg (by tauto)]; ring
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hx, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_unqueried_eq k.property.1]
          field_simp [ne_of_gt hNr_pos]
        · intro a' _ ha'; rw [Fintype.sum_prod_type]; apply Finset.sum_eq_zero; intro x' _
          apply Finset.sum_eq_zero; intro y' _; unfold rotVecB; dsimp only; rw [if_neg (by tauto)]; ring
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hAnorm, hBnorm, mul_one, mul_one]
      dsimp only [cA, cB]
      by_cases hH : consistentH k.val H
      · rw [if_pos hH, if_pos hH, if_pos hH]
        have hsc : Real.sin (θ t_alg k.val.r.val) ^ 2 + (Real.cos (θ t_alg k.val.r.val) - 1) ^ 2 ≤ 4 := by
          have h1 := Real.sin_sq_add_cos_sq (θ t_alg k.val.r.val)
          have h2 := Real.neg_one_le_cos (θ t_alg k.val.r.val)
          nlinarith only [h1, h2]
        have hsq_nn : 0 ≤ (st.c0 k.val.r.val * projEc0 T hN n k.val.r.val k.val H) ^ 2 := sq_nonneg _
        have hlhs : (-Real.sin (θ t_alg k.val.r.val) * (st.c0 k.val.r.val * projEc0 T hN n k.val.r.val k.val H)) ^ 2 +
            ((Real.cos (θ t_alg k.val.r.val) - 1) * (st.c0 k.val.r.val * projEc0 T hN n k.val.r.val k.val H)) ^ 2 =
            (Real.sin (θ t_alg k.val.r.val) ^ 2 + (Real.cos (θ t_alg k.val.r.val) - 1) ^ 2) *
              (st.c0 k.val.r.val * projEc0 T hN n k.val.r.val k.val H) ^ 2 := by ring
        rw [hlhs, mul_pow] at *
        have hmul := mul_le_mul_of_nonneg_right hsc (by positivity : 0 ≤ st.c0 k.val.r.val ^ 2 * projEc0 T hN n k.val.r.val k.val H ^ 2)
        linarith only [hmul]
      · rw [if_neg hH, if_neg hH, if_neg hH]; norm_num
    -- Sum `hperH` over all `H`, swap sums, and apply `sum_proj_gEc0_sq`!
    calc ∑ H : Fin N → (Fin n → Bool), ∑ p : V3Idx T N n, ‖Δ (p.1, p.2.1, p.2.2, H)‖ ^ 2
        ≤ ∑ H : Fin N → (Fin n → Bool), ∑ k : RotKey T N n hN t_alg,
            if consistentH k.val H then
              4 * st.c0 k.val.r.val ^ 2 * projEc0 T hN n k.val.r.val k.val H ^ 2
            else 0 := Finset.sum_le_sum (fun H _ => hperH H)
      _ = ∑ k : RotKey T N n hN t_alg, ∑ H ∈ Finset.univ.filter (consistentH k.val),
            4 * st.c0 k.val.r.val ^ 2 * projEc0 T hN n k.val.r.val k.val H ^ 2 := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _; rw [Finset.sum_filter]
      _ = ∑ r ∈ (Finset.Ico 1 (t_alg + 1)).filter (fun r => r % 2 = t_alg % 2),
            ∑ τ ∈ validTabs T hN n r, ∑ H ∈ Finset.univ.filter (consistentH τ),
              4 * st.c0 r ^ 2 * projEc0 T hN n r τ H ^ 2 := by
          rw [← Finset.sum_sigma ((Finset.Ico 1 (t_alg + 1)).filter (fun r => r % 2 = t_alg % 2))
                (fun r => validTabs T hN n r)
                (fun q => ∑ H ∈ Finset.univ.filter (consistentH q.2), 4 * st.c0 q.1 ^ 2 * projEc0 T hN n q.1 q.2 H ^ 2)]
          symm
          apply Finset.sum_bij (fun (q : (_ : Nat) × RawTab T N n) hq =>
            (⟨q.2, (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2.1,
              by have hr := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).1).1
                 have hreq := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2.2
                 simp only [Finset.mem_Ico] at hr; omega,
              by have hr := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).1).1
                 have hreq := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2.2
                 simp only [Finset.mem_Ico] at hr; omega,
              by have hpar := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).1).2
                 have hreq := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2.2
                 omega⟩ : RotKey T N n hN t_alg))
          · intro _ _; exact Finset.mem_univ _
          · intro q₁ hq₁ q₂ hq₂ heq
            have hτ : q₁.2 = q₂.2 := congrArg Subtype.val heq
            have hr1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq₁).2).2.2
            have hr2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq₂).2).2.2
            cases q₁ with | mk r1 t1 => cases q₂ with | mk r2 t2 =>
            dsimp only at hτ hr1 hr2
            have hr : r1 = r2 := hr1.symm.trans (congrArg (fun t => t.r.val) hτ |>.trans hr2)
            subst hr; subst hτ; rfl
          · intro k _
            refine ⟨⟨k.val.r.val, k.val⟩, ?_, by apply Subtype.ext; rfl⟩
            refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨k.property.2.1, Nat.lt_succ_of_le k.property.2.2.1⟩, k.property.2.2.2⟩, ?_⟩
            simp only [validTabs, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨k.property.1, trivial⟩
          · intro q hq
            have hreq := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2.2
            simp only [hreq]
      _ ≤ ∑ r ∈ Finset.Ico 1 T, (4 / ((N - T : Nat) : ℝ)) * st.c0 r ^ 2 := by
          have hsub : (Finset.Ico 1 (t_alg + 1)).filter (fun r => r % 2 = t_alg % 2) ⊆ Finset.Ico 1 T := by
            intro r hr; simp only [Finset.mem_filter, Finset.mem_Ico] at hr ⊢; omega
          refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
          apply Finset.sum_le_sum; intro r hr
          simp only [Finset.mem_filter, Finset.mem_Ico] at hr
          have hfac : ∑ τ ∈ validTabs T hN n r, ∑ H ∈ Finset.univ.filter (consistentH τ),
                4 * st.c0 r ^ 2 * projEc0 T hN n r τ H ^ 2 =
              (4 * st.c0 r ^ 2) * ∑ τ ∈ validTabs T hN n r, ∑ H ∈ Finset.univ.filter (consistentH τ),
                projEc0 T hN n r τ H ^ 2 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro τ _; rw [Finset.mul_sum]
          rw [hfac, sum_proj_gEc0_sq hN hTN hTM hr.1.1 (by omega)]
          have hmono : 1 / ((N - r : Nat) : ℝ) ≤ 1 / ((N - T : Nat) : ℝ) :=
            one_div_le_one_div_of_le hNT_pos (by exact_mod_cast (by omega : N - T ≤ N - r))
          have h1 := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 4 * st.c0 r ^ 2)
          linarith only [h1, show (4 * st.c0 r ^ 2) * (1 / ((N - T : Nat) : ℝ)) =
            (4 / ((N - T : Nat) : ℝ)) * st.c0 r ^ 2 by ring]
      _ = (4 / ((N - T : Nat) : ℝ)) * ∑ r ∈ Finset.Ico 1 T, st.c0 r ^ 2 := by rw [← Finset.mul_sum]
  change Real.sqrt (vecNormSq Δ) ≤ _
  calc Real.sqrt (vecNormSq Δ)
      ≤ Real.sqrt ((4 / ((N - T : Nat) : ℝ)) * ∑ r ∈ Finset.Ico 1 T, st.c0 r ^ 2) := Real.sqrt_le_sqrt hnorm_sq
    _ = Real.sqrt (4 / ((N - T : Nat) : ℝ)) * Real.sqrt (∑ r ∈ Finset.Ico 1 T, st.c0 r ^ 2) :=
        Real.sqrt_mul (by positivity) _
    _ = (2 / Real.sqrt ((N - T : Nat) : ℝ)) * Real.sqrt (∑ r ∈ Finset.Ico 1 T, st.c0 r ^ 2) := by
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- **EXACT TRANSFER 5 (Global Final Readout Lower Bound):**
    For EVERY `N > T`, `2^n > T`, EVERY `θ`, and EVERY parity-respecting DDRA schedule `η`,
    `v3RunCollProb (2^n) T θ η ≤ stdCollisionFindProb (v3Out hN) (applyAlgUnitary (v3ReadoutUnitary T hN n) (gV3Embed st))`! -/
theorem v3ReadoutUnitary_gV3Embed_coll_ge {T N n : Nat} (hT : 2 ≤ T) (hN : 1 ≤ N)
    (hTN : T < N) (hTM : T < 2 ^ n) (θ η : Nat → Nat → ℝ) (hη : isParityEta η) :
    v3RunCollProb (2 ^ n) T θ η ≤
      stdCollisionFindProb (v3Out hN)
        (applyAlgUnitary (v3ReadoutUnitary T hN n)
          (gV3Embed T hN n (v3Run (v3Prob (2 ^ n)) θ η T))) := by
  set st := v3Run (v3Prob (2 ^ n)) θ η T
  classical
  set M : Nat := 2 ^ n
  have hps := v3Run_parity_support_gen (T := T) (M := M) hT θ η hη T (le_refl T)
  rcases hps with ⟨_, _, hu_par, hv_par⟩
  let φ : GStateV3 T N n := applyAlgUnitary (v3ReadoutUnitary T hN n) (gV3Embed T hN n st)
  -- Express `stdCollisionFindProb` as a single sum over `V3Anc × Fin N × Y × (Fin N → Y)`:
  let term : V3Anc T N n × Fin N × (Fin n → Bool) × (Fin N → (Fin n → Bool)) → ℝ := fun s =>
    if (v3Out hN s.1).1 ≠ (v3Out hN s.1).2 ∧ s.2.2.2 (v3Out hN s.1).1 = s.2.2.2 (v3Out hN s.1).2 then
      ‖φ s‖ ^ 2
    else 0
  have hprob_eq : stdCollisionFindProb (v3Out hN) φ = ∑ s, term s := by
    unfold stdCollisionFindProb
    rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro a _
    rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro x _
    rw [Fintype.sum_prod_type]
  rw [hprob_eq]
  -- Define two disjoint subsets `S_read` (readout mode, `r % 2 ≠ T % 2`) and `S_idle` (idle mode, all `1 ≤ r < T`)!
  let S_read : Finset (V3Anc T N n × Fin N × (Fin n → Bool) × (Fin N → (Fin n → Bool))) :=
    Finset.univ.filter fun ⟨⟨τ, m⟩, x, y, H⟩ =>
      match m with
      | V3Mode.readout x_s y_s =>
        validTab hN τ ∧ 1 ≤ τ.r.val ∧ τ.r.val < T ∧ τ.r.val % 2 ≠ T % 2 ∧
        consistentH τ H ∧ ¬ memTabX τ x_s ∧ memTabY τ y_s ∧ y_s = H x_s ∧ x = zeroX hN ∧ y = zeroY n
      | _ => False
  let S_idle : Finset (V3Anc T N n × Fin N × (Fin n → Bool) × (Fin N → (Fin n → Bool))) :=
    Finset.univ.filter fun ⟨⟨τ, m⟩, x, _, H⟩ =>
      match m with
      | V3Mode.idle x_s y_s =>
        validTab hN τ ∧ 1 ≤ τ.r.val ∧ τ.r.val < T ∧
        consistentH τ H ∧ ¬ memTabX τ x_s ∧ memTabY τ y_s ∧ y_s = H x_s ∧ x = zeroX hN
      | _ => False
  have hdisj : Disjoint S_read S_idle := by
    rw [Finset.disjoint_left]; intro ⟨⟨τ, m⟩, x, y, H⟩ h1 h2
    simp only [S_read, S_idle, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    cases m <;> simp at h1 h2
  have hsub : (∑ s ∈ S_read, term s) + (∑ s ∈ S_idle, term s) ≤ ∑ s, term s := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg (fun s => by dsimp only [term]; split_ifs <;> positivity)
  -- 1. Evaluate `∑ s ∈ S_read, term s = ∑ r ∈ Ico 1 T, st.c1 r ^ 2`!
  have hsum_read : ∑ s ∈ S_read, term s = ∑ r ∈ Finset.Ico 1 T, st.c1 r ^ 2 := by
    have hpt : ∀ s ∈ S_read, term s = st.c1 s.1.tab.r.val ^ 2 * gAmpC1 N M s.1.tab.r.val ^ 2 := by
      intro ⟨⟨τ, m⟩, x, y, H⟩ hs
      simp only [S_read, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      cases m with
      | active => simp at hs
      | idle _ _ => simp at hs
      | readout x_s y_s =>
        rcases hs with ⟨hv, hr1, hrT, hpar, hcons, hnx, hmy, hys, hx0, hy0⟩
        have hcoll := (v3Out_coll_of_mode (hN := hN) hcons hnx (hys ▸ hmy)).2
        dsimp only [term]; rw [if_pos (by rw [hys]; exact hcoll)]
        dsimp only [φ]; rw [applyAlgUnitary_eq_matMulVec]
        unfold matMulVec v3ReadoutUnitary
        rw [permMat_mulVec _ (readoutInvolution_invol T hN n)]
        have hinv : readoutInvolution T hN n (⟨τ, V3Mode.readout x_s y_s⟩, x, y) =
            (⟨τ, V3Mode.active⟩, x_s, y_s) := by
          unfold readoutInvolution; dsimp only; rw [if_pos ⟨hv, hnx, hmy, hx0, hy0⟩]
        rw [hinv]; unfold gV3Embed gV3EmbedR; dsimp only; rw [if_pos hrT]
        rw [(hu_par τ.r.val hpar).1, (hu_par τ.r.val hpar).2]
        simp only [gEicR, zero_mul, zero_add, mul_zero, add_zero]
        have hv0 : gEvR T hN n τ.r.val (⟨τ, V3Mode.active⟩, x_s, y_s, H) = 0 := by
          unfold gEvR; dsimp only; rw [if_neg (by intro hc; exact hc.2.2.2.2.2.1 (hys ▸ hmy))]
        have hc1 : gEc1R T hN n τ.r.val (⟨τ, V3Mode.active⟩, x_s, y_s, H) = gAmpC1 N M τ.r.val := by
          unfold gEc1R; dsimp only; rw [if_pos ⟨rfl, hv, rfl, hcons, hnx, hys ▸ hmy, hys⟩]
        rw [hv0, hc1]; simp only [mul_zero, zero_add, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [Finset.sum_congr rfl hpt]
    let R_odd := (Finset.Ico 1 T).filter (fun r => r % 2 ≠ T % 2)
    have hbij : ∑ s ∈ S_read, st.c1 s.1.tab.r.val ^ 2 * gAmpC1 N M s.1.tab.r.val ^ 2 =
        ∑ r ∈ R_odd, ∑ τ ∈ validTabs T hN n r,
          ∑ x_s ∈ Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x),
            ∑ y_s ∈ Finset.univ.filter (fun y : Fin n → Bool => memTabY τ y),
              ∑ _H ∈ Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => consistentH τ H ∧ H x_s = y_s),
                st.c1 r ^ 2 * gAmpC1 N M r ^ 2 := by
      let S1 := R_odd.sigma (fun r => validTabs T hN n r)
      let S2 := S1.sigma (fun q => Finset.univ.filter (fun x : Fin N => ¬ memTabX q.2 x))
      let S3 := S2.sigma (fun q => Finset.univ.filter (fun y : Fin n → Bool => memTabY q.1.2 y))
      let S4 := S3.sigma (fun q => Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => consistentH q.1.1.2 H ∧ H q.1.2 = q.2))
      have hsig : ∑ r ∈ R_odd, ∑ τ ∈ validTabs T hN n r,
            ∑ x_s ∈ Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x),
              ∑ y_s ∈ Finset.univ.filter (fun y : Fin n → Bool => memTabY τ y),
                ∑ _H ∈ Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => consistentH τ H ∧ H x_s = y_s),
                  st.c1 r ^ 2 * gAmpC1 N M r ^ 2 =
          ∑ q ∈ S4, st.c1 q.1.1.1.1 ^ 2 * gAmpC1 N M q.1.1.1.1 ^ 2 := by
        simp only [S4, S3, S2, S1, Finset.sum_sigma]
      rw [hsig]; symm
      apply Finset.sum_bij (fun q _ => (⟨q.1.1.1.2, V3Mode.readout q.1.1.2 q.1.2⟩, zeroX hN, zeroY n, q.2))
      · intro q hq
        rcases Finset.mem_sigma.mp hq with ⟨hq3, hH⟩
        rcases Finset.mem_sigma.mp hq3 with ⟨hq2, hy⟩
        rcases Finset.mem_sigma.mp hq2 with ⟨hq1, hx⟩
        rcases Finset.mem_sigma.mp hq1 with ⟨hr, hτ⟩
        rcases Finset.mem_filter.mp hr with ⟨hIco, hpar⟩
        rcases Finset.mem_Ico.mp hIco with ⟨hr1, hrT⟩
        rcases (Finset.mem_filter.mp hτ).2 with ⟨hv, hreq⟩
        simp only [S_read, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact ⟨hv, hreq.symm ▸ hr1, hreq.symm ▸ hrT, hreq.symm ▸ hpar,
          (Finset.mem_filter.mp hH).2.1, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2,
          (Finset.mem_filter.mp hH).2.2.symm⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Prod.mk.injEq, V3Anc.mk.injEq, V3Mode.readout.injEq] at heq
        have hτ := heq.1.1; have hx := heq.1.2.1; have hy := heq.1.2.2; have hH := heq.2.2.2
        have hr1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hq₁).1).1).1).2).2.2
        have hr2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hq₂).1).1).1).2).2.2
        cases q₁ with | mk c1 H1 => cases c1 with | mk b1 y1 => cases b1 with | mk a1 x1 => cases a1 with | mk r1 t1 =>
        cases q₂ with | mk c2 H2 => cases c2 with | mk b2 y2 => cases b2 with | mk a2 x2 => cases a2 with | mk r2 t2 =>
        dsimp only at hτ hx hy hH hr1 hr2
        have hr : r1 = r2 := hr1.symm.trans (congrArg (fun t => t.r.val) hτ |>.trans hr2)
        subst hr; subst hτ; subst hx; subst hy; subst hH; rfl
      · intro ⟨⟨τ, m⟩, x, y, H⟩ hs
        simp only [S_read, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        cases m with
        | active => simp at hs
        | idle _ _ => simp at hs
        | readout x_s y_s =>
          rcases hs with ⟨hv, hr1, hrT, hpar, hcons, hnx, hmy, hys, hx0, hy0⟩
          refine ⟨⟨⟨⟨⟨τ.r.val, τ⟩, x_s⟩, y_s⟩, H⟩, ?_, by simp [hx0, hy0]⟩
          refine Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr1, hrT⟩, hpar⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hv, rfl⟩⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnx⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmy⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hcons, hys.symm⟩⟩
      · intro q hq
        have hreq := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hq).1).1).1).2).2.2
        simp only [hreq]
    rw [hbij]
    have hinner : ∀ r ∈ R_odd,
        ∑ τ ∈ validTabs T hN n r,
          ∑ x_s ∈ Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x),
            ∑ y_s ∈ Finset.univ.filter (fun y : Fin n → Bool => memTabY τ y),
              ∑ _H ∈ Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => consistentH τ H ∧ H x_s = y_s),
                st.c1 r ^ 2 * gAmpC1 N M r ^ 2 = st.c1 r ^ 2 := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hIco, _⟩
      rcases Finset.mem_Ico.mp hIco with ⟨hr1, hrT⟩
      have hpos := (gDen_pos (N := N) (M := M) (r := r) (by omega) (by omega)).2.2 hr1
      have hτ_s : ∀ τ ∈ validTabs T hN n r,
          ∑ x_s ∈ Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x),
            ∑ y_s ∈ Finset.univ.filter (fun y : Fin n → Bool => memTabY τ y),
              ∑ _H ∈ Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => consistentH τ H ∧ H x_s = y_s),
                st.c1 r ^ 2 * gAmpC1 N M r ^ 2 =
          ((N - r : Nat) : ℝ) * (r : ℝ) * ((M ^ (N - r - 1) : Nat) : ℝ) * (st.c1 r ^ 2 * gAmpC1 N M r ^ 2) := by
        intro τ hτ
        rcases (Finset.mem_filter.mp hτ).2 with ⟨hv, hreq⟩
        have hx_s : ∀ x_s ∈ Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x),
            ∑ y_s ∈ Finset.univ.filter (fun y : Fin n → Bool => memTabY τ y),
              ∑ _H ∈ Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => consistentH τ H ∧ H x_s = y_s),
                st.c1 r ^ 2 * gAmpC1 N M r ^ 2 =
            (r : ℝ) * ((M ^ (N - r - 1) : Nat) : ℝ) * (st.c1 r ^ 2 * gAmpC1 N M r ^ 2) := by
          intro x_s hx_s
          have hnx := (Finset.mem_filter.mp hx_s).2
          have hy_s : ∀ y_s ∈ Finset.univ.filter (fun y : Fin n → Bool => memTabY τ y),
              ∑ _H ∈ Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => consistentH τ H ∧ H x_s = y_s),
                st.c1 r ^ 2 * gAmpC1 N M r ^ 2 =
              ((M ^ (N - r - 1) : Nat) : ℝ) * (st.c1 r ^ 2 * gAmpC1 N M r ^ 2) := by
            intro y_s _
            rw [Finset.sum_const, nsmul_eq_mul, card_consistentH_eval_eq hv hnx y_s, hreq]
          rw [Finset.sum_congr rfl hy_s, Finset.sum_const, nsmul_eq_mul, card_queriedY_eq hv, hreq]; ring
        rw [Finset.sum_congr rfl hx_s, Finset.sum_const, nsmul_eq_mul, card_unqueried_eq hv, hreq]; ring
      rw [Finset.sum_congr rfl hτ_s, Finset.sum_const, nsmul_eq_mul, card_validTabs_eq hN r (by omega), Nat.cast_mul]
      unfold gAmpC1
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos.1)]
      have hden_ne : gDenC1 N M r ≠ 0 := ne_of_gt hpos.1
      have hrew : ((Nat.descFactorial N r : Nat) : ℝ) * ((Nat.descFactorial M r : Nat) : ℝ) *
          (((N - r : Nat) : ℝ) * (r : ℝ) * ((M ^ (N - r - 1) : Nat) : ℝ) * (st.c1 r ^ 2 * (1 / gDenC1 N M r))) =
          st.c1 r ^ 2 * (gDenC1 N M r / gDenC1 N M r) := by unfold gDenC1; ring
      rw [hrew, div_self hden_ne, mul_one]
    rw [Finset.sum_congr rfl hinner, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro r _
    by_cases hpar : r % 2 ≠ T % 2
    · rw [if_pos hpar]
    · push_neg at hpar; rw [if_neg (by omega), (hv_par r hpar).2]; ring
  -- 2. Evaluate `∑ s ∈ S_idle, term s = ∑ r ∈ Ico 1 T, st.ic r ^ 2`!
  have hsum_idle : ∑ s ∈ S_idle, term s = ∑ r ∈ Finset.Ico 1 T, st.ic r ^ 2 := by
    have hpt : ∀ s ∈ S_idle, term s = st.ic s.1.tab.r.val ^ 2 * gAmpIC N M s.1.tab.r.val ^ 2 := by
      intro ⟨⟨τ, m⟩, x, y, H⟩ hs
      simp only [S_idle, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      cases m with
      | active => simp at hs
      | readout _ _ => simp at hs
      | idle x_s y_s =>
        rcases hs with ⟨hv, hr1, hrT, hcons, hnx, hmy, hys, hx0⟩
        have hcoll := (v3Out_coll_of_mode (hN := hN) hcons hnx (hys ▸ hmy)).1
        dsimp only [term]; rw [if_pos (by rw [hys]; exact hcoll)]
        dsimp only [φ]; rw [applyAlgUnitary_eq_matMulVec]
        unfold matMulVec v3ReadoutUnitary
        rw [permMat_mulVec _ (readoutInvolution_invol T hN n)]
        have hinv : readoutInvolution T hN n (⟨τ, V3Mode.idle x_s y_s⟩, x, y) =
            (⟨τ, V3Mode.idle x_s y_s⟩, x, y) := rfl
        rw [hinv]; unfold gV3Embed gV3EmbedR; dsimp only; rw [if_pos hrT]
        simp only [gEuR, gEvR, gEc1R, gEc0R, gEicR, reduceCtorEq, false_and, ↓reduceIte, mul_zero, zero_add]
        rw [if_pos ⟨hv, trivial, hcons, hnx, hmy, hys, hx0⟩, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [Finset.sum_congr rfl hpt]
    have hbij : ∑ s ∈ S_idle, st.ic s.1.tab.r.val ^ 2 * gAmpIC N M s.1.tab.r.val ^ 2 =
        ∑ r ∈ Finset.Ico 1 T, ∑ τ ∈ validTabs T hN n r,
          ∑ x_s ∈ Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x),
            ∑ y_s ∈ Finset.univ.filter (fun y : Fin n → Bool => memTabY τ y),
              ∑ _y : Fin n → Bool,
                ∑ _H ∈ Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => consistentH τ H ∧ H x_s = y_s),
                  st.ic r ^ 2 * gAmpIC N M r ^ 2 := by
      let S1 := (Finset.Ico 1 T).sigma (fun r => validTabs T hN n r)
      let S2 := S1.sigma (fun q => Finset.univ.filter (fun x : Fin N => ¬ memTabX q.2 x))
      let S3 := S2.sigma (fun q => Finset.univ.filter (fun y : Fin n → Bool => memTabY q.1.2 y))
      let S4 := S3.sigma (fun _ => (Finset.univ : Finset (Fin n → Bool)))
      let S5 := S4.sigma (fun q => Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => consistentH q.1.1.1.2 H ∧ H q.1.1.2 = q.1.2))
      have hsig : ∑ r ∈ Finset.Ico 1 T, ∑ τ ∈ validTabs T hN n r,
            ∑ x_s ∈ Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x),
              ∑ y_s ∈ Finset.univ.filter (fun y : Fin n → Bool => memTabY τ y),
                ∑ _y : Fin n → Bool,
                  ∑ _H ∈ Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => consistentH τ H ∧ H x_s = y_s),
                    st.ic r ^ 2 * gAmpIC N M r ^ 2 =
          ∑ q ∈ S5, st.ic q.1.1.1.1.1 ^ 2 * gAmpIC N M q.1.1.1.1.1 ^ 2 := by
        simp only [S5, S4, S3, S2, S1, Finset.sum_sigma]
      rw [hsig]; symm
      apply Finset.sum_bij (fun q _ => (⟨q.1.1.1.1.2, V3Mode.idle q.1.1.1.2 q.1.1.2⟩, zeroX hN, q.1.2, q.2))
      · intro q hq
        rcases Finset.mem_sigma.mp hq with ⟨hq4, hH⟩
        rcases Finset.mem_sigma.mp hq4 with ⟨hq3, _⟩
        rcases Finset.mem_sigma.mp hq3 with ⟨hq2, hy⟩
        rcases Finset.mem_sigma.mp hq2 with ⟨hq1, hx⟩
        rcases Finset.mem_sigma.mp hq1 with ⟨hr, hτ⟩
        rcases Finset.mem_Ico.mp hr with ⟨hr1, hrT⟩
        rcases (Finset.mem_filter.mp hτ).2 with ⟨hv, hreq⟩
        simp only [S_idle, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact ⟨hv, hreq.symm ▸ hr1, hreq.symm ▸ hrT,
          (Finset.mem_filter.mp hH).2.1, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2,
          (Finset.mem_filter.mp hH).2.2.symm⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Prod.mk.injEq, V3Anc.mk.injEq, V3Mode.idle.injEq] at heq
        have hτ := heq.1.1; have hx := heq.1.2.1; have hy := heq.1.2.2; have hy' := heq.2.2.1; have hH := heq.2.2.2
        have hr1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hq₁).1).1).1).1).2).2.2
        have hr2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hq₂).1).1).1).1).2).2.2
        cases q₁ with | mk d1 H1 => cases d1 with | mk c1 y1' => cases c1 with | mk b1 y1 => cases b1 with | mk a1 x1 => cases a1 with | mk r1 t1 =>
        cases q₂ with | mk d2 H2 => cases d2 with | mk c2 y2' => cases c2 with | mk b2 y2 => cases b2 with | mk a2 x2 => cases a2 with | mk r2 t2 =>
        dsimp only at hτ hx hy hy' hH hr1 hr2
        have hr : r1 = r2 := hr1.symm.trans (congrArg (fun t => t.r.val) hτ |>.trans hr2)
        subst hr; subst hτ; subst hx; subst hy; subst hy'; subst hH; rfl
      · intro ⟨⟨τ, m⟩, x, y, H⟩ hs
        simp only [S_idle, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        cases m with
        | active => simp at hs
        | readout _ _ => simp at hs
        | idle x_s y_s =>
          rcases hs with ⟨hv, hr1, hrT, hcons, hnx, hmy, hys, hx0⟩
          refine ⟨⟨⟨⟨⟨⟨τ.r.val, τ⟩, x_s⟩, y_s⟩, y⟩, H⟩, ?_, by simp [hx0]⟩
          refine Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, Finset.mem_univ _⟩, ?_⟩
          · exact Finset.mem_Ico.mpr ⟨hr1, hrT⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hv, rfl⟩⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnx⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmy⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hcons, hys.symm⟩⟩
      · intro q hq
        have hreq := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hq).1).1).1).1).2).2.2
        simp only [hreq]
    rw [hbij]
    apply Finset.sum_congr rfl; intro r hr
    rcases Finset.mem_Ico.mp hr with ⟨hr1, hrT⟩
    have hpos := (gDen_pos (N := N) (M := M) (r := r) (by omega) (by omega)).2.2 hr1
    have hcardY : (Fintype.card (Fin n → Bool) : ℝ) = (M : ℝ) := by simp [M]
    have hpow : ((M ^ (N - r) : Nat) : ℝ) = ((M ^ (N - r - 1) : Nat) : ℝ) * (M : ℝ) := by
      have : N - r = (N - r - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, Nat.cast_mul]
    have hτ_s : ∀ τ ∈ validTabs T hN n r,
        ∑ x_s ∈ Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x),
          ∑ y_s ∈ Finset.univ.filter (fun y : Fin n → Bool => memTabY τ y),
            ∑ _y : Fin n → Bool,
              ∑ _H ∈ Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => consistentH τ H ∧ H x_s = y_s),
                st.ic r ^ 2 * gAmpIC N M r ^ 2 =
        ((N - r : Nat) : ℝ) * (r : ℝ) * ((M ^ (N - r) : Nat) : ℝ) * (st.ic r ^ 2 * gAmpIC N M r ^ 2) := by
      intro τ hτ
      rcases (Finset.mem_filter.mp hτ).2 with ⟨hv, hreq⟩
      have hx_s : ∀ x_s ∈ Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x),
          ∑ y_s ∈ Finset.univ.filter (fun y : Fin n → Bool => memTabY τ y),
            ∑ _y : Fin n → Bool,
              ∑ _H ∈ Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => consistentH τ H ∧ H x_s = y_s),
                st.ic r ^ 2 * gAmpIC N M r ^ 2 =
          (r : ℝ) * ((M ^ (N - r) : Nat) : ℝ) * (st.ic r ^ 2 * gAmpIC N M r ^ 2) := by
        intro x_s hx_s
        have hnx := (Finset.mem_filter.mp hx_s).2
        have hy_s : ∀ y_s ∈ Finset.univ.filter (fun y : Fin n → Bool => memTabY τ y),
            ∑ _y : Fin n → Bool,
              ∑ _H ∈ Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => consistentH τ H ∧ H x_s = y_s),
                st.ic r ^ 2 * gAmpIC N M r ^ 2 =
            ((M ^ (N - r) : Nat) : ℝ) * (st.ic r ^ 2 * gAmpIC N M r ^ 2) := by
          intro y_s _
          simp_rw [Finset.sum_const, nsmul_eq_mul, card_consistentH_eval_eq hv hnx y_s, hreq,
                   Finset.card_univ, hcardY, hpow]
          ring
        rw [Finset.sum_congr rfl hy_s, Finset.sum_const, nsmul_eq_mul, card_queriedY_eq hv, hreq]; ring
      rw [Finset.sum_congr rfl hx_s, Finset.sum_const, nsmul_eq_mul, card_unqueried_eq hv, hreq]; ring
    rw [Finset.sum_congr rfl hτ_s, Finset.sum_const, nsmul_eq_mul, card_validTabs_eq hN r (by omega), Nat.cast_mul]
    unfold gAmpIC
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos.2)]
    have hden_ne : gDenIC N M r ≠ 0 := ne_of_gt hpos.2
    have hrew : ((Nat.descFactorial N r : Nat) : ℝ) * ((Nat.descFactorial M r : Nat) : ℝ) *
        (((N - r : Nat) : ℝ) * (r : ℝ) * ((M ^ (N - r) : Nat) : ℝ) * (st.ic r ^ 2 * (1 / gDenIC N M r))) =
        st.ic r ^ 2 * (gDenIC N M r / gDenIC N M r) := by unfold gDenIC; ring
    rw [hrew, div_self hden_ne, mul_one]
  unfold v3RunCollProb
  rw [Finset.sum_add_distrib]
  linarith only [hsub, hsum_read, hsum_idle]

/-! ### Part 5: Global `T`-Query Stability Theorem & Literal `N = 2^n` Corollaries (Pillars 1 & 3) -/

/-- Ideal pre-query `V3State` right before query `k + 1` for arbitrary `η`. -/
noncomputable def preV3StateGen (M : Nat) (θ η : Nat → Nat → ℝ) (k : Nat) : V3State :=
  if k = 0 then v3Init
  else rotV3State θ k (diffV3State (bufV3State η k (v3Run (v3Prob M) θ η k)))

private lemma preV3StateGen_oracle_eq (M : Nat) (θ η : Nat → Nat → ℝ) (k : Nat) :
    oracleV3State (v3Prob M) (preV3StateGen M θ η k) = v3Run (v3Prob M) θ η (k + 1) := by
  unfold preV3StateGen
  by_cases hk : k = 0
  · subst hk; rw [if_pos rfl]; exact (v3Step_zero_eq _ _ _ _).symm
  · rw [if_neg hk]; exact (v3Step_pos_eq _ _ _ (by omega) _).symm

private lemma vecDist_applyAlgUnitary {T N n : Nat}
    (U : Matrix (V3Idx T N n) (V3Idx T N n) ℂ) (hU : Uᴴ * U = 1) (ψ φ : GStateV3 T N n) :
    vecDist (applyAlgUnitary U ψ) (applyAlgUnitary U φ) = vecDist ψ φ := by
  unfold vecDist vecNorm
  have hsub : (fun s => applyAlgUnitary U ψ s - applyAlgUnitary U φ s) =
      applyAlgUnitary U (fun s => ψ s - φ s) := by
    funext ⟨a, x, y, H⟩; rw [applyAlgUnitary_eq_matMulVec, applyAlgUnitary_eq_matMulVec,
      applyAlgUnitary_eq_matMulVec, ← matMulVec_sub]
  rw [hsub]
  congr 1
  exact applyAlgUnitary_norm_sq U hU (fun s => ψ s - φ s)

private lemma vecDist_stdBitstringXorOracle {T N n : Nat} (ψ φ : GStateV3 T N n) :
    vecDist (stdBitstringXorOracle n ψ) (stdBitstringXorOracle n φ) = vecDist ψ φ := by
  unfold vecDist vecNorm vecNormSq stdBitstringXorOracle
  congr 1
  rw [Fintype.sum_prod_type]; conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  rw [Fintype.sum_prod_type]; conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x _
  rw [Fintype.sum_prod_type]; conv_rhs => rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro H _
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun y k => xor (y k) (H x k)
      invFun := fun y k => xor (y k) (H x k)
      left_inv := fun y => by funext k; dsimp only; cases y k <;> cases H x k <;> rfl
      right_inv := fun y => by funext k; dsimp only; cases y k <;> cases H x k <;> rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma applyAlgUnitary_mul {T N n : Nat}
    (U V : Matrix (V3Idx T N n) (V3Idx T N n) ℂ) (ψ : GStateV3 T N n) :
    applyAlgUnitary (U * V) ψ = applyAlgUnitary U (applyAlgUnitary V ψ) := by
  funext ⟨a, x, y, H⟩
  rw [applyAlgUnitary_eq_matMulVec, applyAlgUnitary_eq_matMulVec, matMulVec_mul]
  rfl

/-- Global reverse-triangle inequality for `stdCollisionFindProb (v3Out hN)`! -/
private lemma global_stdCollisionFindProb_sqrt_sub_dist_le {T N n : Nat} (hN : 1 ≤ N)
    (ψ φ : GStateV3 T N n) :
    Real.sqrt (stdCollisionFindProb (v3Out hN) φ) - vecDist ψ φ ≤
      Real.sqrt (stdCollisionFindProb (v3Out hN) ψ) := by
  let mask : V3Anc T N n × Fin N × (Fin n → Bool) × (Fin N → (Fin n → Bool)) → ℂ → ℂ := fun s z =>
    if (v3Out hN s.1).1 ≠ (v3Out hN s.1).2 ∧ s.2.2.2 (v3Out hN s.1).1 = s.2.2.2 (v3Out hN s.1).2 then z else 0
  have hprob_eq : ∀ ξ : GStateV3 T N n,
      stdCollisionFindProb (v3Out hN) ξ = vecNormSq (fun s => mask s (ξ s)) := fun ξ => by
    unfold stdCollisionFindProb vecNormSq
    rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro a _
    rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro x _
    rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro H _
    dsimp only [mask]; split_ifs <;> simp
  have hadd : (fun s => mask s (φ s)) = (fun s => mask s (ψ s) + mask s (φ s - ψ s)) := by
    funext s; dsimp only [mask]; split_ifs <;> ring
  have htri : vecNorm (fun s => mask s (φ s)) ≤
      vecNorm (fun s => mask s (ψ s)) + vecNorm (fun s => mask s (φ s - ψ s)) := by
    rw [hadd]; exact vecNorm_add_le _ _
  have hmask_le : vecNorm (fun s => mask s (φ s - ψ s)) ≤ vecDist φ ψ := by
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum; intro s _
    dsimp only [mask]; split_ifs
    · exact le_refl _
    · simp [sq_nonneg]
  rw [hprob_eq φ, hprob_eq ψ]
  change vecNorm (fun s => mask s (φ s)) - vecDist ψ φ ≤ vecNorm (fun s => mask s (ψ s))
  rw [vecDist_symm ψ φ]
  linarith only [htri, hmask_le]

/-- **MASTER GLOBAL `T`-QUERY STABILITY THEOREM (ZERO DOMAIN BLOWUP — ANY `N > T`, `2^n > T`,
    ANY `θ`, ANY PARITY-RESPECTING DDRA `η`):**
    The concrete circuit `execStdBitstringXorQROM n (v3AlgUnitaryGen T hN n θ η) (uniformInitState (v3InitVec T hN n)) T`
    stays within global `L²` distance `(4 / √(N - T)) * ∑_{k=1}^{T-1} √(∑_{r=1}^{T-1} c0_k(r)²)`
    of the exact readout embedding `applyAlgUnitary (v3ReadoutUnitary) (gV3Embed (v3Run ... T))`! -/
theorem global_v3_dist_le_general {T N n : Nat} (hT : 2 ≤ T) (hN : 1 ≤ N)
    (hTN : T < N) (hTM : T < 2 ^ n) (θ η : Nat → Nat → ℝ) (hη : isParityEta η) :
    vecDist
      (execStdBitstringXorQROM n (v3AlgUnitaryGen T hN n θ η)
        (applyAlgUnitary 1 (uniformInitState (v3InitVec T hN n))) T)
      (applyAlgUnitary (v3ReadoutUnitary T hN n)
        (gV3Embed T hN n (v3Run (v3Prob (2 ^ n)) θ η T))) ≤
    (4 / Real.sqrt ((N - T : Nat) : ℝ)) *
      ∑ k ∈ Finset.Ico 1 T, Real.sqrt (∑ r ∈ Finset.Ico 1 T, (v3Run (v3Prob (2 ^ n)) θ η k).c0 r ^ 2) := by
  have hinit1 : applyAlgUnitary (1 : Matrix (V3Idx T N n) (V3Idx T N n) ℂ) (uniformInitState (v3InitVec T hN n)) =
      uniformInitState (v3InitVec T hN n) := by
    funext ⟨a, x, y, H⟩; rw [applyAlgUnitary_eq_matMulVec]; unfold matMulVec
    simp [Matrix.one_apply]
  rw [hinit1]
  -- Inductive bound for `0 ≤ k ≤ T - 1`!
  have hind : ∀ k ≤ T - 1,
      vecDist
        (execStdBitstringXorQROM n (v3AlgUnitaryGen T hN n θ η) (uniformInitState (v3InitVec T hN n)) k)
        (gV3Embed T hN n (preV3StateGen (2 ^ n) θ η k)) ≤
      (4 / Real.sqrt ((N - T : Nat) : ℝ)) *
        ∑ j ∈ Finset.Ico 1 (k + 1), Real.sqrt (∑ r ∈ Finset.Ico 1 T, (v3Run (v3Prob (2 ^ n)) θ η j).c0 r ^ 2) := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : execStdBitstringXorQROM n (v3AlgUnitaryGen T hN n θ η) (uniformInitState (v3InitVec T hN n)) 0 =
          gV3Embed T hN n (preV3StateGen (2 ^ n) θ η 0) := by
        unfold execStdBitstringXorQROM preV3StateGen; rw [if_pos rfl]
        exact uniformInitState_v3InitVec_eq_gV3Embed (by omega) hN
      rw [heq, vecDist_self]; simp
    | succ k ih =>
      intro hk1
      have hih := ih (by omega)
      have hkt : k + 1 < T := by omega
      have hU_alg : v3AlgUnitaryGen T hN n θ η k =
          v3RotUnitary T hN n θ (k + 1) * v3DiffUnitary T hN n (k + 1) * v3BufUnitary T hN n η (k + 1) := by
        unfold v3AlgUnitaryGen; rw [if_pos hkt]
      have hU_unit := v3AlgUnitaryGen_unitary T hN n hTN θ η k
      set st_pre := preV3StateGen (2 ^ n) θ η k
      set st_run := v3Run (v3Prob (2 ^ n)) θ η (k + 1)
      set st_buf := bufV3State η (k + 1) st_run
      set st_diff := diffV3State st_buf
      set st_next := rotV3State θ (k + 1) st_diff
      have hpre_next : preV3StateGen (2 ^ n) θ η (k + 1) = st_next := by
        unfold preV3StateGen; rw [if_neg (by omega)]
      have hps := v3Run_parity_support_gen (T := T) (M := 2 ^ n) hT θ η hη (k + 1) (by omega)
      rcases hps with ⟨hsupp_r, h0_r, hu_r, hv_r⟩
      have hpre_0 : st_pre.c1 0 = 0 ∧ st_pre.c0 0 = 0 ∧ st_pre.ic 0 = 0 := by
        unfold st_pre preV3StateGen
        by_cases hk0 : k = 0
        · subst hk0; rw [if_pos rfl]; exact ⟨rfl, rfl, rfl⟩
        · rw [if_neg hk0]
          have h0k := (v3Run_parity_support_gen (T := T) (M := 2 ^ n) hT θ η hη k (by omega)).2.1
          unfold rotV3State diffV3State bufV3State; dsimp only; simp [h0k.1, h0k.2.1, h0k.2.2]
      -- Step A: propagate IH through `U k ∘ O_XOR` (exact isometry) + exact `O_XOR` transfer (`= 0` error!)
      have hd1 : vecDist
          (execStdBitstringXorQROM n (v3AlgUnitaryGen T hN n θ η) (uniformInitState (v3InitVec T hN n)) (k + 1))
          (applyAlgUnitary (v3AlgUnitaryGen T hN n θ η k) (gV3Embed T hN n st_run)) ≤
          (4 / Real.sqrt ((N - T : Nat) : ℝ)) *
            ∑ j ∈ Finset.Ico 1 (k + 1), Real.sqrt (∑ r ∈ Finset.Ico 1 T, (v3Run (v3Prob (2 ^ n)) θ η j).c0 r ^ 2) := by
        unfold execStdBitstringXorQROM
        dsimp only [st_run]
        rw [← preV3StateGen_oracle_eq (2 ^ n) θ η k, ← stdBitstringXorOracle_gV3Embed_eq hN hTN hTM st_pre hpre_0,
            vecDist_applyAlgUnitary _ hU_unit, vecDist_stdBitstringXorOracle]
        exact hih
      -- Step B: exact `v3BufUnitary` (`= 0` error!), then `v3DiffUnitary` (`≤ 2/√(N-T) * √∑c0^2`), then `v3RotUnitary` (`≤ 2/√(N-T) * √∑c0^2`)!
      have hbuf_eq : applyAlgUnitary (v3BufUnitary T hN n η (k + 1)) (gV3Embed T hN n st_run) =
          gV3Embed T hN n st_buf :=
        v3BufUnitary_gV3Embed_eq hN hTN hTM (by omega) hkt η hη st_run h0_r hu_r hv_r
      have hv_buf : ∀ r, r % 2 = (k + 1) % 2 → st_buf.v r = 0 ∧ st_buf.c1 r = 0 := by
        intro r hr; unfold st_buf bufV3State; dsimp only
        refine ⟨(hv_r r hr).1, ?_⟩
        split_ifs
        · rw [hη (k + 1) r hr, Real.sin_zero, (hv_r r hr).2]; ring
        · exact (hv_r r hr).2
      have hdiff_c0_eq : ∀ r, st_diff.c0 r ^ 2 = st_run.c0 r ^ 2 := fun r => by
        unfold st_diff diffV3State st_buf bufV3State; dsimp only; ring
      have hd_diff : vecDist
          (applyAlgUnitary (v3RotUnitary T hN n θ (k + 1))
            (applyAlgUnitary (v3DiffUnitary T hN n (k + 1)) (gV3Embed T hN n st_buf)))
          (applyAlgUnitary (v3RotUnitary T hN n θ (k + 1)) (gV3Embed T hN n st_diff)) ≤
          (2 / Real.sqrt ((N - T : Nat) : ℝ)) * Real.sqrt (∑ r ∈ Finset.Ico 1 T, st_run.c0 r ^ 2) := by
        rw [vecDist_applyAlgUnitary _ (v3RotUnitary_unitary T hN n hTN θ (k + 1))]
        exact v3DiffUnitary_gV3Embed_dist_le hN hTN hTM (k + 1) st_buf h0_r.2.1 hu_r hv_buf
      have hsupp_diff : ∀ r, T ≤ r → st_diff.u r = 0 ∧ st_diff.v r = 0 ∧ st_diff.c1 r = 0 ∧ st_diff.c0 r = 0 ∧ st_diff.ic r = 0 := by
        intro r hr
        have hs := (hsupp_r r).2 (by omega) (by omega)
        unfold st_diff diffV3State st_buf bufV3State; dsimp only
        refine ⟨hs.1, hs.2.1, ?_, by rw [hs.2.2.2.1]; ring, ?_⟩
        · split_ifs
          · rw [hs.2.2.1, hs.2.2.2.2]; ring
          · exact hs.2.2.1
        · split_ifs
          · rw [hs.2.2.1, hs.2.2.2.2]; ring
          · exact hs.2.2.2.2
      have hu_diff : ∀ r, r % 2 ≠ (k + 1) % 2 → st_diff.u r = 0 ∧ st_diff.c0 r = 0 := by
        intro r hr; unfold st_diff diffV3State st_buf bufV3State; dsimp only
        exact ⟨(hu_r r hr).1, by rw [(hu_r r hr).2]; ring⟩
      have hd_rot : vecDist
          (applyAlgUnitary (v3RotUnitary T hN n θ (k + 1)) (gV3Embed T hN n st_diff))
          (gV3Embed T hN n st_next) ≤
          (2 / Real.sqrt ((N - T : Nat) : ℝ)) * Real.sqrt (∑ r ∈ Finset.Ico 1 T, st_run.c0 r ^ 2) := by
        have h := v3RotUnitary_gV3Embed_dist_le hN hTN hTM (by omega) hkt θ st_diff hsupp_diff hu_diff hv_buf
        simpa only [hdiff_c0_eq] using h
      -- Combine via triangle inequality!
      rw [hpre_next]
      have hU_rw : applyAlgUnitary (v3AlgUnitaryGen T hN n θ η k) (gV3Embed T hN n st_run) =
          applyAlgUnitary (v3RotUnitary T hN n θ (k + 1))
            (applyAlgUnitary (v3DiffUnitary T hN n (k + 1)) (gV3Embed T hN n st_buf)) := by
        rw [hU_alg, applyAlgUnitary_mul, applyAlgUnitary_mul, hbuf_eq]
      have htri1 := vecDist_triangle
        (execStdBitstringXorQROM n (v3AlgUnitaryGen T hN n θ η) (uniformInitState (v3InitVec T hN n)) (k + 1))
        (applyAlgUnitary (v3AlgUnitaryGen T hN n θ η k) (gV3Embed T hN n st_run))
        (gV3Embed T hN n st_next)
      have htri2 := vecDist_triangle
        (applyAlgUnitary (v3RotUnitary T hN n θ (k + 1))
          (applyAlgUnitary (v3DiffUnitary T hN n (k + 1)) (gV3Embed T hN n st_buf)))
        (applyAlgUnitary (v3RotUnitary T hN n θ (k + 1)) (gV3Embed T hN n st_diff))
        (gV3Embed T hN n st_next)
      rw [hU_rw] at htri1 hd1
      have hIco : Finset.Ico 1 (k + 1 + 1) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]
      have halg : (4 / Real.sqrt ((N - T : Nat) : ℝ)) *
            (Real.sqrt (∑ r ∈ Finset.Ico 1 T, st_run.c0 r ^ 2) +
              ∑ j ∈ Finset.Ico 1 (k + 1), Real.sqrt (∑ r ∈ Finset.Ico 1 T, (v3Run (v3Prob (2 ^ n)) θ η j).c0 r ^ 2)) =
          (4 / Real.sqrt ((N - T : Nat) : ℝ)) *
            (∑ j ∈ Finset.Ico 1 (k + 1), Real.sqrt (∑ r ∈ Finset.Ico 1 T, (v3Run (v3Prob (2 ^ n)) θ η j).c0 r ^ 2)) +
          (2 / Real.sqrt ((N - T : Nat) : ℝ)) * Real.sqrt (∑ r ∈ Finset.Ico 1 T, st_run.c0 r ^ 2) +
          (2 / Real.sqrt ((N - T : Nat) : ℝ)) * Real.sqrt (∑ r ∈ Finset.Ico 1 T, st_run.c0 r ^ 2) := by ring
      linarith only [htri1, htri2, hd1, hd_diff, hd_rot, halg]
  -- Final query `T - 1`: exact `O_XOR` + exact `v3ReadoutUnitary` isometry (`= 0` additional error!)
  have hT_eq : T = (T - 1) + 1 := by omega
  have hU_ro : v3AlgUnitaryGen T hN n θ η (T - 1) = v3ReadoutUnitary T hN n := by
    unfold v3AlgUnitaryGen; rw [if_neg (by omega), if_pos (by omega)]
  have hpre_0 : (preV3StateGen (2 ^ n) θ η (T - 1)).c1 0 = 0 ∧
      (preV3StateGen (2 ^ n) θ η (T - 1)).c0 0 = 0 ∧ (preV3StateGen (2 ^ n) θ η (T - 1)).ic 0 = 0 := by
    unfold preV3StateGen; rw [if_neg (by omega)]
    have h0k := (v3Run_parity_support_gen (T := T) (M := 2 ^ n) hT θ η hη (T - 1) (by omega)).2.1
    unfold rotV3State diffV3State bufV3State; dsimp only; simp [h0k.1, h0k.2.1, h0k.2.2]
  have hor_eq : oracleV3State (v3Prob (2 ^ n)) (preV3StateGen (2 ^ n) θ η (T - 1)) =
      v3Run (v3Prob (2 ^ n)) θ η T := by
    rw [preV3StateGen_oracle_eq, ← hT_eq]
  have hexecT : execStdBitstringXorQROM n (v3AlgUnitaryGen T hN n θ η) (uniformInitState (v3InitVec T hN n)) T =
      applyAlgUnitary (v3ReadoutUnitary T hN n)
        (stdBitstringXorOracle n
          (execStdBitstringXorQROM n (v3AlgUnitaryGen T hN n θ η) (uniformInitState (v3InitVec T hN n)) (T - 1))) := by
    conv_lhs => arg 4; rw [hT_eq]
    change applyAlgUnitary (v3AlgUnitaryGen T hN n θ η (T - 1)) _ = _
    rw [hU_ro]
  rw [hexecT, ← hor_eq, ← stdBitstringXorOracle_gV3Embed_eq hN hTN hTM _ hpre_0,
      vecDist_applyAlgUnitary _ (v3ReadoutUnitary_unitary T hN n), vecDist_stdBitstringXorOracle]
  have hfinal := hind (T - 1) (le_refl _)
  rwa [← hT_eq] at hfinal

/-- **COROLLARY 1 (LITERAL `N = 2^n` SMALL-ε BRIDGE — ZERO DOMAIN BLOWUP!):**
    For EVERY `T ≥ 2`, EVERY `n` with `T < 2^n`, EVERY `θ`, and EVERY parity-respecting DDRA `η`,
    directly on literal cryptographic hash domain `X = Fin (2^n)`:
      `√(v3RunCollProb (2^n) T θ η) - (2 * (T - 1) / √(2^n - T)) * √(T^3 / 2^n)`
      `  ≤ √(stdCollisionFindProb (v3Out _) (execStdBitstringXorQROM n (v3AlgUnitaryGen ...) ... T))`! -/
theorem global_v3_small_eps_sqrt_lb {T n : Nat} (hT : 2 ≤ T) (hTM : T < 2 ^ n)
    (θ η : Nat → Nat → ℝ) (hη : isParityEta η) :
    let hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    Real.sqrt (v3RunCollProb (2 ^ n) T θ η) -
        (2 * ((T - 1 : Nat) : ℝ) / Real.sqrt (((2 ^ n - T : Nat) : ℝ))) *
          Real.sqrt ((T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ)) ≤
      Real.sqrt (stdCollisionFindProb (v3Out hN)
        (execStdBitstringXorQROM n (v3AlgUnitaryGen T hN n θ η)
          (applyAlgUnitary 1 (uniformInitState (v3InitVec T hN n))) T)) := by
  dsimp only
  set hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hdist := global_v3_dist_le_general hT hN hTM hTM θ η hη
  have hcoll := v3ReadoutUnitary_gV3Embed_coll_ge hT hN hTM hTM θ η hη
  have hrev := global_stdCollisionFindProb_sqrt_sub_dist_le hN
    (execStdBitstringXorQROM n (v3AlgUnitaryGen T hN n θ η) (applyAlgUnitary 1 (uniformInitState (v3InitVec T hN n))) T)
    (applyAlgUnitary (v3ReadoutUnitary T hN n) (gV3Embed T hN n (v3Run (v3Prob (2 ^ n)) θ η T)))
  -- Bound `∑_{k ∈ Ico 1 T} √(∑_{r ∈ Ico 1 T} c0_k(r)^2) ≤ (T * (T - 1) / 2) * √(T / 2^n)`!
  have hsum_c0 : ∑ k ∈ Finset.Ico 1 T, Real.sqrt (∑ r ∈ Finset.Ico 1 T, (v3Run (v3Prob (2 ^ n)) θ η k).c0 r ^ 2) ≤
      ((T : ℝ) * ((T - 1 : Nat) : ℝ) / 2) * Real.sqrt ((T : ℝ) / ((2 ^ n : Nat) : ℝ)) := by
    have hpt : ∀ k ∈ Finset.Ico 1 T,
        Real.sqrt (∑ r ∈ Finset.Ico 1 T, (v3Run (v3Prob (2 ^ n)) θ η k).c0 r ^ 2) ≤
          (k : ℝ) * Real.sqrt ((T : ℝ) / ((2 ^ n : Nat) : ℝ)) := by
      intro k hk; rcases Finset.mem_Ico.mp hk with ⟨_, hkT⟩
      have hsub : ∑ r ∈ Finset.Ico 1 T, (v3Run (v3Prob (2 ^ n)) θ η k).c0 r ^ 2 ≤
          ∑ r ∈ Finset.range (T + 1),
            ((v3Run (v3Prob (2 ^ n)) θ η k).c1 r ^ 2 + (v3Run (v3Prob (2 ^ n)) θ η k).c0 r ^ 2 +
             (v3Run (v3Prob (2 ^ n)) θ η k).ic r ^ 2) := by
        have hinc : Finset.Ico 1 T ⊆ Finset.range (T + 1) := by
          intro r hr; simp only [Finset.mem_Ico] at hr; simp only [Finset.mem_range]; omega
        calc ∑ r ∈ Finset.Ico 1 T, (v3Run (v3Prob (2 ^ n)) θ η k).c0 r ^ 2
            ≤ ∑ r ∈ Finset.Ico 1 T, ((v3Run (v3Prob (2 ^ n)) θ η k).c1 r ^ 2 +
                (v3Run (v3Prob (2 ^ n)) θ η k).c0 r ^ 2 + (v3Run (v3Prob (2 ^ n)) θ η k).ic r ^ 2) :=
              Finset.sum_le_sum (fun r _ => by
                linarith only [sq_nonneg ((v3Run (v3Prob (2 ^ n)) θ η k).c1 r),
                  sq_nonneg ((v3Run (v3Prob (2 ^ n)) θ η k).ic r)])
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hinc (fun _ _ _ => by positivity)
      exact le_trans (Real.sqrt_le_sqrt hsub) (v3Run_coll_norm_le (by omega) (by omega) θ η k (by omega))
    calc ∑ k ∈ Finset.Ico 1 T, Real.sqrt (∑ r ∈ Finset.Ico 1 T, (v3Run (v3Prob (2 ^ n)) θ η k).c0 r ^ 2)
        ≤ ∑ k ∈ Finset.Ico 1 T, ((k : ℝ) * Real.sqrt ((T : ℝ) / ((2 ^ n : Nat) : ℝ))) := Finset.sum_le_sum hpt
      _ = (∑ k ∈ Finset.Ico 1 T, (k : ℝ)) * Real.sqrt ((T : ℝ) / ((2 ^ n : Nat) : ℝ)) := by rw [← Finset.sum_mul]
      _ = ((T : ℝ) * ((T - 1 : Nat) : ℝ) / 2) * Real.sqrt ((T : ℝ) / ((2 ^ n : Nat) : ℝ)) := by
          congr 1
          have hnat : 2 * ∑ k ∈ Finset.Ico 1 T, k = T * (T - 1) := by
            have h0 : ∑ k ∈ Finset.range T, k = ∑ k ∈ Finset.Ico 1 T, k := by
              have hrg : Finset.range T = insert 0 (Finset.Ico 1 T) := by
                ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
              rw [hrg, Finset.sum_insert (by simp), zero_add]
            rw [← h0]; have := Finset.sum_range_id_mul_two T; linarith
          have hcast : (2 : ℝ) * ∑ k ∈ Finset.Ico 1 T, (k : ℝ) = (T : ℝ) * ((T - 1 : Nat) : ℝ) := by
            have h1 := congrArg (fun m : Nat => (m : ℝ)) hnat
            simpa [Nat.cast_mul, Nat.cast_sum] using h1
          linarith
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hsqrt_T3 : (T : ℝ) * Real.sqrt ((T : ℝ) / ((2 ^ n : Nat) : ℝ)) =
      Real.sqrt ((T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.sqrt_sq hT_nn]
    rw [← Real.sqrt_mul (sq_nonneg (T : ℝ))]
    congr 1; ring
  have herr_le : (4 / Real.sqrt (((2 ^ n - T : Nat) : ℝ))) *
      ∑ k ∈ Finset.Ico 1 T, Real.sqrt (∑ r ∈ Finset.Ico 1 T, (v3Run (v3Prob (2 ^ n)) θ η k).c0 r ^ 2) ≤
      (2 * ((T - 1 : Nat) : ℝ) / Real.sqrt (((2 ^ n - T : Nat) : ℝ))) *
        Real.sqrt ((T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_c0 (by positivity : 0 ≤ 4 / Real.sqrt (((2 ^ n - T : Nat) : ℝ)))
    have h2 : (4 / Real.sqrt (((2 ^ n - T : Nat) : ℝ))) *
          (((T : ℝ) * ((T - 1 : Nat) : ℝ) / 2) * Real.sqrt ((T : ℝ) / ((2 ^ n : Nat) : ℝ))) =
        (2 * ((T - 1 : Nat) : ℝ) / Real.sqrt (((2 ^ n - T : Nat) : ℝ))) *
          ((T : ℝ) * Real.sqrt ((T : ℝ) / ((2 ^ n : Nat) : ℝ))) := by ring
    rw [h2, hsqrt_T3] at h1
    exact h1
  have hcoll_sq : Real.sqrt (v3RunCollProb (2 ^ n) T θ η) ≤
      Real.sqrt (stdCollisionFindProb (v3Out hN)
        (applyAlgUnitary (v3ReadoutUnitary T hN n) (gV3Embed T hN n (v3Run (v3Prob (2 ^ n)) θ η T)))) :=
    Real.sqrt_le_sqrt hcoll
  linarith only [hrev, hdist, herr_le, hcoll_sq]

/-- **COROLLARY 2 (PILLAR 3 CONSTANT-PROBABILITY / HIGH-QUERY BRIDGE ON LITERAL `N = 2^n`):**
    For EVERY `T ≥ 2`, EVERY `n` with `T < 2^n`, EVERY `θ`, and EVERY parity-respecting DDRA `η`,
    even in the constant-probability high-query regime `T = c · 2^{n/3}` (where `c0 = Θ(1)`!):
      `√(v3RunCollProb (2^n) T θ η) - 4 * (T - 1) / √(2^n - T)`
      `  ≤ √(stdCollisionFindProb (v3Out _) (execStdBitstringXorQROM n (v3AlgUnitaryGen ...) ... T))`
    so the literal standard-model error vanishes unconditionally as `O(2^{-n/6}) → 0`! -/
theorem global_v3_const_prob_sqrt_lb {T n : Nat} (hT : 2 ≤ T) (hTM : T < 2 ^ n)
    (θ η : Nat → Nat → ℝ) (hη : isParityEta η) :
    let hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    Real.sqrt (v3RunCollProb (2 ^ n) T θ η) -
        4 * ((T - 1 : Nat) : ℝ) / Real.sqrt (((2 ^ n - T : Nat) : ℝ)) ≤
      Real.sqrt (stdCollisionFindProb (v3Out hN)
        (execStdBitstringXorQROM n (v3AlgUnitaryGen T hN n θ η)
          (applyAlgUnitary 1 (uniformInitState (v3InitVec T hN n))) T)) := by
  dsimp only
  set hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hdist := global_v3_dist_le_general hT hN hTM hTM θ η hη
  have hcoll := v3ReadoutUnitary_gV3Embed_coll_ge hT hN hTM hTM θ η hη
  have hrev := global_stdCollisionFindProb_sqrt_sub_dist_le hN
    (execStdBitstringXorQROM n (v3AlgUnitaryGen T hN n θ η) (applyAlgUnitary 1 (uniformInitState (v3InitVec T hN n))) T)
    (applyAlgUnitary (v3ReadoutUnitary T hN n) (gV3Embed T hN n (v3Run (v3Prob (2 ^ n)) θ η T)))
  have hp_mem : ∀ r, 0 ≤ v3Prob (2 ^ n) r ∧ v3Prob (2 ^ n) r ≤ 1 := fun r => by
    unfold v3Prob; exact ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hsum_le : ∑ k ∈ Finset.Ico 1 T, Real.sqrt (∑ r ∈ Finset.Ico 1 T, (v3Run (v3Prob (2 ^ n)) θ η k).c0 r ^ 2) ≤
      ((T - 1 : Nat) : ℝ) := by
    have hpt : ∀ k ∈ Finset.Ico 1 T,
        Real.sqrt (∑ r ∈ Finset.Ico 1 T, (v3Run (v3Prob (2 ^ n)) θ η k).c0 r ^ 2) ≤ 1 := by
      intro k hk; rcases Finset.mem_Ico.mp hk with ⟨_, hkT⟩
      have hnorm : v3NormSq T (v3Run (v3Prob (2 ^ n)) θ η k) = 1 := by
        have hgen : ∀ j ≤ T, v3NormSq T (v3Run (v3Prob (2 ^ n)) θ η j) = 1 := by
          intro j; induction j with
          | zero => intro _; unfold v3Run v3NormSq v3Init; simp
          | succ j ihj => intro hj; unfold v3Run; rw [v3Step_norm_sq (by omega) hp_mem θ η, ihj (by omega)]
        exact hgen k (by omega)
      have hsub : ∑ r ∈ Finset.Ico 1 T, (v3Run (v3Prob (2 ^ n)) θ η k).c0 r ^ 2 ≤ 1 := by
        rw [← hnorm]; unfold v3NormSq
        have hinc : Finset.Ico 1 T ⊆ Finset.range (T + 1) := by
          intro r hr; simp only [Finset.mem_Ico] at hr; simp only [Finset.mem_range]; omega
        calc ∑ r ∈ Finset.Ico 1 T, (v3Run (v3Prob (2 ^ n)) θ η k).c0 r ^ 2
            ≤ ∑ r ∈ Finset.Ico 1 T, ((v3Run (v3Prob (2 ^ n)) θ η k).u r ^ 2 +
                (v3Run (v3Prob (2 ^ n)) θ η k).v r ^ 2 + (v3Run (v3Prob (2 ^ n)) θ η k).c1 r ^ 2 +
                (v3Run (v3Prob (2 ^ n)) θ η k).c0 r ^ 2 + (v3Run (v3Prob (2 ^ n)) θ η k).ic r ^ 2) :=
              Finset.sum_le_sum (fun r _ => by
                linarith only [sq_nonneg ((v3Run (v3Prob (2 ^ n)) θ η k).u r),
                  sq_nonneg ((v3Run (v3Prob (2 ^ n)) θ η k).v r),
                  sq_nonneg ((v3Run (v3Prob (2 ^ n)) θ η k).c1 r),
                  sq_nonneg ((v3Run (v3Prob (2 ^ n)) θ η k).ic r)])
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hinc (fun _ _ _ => by positivity)
      calc Real.sqrt (∑ r ∈ Finset.Ico 1 T, (v3Run (v3Prob (2 ^ n)) θ η k).c0 r ^ 2)
          ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsub
        _ = 1 := Real.sqrt_one
    calc ∑ k ∈ Finset.Ico 1 T, Real.sqrt (∑ r ∈ Finset.Ico 1 T, (v3Run (v3Prob (2 ^ n)) θ η k).c0 r ^ 2)
        ≤ ∑ _k ∈ Finset.Ico 1 T, (1 : ℝ) := Finset.sum_le_sum hpt
      _ = ((T - 1 : Nat) : ℝ) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  have herr_le : (4 / Real.sqrt (((2 ^ n - T : Nat) : ℝ))) *
      ∑ k ∈ Finset.Ico 1 T, Real.sqrt (∑ r ∈ Finset.Ico 1 T, (v3Run (v3Prob (2 ^ n)) θ η k).c0 r ^ 2) ≤
      4 * ((T - 1 : Nat) : ℝ) / Real.sqrt (((2 ^ n - T : Nat) : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 4 / Real.sqrt (((2 ^ n - T : Nat) : ℝ)))
    linarith only [h1, show (4 / Real.sqrt (((2 ^ n - T : Nat) : ℝ))) * ((T - 1 : Nat) : ℝ) =
      4 * ((T - 1 : Nat) : ℝ) / Real.sqrt (((2 ^ n - T : Nat) : ℝ)) by ring]
  have hcoll_sq : Real.sqrt (v3RunCollProb (2 ^ n) T θ η) ≤
      Real.sqrt (stdCollisionFindProb (v3Out hN)
        (applyAlgUnitary (v3ReadoutUnitary T hN n) (gV3Embed T hN n (v3Run (v3Prob (2 ^ n)) θ η T)))) :=
    Real.sqrt_le_sqrt hcoll
  linarith only [hrev, hdist, herr_le, hcoll_sq]

end GlobalBasis

end QROMExactConstants.V3GlobalBasisExactBridge
