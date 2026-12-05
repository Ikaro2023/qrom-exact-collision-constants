/-
CoherentDynamicTableBHT.lean
Formalization of the symmetric 5-state unitary model of our Coherent Dynamic-Table + `|+^n⟩`
Collision-Buffer quantum collision algorithm (`DTC-BHT / V3`) and its zero-parameter closed-form
Staggered-CDF brickwork schedule strictly beating Brassard-Høyer-Tapp's (1998) universal
small-epsilon constant `4/27`, proved exclusively in pure standard axioms
(`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `Lean.ofReduceBool`,
zero `native_decide`).

Explicit Formalization Scope (Honesty Statement):
  - **Formally machine-verified in Lean 4 here:**
    1. Exact `|+^n⟩` eigenstate invariance in the literal standard bitstring XOR-QROM
       (`stdBitstringXorOracle_plusState_inv`, `plusBufferState_norm_sq`).
    2. Exact global unitarity (norm conservation) of the nonlinear finite-`M` 5-state symmetric
       V3 recurrence (`v3Step_norm_sq`, `v3Run_norm_sq`) for arbitrary `p_r ∈ [0, 1]`, `θ`, `η`.
    3. Exact quantitative `O(1/M)` linearization bridge theorem (`v3FiniteM_lin_err_bound`)
       proving that the rescaled nonlinear finite-`M` collision probability
       `M * v3FiniteMCollProb M T θ / T^3` converges to `v3SmallEpsScore T θ` as `M → ∞`.
    4. Exact parity-invariant brickwork reduction (`v3SmallEps_eq_brickScore`) showing that the
       single-swap `|+^n⟩` buffer (`η_r(T-1) = π/2` for `r ≡ T (mod 2)`) makes `v3SmallEpsScore T θ`
       equal identically to `brickScore T θ`, alongside the elementary BHT ceiling
       `bht_small_eps_le_4_27` (`r₀ (T - r₀)^2 / T^3 ≤ 4/27`).
    5. Zero-parameter Staggered-CDF (`Φ(u) = u⁴`, stopping radius `R = T/2`) monotonicity
       (`stagCDF_F_mono`, for all `R ≥ 1`), pair-norm conservation (`stagCDF_pair_norm_eq`),
       explicit 2x2 brickwork rotation realization (`exists_brickwork_thetas_realizing_stagCDF`),
       linearized dominance (`stagCDF_strictly_beats_BHT_4_27`: `≥ 1486/10000 > 4/27` for all
       `R ≥ 10000`), AND nonlinear finite-`M` dominance (`stagCDF_finiteM_strictly_beats_BHT_4_27`:
       `v3FiniteMCollProb M (2*R) θ ≥ (1485/10000) * (2*R)^3 / M > (4/27) * (2*R)^3 / M`
       for all `R ≥ 10000` and all sufficiently large `M`).
  - **Verified externally (not formalized as a concrete `U_init, U` matrix inside `execStdBitstringXorQROM`):**
    The full-Hilbert-space gate compilation of the dynamic-table insertion / fresh-`x*` sampling
    unitary mapping `execStdBitstringXorQROM` onto the 5-state symmetric subspace (verified to
    `10^{-14}`–`10^{-12}` on literal 2-to-1 and uniformly random `H` in Python `exp9` & `exp12`).
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic
import QROMExactConstants.StandardOracleCollisionFinding

namespace QROMExactConstants.CoherentDynamicTableBHT

open Matrix BigOperators Real Complex
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.StandardOracleCollisionFinding

/-! ### Part 1: Exact `|+^n⟩` Idle-Buffer Eigenstate Theorem in `stdBitstringXorOracle` -/

/-- A state whose query response register `y : Fin n → Bool` is in the uniform `|+^n⟩`
    superposition `2^{-n/2} ∑_y |y⟩`, independent of `y`. -/
noncomputable def plusBufferState {A X : Type*} (n : Nat)
    (amp : A → X → (X → Fin n → Bool) → ℂ) : GlobalState A X (Fin n → Bool) :=
  fun ⟨a, x, _, H⟩ => amp a x H / ((Real.sqrt ((2 ^ n : Nat) : ℝ) : ℝ) : ℂ)

/-- **EXACT `|+^n⟩` IDLE-BUFFER INVARIANCE:**
    In the literal standard `n`-bit bitstring XOR random oracle `stdBitstringXorOracle n`,
    EVERY `plusBufferState` is an exact `+1` eigenstate (`stdBitstringXorOracle n ψ = ψ`)
    for EVERY oracle truth table `H`, with ZERO oracle disturbance! -/
theorem stdBitstringXorOracle_plusState_inv {A X : Type*} [Fintype A] [DecidableEq A]
    [Fintype X] [DecidableEq X] (n : Nat) (amp : A → X → (X → Fin n → Bool) → ℂ) :
    stdBitstringXorOracle n (plusBufferState n amp) = plusBufferState n amp := by
  funext ⟨a, x, y, H⟩
  rfl

/-- Exact norm preservation of `plusBufferState`: summing `‖plusBufferState n amp‖²` over
    all `y : Fin n → Bool` recovers `‖amp a x H‖²` identically. -/
theorem plusBufferState_norm_sq {A X : Type*} (n : Nat)
    (amp : A → X → (X → Fin n → Bool) → ℂ) (a : A) (x : X) (H : X → Fin n → Bool) :
    ∑ y : Fin n → Bool, ‖plusBufferState n amp ⟨a, x, y, H⟩‖ ^ 2 = ‖amp a x H‖ ^ 2 := by
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  have hsq : Real.sqrt ((2 ^ n : Nat) : ℝ) ^ 2 = ((2 ^ n : Nat) : ℝ) := Real.sq_sqrt (le_of_lt h2n_pos)
  have hpt : ∀ y : Fin n → Bool,
      ‖plusBufferState n amp ⟨a, x, y, H⟩‖ ^ 2 = ‖amp a x H‖ ^ 2 / ((2 ^ n : Nat) : ℝ) := by
    intro y
    unfold plusBufferState
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, hsq]
  simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = ((2 ^ n : Nat) : ℝ) := by simp
  rw [hcard]
  field_simp [ne_of_gt h2n_pos]

/-! ### Part 2: Exact 5-State Unitary V3 Dynamics, BHT Ceiling, and Brickwork Reduction -/

/-- 5-state symmetric subspace state vector `(u, v, c1, c0, ic)` indexed by database size `r : Nat`:
    - `u r`: `|r, u0⟩` (collision-free `r`-table + uniform fresh unqueried `x*`, `y = 0`)
    - `v r`: `|r, 1_nc⟩` (collision-free `r`-table + queried non-colliding `(x*, H(x*))`)
    - `c1 r`: `|r, 1_c⟩` (collision-free `r`-table + active colliding `(x*, H(x*))`, `flag = 1`)
    - `c0 r`: `|r, u0_perp⟩` (collision-free `r`-table + unqueried colliding `x*`, `y = 0`)
    - `ic r`: `|r, idle_c⟩` (collision-free `r`-table + colliding `(x*, H(x*))` parked in `|+^n⟩` buffer!) -/
structure V3State where
  u  : Nat → ℝ
  v  : Nat → ℝ
  c1 : Nat → ℝ
  c0 : Nat → ℝ
  ic : Nat → ℝ

/-- Initial state at `t = 0`: unit amplitude in `|0, u0⟩`. -/
def v3Init : V3State where
  u  := fun r => if r = 0 then 1 else 0
  v  := fun _ => 0
  c1 := fun _ => 0
  c0 := fun _ => 0
  ic := fun _ => 0

/-- 2x2 orthogonal rotation `R(θ) (a, b) = (cos θ * a - sin θ * b, sin θ * a + cos θ * b)`
    preserves Euclidean norm identically. -/
lemma rot2x2_norm_sq (θ a b : ℝ) :
    (Real.cos θ * a - Real.sin θ * b) ^ 2 + (Real.sin θ * a + Real.cos θ * b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ
  nlinarith [sq_nonneg a, sq_nonneg b]

/-- 2x2 orthogonal reflection `F(η) (a, b) = (-cos η * a + sin η * b, sin η * a + cos η * b)`
    preserves Euclidean norm identically. -/
lemma refl2x2_norm_sq (η a b : ℝ) :
    (-Real.cos η * a + Real.sin η * b) ^ 2 + (Real.sin η * a + Real.cos η * b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h := Real.sin_sq_add_cos_sq η
  nlinarith [sq_nonneg a, sq_nonneg b]

/-- Exact 4x4 symmetric `O_XOR` oracle step at level `r` with collision probability `p ∈ [0, 1]`
    preserves Euclidean norm identically! -/
lemma oracle4x4_norm_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u v c1 c0 : ℝ) :
    let c := Real.sqrt (1 - p)
    let s := Real.sqrt p
    (c * v + s * c1) ^ 2 + (s * v - c * c1) ^ 2 + (c * u + s * c0) ^ 2 + (s * u - c * c0) ^ 2 =
      u ^ 2 + v ^ 2 + c1 ^ 2 + c0 ^ 2 := by
  dsimp only
  have hc2 : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  have hs2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
  nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg c1, sq_nonneg c0]

/-- One step of the exact finite-`p` 5-state V3 unitary dynamics at step `t`:
    1. For `t ≥ 1`: apply disjoint 2x2 rotations `R(θ t k)` on `(v (k - 1), u k)` for `1 ≤ k ≤ t`,
       flip `c0 r ↦ -c0 r` (Grover diffusion), and apply 2x2 idle-buffer reflection `F(η t r)`
       on `(c1 r, ic r)` for `1 ≤ r ≤ t`.
    2. Apply exact 4x4 `O_XOR` oracle block at each `r` (leaving `ic r` invariant via `|+^n⟩`!). -/
noncomputable def v3Step (p : Nat → ℝ) (θ η : Nat → Nat → ℝ) (t : Nat) (st : V3State) : V3State :=
  -- Step 1: Algorithm-side unitary (disjoint 2x2 blocks!)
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
  -- Step 2: Exact O_XOR oracle action at each level r
  { u  := fun r => Real.sqrt (1 - p r) * v1 r + Real.sqrt (p r) * c1_1 r
    v  := fun r => Real.sqrt (1 - p r) * u1 r + Real.sqrt (p r) * c0_1 r
    c1 := fun r => Real.sqrt (p r) * u1 r - Real.sqrt (1 - p r) * c0_1 r
    c0 := fun r => Real.sqrt (p r) * v1 r - Real.sqrt (1 - p r) * c1_1 r
    ic := ic_1 }

/-- `T`-query execution of the exact finite-`p` 5-state V3 dynamics. -/
noncomputable def v3Run (p : Nat → ℝ) (θ η : Nat → Nat → ℝ) : Nat → V3State
  | 0 => v3Init
  | t + 1 => v3Step p θ η t (v3Run p θ η t)

/-- Total squared norm of a `V3State` on levels `0 .. K`. -/
def v3NormSq (K : Nat) (st : V3State) : ℝ :=
  ∑ r ∈ Finset.range (K + 1), (st.u r ^ 2 + st.v r ^ 2 + st.c1 r ^ 2 + st.c0 r ^ 2 + st.ic r ^ 2)

/-- Exact 1-step norm conservation of `v3Step` on `0 .. K` (for `t ≤ K`, provided `st.u (K+1) = 0` etc.). -/
theorem v3Step_norm_sq {K t : Nat} (ht : t ≤ K) {p : Nat → ℝ} (hp : ∀ r, 0 ≤ p r ∧ p r ≤ 1)
    (θ η : Nat → Nat → ℝ) (st : V3State) :
    v3NormSq K (v3Step p θ η t st) = v3NormSq K st := by
  unfold v3NormSq v3Step
  dsimp only
  -- First eliminate Step 2 (exact 4x4 oracle block at every `r`)!
  have horacle : ∀ r ∈ Finset.range (K + 1),
      (let u1 := if t = 0 then st.u r else if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * st.v (r - 1) + Real.cos (θ t r) * st.u r else st.u r
       let v1 := if t = 0 then st.v r else if r < t then Real.cos (θ t (r + 1)) * st.v r - Real.sin (θ t (r + 1)) * st.u (r + 1) else st.v r
       let c0_1 := if t = 0 then st.c0 r else -st.c0 r
       let c1_1 := if t = 0 then st.c1 r else if 1 ≤ r ∧ r ≤ t then -Real.cos (η t r) * st.c1 r + Real.sin (η t r) * st.ic r else st.c1 r
       let ic_1 := if t = 0 then st.ic r else if 1 ≤ r ∧ r ≤ t then Real.sin (η t r) * st.c1 r + Real.cos (η t r) * st.ic r else st.ic r
       (Real.sqrt (1 - p r) * v1 + Real.sqrt (p r) * c1_1) ^ 2 +
       (Real.sqrt (1 - p r) * u1 + Real.sqrt (p r) * c0_1) ^ 2 +
       (Real.sqrt (p r) * u1 - Real.sqrt (1 - p r) * c0_1) ^ 2 +
       (Real.sqrt (p r) * v1 - Real.sqrt (1 - p r) * c1_1) ^ 2 +
       ic_1 ^ 2) =
      (let u1 := if t = 0 then st.u r else if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * st.v (r - 1) + Real.cos (θ t r) * st.u r else st.u r
       let v1 := if t = 0 then st.v r else if r < t then Real.cos (θ t (r + 1)) * st.v r - Real.sin (θ t (r + 1)) * st.u (r + 1) else st.v r
       let c0_1 := if t = 0 then st.c0 r else -st.c0 r
       let c1_1 := if t = 0 then st.c1 r else if 1 ≤ r ∧ r ≤ t then -Real.cos (η t r) * st.c1 r + Real.sin (η t r) * st.ic r else st.c1 r
       let ic_1 := if t = 0 then st.ic r else if 1 ≤ r ∧ r ≤ t then Real.sin (η t r) * st.c1 r + Real.cos (η t r) * st.ic r else st.ic r
       u1 ^ 2 + v1 ^ 2 + c1_1 ^ 2 + c0_1 ^ 2 + ic_1 ^ 2) := by
    intro r _
    dsimp only
    have h4 := oracle4x4_norm_sq (hp r).1 (hp r).2
      (if t = 0 then st.u r else if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * st.v (r - 1) + Real.cos (θ t r) * st.u r else st.u r)
      (if t = 0 then st.v r else if r < t then Real.cos (θ t (r + 1)) * st.v r - Real.sin (θ t (r + 1)) * st.u (r + 1) else st.v r)
      (if t = 0 then st.c1 r else if 1 ≤ r ∧ r ≤ t then -Real.cos (η t r) * st.c1 r + Real.sin (η t r) * st.ic r else st.c1 r)
      (if t = 0 then st.c0 r else -st.c0 r)
    dsimp only at h4
    linarith
  rw [Finset.sum_congr rfl horacle]
  by_cases ht0 : t = 0
  · subst ht0; simp
  · simp only [if_neg ht0]
    -- Split sum into `(u1^2 + v1^2)` and `(c1_1^2 + c0_1^2 + ic_1^2)`!
    have hci : ∀ r ∈ Finset.range (K + 1),
        (if 1 ≤ r ∧ r ≤ t then -Real.cos (η t r) * st.c1 r + Real.sin (η t r) * st.ic r else st.c1 r) ^ 2 +
        (-st.c0 r) ^ 2 +
        (if 1 ≤ r ∧ r ≤ t then Real.sin (η t r) * st.c1 r + Real.cos (η t r) * st.ic r else st.ic r) ^ 2 =
        st.c1 r ^ 2 + st.c0 r ^ 2 + st.ic r ^ 2 := by
      intro r _
      split_ifs
      · have hrf := refl2x2_norm_sq (η t r) (st.c1 r) (st.ic r); linarith [neg_sq (st.c0 r)]
      · linarith [neg_sq (st.c0 r)]
    -- Now prove `∑ r ∈ range (K+1), (u1 r^2 + v1 r^2) = ∑ r ∈ range (K+1), (st.u r^2 + st.v r^2)`
    -- by pairing `v1 (k - 1)^2 + u1 k^2 = st.v (k - 1)^2 + st.u k^2` for `k ∈ 1 .. t`!
    have huv : ∑ r ∈ Finset.range (K + 1),
        ((if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * st.v (r - 1) + Real.cos (θ t r) * st.u r else st.u r) ^ 2 +
         (if r < t then Real.cos (θ t (r + 1)) * st.v r - Real.sin (θ t (r + 1)) * st.u (r + 1) else st.v r) ^ 2) =
        ∑ r ∈ Finset.range (K + 1), (st.u r ^ 2 + st.v r ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      -- Split `range (K + 1)` at `t`: `range t` vs `Ico t (K + 1)` for `v1`, and `{0}`, `Ico 1 (t+1)`, `Ico (t+1) (K+1)` for `u1`!
      have hsplit_v : Finset.range (K + 1) = Finset.range t ∪ Finset.Ico t (K + 1) := by
        ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj_v : Disjoint (Finset.range t) (Finset.Ico t (K + 1)) := by
        rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      have hsplit_u : Finset.range (K + 1) = insert 0 (Finset.Ico 1 (t + 1) ∪ Finset.Ico (t + 1) (K + 1)) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj_u1 : Disjoint (Finset.Ico 1 (t + 1)) (Finset.Ico (t + 1) (K + 1)) := by
        rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
      have h0_nmem : (0 : Nat) ∉ Finset.Ico 1 (t + 1) ∪ Finset.Ico (t + 1) (K + 1) := by
        simp only [Finset.mem_union, Finset.mem_Ico]; omega
      -- Reindex `∑ r ∈ Ico 1 (t + 1), f r = ∑ r ∈ range t, f (r + 1)`
      have hshift : ∀ f : Nat → ℝ, ∑ r ∈ Finset.Ico 1 (t + 1), f r = ∑ r ∈ Finset.range t, f (r + 1) := by
        intro f
        symm
        apply Finset.sum_bij (fun r _ => r + 1)
        · intro r hr; simp only [Finset.mem_range] at hr; simp only [Finset.mem_Ico]; omega
        · intro r1 _ r2 _ h; omega
        · intro b hb; simp only [Finset.mem_Ico] at hb; exact ⟨b - 1, by simp only [Finset.mem_range]; omega, by omega⟩
        · intro _ _; rfl
      -- Compute LHS u1-sum + v1-sum
      have hu1_eq : ∑ r ∈ Finset.range (K + 1),
          (if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * st.v (r - 1) + Real.cos (θ t r) * st.u r else st.u r) ^ 2 =
          st.u 0 ^ 2 + (∑ r ∈ Finset.range t, (Real.sin (θ t (r + 1)) * st.v r + Real.cos (θ t (r + 1)) * st.u (r + 1)) ^ 2) +
          ∑ r ∈ Finset.Ico (t + 1) (K + 1), st.u r ^ 2 := by
        rw [hsplit_u, Finset.sum_insert h0_nmem, Finset.sum_union hdisj_u1]
        have h0 : (if 1 ≤ (0 : Nat) ∧ (0 : Nat) ≤ t then
            Real.sin (θ t 0) * st.v (0 - 1) + Real.cos (θ t 0) * st.u 0 else st.u 0) ^ 2 = st.u 0 ^ 2 := by simp
        have hmid : ∑ r ∈ Finset.Ico 1 (t + 1),
            (if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * st.v (r - 1) + Real.cos (θ t r) * st.u r else st.u r) ^ 2 =
            ∑ r ∈ Finset.range t, (Real.sin (θ t (r + 1)) * st.v r + Real.cos (θ t (r + 1)) * st.u (r + 1)) ^ 2 := by
          rw [hshift]
          apply Finset.sum_congr rfl; intro r hr; simp only [Finset.mem_range] at hr
          rw [if_pos (by omega), Nat.add_sub_cancel]
        have hhi : ∑ r ∈ Finset.Ico (t + 1) (K + 1),
            (if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * st.v (r - 1) + Real.cos (θ t r) * st.u r else st.u r) ^ 2 =
            ∑ r ∈ Finset.Ico (t + 1) (K + 1), st.u r ^ 2 := by
          apply Finset.sum_congr rfl; intro r hr; simp only [Finset.mem_Ico] at hr
          rw [if_neg (by omega)]
        rw [h0, hmid, hhi]; ring
      have hv1_eq : ∑ r ∈ Finset.range (K + 1),
          (if r < t then Real.cos (θ t (r + 1)) * st.v r - Real.sin (θ t (r + 1)) * st.u (r + 1) else st.v r) ^ 2 =
          (∑ r ∈ Finset.range t, (Real.cos (θ t (r + 1)) * st.v r - Real.sin (θ t (r + 1)) * st.u (r + 1)) ^ 2) +
          ∑ r ∈ Finset.Ico t (K + 1), st.v r ^ 2 := by
        rw [hsplit_v, Finset.sum_union hdisj_v]
        congr 1
        · apply Finset.sum_congr rfl; intro r hr; simp only [Finset.mem_range] at hr; rw [if_pos hr]
        · apply Finset.sum_congr rfl; intro r hr; simp only [Finset.mem_Ico] at hr; rw [if_neg (by omega)]
      have hu_rhs : ∑ r ∈ Finset.range (K + 1), st.u r ^ 2 =
          st.u 0 ^ 2 + (∑ r ∈ Finset.range t, st.u (r + 1) ^ 2) + ∑ r ∈ Finset.Ico (t + 1) (K + 1), st.u r ^ 2 := by
        rw [hsplit_u, Finset.sum_insert h0_nmem, Finset.sum_union hdisj_u1, hshift]; ring
      have hv_rhs : ∑ r ∈ Finset.range (K + 1), st.v r ^ 2 =
          (∑ r ∈ Finset.range t, st.v r ^ 2) + ∑ r ∈ Finset.Ico t (K + 1), st.v r ^ 2 := by
        rw [hsplit_v, Finset.sum_union hdisj_v]
      have hpair : (∑ r ∈ Finset.range t, (Real.sin (θ t (r + 1)) * st.v r + Real.cos (θ t (r + 1)) * st.u (r + 1)) ^ 2) +
          (∑ r ∈ Finset.range t, (Real.cos (θ t (r + 1)) * st.v r - Real.sin (θ t (r + 1)) * st.u (r + 1)) ^ 2) =
          (∑ r ∈ Finset.range t, st.u (r + 1) ^ 2) + (∑ r ∈ Finset.range t, st.v r ^ 2) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _
        have h := rot2x2_norm_sq (θ t (r + 1)) (st.v r) (st.u (r + 1))
        linarith
      rw [hu1_eq, hv1_eq, hu_rhs, hv_rhs]; linarith
    have hci_sum : ∑ r ∈ Finset.range (K + 1),
        ((if 1 ≤ r ∧ r ≤ t then -Real.cos (η t r) * st.c1 r + Real.sin (η t r) * st.ic r else st.c1 r) ^ 2 +
         (-st.c0 r) ^ 2 +
         (if 1 ≤ r ∧ r ≤ t then Real.sin (η t r) * st.c1 r + Real.cos (η t r) * st.ic r else st.ic r) ^ 2) =
        ∑ r ∈ Finset.range (K + 1), (st.c1 r ^ 2 + st.c0 r ^ 2 + st.ic r ^ 2) :=
      Finset.sum_congr rfl hci
    have hre1 : ∑ r ∈ Finset.range (K + 1),
        ((if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * st.v (r - 1) + Real.cos (θ t r) * st.u r else st.u r) ^ 2 +
         (if r < t then Real.cos (θ t (r + 1)) * st.v r - Real.sin (θ t (r + 1)) * st.u (r + 1) else st.v r) ^ 2 +
         (if 1 ≤ r ∧ r ≤ t then -Real.cos (η t r) * st.c1 r + Real.sin (η t r) * st.ic r else st.c1 r) ^ 2 +
         (-st.c0 r) ^ 2 +
         (if 1 ≤ r ∧ r ≤ t then Real.sin (η t r) * st.c1 r + Real.cos (η t r) * st.ic r else st.ic r) ^ 2) =
        (∑ r ∈ Finset.range (K + 1),
          ((if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * st.v (r - 1) + Real.cos (θ t r) * st.u r else st.u r) ^ 2 +
           (if r < t then Real.cos (θ t (r + 1)) * st.v r - Real.sin (θ t (r + 1)) * st.u (r + 1) else st.v r) ^ 2)) +
        (∑ r ∈ Finset.range (K + 1),
          ((if 1 ≤ r ∧ r ≤ t then -Real.cos (η t r) * st.c1 r + Real.sin (η t r) * st.ic r else st.c1 r) ^ 2 +
           (-st.c0 r) ^ 2 +
           (if 1 ≤ r ∧ r ≤ t then Real.sin (η t r) * st.c1 r + Real.cos (η t r) * st.ic r else st.ic r) ^ 2)) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _; ring
    have hre2 : ∑ r ∈ Finset.range (K + 1), (st.u r ^ 2 + st.v r ^ 2 + st.c1 r ^ 2 + st.c0 r ^ 2 + st.ic r ^ 2) =
        (∑ r ∈ Finset.range (K + 1), (st.u r ^ 2 + st.v r ^ 2)) +
        (∑ r ∈ Finset.range (K + 1), (st.c1 r ^ 2 + st.c0 r ^ 2 + st.ic r ^ 2)) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _; ring
    rw [hre1, huv, hci_sum, hre2]

/-- Exact global unitarity of the `T`-query 5-state V3 quantum walk (`v3NormSq T (v3Run p θ η T) = 1`). -/
theorem v3Run_norm_sq {T : Nat} {p : Nat → ℝ} (hp : ∀ r, 0 ≤ p r ∧ p r ≤ 1)
    (θ η : Nat → Nat → ℝ) :
    v3NormSq T (v3Run p θ η T) = 1 := by
  have hgen : ∀ t ≤ T, v3NormSq T (v3Run p θ η t) = 1 := by
    intro t
    induction t with
    | zero =>
      intro _
      unfold v3Run v3NormSq v3Init
      simp
    | succ t ih =>
      intro ht
      unfold v3Run
      rw [v3Step_norm_sq (by omega) hp θ η, ih (by omega)]
  exact hgen T (le_refl T)

/-- **EXACT BHT (1998) SMALL-EPSILON UNIVERSAL CEILING (`4 / 27`):**
    For EVERY query count `T ≥ 1` and EVERY static table size `r₀ ≤ T`, textbook BHT's
    small-epsilon collision coefficient satisfies `r₀ * (T - r₀)^2 / T^3 ≤ 4 / 27`. -/
theorem bht_small_eps_le_4_27 (T r₀ : Nat) (hT : 1 ≤ T) (hr₀ : r₀ ≤ T) :
    (r₀ : ℝ) * ((T - r₀ : Nat) : ℝ) ^ 2 / (T : ℝ) ^ 3 ≤ 4 / 27 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT3_pos : (0 : ℝ) < (T : ℝ) ^ 3 := by positivity
  rw [Nat.cast_sub hr₀, div_le_iff₀ hT3_pos]
  have h4T : 0 ≤ 4 * (T : ℝ) - 3 * (r₀ : ℝ) := by
    have : (r₀ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hr₀
    linarith
  have hfac : 0 ≤ ((4 * (T : ℝ) - 3 * (r₀ : ℝ)) / 27) * ((T : ℝ) - 3 * (r₀ : ℝ)) ^ 2 :=
    mul_nonneg (div_nonneg h4T (by norm_num)) (sq_nonneg _)
  linarith [show (4 / 27 : ℝ) * (T : ℝ) ^ 3 - (r₀ : ℝ) * ((T : ℝ) - (r₀ : ℝ)) ^ 2 =
      ((4 * (T : ℝ) - 3 * (r₀ : ℝ)) / 27) * ((T : ℝ) - 3 * (r₀ : ℝ)) ^ 2 by ring]

/-! ### Part 3: Exact 1D Brickwork Quantum Walk & Parity-Exact Equivalence with Linearized V3 -/

/-- One step of the 1D brickwork quantum walk on `Nat`: at step `t ≥ 1`, every active pair
    `(k - 1, k)` with `1 ≤ k ≤ t` and `k % 2 = t % 2` undergoes the 2x2 orthogonal rotation `R(θ t k)`. -/
noncomputable def brickStep (θ : Nat → Nat → ℝ) (t : Nat) (ψ : Nat → ℝ) : Nat → ℝ :=
  fun r =>
    if t = 0 then ψ r
    else if 1 ≤ r ∧ r ≤ t ∧ r % 2 = t % 2 then
      Real.sin (θ t r) * ψ (r - 1) + Real.cos (θ t r) * ψ r
    else if r < t ∧ (r + 1) % 2 = t % 2 then
      Real.cos (θ t (r + 1)) * ψ r - Real.sin (θ t (r + 1)) * ψ (r + 1)
    else ψ r

/-- `t`-step 1D brickwork quantum walk starting from `δ_0`. -/
noncomputable def brickWalk (θ : Nat → Nat → ℝ) : Nat → Nat → ℝ
  | 0 => fun r => if r = 0 then 1 else 0
  | t + 1 => brickStep θ (t + 1) (brickWalk θ t)

/-- Small-epsilon collision probability coefficient achieved by a 1D brickwork walk `brickWalk θ`
    using V3's single-swap `|+^n⟩` collision buffer (`η_r(T - 1) = π/2` for `r ≡ T (mod 2)`):
      `brickScore T θ = (1 / T^3) * ∑_{r=1}^{T-1} r * (∑_{t=r}^{T - 1 - 1_{r ≡ T}} ψ_t(r))^2`. -/
noncomputable def brickScore (T : Nat) (θ : Nat → Nat → ℝ) : ℝ :=
  (∑ r ∈ Finset.Ico 1 T,
    (r : ℝ) * (∑ t ∈ Finset.Ico r (if r % 2 = T % 2 then T - 1 else T), brickWalk θ t r) ^ 2) / (T : ℝ) ^ 3

/-- Exact small-epsilon linearized 5-state V3 evolution (first order in `√(1/M)`):
    - `u_{t+1}(r) = v1_t(r)`, `v_{t+1}(r) = u1_t(r)`
    - `c1_{t+1}(r) = √r * u1_t(r) - c0_1_t(r)`, `c0_{t+1}(r) = √r * v1_t(r) - c1_1_t(r)`, `ic_{t+1}(r) = ic_1_t(r)`. -/
noncomputable def v3LinStep (θ η : Nat → Nat → ℝ) (t : Nat) (st : V3State) : V3State :=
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
  { u  := v1
    v  := u1
    c1 := fun r => Real.sqrt (r : ℝ) * u1 r - c0_1 r
    c0 := fun r => Real.sqrt (r : ℝ) * v1 r - c1_1 r
    ic := ic_1 }

noncomputable def v3LinRun (θ η : Nat → Nat → ℝ) : Nat → V3State
  | 0 => v3Init
  | t + 1 => v3LinStep θ η t (v3LinRun θ η t)

/-- Single-swap collision-buffer angle schedule: `η_r(T - 1) = π / 2` for `r ≡ T (mod 2)`, `0` otherwise. -/
noncomputable def singleSwapEta (T : Nat) (t r : Nat) : ℝ :=
  if t = T - 1 ∧ r % 2 = T % 2 then Real.pi / 2 else 0

/-- Exact small-epsilon collision probability coefficient of the linearized 5-state V3 dynamics
    with single-swap `|+^n⟩` collision buffer: `(1 / T^3) * ∑_{r=1}^{T-1} (c1_T(r)^2 + ic_T(r)^2)`. -/
noncomputable def v3SmallEpsScore (T : Nat) (θ : Nat → Nat → ℝ) : ℝ :=
  let st := v3LinRun θ (singleSwapEta T) T
  (∑ r ∈ Finset.Ico 1 T, (st.c1 r ^ 2 + st.ic r ^ 2)) / (T : ℝ) ^ 3

/-- Exact parity & single-stream accumulation invariant of `v3LinRun` for any brickwork schedule `θ`
    (with `η = 0` for all `t < T - 1`):
    - At every step `t < T`, `u_t(r)` is nonzero ONLY when `t ≡ r (mod 2)` and equals `brickWalk θ t r`
      after step `t`'s rotation (`u1_t(r)`), while `v_t(r)` is nonzero ONLY when `t ≡ r + 1 (mod 2)`!
    - The entire collision amplitude at level `r` accumulates coherently in ONE single parity stream
      `√r * ∑_{s=r}^{t-1} brickWalk θ s r`! -/
private lemma v3LinRun_parity_and_stream (T : Nat) (θ : Nat → Nat → ℝ) :
    ∀ t < T,
      let st := v3LinRun θ (singleSwapEta T) t
      (∀ r, st.u r = if t % 2 = r % 2 then (if t = 0 then (if r = 0 then 1 else 0) else brickWalk θ (t - 1) r) else 0) ∧
      (∀ r, st.v r = if t % 2 ≠ r % 2 then (if t = 0 then 0 else brickWalk θ (t - 1) r) else 0) ∧
      (∀ r, 1 ≤ r → r < T →
        st.c1 r = (if t % 2 ≠ r % 2 then Real.sqrt (r : ℝ) * ∑ s ∈ Finset.Ico r t, brickWalk θ s r else 0) ∧
        st.c0 r = (if t % 2 = r % 2 then Real.sqrt (r : ℝ) * ∑ s ∈ Finset.Ico r t, brickWalk θ s r else 0) ∧
        st.ic r = 0) := by
  -- Note: `brickWalk θ t r` is the post-rotation amplitude at time `t`, so BEFORE `O_XOR` at time `t`:
  -- `u1_t(r) = if t % 2 = r % 2 then brickWalk θ t r else 0`
  -- `v1_t(r) = if t % 2 ≠ r % 2 then brickWalk θ t r else 0`!
  -- And AFTER `O_XOR` at time `t` (= state at time `t + 1`):
  -- `u_{t+1}(r) = v1_t(r) = if (t+1) % 2 = r % 2 then brickWalk θ t r else 0`
  -- `v_{t+1}(r) = u1_t(r) = if (t+1) % 2 ≠ r % 2 then brickWalk θ t r else 0`!
  -- Also note `brickWalk θ s r = 0` for `r > s`!
  have hsupp : ∀ s r, s < r → brickWalk θ s r = 0 := by
    intro s
    induction s with
    | zero => intro r hr; unfold brickWalk; simp [show r ≠ 0 by omega]
    | succ s ih =>
      intro r hr; unfold brickWalk brickStep
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact ih r (by omega)
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun r => ?_, fun r => ?_, fun r hr1 _ => ?_⟩
    · unfold v3LinRun v3Init; simp only [Nat.zero_mod, ↓reduceIte]; by_cases hr0 : r = 0 <;> simp [hr0]
    · unfold v3LinRun v3Init; simp
    · unfold v3LinRun v3Init
      have hempty : Finset.Ico r 0 = ∅ := Finset.Ico_eq_empty (by omega)
      simp [hempty]
  | succ t ih =>
    intro ht1
    rcases ih (by omega) with ⟨hu_ih, hv_ih, hc_ih⟩
    set st := v3LinRun θ (singleSwapEta T) t
    -- Compute post-rotation `(u1, v1)` at step `t`:
    have hu1_eq : ∀ r,
        (if t = 0 then st.u r else if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * st.v (r - 1) + Real.cos (θ t r) * st.u r else st.u r) =
        if t % 2 = r % 2 then brickWalk θ t r else 0 := by
      intro r
      by_cases ht0 : t = 0
      · subst ht0; rw [if_pos rfl, hu_ih r]; unfold brickWalk; simp only [Nat.zero_mod, ↓reduceIte]
      · rw [if_neg ht0]
        have hbt : brickWalk θ t r = brickStep θ t (brickWalk θ (t - 1)) r := by
          cases t with | zero => exact absurd rfl ht0 | succ m => rfl
        rw [hbt]; unfold brickStep; rw [if_neg ht0]
        by_cases hpar : t % 2 = r % 2
        · rw [if_pos hpar]
          by_cases hrange : 1 ≤ r ∧ r ≤ t
          · rw [if_pos hrange, if_pos ⟨hrange.1, hrange.2, hpar.symm⟩, hu_ih r, hv_ih (r - 1)]
            rw [if_pos hpar, if_pos (by omega : t % 2 ≠ (r - 1) % 2), if_neg ht0, if_neg ht0]
          · rw [if_neg hrange, if_neg (by omega), if_neg (by omega), hu_ih r, if_pos hpar, if_neg ht0]
        · rw [if_neg hpar]
          split_ifs with hrange
          · rw [hu_ih r, hv_ih (r - 1), if_neg hpar, if_neg (by omega : ¬(t % 2 ≠ (r - 1) % 2))]; ring
          · rw [hu_ih r, if_neg hpar]
    have hv1_eq : ∀ r,
        (if t = 0 then st.v r else if r < t then Real.cos (θ t (r + 1)) * st.v r - Real.sin (θ t (r + 1)) * st.u (r + 1) else st.v r) =
        if t % 2 ≠ r % 2 then brickWalk θ t r else 0 := by
      intro r
      by_cases ht0 : t = 0
      · subst ht0; rw [if_pos rfl, hv_ih r]; unfold brickWalk
        by_cases hr0 : r = 0
        · subst hr0; simp
        · simp [hr0]
      · rw [if_neg ht0]
        have hbt : brickWalk θ t r = brickStep θ t (brickWalk θ (t - 1)) r := by
          cases t with | zero => exact absurd rfl ht0 | succ m => rfl
        rw [hbt]; unfold brickStep; rw [if_neg ht0]
        by_cases hpar : t % 2 ≠ r % 2
        · rw [if_pos hpar]
          by_cases hlt : r < t
          · rw [if_pos hlt, if_neg (by omega), if_pos ⟨hlt, by omega⟩, hv_ih r, hu_ih (r + 1)]
            rw [if_pos hpar, if_pos (by omega : t % 2 = (r + 1) % 2), if_neg ht0, if_neg ht0]
          · rw [if_neg hlt, if_neg (by omega), if_neg (by omega), hv_ih r, if_pos hpar, if_neg ht0]
        · rw [if_neg hpar]
          split_ifs with hlt
          · rw [hv_ih r, hu_ih (r + 1), if_neg hpar, if_neg (by omega : ¬(t % 2 = (r + 1) % 2))]; ring
          · rw [hv_ih r, if_neg hpar]
    -- Since `t + 1 < T`, we have `t ≠ T - 1`, so `singleSwapEta T t r = 0`!
    have heta0 : ∀ r, singleSwapEta T t r = 0 := fun r => by unfold singleSwapEta; rw [if_neg (by omega)]
    refine ⟨fun r => ?_, fun r => ?_, fun r hr1 hrT => ?_⟩
    · change (if t = 0 then st.v r else if r < t then Real.cos (θ t (r + 1)) * st.v r - Real.sin (θ t (r + 1)) * st.u (r + 1) else st.v r) = _
      rw [hv1_eq r, if_neg (by omega : t + 1 ≠ 0), Nat.add_sub_cancel]
      have hiff : (t % 2 ≠ r % 2) ↔ ((t + 1) % 2 = r % 2) := by omega
      by_cases h : t % 2 ≠ r % 2
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (mt hiff.mpr h)]
    · change (if t = 0 then st.u r else if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * st.v (r - 1) + Real.cos (θ t r) * st.u r else st.u r) = _
      rw [hu1_eq r, if_neg (by omega : t + 1 ≠ 0), Nat.add_sub_cancel]
      have hiff : (t % 2 = r % 2) ↔ ((t + 1) % 2 ≠ r % 2) := by omega
      by_cases h : t % 2 = r % 2
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (mt hiff.mpr h)]
    · rcases hc_ih r hr1 hrT with ⟨hc1_ih, hc0_ih, hic_ih⟩
      have hsum_step : ∑ s ∈ Finset.Ico r (t + 1), brickWalk θ s r =
          (∑ s ∈ Finset.Ico r t, brickWalk θ s r) + brickWalk θ t r := by
        by_cases hrt : r ≤ t
        · rw [Finset.sum_Ico_succ_top hrt]
        · have he1 : Finset.Ico r (t + 1) = ∅ := Finset.Ico_eq_empty (by omega)
          have he2 : Finset.Ico r t = ∅ := Finset.Ico_eq_empty (by omega)
          rw [he1, he2, Finset.sum_empty, hsupp t r (by omega), add_zero]
      have hpar1 : (t % 2 = r % 2) ↔ ((t + 1) % 2 ≠ r % 2) := by omega
      have hpar2 : (t % 2 ≠ r % 2) ↔ ((t + 1) % 2 = r % 2) := by omega
      -- Compute `c1_1 r = -st.c1 r`, `c0_1 r = -st.c0 r`, `ic_1 r = 0`!
      have hc0_1 : (if t = 0 then st.c0 r else -st.c0 r) = -st.c0 r := by
        by_cases ht0 : t = 0
        · subst ht0; rw [if_pos rfl, hc0_ih]; simp [Finset.Ico_eq_empty (by omega : ¬(r < 0))]
        · rw [if_neg ht0]
      have hc1_1 : (if t = 0 then st.c1 r else if 1 ≤ r ∧ r ≤ t then -Real.cos (singleSwapEta T t r) * st.c1 r + Real.sin (singleSwapEta T t r) * st.ic r else st.c1 r) = -st.c1 r := by
        by_cases ht0 : t = 0
        · subst ht0; rw [if_pos rfl, hc1_ih]; simp [Finset.Ico_eq_empty (by omega : ¬(r < 0))]
        · rw [if_neg ht0]
          by_cases hrt : 1 ≤ r ∧ r ≤ t
          · rw [if_pos hrt, heta0 r, Real.cos_zero, Real.sin_zero, hic_ih]; ring
          · rw [if_neg hrt, hc1_ih]
            have he : Finset.Ico r t = ∅ := Finset.Ico_eq_empty (by omega)
            simp [he]
      have hic_1 : (if t = 0 then st.ic r else if 1 ≤ r ∧ r ≤ t then Real.sin (singleSwapEta T t r) * st.c1 r + Real.cos (singleSwapEta T t r) * st.ic r else st.ic r) = 0 := by
        by_cases ht0 : t = 0
        · subst ht0; rw [if_pos rfl, hic_ih]
        · rw [if_neg ht0]; split_ifs
          · rw [heta0 r, Real.sin_zero, Real.cos_zero, hic_ih]; ring
          · exact hic_ih
      refine ⟨?_, ?_, hic_1⟩
      · -- `c1_{t+1}(r) = √r * u1_t(r) - c0_1_t(r)`
        change Real.sqrt (r : ℝ) * (if t = 0 then st.u r else if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * st.v (r - 1) + Real.cos (θ t r) * st.u r else st.u r) -
          (if t = 0 then st.c0 r else -st.c0 r) = _
        rw [hu1_eq r, hc0_1, hc0_ih]
        by_cases h : t % 2 = r % 2
        · rw [if_pos h, if_pos h, if_pos (hpar1.mp h), hsum_step]; ring
        · rw [if_neg h, if_neg h, if_neg (mt hpar1.mpr h)]; ring
      · -- `c0_{t+1}(r) = √r * v1_t(r) - c1_1_t(r)`
        change Real.sqrt (r : ℝ) * (if t = 0 then st.v r else if r < t then Real.cos (θ t (r + 1)) * st.v r - Real.sin (θ t (r + 1)) * st.u (r + 1) else st.v r) -
          (if t = 0 then st.c1 r else if 1 ≤ r ∧ r ≤ t then -Real.cos (singleSwapEta T t r) * st.c1 r + Real.sin (singleSwapEta T t r) * st.ic r else st.c1 r) = _
        rw [hv1_eq r, hc1_1, hc1_ih]
        by_cases h : t % 2 ≠ r % 2
        · rw [if_pos h, if_pos h, if_pos (hpar2.mp h), hsum_step]; ring
        · rw [if_neg h, if_neg h, if_neg (mt hpar2.mpr h)]; ring

/-- **EXACT EQUIVALENCE OF LINEARIZED V3 (WITH SINGLE-SWAP `|+^n⟩` BUFFER) AND 1D BRICKWORK SCORE:**
    For EVERY `T ≥ 2` and EVERY brickwork schedule `θ`:
      `v3SmallEpsScore T θ = brickScore T θ`! -/
theorem v3SmallEps_eq_brickScore {T : Nat} (hT : 2 ≤ T) (θ : Nat → Nat → ℝ) :
    v3SmallEpsScore T θ = brickScore T θ := by
  have hprev := v3LinRun_parity_and_stream T θ (T - 1) (by omega)
  rcases hprev with ⟨hu_p, hv_p, hc_p⟩
  set t := T - 1
  have ht_pos : t ≠ 0 := by omega
  have hT_eq : T = t + 1 := by omega
  unfold v3SmallEpsScore brickScore
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  simp only [Finset.mem_Ico] at hr
  rcases hc_p r hr.1 hr.2 with ⟨hc1_p, hc0_p, hic_p⟩
  set st := v3LinRun θ (singleSwapEta T) t
  -- Compute `u1_t r` at final step `t = T - 1`:
  have hu1_eq : (if t = 0 then st.u r else if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * st.v (r - 1) + Real.cos (θ t r) * st.u r else st.u r) =
      if t % 2 = r % 2 then brickWalk θ t r else 0 := by
    rw [if_neg ht_pos]
    have hbt : brickWalk θ t r = brickStep θ t (brickWalk θ (t - 1)) r := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos
      rw [hm]; rfl
    rw [hbt]; unfold brickStep; rw [if_neg ht_pos]
    have hrange : 1 ≤ r ∧ r ≤ t := by omega
    by_cases hpar : t % 2 = r % 2
    · rw [if_pos hpar, if_pos hrange, if_pos ⟨hrange.1, hrange.2, hpar.symm⟩, hu_p r, hv_p (r - 1)]
      rw [if_pos hpar, if_pos (by omega : t % 2 ≠ (r - 1) % 2), if_neg ht_pos, if_neg ht_pos]
    · rw [if_neg hpar, if_pos hrange, hu_p r, hv_p (r - 1), if_neg hpar, if_neg (by omega : ¬(t % 2 ≠ (r - 1) % 2))]
      ring
  -- Evaluate `(v3LinRun θ (singleSwapEta T) T).c1 r` and `.ic r`!
  have hrun_eq : v3LinRun θ (singleSwapEta T) T = v3LinStep θ (singleSwapEta T) t st := by
    change v3LinRun θ (singleSwapEta T) T = v3LinStep θ (singleSwapEta T) t (v3LinRun θ (singleSwapEta T) t)
    generalize singleSwapEta T = η
    rw [hT_eq]; rfl
  rw [hrun_eq]
  unfold v3LinStep
  dsimp only
  have hhr : 1 ≤ r ∧ r ≤ t := by omega
  by_cases hparT : r % 2 = T % 2
  · -- Parity `r ≡ T (mod 2)` (`t % 2 ≠ r % 2`): `singleSwapEta T t r = π / 2` swaps `c1_t(r)` into `ic_T(r)`!
    have hpar_t : ¬(t % 2 = r % 2) := by omega
    have hpar_tne : t % 2 ≠ r % 2 := hpar_t
    have heta : singleSwapEta T t r = Real.pi / 2 := by unfold singleSwapEta; rw [if_pos ⟨rfl, hparT⟩]
    rw [if_pos hparT, hu1_eq, if_neg hpar_t, if_neg ht_pos, if_neg ht_pos, if_pos hhr, heta,
      hc0_p, if_neg hpar_t, hc1_p, if_pos hpar_tne, hic_p, Real.sin_pi_div_two, Real.cos_pi_div_two]
    have hsq : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt (Nat.cast_nonneg r)
    nlinarith [sq_nonneg (∑ s ∈ Finset.Ico r t, brickWalk θ s r)]
  · -- Parity `r ≢ T (mod 2)` (`t % 2 = r % 2`): `singleSwapEta T t r = 0`, `c1_T(r)` collects full sum up to `T`!
    have hpar_t : t % 2 = r % 2 := by omega
    have hpar_tne : ¬(t % 2 ≠ r % 2) := by omega
    have heta : singleSwapEta T t r = 0 := by unfold singleSwapEta; rw [if_neg (by tauto)]
    rw [if_neg hparT, hu1_eq, if_pos hpar_t, if_neg ht_pos, if_neg ht_pos, if_pos hhr, heta,
      hc0_p, if_pos hpar_t, hc1_p, if_neg hpar_tne, hic_p, Real.sin_zero, Real.cos_zero]
    have hsum_full : (∑ s ∈ Finset.Ico r t, brickWalk θ s r) + brickWalk θ t r =
        ∑ s ∈ Finset.Ico r T, brickWalk θ s r := by
      rw [hT_eq, Finset.sum_Ico_succ_top (by omega)]
    have hsq : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt (Nat.cast_nonneg r)
    have hlin : Real.sqrt (r : ℝ) * brickWalk θ t r - -(Real.sqrt (r : ℝ) * ∑ s ∈ Finset.Ico r t, brickWalk θ s r) =
        Real.sqrt (r : ℝ) * ∑ s ∈ Finset.Ico r T, brickWalk θ s r := by rw [← hsum_full]; ring
    rw [hlin]
    nlinarith [sq_nonneg (∑ s ∈ Finset.Ico r T, brickWalk θ s r)]

/-! ### Part 4: Zero-Parameter Closed-Form Staggered-CDF Algorithm (`Φ(u) = u⁴`) Strictly Beating `4/27` -/

/-- Zero-parameter closed-form staggered-lattice CDF `stagCDF_F R t r` for stopping radius `R`:
    - `t = 0`: `1`
    - `t ≥ 1`: if `(t + r) % 2 = 1`, `((r + 1) / min (t + 1) R)^4` (clamped to `1` for `r + 1 ≥ min (t + 1) R`);
               if `(t + r) % 2 = 0`, `stagCDF_F R (t - 1) r` (automatic pair-norm conservation!). -/
noncomputable def stagCDF_F (R : Nat) : Nat → Nat → ℝ
  | 0, _ => 1
  | t + 1, r =>
    if (t + 1 + r) % 2 = 1 then
      if r + 1 ≥ min (t + 2) R then 1
      else ((r + 1 : ℝ) / ((min (t + 2) R : Nat) : ℝ)) ^ 4
    else
      stagCDF_F R t r

/-- Closed-form amplitude `stagCDF_psi R t r = √(F[t, r] - F[t, r - 1])`. -/
noncomputable def stagCDF_psi (R t r : Nat) : ℝ :=
  Real.sqrt (stagCDF_F R t r - (if r = 0 then 0 else stagCDF_F R t (r - 1)))

private lemma stagCDF_F_bounds (R : Nat) (hR : 1 ≤ R) :
    ∀ t r, 0 ≤ stagCDF_F R t r ∧ stagCDF_F R t r ≤ 1 := by
  intro t
  induction t with
  | zero => intro r; unfold stagCDF_F; norm_num
  | succ t ih =>
    intro r; unfold stagCDF_F
    split_ifs with hpar hcl
    · norm_num
    · have hd_pos : (0 : ℝ) < ((min (t + 2) R : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < min (t + 2) R)
      have hle1 : (r + 1 : ℝ) / ((min (t + 2) R : Nat) : ℝ) ≤ 1 := by
        rw [div_le_one hd_pos]; exact_mod_cast (by omega : r + 1 ≤ min (t + 2) R)
      have hnn : 0 ≤ (r + 1 : ℝ) / ((min (t + 2) R : Nat) : ℝ) := by positivity
      exact ⟨by positivity, by
        have h1 : ((r + 1 : ℝ) / ((min (t + 2) R : Nat) : ℝ)) ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ hnn hle1 4
        simpa using h1⟩
    · exact ih r

/-- Exact closed-form evaluation of `stagCDF_F R t r` for every `t ≥ 0` and `r`:
    - If `(t + r) % 2 = 1`: `((r + 1) / min (t + 1) R)^4` (clamped at `1`)
    - If `(t + r) % 2 = 0` and `t = 0`: `1`
    - If `(t + r) % 2 = 0` and `t ≥ 1`: `((r + 1) / min t R)^4` (clamped at `1`)! -/
private lemma stagCDF_F_eval_odd (R t r : Nat) (hodd : (t + r) % 2 = 1) :
    stagCDF_F R t r = if r + 1 ≥ min (t + 1) R then 1 else ((r + 1 : ℝ) / ((min (t + 1) R : Nat) : ℝ)) ^ 4 := by
  cases t with
  | zero =>
    unfold stagCDF_F
    have hcl : r + 1 ≥ min 1 R := by omega
    rw [if_pos hcl]
  | succ t =>
    unfold stagCDF_F; rw [if_pos hodd]

private lemma stagCDF_F_eval_even (R t r : Nat) (ht : 1 ≤ t) (heven : (t + r) % 2 = 0) :
    stagCDF_F R t r = if r + 1 ≥ min t R then 1 else ((r + 1 : ℝ) / ((min t R : Nat) : ℝ)) ^ 4 := by
  cases t with
  | zero => omega
  | succ t =>
    unfold stagCDF_F; rw [if_neg (by omega)]
    exact stagCDF_F_eval_odd R t r (by omega)

private lemma stagCDF_F_step_even (R t r : Nat) (h : (t + 1 + r) % 2 = 0) :
    stagCDF_F R (t + 1) r = stagCDF_F R t r := by
  change (if (t + 1 + r) % 2 = 1 then _ else stagCDF_F R t r) = stagCDF_F R t r
  rw [if_neg (by omega)]

/-- **EXACT MONOTONICITY OF `stagCDF_F`:** `0 ≤ F[t, r - 1] ≤ F[t, r] ≤ 1` for EVERY `R ≥ 1, t, r`! -/
theorem stagCDF_F_mono (R : Nat) (hR : 1 ≤ R) (t r : Nat) (hr : 1 ≤ r) :
    stagCDF_F R t (r - 1) ≤ stagCDF_F R t r := by
  by_cases ht0 : t = 0
  · subst ht0; unfold stagCDF_F; exact le_refl 1
  · have ht1 : 1 ≤ t := by omega
    have hpow_mono : ∀ (a b c d : Nat), 1 ≤ b → 1 ≤ d → a * d ≤ c * b →
        ((a : ℝ) / (b : ℝ)) ^ 4 ≤ ((c : ℝ) / (d : ℝ)) ^ 4 := by
      intro a b c d hb hd hmul
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have hle : (a : ℝ) / (b : ℝ) ≤ (c : ℝ) / (d : ℝ) := by
        rw [div_le_div_iff₀ hb_pos hd_pos]; exact_mod_cast hmul
      exact pow_le_pow_left₀ (by positivity) hle 4
    have hrm1 : r - 1 + 1 = r := by omega
    have hrm1R : ((r - 1 : Nat) : ℝ) + 1 = (r : ℝ) := by
      rw [Nat.cast_sub hr, Nat.cast_one]; ring
    have hrp1R : (r : ℝ) + 1 = ((r + 1 : Nat) : ℝ) := by push_cast; rfl
    rcases Nat.mod_two_eq_zero_or_one (t + r) with hev | hodd
    · -- `(t + r)` even, `(t + (r - 1))` odd!
      rw [stagCDF_F_eval_even R t r ht1 hev, stagCDF_F_eval_odd R t (r - 1) (by omega), hrm1, hrm1R, hrp1R]
      split_ifs with h1 h2 h2
      · exact le_refl 1
      · omega
      · have hd_pos : (0 : ℝ) < ((min (t + 1) R : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < min (t + 1) R)
        have hle1 : (r : ℝ) / ((min (t + 1) R : Nat) : ℝ) ≤ 1 := by
          rw [div_le_one hd_pos]; exact_mod_cast (by omega : r ≤ min (t + 1) R)
        simpa using pow_le_pow_left₀ (by positivity) hle1 4
      · apply hpow_mono r (min (t + 1) R) (r + 1) (min t R) (by omega) (by omega)
        have h1 : min t R ≤ min (t + 1) R := by omega
        nlinarith
    · -- `(t + r)` odd, `(t + (r - 1))` even!
      rw [stagCDF_F_eval_odd R t r hodd, stagCDF_F_eval_even R t (r - 1) ht1 (by omega), hrm1, hrm1R, hrp1R]
      split_ifs with h1 h2 h2
      · exact le_refl 1
      · omega
      · have hd_pos : (0 : ℝ) < ((min t R : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < min t R)
        have hle1 : (r : ℝ) / ((min t R : Nat) : ℝ) ≤ 1 := by
          rw [div_le_one hd_pos]; exact_mod_cast (by omega : r ≤ min t R)
        simpa using pow_le_pow_left₀ (by positivity) hle1 4
      · apply hpow_mono r (min t R) (r + 1) (min (t + 1) R) (by omega) (by omega)
        have h1 : min (t + 1) R ≤ min t R + 1 := by omega
        have h2' : r ≤ min t R := by omega
        nlinarith

/-- **EXACT PAIR-NORM CONSERVATION OF `stagCDF_psi`:**
    For EVERY `R ≥ 1`, EVERY `t ≥ 1`, and EVERY active brickwork pair `(k - 1, k)` with `k % 2 = t % 2`:
      `stagCDF_psi R t (k - 1)^2 + stagCDF_psi R t k^2 = stagCDF_psi R (t - 1) (k - 1)^2 + stagCDF_psi R (t - 1) k^2`! -/
theorem stagCDF_pair_norm_eq (R : Nat) (hR : 1 ≤ R) (t k : Nat) (ht : 1 ≤ t) (hk : 1 ≤ k) (hpar : k % 2 = t % 2) :
    stagCDF_psi R t (k - 1) ^ 2 + stagCDF_psi R t k ^ 2 =
      stagCDF_psi R (t - 1) (k - 1) ^ 2 + stagCDF_psi R (t - 1) k ^ 2 := by
  have hnn : ∀ s r, 0 ≤ stagCDF_F R s r - (if r = 0 then 0 else stagCDF_F R s (r - 1)) := by
    intro s r
    by_cases hr0 : r = 0
    · subst hr0; simp only [↓reduceIte, sub_zero]; exact (stagCDF_F_bounds R hR s 0).1
    · rw [if_neg hr0]; linarith [stagCDF_F_mono R hR s r (by omega)]
  unfold stagCDF_psi
  rw [Real.sq_sqrt (hnn t (k - 1)), Real.sq_sqrt (hnn t k),
      Real.sq_sqrt (hnn (t - 1) (k - 1)), Real.sq_sqrt (hnn (t - 1) k)]
  simp only [if_neg (by omega : k ≠ 0)]
  have hFk : stagCDF_F R t k = stagCDF_F R (t - 1) k := by
    cases t with
    | zero => omega
    | succ t => rw [Nat.add_sub_cancel]; exact stagCDF_F_step_even R t k (by omega)
  by_cases hk1 : k = 1
  · subst hk1; simp [hFk]
  · simp only [if_neg (by omega : k - 1 ≠ 0)]
    have hFk2 : stagCDF_F R t (k - 1 - 1) = stagCDF_F R (t - 1) (k - 1 - 1) := by
      cases t with
      | zero => omega
      | succ t => rw [Nat.add_sub_cancel]; exact stagCDF_F_step_even R t (k - 1 - 1) (by omega)
    rw [hFk, hFk2]; ring

/-- Elementary 2x2 rotation existence: for any `(a, b)` and `(a', b')` with `a^2 + b^2 = a'^2 + b'^2`,
    there exists `θ : ℝ` such that `R(θ) (a, b) = (a', b')`! -/
private lemma exists_rot2x2_of_norm_eq {a b a' b' : ℝ} (h : a ^ 2 + b ^ 2 = a' ^ 2 + b' ^ 2) :
    ∃ θ : ℝ, Real.cos θ * a - Real.sin θ * b = a' ∧ Real.sin θ * a + Real.cos θ * b = b' := by
  by_cases h0 : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have ha' : a' = 0 := by nlinarith [sq_nonneg a', sq_nonneg b']
    have hb' : b' = 0 := by nlinarith [sq_nonneg a', sq_nonneg b']
    exact ⟨0, by simp [ha, hb, ha'], by simp [ha, hb, hb']⟩
  · set R2 : ℝ := a ^ 2 + b ^ 2
    have hR2_pos : 0 < R2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    -- Set `c = (a*a' + b*b') / R2`, `s = (a*b' - b*a') / R2`: exact `c^2 + s^2 = 1`!
    set c : ℝ := (a * a' + b * b') / R2
    set s : ℝ := (a * b' - b * a') / R2
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      simp only [c, s]
      have hnum : (a * a' + b * b') ^ 2 + (a * b' - b * a') ^ 2 = R2 ^ 2 := by
        have hbrahm : (a * a' + b * b') ^ 2 + (a * b' - b * a') ^ 2 = (a ^ 2 + b ^ 2) * (a' ^ 2 + b' ^ 2) := by ring
        rw [hbrahm, ← h]; simp only [R2]; ring
      field_simp [ne_of_gt hR2_pos]
      exact hnum
    have hc_le1 : -1 ≤ c ∧ c ≤ 1 := by constructor <;> nlinarith [sq_nonneg s]
    -- Choose `θ = if 0 ≤ s then arccos c else -arccos c`!
    refine ⟨if 0 ≤ s then Real.arccos c else -Real.arccos c, ?_, ?_⟩
    · have hcos : Real.cos (if 0 ≤ s then Real.arccos c else -Real.arccos c) = c := by
        split_ifs <;> simp [Real.cos_arccos hc_le1.1 hc_le1.2]
      have hsin : Real.sin (if 0 ≤ s then Real.arccos c else -Real.arccos c) = s := by
        split_ifs with hs
        · rw [Real.sin_arccos]
          have h1mc : 1 - c ^ 2 = s ^ 2 := by linarith
          rw [h1mc, Real.sqrt_sq hs]
        · rw [Real.sin_neg, Real.sin_arccos]
          have h1mc : 1 - c ^ 2 = (-s) ^ 2 := by linarith
          rw [h1mc, Real.sqrt_sq (by linarith)]; ring
      rw [hcos, hsin]; simp only [c, s]; field_simp [ne_of_gt hR2_pos]; simp only [R2]; ring
    · have hcos : Real.cos (if 0 ≤ s then Real.arccos c else -Real.arccos c) = c := by
        split_ifs <;> simp [Real.cos_arccos hc_le1.1 hc_le1.2]
      have hsin : Real.sin (if 0 ≤ s then Real.arccos c else -Real.arccos c) = s := by
        split_ifs with hs
        · rw [Real.sin_arccos]
          have h1mc : 1 - c ^ 2 = s ^ 2 := by linarith
          rw [h1mc, Real.sqrt_sq hs]
        · rw [Real.sin_neg, Real.sin_arccos]
          have h1mc : 1 - c ^ 2 = (-s) ^ 2 := by linarith
          rw [h1mc, Real.sqrt_sq (by linarith)]; ring
      rw [hcos, hsin]; simp only [c, s]; field_simp [ne_of_gt hR2_pos]; simp only [R2]; ring

/-- **EXACT UNITARY BRICKWORK REALIZATION OF `stagCDF_psi`:**
    For EVERY stopping radius `R ≥ 1`, there EXISTS an explicit brickwork angle schedule
    `θ : Nat → Nat → ℝ` such that `brickWalk θ t r = stagCDF_psi R t r` for EVERY `t, r : Nat`! -/
theorem exists_brickwork_thetas_realizing_stagCDF (R : Nat) (hR : 1 ≤ R) :
    ∃ θ : Nat → Nat → ℝ, ∀ t r, brickWalk θ t r = stagCDF_psi R t r := by
  -- For each active `(t, k)` with `1 ≤ t`, `1 ≤ k ≤ t`, `k % 2 = t % 2`, choose `θ t k` via `exists_rot2x2_of_norm_eq`!
  have hchoice : ∀ t k : Nat, ∃ th : ℝ,
      (1 ≤ t ∧ 1 ≤ k ∧ k % 2 = t % 2) →
        Real.cos th * stagCDF_psi R (t - 1) (k - 1) - Real.sin th * stagCDF_psi R (t - 1) k = stagCDF_psi R t (k - 1) ∧
        Real.sin th * stagCDF_psi R (t - 1) (k - 1) + Real.cos th * stagCDF_psi R (t - 1) k = stagCDF_psi R t k := by
    intro t k
    by_cases hcond : 1 ≤ t ∧ 1 ≤ k ∧ k % 2 = t % 2
    · rcases exists_rot2x2_of_norm_eq (stagCDF_pair_norm_eq R hR t k hcond.1 hcond.2.1 hcond.2.2).symm with ⟨th, h1, h2⟩
      exact ⟨th, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hcond⟩
  choose θ hθ using hchoice
  refine ⟨θ, fun t => ?_⟩
  induction t with
  | zero =>
    intro r; unfold brickWalk stagCDF_psi stagCDF_F
    by_cases hr0 : r = 0
    · subst hr0; simp
    · simp [hr0]
  | succ t ih =>
    intro r
    unfold brickWalk brickStep
    rw [if_neg (by omega : t + 1 ≠ 0)]
    split_ifs with h1 h2
    · rw [ih (r - 1), ih r]
      have hspec := hθ (t + 1) r ⟨by omega, h1.1, h1.2.2⟩
      rw [Nat.add_sub_cancel] at hspec
      exact hspec.2
    · rw [ih r, ih (r + 1)]
      have hspec := hθ (t + 1) (r + 1) ⟨by omega, by omega, h2.2⟩
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at hspec
      exact hspec.1
    · -- Unpaired site `r`: either `r = 0` with `(t+1)` even, or `r > t + 1`!
      rw [ih r]
      by_cases hr0 : r = 0
      · subst hr0
        have hev : (t + 1 + 0) % 2 = 0 := by omega
        unfold stagCDF_psi; simp only [↓reduceIte, sub_zero]
        congr 1; exact (stagCDF_F_step_even R t 0 hev).symm
      · -- Here `r ≥ t + 2`!
        have hr_ge : t + 2 ≤ r := by omega
        -- For `s ≤ q`, `stagCDF_F R s q = 1`!
        have hF1 : ∀ s q, s ≤ q → stagCDF_F R s q = 1 := by
          intro s
          induction s with
          | zero => intro q _; unfold stagCDF_F; rfl
          | succ s ihs =>
            intro q hq; unfold stagCDF_F
            split_ifs with hodd hcl
            · rfl
            · omega
            · exact ihs q (by omega)
        unfold stagCDF_psi
        simp only [if_neg hr0]
        rw [hF1 t r (by omega), hF1 t (r - 1) (by omega),
            hF1 (t + 1) r (by omega), hF1 (t + 1) (r - 1) (by omega)]

/-! ### Part 5: Elementary Telescoping Lower Bound Proving `stagCDF` Strictly Beats BHT (`4/27`)! -/

private lemma sqrt_one_sub_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - u / 2 - u ^ 2 / 2 ≤ Real.sqrt (1 - u) := by
  by_cases hnn : 0 ≤ 1 - u / 2 - u ^ 2 / 2
  · rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    have hid : (1 - u) - (1 - u / 2 - u ^ 2 / 2) ^ 2 = u ^ 2 * (1 - u) * (3 + u) / 4 := by ring
    have hfac : 0 ≤ u ^ 2 * (1 - u) * (3 + u) / 4 := by
      have h1 : 0 ≤ 1 - u := by linarith
      have h3 : 0 ≤ 3 + u := by linarith
      positivity
    linarith
  · exact le_trans (le_of_not_ge hnn) (Real.sqrt_nonneg _)

private lemma sqrt_one_add_ge {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    1 + v / 2 - v ^ 2 / 8 ≤ Real.sqrt (1 + v) := by
  have hnn : 0 ≤ 1 + v / 2 - v ^ 2 / 8 := by nlinarith
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  have hid : (1 + v) - (1 + v / 2 - v ^ 2 / 8) ^ 2 = v ^ 3 * (8 - v) / 64 := by ring
  have hfac : 0 ≤ v ^ 3 * (8 - v) / 64 := by
    have h8 : 0 ≤ 8 - v := by linarith
    positivity
  linarith

private lemma pow4_sub_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    4 * a ^ 3 * (b - a) ≤ b ^ 4 - a ^ 4 := by
  have hid : b ^ 4 - a ^ 4 - 4 * a ^ 3 * (b - a) = (b - a) ^ 2 * (b ^ 2 + 2 * a * b + 3 * a ^ 2) := by ring
  have hnn : 0 ≤ (b - a) ^ 2 * (b ^ 2 + 2 * a * b + 3 * a ^ 2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  linarith

/-- Elementary finite-sum power lower bound:
    `∑ r ∈ Ico a b, (r : ℝ)^k ≥ ((b - 1 : ℝ)^(k + 1) - (a - 1 : ℝ)^(k + 1)) / (k + 1)`
    (in fact `(k + 1) * ∑ r ∈ Ico a b, r^k ≥ b^(k+1) - a^(k+1) - ...`; specifically for `1 ≤ a ≤ b`,
    `((b : ℝ)^(k+1) - (a : ℝ)^(k+1)) / (k + 1) ≤ ∑ r ∈ Ico a (b + 1), (r : ℝ)^k`!). -/
private lemma sum_Ico_pow_ge {a b k : Nat} (hab : a ≤ b) :
    ((b : ℝ) ^ (k + 1) - (a : ℝ) ^ (k + 1)) / ((k + 1 : Nat) : ℝ) ≤
      ∑ r ∈ Finset.Ico a (b + 1), (r : ℝ) ^ k := by
  have hk_pos : (0 : ℝ) < ((k + 1 : Nat) : ℝ) := by positivity
  rw [div_le_iff₀ hk_pos]
  -- By Bernoulli/binomial monotonicity, for every `m : Nat`, `(m + 1)^(k+1) - m^(k+1) ≤ (k + 1) * (m + 1)^k`!
  have hstep : ∀ m : Nat, ((m + 1 : Nat) : ℝ) ^ (k + 1) - (m : ℝ) ^ (k + 1) ≤
      ((k + 1 : Nat) : ℝ) * ((m + 1 : Nat) : ℝ) ^ k := by
    intro m
    have hgeom : ((m + 1 : Nat) : ℝ) ^ (k + 1) - (m : ℝ) ^ (k + 1) =
        (((m + 1 : Nat) : ℝ) - (m : ℝ)) *
          ∑ i ∈ Finset.range (k + 1), ((m + 1 : Nat) : ℝ) ^ i * (m : ℝ) ^ (k - i) := by
      have h := geom_sum₂_mul ((m + 1 : Nat) : ℝ) (m : ℝ) (k + 1)
      simp only [Nat.add_sub_cancel] at h
      rw [mul_comm] at h
      exact h.symm
    have hdiff1 : ((m + 1 : Nat) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
    rw [hgeom, hdiff1, one_mul]
    have hle : ∑ i ∈ Finset.range (k + 1), ((m + 1 : Nat) : ℝ) ^ i * (m : ℝ) ^ (k - i) ≤
        ∑ _i ∈ Finset.range (k + 1), ((m + 1 : Nat) : ℝ) ^ k := by
      apply Finset.sum_le_sum; intro i hi
      simp only [Finset.mem_range] at hi
      have hm_le : (m : ℝ) ≤ ((m + 1 : Nat) : ℝ) := by push_cast; linarith
      calc ((m + 1 : Nat) : ℝ) ^ i * (m : ℝ) ^ (k - i)
          ≤ ((m + 1 : Nat) : ℝ) ^ i * ((m + 1 : Nat) : ℝ) ^ (k - i) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le _) (by positivity)
        _ = ((m + 1 : Nat) : ℝ) ^ (i + (k - i)) := (pow_add _ _ _).symm
        _ = ((m + 1 : Nat) : ℝ) ^ k := by rw [Nat.add_sub_of_le (by omega)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    exact hle
  -- Telescope `m` over `Finset.Ico a b`!
  have htel : (b : ℝ) ^ (k + 1) - (a : ℝ) ^ (k + 1) =
      ∑ m ∈ Finset.Ico a b, (((m + 1 : Nat) : ℝ) ^ (k + 1) - (m : ℝ) ^ (k + 1)) := by
    have h1 := Finset.sum_Ico_consecutive (f := fun m => ((m + 1 : Nat) : ℝ) ^ (k + 1) - (m : ℝ) ^ (k + 1))
      (Nat.zero_le a) hab
    have hzero : ∀ n : Nat, ∑ m ∈ Finset.range n, (((m + 1 : Nat) : ℝ) ^ (k + 1) - (m : ℝ) ^ (k + 1)) =
        (n : ℝ) ^ (k + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn => rw [Finset.sum_range_succ, ihn]; ring
    have hIco0 : ∀ n : Nat, Finset.Ico 0 n = Finset.range n := fun n => by ext x; simp
    rw [hIco0 a, hIco0 b, hzero a, hzero b] at h1
    linarith
  rw [htel]
  have hsum1 : ∑ m ∈ Finset.Ico a b, (((m + 1 : Nat) : ℝ) ^ (k + 1) - (m : ℝ) ^ (k + 1)) ≤
      ∑ m ∈ Finset.Ico a b, ((k + 1 : Nat) : ℝ) * ((m + 1 : Nat) : ℝ) ^ k :=
    Finset.sum_le_sum (fun m _ => hstep m)
  rw [← Finset.mul_sum] at hsum1
  have hshift : ∑ m ∈ Finset.Ico a b, ((m + 1 : Nat) : ℝ) ^ k =
      ∑ r ∈ Finset.Ico (a + 1) (b + 1), (r : ℝ) ^ k := by
    apply Finset.sum_bij (fun m _ => m + 1)
    · intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
    · intro m1 _ m2 _ h; omega
    · intro r hr; simp only [Finset.mem_Ico] at hr; exact ⟨r - 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro _ _; rfl
  have hsub : ∑ r ∈ Finset.Ico (a + 1) (b + 1), (r : ℝ) ^ k ≤ ∑ r ∈ Finset.Ico a (b + 1), (r : ℝ) ^ k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr; simp only [Finset.mem_Ico] at hr ⊢; omega
    · intro r _ _; positivity
  calc ∑ m ∈ Finset.Ico a b, (((m + 1 : Nat) : ℝ) ^ (k + 1) - (m : ℝ) ^ (k + 1))
      ≤ ((k + 1 : Nat) : ℝ) * ∑ m ∈ Finset.Ico a b, ((m + 1 : Nat) : ℝ) ^ k := hsum1
    _ = ((k + 1 : Nat) : ℝ) * ∑ r ∈ Finset.Ico (a + 1) (b + 1), (r : ℝ) ^ k := by rw [hshift]
    _ ≤ ((k + 1 : Nat) : ℝ) * ∑ r ∈ Finset.Ico a (b + 1), (r : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hsub (le_of_lt hk_pos)
    _ = (∑ r ∈ Finset.Ico a (b + 1), (r : ℝ) ^ k) * ((k + 1 : Nat) : ℝ) := mul_comm _ _

/-- Helper 1 for growth phase: odd step `t` with `(t + r) % 2 = 1`, `1 ≤ r < t`, `t + 1 < R`. -/
private lemma stagCDF_odd_step_lb {R t r : Nat} (hr1 : 1 ≤ r) (hr_lt_t : r < t) (ht_ltR : t + 1 < R)
    (hodd : (t + r) % 2 = 1) :
    2 * (r : ℝ) * Real.sqrt (r : ℝ) / ((t : ℝ) + 2) ^ 2 *
        (1 - (r : ℝ) / (2 * (t : ℝ)) - (r : ℝ) ^ 2 / (2 * (t : ℝ) ^ 2)) ≤ stagCDF_psi R t r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have ht2_pos : (0 : ℝ) < (t : ℝ) + 2 := by linarith
  have hr_le_t : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : r ≤ t)
  have hrm1 : r - 1 + 1 = r := by omega
  have hrm1R : ((r - 1 : Nat) : ℝ) + 1 = (r : ℝ) := by rw [Nat.cast_sub hr1, Nat.cast_one]; ring
  unfold stagCDF_psi; rw [if_neg (by omega : r ≠ 0)]
  have hFt : stagCDF_F R t r = (((r : ℝ) + 1) / ((t : ℝ) + 1)) ^ 4 := by
    rw [stagCDF_F_eval_odd R t r hodd]
    have hm : min (t + 1) R = t + 1 := Nat.min_eq_left (by omega)
    rw [hm, if_neg (by omega)]; push_cast; rfl
  have hFtm : stagCDF_F R t (r - 1) = ((r : ℝ) / (t : ℝ)) ^ 4 := by
    rw [stagCDF_F_eval_even R t (r - 1) (by omega) (by omega), hrm1, hrm1R]
    have hm : min t R = t := Nat.min_eq_left (by omega)
    rw [hm, if_neg (by omega)]
  rw [hFt, hFtm]
  have hdiff_ge : (2 * (r : ℝ) * Real.sqrt (r : ℝ) / ((t : ℝ) + 2) ^ 2) ^ 2 * (1 - (r : ℝ) / (t : ℝ)) ≤
      (((r : ℝ) + 1) / ((t : ℝ) + 1)) ^ 4 - ((r : ℝ) / (t : ℝ)) ^ 4 := by
    have hab : (r : ℝ) / (t : ℝ) ≤ ((r : ℝ) + 1) / ((t : ℝ) + 1) := by
      rw [div_le_div_iff₀ ht_pos ht1_pos]; linarith
    have hp4 := pow4_sub_ge (by positivity : 0 ≤ (r : ℝ) / (t : ℝ)) hab
    have hba : ((r : ℝ) + 1) / ((t : ℝ) + 1) - (r : ℝ) / (t : ℝ) = ((t : ℝ) - (r : ℝ)) / ((t : ℝ) * ((t : ℝ) + 1)) := by
      field_simp [ne_of_gt ht_pos, ne_of_gt ht1_pos]; ring
    have hsq : (2 * (r : ℝ) * Real.sqrt (r : ℝ) / ((t : ℝ) + 2) ^ 2) ^ 2 * (1 - (r : ℝ) / (t : ℝ)) =
        4 * (r : ℝ) ^ 3 * ((t : ℝ) - (r : ℝ)) / ((t : ℝ) * ((t : ℝ) + 2) ^ 4) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hr_pos)]
      have h1mt : 1 - (r : ℝ) / (t : ℝ) = ((t : ℝ) - (r : ℝ)) / (t : ℝ) := by field_simp [ne_of_gt ht_pos]
      rw [h1mt, div_mul_div_comm]; ring
    have hrhs4 : 4 * ((r : ℝ) / (t : ℝ)) ^ 3 * (((r : ℝ) + 1) / ((t : ℝ) + 1) - (r : ℝ) / (t : ℝ)) =
        4 * (r : ℝ) ^ 3 * ((t : ℝ) - (r : ℝ)) / ((t : ℝ) ^ 4 * ((t : ℝ) + 1)) := by
      rw [hba, div_pow]
      have h1 : 4 * ((r : ℝ) ^ 3 / (t : ℝ) ^ 3) = (4 * (r : ℝ) ^ 3) / (t : ℝ) ^ 3 := by ring
      rw [h1, div_mul_div_comm]; congr 1; ring
    rw [hsq]; refine le_trans ?_ hp4; rw [hrhs4]
    have hnum_nn : 0 ≤ 4 * (r : ℝ) ^ 3 * ((t : ℝ) - (r : ℝ)) := mul_nonneg (by positivity) (by linarith)
    have hden_le : (t : ℝ) ^ 4 * ((t : ℝ) + 1) ≤ (t : ℝ) * ((t : ℝ) + 2) ^ 4 := by
      have h1 : (t : ℝ) ^ 3 ≤ ((t : ℝ) + 2) ^ 3 := pow_le_pow_left₀ (le_of_lt ht_pos) (by linarith) 3
      have h2 : (t : ℝ) + 1 ≤ (t : ℝ) + 2 := by linarith
      have h3 : (t : ℝ) ^ 3 * ((t : ℝ) + 1) ≤ ((t : ℝ) + 2) ^ 3 * ((t : ℝ) + 2) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt ht_pos)
      linarith [show (t : ℝ) * ((t : ℝ) ^ 3 * ((t : ℝ) + 1)) = (t : ℝ) ^ 4 * ((t : ℝ) + 1) by ring,
                show (t : ℝ) * (((t : ℝ) + 2) ^ 3 * ((t : ℝ) + 2)) = (t : ℝ) * ((t : ℝ) + 2) ^ 4 by ring]
    exact div_le_div_of_nonneg_left hnum_nn (by positivity) hden_le
  have hsq_le : 2 * (r : ℝ) * Real.sqrt (r : ℝ) / ((t : ℝ) + 2) ^ 2 * Real.sqrt (1 - (r : ℝ) / (t : ℝ)) ≤
      Real.sqrt ((((r : ℝ) + 1) / ((t : ℝ) + 1)) ^ 4 - ((r : ℝ) / (t : ℝ)) ^ 4) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (r : ℝ) * Real.sqrt (r : ℝ) / ((t : ℝ) + 2) ^ 2),
        ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hdiff_ge
  have hrt_le1 : (r : ℝ) / (t : ℝ) ≤ 1 := (div_le_one ht_pos).mpr hr_le_t
  have hpoly := sqrt_one_sub_ge (by positivity : 0 ≤ (r : ℝ) / (t : ℝ)) hrt_le1
  have hpoly' : 1 - (r : ℝ) / (2 * (t : ℝ)) - (r : ℝ) ^ 2 / (2 * (t : ℝ) ^ 2) ≤ Real.sqrt (1 - (r : ℝ) / (t : ℝ)) := by
    have heq : 1 - (r : ℝ) / (t : ℝ) / 2 - ((r : ℝ) / (t : ℝ)) ^ 2 / 2 =
        1 - (r : ℝ) / (2 * (t : ℝ)) - (r : ℝ) ^ 2 / (2 * (t : ℝ) ^ 2) := by
      rw [div_pow, div_div, div_div]; ring
    linarith
  exact le_trans (mul_le_mul_of_nonneg_left hpoly' (by positivity)) hsq_le

/-- Helper 2 for growth phase: even step `t + 1` with `(t + 1 + r) % 2 = 0`, `1 ≤ r < t`, `t + 1 < R`. -/
private lemma stagCDF_even_step_lb {R t r : Nat} (hr1 : 1 ≤ r) (hr_lt_t : r < t) (ht_ltR : t + 1 < R)
    (heven : (t + 1 + r) % 2 = 0) :
    2 * (r : ℝ) * Real.sqrt (r : ℝ) / ((t : ℝ) + 2) ^ 2 *
        (1 + (r : ℝ) / (2 * ((t : ℝ) + 2)) - (r : ℝ) ^ 2 / (8 * ((t : ℝ) + 2) ^ 2)) ≤ stagCDF_psi R (t + 1) r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have ht2_pos : (0 : ℝ) < (t : ℝ) + 2 := by linarith
  have hr_le_t : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : r ≤ t)
  have hrm1 : r - 1 + 1 = r := by omega
  have hrm1R : ((r - 1 : Nat) : ℝ) + 1 = (r : ℝ) := by rw [Nat.cast_sub hr1, Nat.cast_one]; ring
  unfold stagCDF_psi; rw [if_neg (by omega : r ≠ 0)]
  have hFt : stagCDF_F R (t + 1) r = (((r : ℝ) + 1) / ((t : ℝ) + 1)) ^ 4 := by
    rw [stagCDF_F_eval_even R (t + 1) r (by omega) heven]
    have hm : min (t + 1) R = t + 1 := Nat.min_eq_left (by omega)
    rw [hm, if_neg (by omega)]; push_cast; rfl
  have hFtm : stagCDF_F R (t + 1) (r - 1) = ((r : ℝ) / ((t : ℝ) + 2)) ^ 4 := by
    rw [stagCDF_F_eval_odd R (t + 1) (r - 1) (by omega), hrm1, hrm1R]
    have hm : min (t + 1 + 1) R = t + 2 := Nat.min_eq_left (by omega)
    rw [hm, if_neg (by omega)]; push_cast; rfl
  rw [hFt, hFtm]
  have hdiff_ge : (2 * (r : ℝ) * Real.sqrt (r : ℝ) / ((t : ℝ) + 2) ^ 2) ^ 2 * (1 + (r : ℝ) / ((t : ℝ) + 2)) ≤
      (((r : ℝ) + 1) / ((t : ℝ) + 1)) ^ 4 - ((r : ℝ) / ((t : ℝ) + 2)) ^ 4 := by
    have hab : (r : ℝ) / ((t : ℝ) + 2) ≤ ((r : ℝ) + 1) / ((t : ℝ) + 1) := by
      rw [div_le_div_iff₀ ht2_pos ht1_pos]; nlinarith
    have hp4 := pow4_sub_ge (by positivity : 0 ≤ (r : ℝ) / ((t : ℝ) + 2)) hab
    have hba : ((r : ℝ) + 1) / ((t : ℝ) + 1) - (r : ℝ) / ((t : ℝ) + 2) =
        ((t : ℝ) + 2 + (r : ℝ)) / (((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
      field_simp [ne_of_gt ht1_pos, ne_of_gt ht2_pos]; ring
    have hsq : (2 * (r : ℝ) * Real.sqrt (r : ℝ) / ((t : ℝ) + 2) ^ 2) ^ 2 * (1 + (r : ℝ) / ((t : ℝ) + 2)) =
        4 * (r : ℝ) ^ 3 * ((t : ℝ) + 2 + (r : ℝ)) / ((t : ℝ) + 2) ^ 5 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hr_pos)]
      have h1pt : 1 + (r : ℝ) / ((t : ℝ) + 2) = ((t : ℝ) + 2 + (r : ℝ)) / ((t : ℝ) + 2) := by
        field_simp [ne_of_gt ht2_pos]
      rw [h1pt, div_mul_div_comm]; ring
    have hrhs4 : 4 * ((r : ℝ) / ((t : ℝ) + 2)) ^ 3 * (((r : ℝ) + 1) / ((t : ℝ) + 1) - (r : ℝ) / ((t : ℝ) + 2)) =
        4 * (r : ℝ) ^ 3 * ((t : ℝ) + 2 + (r : ℝ)) / (((t : ℝ) + 2) ^ 4 * ((t : ℝ) + 1)) := by
      rw [hba, div_pow]
      have h1 : 4 * ((r : ℝ) ^ 3 / ((t : ℝ) + 2) ^ 3) = (4 * (r : ℝ) ^ 3) / ((t : ℝ) + 2) ^ 3 := by ring
      rw [h1, div_mul_div_comm]; congr 1; ring
    rw [hsq]; refine le_trans ?_ hp4; rw [hrhs4]
    have hden_le : ((t : ℝ) + 2) ^ 4 * ((t : ℝ) + 1) ≤ ((t : ℝ) + 2) ^ 5 := by
      have : ((t : ℝ) + 2) ^ 5 - ((t : ℝ) + 2) ^ 4 * ((t : ℝ) + 1) = ((t : ℝ) + 2) ^ 4 := by ring
      linarith [show (0 : ℝ) ≤ ((t : ℝ) + 2) ^ 4 by positivity]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  have hsq_le : 2 * (r : ℝ) * Real.sqrt (r : ℝ) / ((t : ℝ) + 2) ^ 2 * Real.sqrt (1 + (r : ℝ) / ((t : ℝ) + 2)) ≤
      Real.sqrt ((((r : ℝ) + 1) / ((t : ℝ) + 1)) ^ 4 - ((r : ℝ) / ((t : ℝ) + 2)) ^ 4) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (r : ℝ) * Real.sqrt (r : ℝ) / ((t : ℝ) + 2) ^ 2),
        ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hdiff_ge
  have hrt_le1 : (r : ℝ) / ((t : ℝ) + 2) ≤ 1 := (div_le_one ht2_pos).mpr (by linarith)
  have hpoly := sqrt_one_add_ge (by positivity : 0 ≤ (r : ℝ) / ((t : ℝ) + 2)) hrt_le1
  have hpoly' : 1 + (r : ℝ) / (2 * ((t : ℝ) + 2)) - (r : ℝ) ^ 2 / (8 * ((t : ℝ) + 2) ^ 2) ≤
      Real.sqrt (1 + (r : ℝ) / ((t : ℝ) + 2)) := by
    have heq : 1 + (r : ℝ) / ((t : ℝ) + 2) / 2 - ((r : ℝ) / ((t : ℝ) + 2)) ^ 2 / 8 =
        1 + (r : ℝ) / (2 * ((t : ℝ) + 2)) - (r : ℝ) ^ 2 / (8 * ((t : ℝ) + 2) ^ 2) := by
      rw [div_pow, div_div, div_div]; ring
    linarith
  exact le_trans (mul_le_mul_of_nonneg_left hpoly' (by positivity)) hsq_le

/-- Helper 3 for growth phase: combined telescoping bound on one consecutive pair `(t, t + 1)`
    with `(t + r) % 2 = 1`, `1 ≤ r < t`, `t + 1 < R`. -/
private lemma stagCDF_pair_step_lb {R t r : Nat} (hr1 : 1 ≤ r) (hr_lt_t : r < t) (ht_ltR : t + 1 < R)
    (hodd : (t + r) % 2 = 1) :
    2 * (r : ℝ) * Real.sqrt (r : ℝ) *
        ((1 / ((t : ℝ) + 2) - 1 / ((t : ℝ) + 4)) -
         (5 / 48) * (r : ℝ) ^ 2 * (1 / (t : ℝ) ^ 3 - 1 / ((t : ℝ) + 2) ^ 3) -
         (1 / 4) * (1 / ((t : ℝ) + 1) ^ 2 - 1 / ((t : ℝ) + 3) ^ 2)) ≤
      stagCDF_psi R t r + stagCDF_psi R (t + 1) r := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have ht2_pos : (0 : ℝ) < (t : ℝ) + 2 := by linarith
  have ht3_pos : (0 : ℝ) < (t : ℝ) + 3 := by linarith
  have ht4_pos : (0 : ℝ) < (t : ℝ) + 4 := by linarith
  have hr_le_t : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : r ≤ t)
  have hodd_step := stagCDF_odd_step_lb (R := R) (t := t) (r := r) hr1 hr_lt_t ht_ltR hodd
  have hevn_step := stagCDF_even_step_lb (R := R) (t := t) (r := r) hr1 hr_lt_t ht_ltR (by omega)
  have hsum_comb : 2 * (r : ℝ) * Real.sqrt (r : ℝ) *
      (2 / ((t : ℝ) + 2) ^ 2 - (5 / 8) * (r : ℝ) ^ 2 / ((t : ℝ) ^ 2 * ((t : ℝ) + 2) ^ 2) - 1 / ((t : ℝ) + 2) ^ 3) ≤
      stagCDF_psi R t r + stagCDF_psi R (t + 1) r := by
    have hmid_le : 2 / ((t : ℝ) + 2) ^ 2 - (5 / 8) * (r : ℝ) ^ 2 / ((t : ℝ) ^ 2 * ((t : ℝ) + 2) ^ 2) - 1 / ((t : ℝ) + 2) ^ 3 ≤
        (1 - (r : ℝ) / (2 * (t : ℝ)) - (r : ℝ) ^ 2 / (2 * (t : ℝ) ^ 2)) / ((t : ℝ) + 2) ^ 2 +
        (1 + (r : ℝ) / (2 * ((t : ℝ) + 2)) - (r : ℝ) ^ 2 / (8 * ((t : ℝ) + 2) ^ 2)) / ((t : ℝ) + 2) ^ 2 := by
      have h1 : (r : ℝ) / (2 * (t : ℝ)) - (r : ℝ) / (2 * ((t : ℝ) + 2)) ≤ 1 / ((t : ℝ) + 2) := by
        have heq : (r : ℝ) / (2 * (t : ℝ)) - (r : ℝ) / (2 * ((t : ℝ) + 2)) = (r : ℝ) / ((t : ℝ) * ((t : ℝ) + 2)) := by
          field_simp [ne_of_gt ht_pos, ne_of_gt ht2_pos]; ring
        rw [heq, div_le_div_iff₀ (mul_pos ht_pos ht2_pos) ht2_pos]; nlinarith only [hr_le_t, ht2_pos]
      have h2 : (r : ℝ) ^ 2 / (8 * ((t : ℝ) + 2) ^ 2) ≤ (r : ℝ) ^ 2 / (8 * (t : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith only [ht_pos])
      have h3 : (1 / ((t : ℝ) + 2)) / ((t : ℝ) + 2) ^ 2 = 1 / ((t : ℝ) + 2) ^ 3 := by
        rw [div_div]; congr 1; ring
      have h4 : (5 / 8) * (r : ℝ) ^ 2 / ((t : ℝ) ^ 2 * ((t : ℝ) + 2) ^ 2) =
          ((r : ℝ) ^ 2 / (2 * (t : ℝ) ^ 2) + (r : ℝ) ^ 2 / (8 * (t : ℝ) ^ 2)) / ((t : ℝ) + 2) ^ 2 := by
        field_simp [ne_of_gt ht_pos, ne_of_gt ht2_pos]; ring
      rw [h4, ← h3, ← sub_div, ← sub_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [h1, h2]) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hmid_le (by positivity : 0 ≤ 2 * (r : ℝ) * Real.sqrt (r : ℝ))
    have hl1 : 2 * (r : ℝ) * Real.sqrt (r : ℝ) *
        ((1 - (r : ℝ) / (2 * (t : ℝ)) - (r : ℝ) ^ 2 / (2 * (t : ℝ) ^ 2)) / ((t : ℝ) + 2) ^ 2 +
         (1 + (r : ℝ) / (2 * ((t : ℝ) + 2)) - (r : ℝ) ^ 2 / (8 * ((t : ℝ) + 2) ^ 2)) / ((t : ℝ) + 2) ^ 2) =
        2 * (r : ℝ) * Real.sqrt (r : ℝ) / ((t : ℝ) + 2) ^ 2 * (1 - (r : ℝ) / (2 * (t : ℝ)) - (r : ℝ) ^ 2 / (2 * (t : ℝ) ^ 2)) +
        2 * (r : ℝ) * Real.sqrt (r : ℝ) / ((t : ℝ) + 2) ^ 2 * (1 + (r : ℝ) / (2 * ((t : ℝ) + 2)) - (r : ℝ) ^ 2 / (8 * ((t : ℝ) + 2) ^ 2)) := by
      ring
    linarith only [hmul, hl1, hodd_step, hevn_step]
  have htel1 : 1 / ((t : ℝ) + 2) - 1 / ((t : ℝ) + 4) ≤ 2 / ((t : ℝ) + 2) ^ 2 := by
    have heq : 1 / ((t : ℝ) + 2) - 1 / ((t : ℝ) + 4) = 2 / (((t : ℝ) + 2) * ((t : ℝ) + 4)) := by
      field_simp [ne_of_gt ht2_pos, ne_of_gt ht4_pos]; ring
    rw [heq]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [ht2_pos])
  have htel2 : 1 / ((t : ℝ) ^ 2 * ((t : ℝ) + 2) ^ 2) ≤ (1 / 6) * (1 / (t : ℝ) ^ 3 - 1 / ((t : ℝ) + 2) ^ 3) := by
    have heq : (1 / 6) * (1 / (t : ℝ) ^ 3 - 1 / ((t : ℝ) + 2) ^ 3) - 1 / ((t : ℝ) ^ 2 * ((t : ℝ) + 2) ^ 2) =
        (4 / 3) / ((t : ℝ) ^ 3 * ((t : ℝ) + 2) ^ 3) := by
      field_simp [ne_of_gt ht_pos, ne_of_gt ht2_pos]; ring
    have hnn : (0 : ℝ) ≤ (4 / 3) / ((t : ℝ) ^ 3 * ((t : ℝ) + 2) ^ 3) := by positivity
    linarith only [heq, hnn]
  have htel3 : 1 / ((t : ℝ) + 2) ^ 3 ≤ (1 / 4) * (1 / ((t : ℝ) + 1) ^ 2 - 1 / ((t : ℝ) + 3) ^ 2) := by
    have heq : (1 / 4) * (1 / ((t : ℝ) + 1) ^ 2 - 1 / ((t : ℝ) + 3) ^ 2) - 1 / ((t : ℝ) + 2) ^ 3 =
        (2 * ((t : ℝ) + 2) ^ 2 - 1) / (((t : ℝ) + 1) ^ 2 * ((t : ℝ) + 3) ^ 2 * ((t : ℝ) + 2) ^ 3) := by
      field_simp [ne_of_gt ht1_pos, ne_of_gt ht2_pos, ne_of_gt ht3_pos]; ring
    have hnum : 0 ≤ 2 * ((t : ℝ) + 2) ^ 2 - 1 := by nlinarith only [ht_pos]
    have hnn := div_nonneg hnum (by positivity : 0 ≤ ((t : ℝ) + 1) ^ 2 * ((t : ℝ) + 3) ^ 2 * ((t : ℝ) + 2) ^ 3)
    linarith only [heq, hnn]
  have hbr : (1 / ((t : ℝ) + 2) - 1 / ((t : ℝ) + 4)) -
      (5 / 48) * (r : ℝ) ^ 2 * (1 / (t : ℝ) ^ 3 - 1 / ((t : ℝ) + 2) ^ 3) -
      (1 / 4) * (1 / ((t : ℝ) + 1) ^ 2 - 1 / ((t : ℝ) + 3) ^ 2) ≤
      2 / ((t : ℝ) + 2) ^ 2 - (5 / 8) * (r : ℝ) ^ 2 / ((t : ℝ) ^ 2 * ((t : ℝ) + 2) ^ 2) - 1 / ((t : ℝ) + 2) ^ 3 := by
    have h2' := mul_le_mul_of_nonneg_left htel2 (by positivity : 0 ≤ (5 / 8 : ℝ) * (r : ℝ) ^ 2)
    have h2a : (5 / 8 : ℝ) * (r : ℝ) ^ 2 * (1 / ((t : ℝ) ^ 2 * ((t : ℝ) + 2) ^ 2)) =
        (5 / 8) * (r : ℝ) ^ 2 / ((t : ℝ) ^ 2 * ((t : ℝ) + 2) ^ 2) := by ring
    have h2b : (5 / 8 : ℝ) * (r : ℝ) ^ 2 * ((1 / 6) * (1 / (t : ℝ) ^ 3 - 1 / ((t : ℝ) + 2) ^ 3)) =
        (5 / 48) * (r : ℝ) ^ 2 * (1 / (t : ℝ) ^ 3 - 1 / ((t : ℝ) + 2) ^ 3) := by ring
    linarith only [htel1, htel3, h2', h2a, h2b]
  exact le_trans (mul_le_mul_of_nonneg_left hbr (by positivity : 0 ≤ 2 * (r : ℝ) * Real.sqrt (r : ℝ))) hsum_comb

/-- Per-level telescoping lower bound on `∑_{t=r}^{2*R - 2} stagCDF_psi R t r` for `1 ≤ r ≤ R - 2`:
    `2 * √r * (43/48 + (5/48) * (r / R)^3 - 13 / (4 * r) - 1 / R) ≤ ∑ t ∈ Ico r (2 * R - 1), stagCDF_psi R t r`. -/
private lemma stagCDF_level_sum_ge {R r : Nat} (hR : 4 ≤ R) (hr1 : 1 ≤ r) (hr2 : r + 2 ≤ R) :
    2 * Real.sqrt (r : ℝ) *
        (43 / 48 + (5 / 48) * ((r : ℝ) / (R : ℝ)) ^ 3 - 13 / (4 * (r : ℝ)) - 1 / (R : ℝ)) ≤
      ∑ t ∈ Finset.Ico r (2 * R - 1), stagCDF_psi R t r := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsr_nn : 0 ≤ Real.sqrt (r : ℝ) := Real.sqrt_nonneg _
  have hpsi_nn : ∀ t, 0 ≤ stagCDF_psi R t r := fun t => Real.sqrt_nonneg _
  have hrm1R : ((r - 1 : Nat) : ℝ) + 1 = (r : ℝ) := by rw [Nat.cast_sub hr1, Nat.cast_one]; ring
  -- Split `Ico r (2 * R - 1)` into growth (`Ico r R`) + static (`Ico R (2 * R - 1)`):
  have hsplit : ∑ t ∈ Finset.Ico r (2 * R - 1), stagCDF_psi R t r =
      (∑ t ∈ Finset.Ico r R, stagCDF_psi R t r) + (∑ t ∈ Finset.Ico R (2 * R - 1), stagCDF_psi R t r) := by
    rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)]
  rw [hsplit]
  -- 1. Static phase (`t ∈ Ico R (2 * R - 1)`, `R - 1` steps): each `stagCDF_psi R t r ≥ 2 * r^(3/2) / R^2`!
  have hstatic_pt : ∀ t ∈ Finset.Ico R (2 * R - 1),
      2 * (r : ℝ) * Real.sqrt (r : ℝ) / (R : ℝ) ^ 2 ≤ stagCDF_psi R t r := by
    intro t ht; simp only [Finset.mem_Ico] at ht
    unfold stagCDF_psi; rw [if_neg (by omega : r ≠ 0)]
    have hFt : stagCDF_F R t r = ((r + 1 : ℝ) / (R : ℝ)) ^ 4 := by
      rcases Nat.mod_two_eq_zero_or_one (t + r) with hev | hodd
      · rw [stagCDF_F_eval_even R t r (by omega) hev]
        have hm : min t R = R := Nat.min_eq_right (by omega)
        rw [hm, if_neg (by omega)]
      · rw [stagCDF_F_eval_odd R t r hodd]
        have hm : min (t + 1) R = R := Nat.min_eq_right (by omega)
        rw [hm, if_neg (by omega)]
    have hFtm : stagCDF_F R t (r - 1) = ((r : ℝ) / (R : ℝ)) ^ 4 := by
      have hrm1 : r - 1 + 1 = r := by omega
      rcases Nat.mod_two_eq_zero_or_one (t + (r - 1)) with hev | hodd
      · rw [stagCDF_F_eval_even R t (r - 1) (by omega) hev, hrm1, hrm1R]
        have hm : min t R = R := Nat.min_eq_right (by omega)
        rw [hm, if_neg (by omega)]
      · rw [stagCDF_F_eval_odd R t (r - 1) hodd, hrm1, hrm1R]
        have hm : min (t + 1) R = R := Nat.min_eq_right (by omega)
        rw [hm, if_neg (by omega)]
    rw [hFt, hFtm]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (r : ℝ) * Real.sqrt (r : ℝ) / (R : ℝ) ^ 2)]
    apply Real.sqrt_le_sqrt
    have hsq : (2 * (r : ℝ) * Real.sqrt (r : ℝ) / (R : ℝ) ^ 2) ^ 2 = 4 * (r : ℝ) ^ 3 / (R : ℝ) ^ 4 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hr_pos)]; ring
    rw [hsq, div_pow, div_pow, ← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hid : ((r : ℝ) + 1) ^ 4 - (r : ℝ) ^ 4 - 4 * (r : ℝ) ^ 3 = 6 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 1 := by ring
    nlinarith
  have hstatic : 2 * (r : ℝ) * Real.sqrt (r : ℝ) * (((R : ℝ) - 1) / (R : ℝ) ^ 2) ≤
      ∑ t ∈ Finset.Ico R (2 * R - 1), stagCDF_psi R t r := by
    have hsum := Finset.sum_le_sum hstatic_pt
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    have hcard : ((2 * R - 1 - R : Nat) : ℝ) = (R : ℝ) - 1 := by
      have : 2 * R - 1 - R = R - 1 := by omega
      rw [this, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcard] at hsum
    linarith [show ((R : ℝ) - 1) * (2 * (r : ℝ) * Real.sqrt (r : ℝ) / (R : ℝ) ^ 2) =
      2 * (r : ℝ) * Real.sqrt (r : ℝ) * (((R : ℝ) - 1) / (R : ℝ) ^ 2) by ring]
  -- 2. Growth phase: pair consecutive steps `(r + 1 + 2*j, r + 2 + 2*j)` for `j ∈ range K` where `K = (R - 1 - r) / 2`!
  set K : Nat := (R - 1 - r) / 2
  have hpair_sub : ∑ j ∈ Finset.range K,
      (stagCDF_psi R (r + 1 + 2 * j) r + stagCDF_psi R (r + 2 + 2 * j) r) ≤
      ∑ t ∈ Finset.Ico r R, stagCDF_psi R t r := by
    have hpair_eq : ∀ n : Nat, ∑ j ∈ Finset.range n,
        (stagCDF_psi R (r + 1 + 2 * j) r + stagCDF_psi R (r + 2 + 2 * j) r) =
        ∑ t ∈ Finset.Ico (r + 1) (r + 1 + 2 * n), stagCDF_psi R t r := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn]
        have h1 : r + 1 + 2 * (n + 1) = (r + 1 + 2 * n + 1) + 1 := by omega
        have h2 : r + 1 + 2 * n + 1 = r + 2 + 2 * n := by omega
        rw [h1, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), h2]; ring
    rw [hpair_eq K]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht; simp only [Finset.mem_Ico] at ht ⊢; omega
    · intro t _ _; exact hpsi_nn t
  -- Bound each pair `(t_j, t_j + 1)` via `stagCDF_pair_step_lb`!
  have hpair_pt : ∀ j ∈ Finset.range K,
      2 * (r : ℝ) * Real.sqrt (r : ℝ) *
        ((1 / ((r + 1 + 2 * j : Nat) + 2 : ℝ) - 1 / ((r + 1 + 2 * j : Nat) + 4 : ℝ)) -
         (5 / 48) * (r : ℝ) ^ 2 * (1 / ((r + 1 + 2 * j : Nat) : ℝ) ^ 3 - 1 / (((r + 1 + 2 * j : Nat) : ℝ) + 2) ^ 3) -
         (1 / 4) * (1 / (((r + 1 + 2 * j : Nat) : ℝ) + 1) ^ 2 - 1 / (((r + 1 + 2 * j : Nat) : ℝ) + 3) ^ 2)) ≤
      stagCDF_psi R (r + 1 + 2 * j) r + stagCDF_psi R (r + 2 + 2 * j) r := by
    intro j hj; simp only [Finset.mem_range] at hj
    have hidx : r + 2 + 2 * j = (r + 1 + 2 * j) + 1 := by omega
    rw [hidx]
    exact stagCDF_pair_step_lb (R := R) (t := r + 1 + 2 * j) (r := r) hr1 (by omega) (by omega) (by omega)
  -- Telescope all 3 sums over `j ∈ Finset.range K`!
  have htel_sum : ∀ f : Nat → ℝ,
      ∑ j ∈ Finset.range K, (f j - f (j + 1)) = f 0 - f K := by
    intro f
    induction K with
    | zero => simp
    | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
  have hS1 : ∑ j ∈ Finset.range K, (1 / ((r + 1 + 2 * j : Nat) + 2 : ℝ) - 1 / ((r + 1 + 2 * j : Nat) + 4 : ℝ)) =
      1 / ((r : ℝ) + 3) - 1 / ((r : ℝ) + 3 + 2 * (K : ℝ)) := by
    have h := htel_sum (fun j => 1 / ((r : ℝ) + 3 + 2 * (j : ℝ)))
    have hcongr : ∑ j ∈ Finset.range K, (1 / ((r + 1 + 2 * j : Nat) + 2 : ℝ) - 1 / ((r + 1 + 2 * j : Nat) + 4 : ℝ)) =
        ∑ j ∈ Finset.range K, (1 / ((r : ℝ) + 3 + 2 * (j : ℝ)) - 1 / ((r : ℝ) + 3 + 2 * ((j + 1 : Nat) : ℝ))) := by
      apply Finset.sum_congr rfl; intro j _; push_cast; ring_nf
    rw [hcongr, h]; simp
  have hS2 : ∑ j ∈ Finset.range K, (1 / ((r + 1 + 2 * j : Nat) : ℝ) ^ 3 - 1 / (((r + 1 + 2 * j : Nat) : ℝ) + 2) ^ 3) =
      1 / ((r : ℝ) + 1) ^ 3 - 1 / ((r : ℝ) + 1 + 2 * (K : ℝ)) ^ 3 := by
    have h := htel_sum (fun j => 1 / ((r : ℝ) + 1 + 2 * (j : ℝ)) ^ 3)
    have hcongr : ∑ j ∈ Finset.range K, (1 / ((r + 1 + 2 * j : Nat) : ℝ) ^ 3 - 1 / (((r + 1 + 2 * j : Nat) : ℝ) + 2) ^ 3) =
        ∑ j ∈ Finset.range K, (1 / ((r : ℝ) + 1 + 2 * (j : ℝ)) ^ 3 - 1 / ((r : ℝ) + 1 + 2 * ((j + 1 : Nat) : ℝ)) ^ 3) := by
      apply Finset.sum_congr rfl; intro j _; push_cast; ring_nf
    rw [hcongr, h]; simp
  have hS3 : ∑ j ∈ Finset.range K, (1 / (((r + 1 + 2 * j : Nat) : ℝ) + 1) ^ 2 - 1 / (((r + 1 + 2 * j : Nat) : ℝ) + 3) ^ 2) =
      1 / ((r : ℝ) + 2) ^ 2 - 1 / ((r : ℝ) + 2 + 2 * (K : ℝ)) ^ 2 := by
    have h := htel_sum (fun j => 1 / ((r : ℝ) + 2 + 2 * (j : ℝ)) ^ 2)
    have hcongr : ∑ j ∈ Finset.range K, (1 / (((r + 1 + 2 * j : Nat) : ℝ) + 1) ^ 2 - 1 / (((r + 1 + 2 * j : Nat) : ℝ) + 3) ^ 2) =
        ∑ j ∈ Finset.range K, (1 / ((r : ℝ) + 2 + 2 * (j : ℝ)) ^ 2 - 1 / ((r : ℝ) + 2 + 2 * ((j + 1 : Nat) : ℝ)) ^ 2) := by
      apply Finset.sum_congr rfl; intro j _; push_cast; ring_nf
    rw [hcongr, h]; simp
  have hgrowth_sum := Finset.sum_le_sum hpair_pt
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hS1, hS2, hS3] at hgrowth_sum
  have hgrowth : 2 * (r : ℝ) * Real.sqrt (r : ℝ) *
      ((1 / ((r : ℝ) + 3) - 1 / ((r : ℝ) + 3 + 2 * (K : ℝ))) -
       (5 / 48) * (r : ℝ) ^ 2 * (1 / ((r : ℝ) + 1) ^ 3 - 1 / ((r : ℝ) + 1 + 2 * (K : ℝ)) ^ 3) -
       (1 / 4) * (1 / ((r : ℝ) + 2) ^ 2 - 1 / ((r : ℝ) + 2 + 2 * (K : ℝ)) ^ 2)) ≤
      ∑ t ∈ Finset.Ico r R, stagCDF_psi R t r :=
    le_trans hgrowth_sum hpair_sub
  -- Simplify endpoints using `R ≤ r + 3 + 2 * K` and `r + 1 + 2 * K ≤ R`!
  have hK_lo : (R : ℝ) ≤ (r : ℝ) + 3 + 2 * (K : ℝ) := by exact_mod_cast (by omega : R ≤ r + 3 + 2 * K)
  have hK_hi : (r : ℝ) + 1 + 2 * (K : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : r + 1 + 2 * K ≤ R)
  have hb1 : 1 / ((r : ℝ) + 3 + 2 * (K : ℝ)) ≤ 1 / (R : ℝ) := one_div_le_one_div_of_le hR_pos hK_lo
  have hb2a : 1 / ((r : ℝ) + 1) ^ 3 ≤ 1 / (r : ℝ) ^ 3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (le_of_lt hr_pos) (by linarith) 3)
  have hb2b : 1 / (R : ℝ) ^ 3 ≤ 1 / ((r : ℝ) + 1 + 2 * (K : ℝ)) ^ 3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hK_hi 3)
  have hb3 : 1 / ((r : ℝ) + 2) ^ 2 - 1 / ((r : ℝ) + 2 + 2 * (K : ℝ)) ^ 2 ≤ 1 / (r : ℝ) ^ 2 := by
    have h1 : 1 / ((r : ℝ) + 2) ^ 2 ≤ 1 / (r : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith only [hr_pos])
    have h2 : 0 ≤ 1 / ((r : ℝ) + 2 + 2 * (K : ℝ)) ^ 2 := by positivity
    linarith only [h1, h2]
  have hcomb : 2 * Real.sqrt (r : ℝ) *
        (43 / 48 + (5 / 48) * ((r : ℝ) / (R : ℝ)) ^ 3 - 13 / (4 * (r : ℝ)) - 1 / (R : ℝ)) ≤
      2 * (r : ℝ) * Real.sqrt (r : ℝ) *
        ((1 / ((r : ℝ) + 3) - 1 / ((r : ℝ) + 3 + 2 * (K : ℝ))) -
         (5 / 48) * (r : ℝ) ^ 2 * (1 / ((r : ℝ) + 1) ^ 3 - 1 / ((r : ℝ) + 1 + 2 * (K : ℝ)) ^ 3) -
         (1 / 4) * (1 / ((r : ℝ) + 2) ^ 2 - 1 / ((r : ℝ) + 2 + 2 * (K : ℝ)) ^ 2)) +
      2 * (r : ℝ) * Real.sqrt (r : ℝ) * (((R : ℝ) - 1) / (R : ℝ) ^ 2) := by
    have hfac_eq : ∀ X : ℝ, 2 * (r : ℝ) * Real.sqrt (r : ℝ) * X = 2 * Real.sqrt (r : ℝ) * ((r : ℝ) * X) :=
      fun X => by ring
    rw [hfac_eq, hfac_eq, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    -- Show `43/48 + (5/48)*(r/R)^3 - 13/(4*r) - 1/R ≤ r * (bracket + (R-1)/R^2)`!
    have hr_div : 1 - 3 / (r : ℝ) ≤ (r : ℝ) / ((r : ℝ) + 3) := by
      have heq : (r : ℝ) / ((r : ℝ) + 3) - (1 - 3 / (r : ℝ)) = 9 / ((r : ℝ) * ((r : ℝ) + 3)) := by
        field_simp [ne_of_gt hr_pos, show (r : ℝ) + 3 ≠ 0 by linarith only [hr_pos]]; ring
      have hnn : (0 : ℝ) ≤ 9 / ((r : ℝ) * ((r : ℝ) + 3)) := by positivity
      linarith only [heq, hnn]
    have hrR_le : (r : ℝ) / (R : ℝ) ^ 2 ≤ 1 / (R : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hR_pos]
      have hle : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : r ≤ R)
      nlinarith only [hle, hR_pos]
    have hstep1 : 1 / ((r : ℝ) + 3) - 1 / (R : ℝ) - (5 / 48) * (r : ℝ) ^ 2 * (1 / (r : ℝ) ^ 3 - 1 / (R : ℝ) ^ 3) -
        (1 / 4) * (1 / (r : ℝ) ^ 2) ≤
        (1 / ((r : ℝ) + 3) - 1 / ((r : ℝ) + 3 + 2 * (K : ℝ))) -
         (5 / 48) * (r : ℝ) ^ 2 * (1 / ((r : ℝ) + 1) ^ 3 - 1 / ((r : ℝ) + 1 + 2 * (K : ℝ)) ^ 3) -
         (1 / 4) * (1 / ((r : ℝ) + 2) ^ 2 - 1 / ((r : ℝ) + 2 + 2 * (K : ℝ)) ^ 2) := by
      have h2m : (5 / 48 : ℝ) * (r : ℝ) ^ 2 * (1 / ((r : ℝ) + 1) ^ 3 - 1 / ((r : ℝ) + 1 + 2 * (K : ℝ)) ^ 3) ≤
          (5 / 48 : ℝ) * (r : ℝ) ^ 2 * (1 / (r : ℝ) ^ 3 - 1 / (R : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (by linarith only [hb2a, hb2b]) (by positivity)
      linarith only [hb1, h2m, hb3]
    have hstep2 := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hr_pos)
    have halg : (r : ℝ) * (1 / ((r : ℝ) + 3) - 1 / (R : ℝ) -
        (5 / 48) * (r : ℝ) ^ 2 * (1 / (r : ℝ) ^ 3 - 1 / (R : ℝ) ^ 3) -
        (1 / 4) * (1 / (r : ℝ) ^ 2)) + (r : ℝ) * (((R : ℝ) - 1) / (R : ℝ) ^ 2) =
        (r : ℝ) / ((r : ℝ) + 3) - 5 / 48 + (5 / 48) * ((r : ℝ) / (R : ℝ)) ^ 3 - 1 / (4 * (r : ℝ)) - (r : ℝ) / (R : ℝ) ^ 2 := by
      field_simp [ne_of_gt hr_pos, ne_of_gt hR_pos, show (r : ℝ) + 3 ≠ 0 by linarith only [hr_pos]]; ring
    have h13 : 13 / (4 * (r : ℝ)) = 3 / (r : ℝ) + 1 / (4 * (r : ℝ)) := by
      field_simp [ne_of_gt hr_pos]; ring
    linarith only [hstep2, halg, hr_div, hrR_le, h13]
  linarith only [hcomb, hgrowth, hstatic]

/-- **HEADLINE ALGORITHMIC BREAKTHROUGH THEOREM (BEATING BHT'S `4/27` CONSTANT — PURE STANDARD AXIOMS!):**
    For EVERY `R ≥ 10000` (query count `T = 2 * R ≥ 20000`), there EXISTS an explicit unitary
    brickwork schedule `θ` (realizing our zero-parameter closed-form staggered-CDF `Φ(u) = u⁴`
    with single-swap `|+^n⟩` collision buffer) whose exact small-epsilon V3 collision probability
    coefficient STRICTLY BEATS Brassard-Høyer-Tapp's (1998) universal constant `4/27`:
      `v3SmallEpsScore (2 * R) θ = brickScore (2 * R) θ ≥ 1486 / 10000 > 4 / 27`! -/
theorem stagCDF_strictly_beats_BHT_4_27 (R : Nat) (hR : 10000 ≤ R) :
    ∃ θ : Nat → Nat → ℝ,
      v3SmallEpsScore (2 * R) θ = brickScore (2 * R) θ ∧
      (4 / 27 : ℝ) < v3SmallEpsScore (2 * R) θ ∧
      (1486 / 10000 : ℝ) ≤ v3SmallEpsScore (2 * R) θ := by
  rcases exists_brickwork_thetas_realizing_stagCDF R (by omega) with ⟨θ, hθ⟩
  have heq : v3SmallEpsScore (2 * R) θ = brickScore (2 * R) θ := v3SmallEps_eq_brickScore (by omega) θ
  suffices hmain : (1486 / 10000 : ℝ) ≤ brickScore (2 * R) θ by
    exact ⟨θ, heq, by rw [heq]; linarith, by rw [heq]; exact hmain⟩
  unfold brickScore
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hR_ge : (10000 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  set a : Nat := R / 10 + 1
  set b : Nat := R - 2
  -- Restrict outer sum to `Ico a (b + 1) ⊆ Ico 1 (2 * R)`!
  have hsub_outer : ∑ r ∈ Finset.Ico a (b + 1),
        (r : ℝ) * (∑ t ∈ Finset.Ico r (2 * R - 1), stagCDF_psi R t r) ^ 2 ≤
      ∑ r ∈ Finset.Ico 1 (2 * R),
        (r : ℝ) * (∑ t ∈ Finset.Ico r (if r % 2 = (2 * R) % 2 then 2 * R - 1 else 2 * R), brickWalk θ t r) ^ 2 := by
    have hpt : ∀ r ∈ Finset.Ico a (b + 1),
        (r : ℝ) * (∑ t ∈ Finset.Ico r (2 * R - 1), stagCDF_psi R t r) ^ 2 ≤
        (r : ℝ) * (∑ t ∈ Finset.Ico r (if r % 2 = (2 * R) % 2 then 2 * R - 1 else 2 * R), brickWalk θ t r) ^ 2 := by
      intro r hr; simp only [Finset.mem_Ico] at hr
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg r)
      have hsum_le : ∑ t ∈ Finset.Ico r (2 * R - 1), stagCDF_psi R t r ≤
          ∑ t ∈ Finset.Ico r (if r % 2 = (2 * R) % 2 then 2 * R - 1 else 2 * R), brickWalk θ t r := by
        simp_rw [hθ]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht; simp only [Finset.mem_Ico] at ht ⊢; split_ifs <;> omega
        · intro t _ _; exact Real.sqrt_nonneg _
      have hnn : 0 ≤ ∑ t ∈ Finset.Ico r (2 * R - 1), stagCDF_psi R t r :=
        Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
      exact pow_le_pow_left₀ hnn hsum_le 2
    calc ∑ r ∈ Finset.Ico a (b + 1), (r : ℝ) * (∑ t ∈ Finset.Ico r (2 * R - 1), stagCDF_psi R t r) ^ 2
        ≤ ∑ r ∈ Finset.Ico a (b + 1),
            (r : ℝ) * (∑ t ∈ Finset.Ico r (if r % 2 = (2 * R) % 2 then 2 * R - 1 else 2 * R), brickWalk θ t r) ^ 2 :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ r ∈ Finset.Ico 1 (2 * R),
            (r : ℝ) * (∑ t ∈ Finset.Ico r (if r % 2 = (2 * R) % 2 then 2 * R - 1 else 2 * R), brickWalk θ t r) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro r hr; simp only [Finset.mem_Ico] at hr ⊢; omega
          · intro r _ _; positivity
  -- On `r ∈ Ico a (b + 1)`, we have `R / 10 ≤ r`, so `13 / (4 * r) + 1 / R ≤ 34 / R ≤ 34 / 10000`!
  set c0 : ℝ := 43 / 48 - 34 / 10000
  set c3 : ℝ := 5 / 48
  have hc0_pos : 0 < c0 := by simp only [c0]; norm_num
  have hterm_lb : ∀ r ∈ Finset.Ico a (b + 1),
      4 * (r : ℝ) ^ 2 * (c0 + c3 * ((r : ℝ) / (R : ℝ)) ^ 3) ^ 2 ≤
      (r : ℝ) * (∑ t ∈ Finset.Ico r (2 * R - 1), stagCDF_psi R t r) ^ 2 := by
    intro r hr; simp only [Finset.mem_Ico] at hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hr_ge_R10 : (R : ℝ) / 10 ≤ (r : ℝ) := by
      have h1 : R ≤ 10 * r := by omega
      have h2 : (R : ℝ) ≤ 10 * (r : ℝ) := by exact_mod_cast h1
      linarith
    have h13r : 13 / (4 * (r : ℝ)) + 1 / (R : ℝ) ≤ 34 / 10000 := by
      have h1 : 13 / (4 * (r : ℝ)) ≤ 13 / (4 * ((R : ℝ) / 10)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have h2 : 13 / (4 * ((R : ℝ) / 10)) + 1 / (R : ℝ) = 335 / (10 * (R : ℝ)) := by
        field_simp [ne_of_gt hR_pos]; ring
      have h3 : 335 / (10 * (R : ℝ)) ≤ 335 / (10 * 10000) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      linarith [show (335 : ℝ) / (10 * 10000) ≤ 34 / 10000 by norm_num]
    have hlev := stagCDF_level_sum_ge (R := R) (r := r) (by omega) (by omega) (by omega)
    have hval_le : 2 * Real.sqrt (r : ℝ) * (c0 + c3 * ((r : ℝ) / (R : ℝ)) ^ 3) ≤
        ∑ t ∈ Finset.Ico r (2 * R - 1), stagCDF_psi R t r := by
      refine le_trans ?_ hlev
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp only [c0, c3]; linarith
    have hsq := pow_le_pow_left₀ (by positivity) hval_le 2
    have hmul := mul_le_mul_of_nonneg_left hsq (le_of_lt hr_pos)
    have hlhs : (r : ℝ) * (2 * Real.sqrt (r : ℝ) * (c0 + c3 * ((r : ℝ) / (R : ℝ)) ^ 3)) ^ 2 =
        4 * (r : ℝ) ^ 2 * (c0 + c3 * ((r : ℝ) / (R : ℝ)) ^ 3) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hr_pos)]; ring
    linarith
  -- Expand `(c0 + c3*(r/R)^3)^2` and apply `sum_Ico_pow_ge` for `k = 2, 5, 8`!
  have hexp_sum : ∑ r ∈ Finset.Ico a (b + 1), 4 * (r : ℝ) ^ 2 * (c0 + c3 * ((r : ℝ) / (R : ℝ)) ^ 3) ^ 2 =
      4 * c0 ^ 2 * (∑ r ∈ Finset.Ico a (b + 1), (r : ℝ) ^ 2) +
      8 * c0 * c3 / (R : ℝ) ^ 3 * (∑ r ∈ Finset.Ico a (b + 1), (r : ℝ) ^ 5) +
      4 * c3 ^ 2 / (R : ℝ) ^ 6 * (∑ r ∈ Finset.Ico a (b + 1), (r : ℝ) ^ 8) := by
    have hpt : ∀ r : Nat, 4 * (r : ℝ) ^ 2 * (c0 + c3 * ((r : ℝ) / (R : ℝ)) ^ 3) ^ 2 =
        4 * c0 ^ 2 * (r : ℝ) ^ 2 + 8 * c0 * c3 / (R : ℝ) ^ 3 * (r : ℝ) ^ 5 +
        4 * c3 ^ 2 / (R : ℝ) ^ 6 * (r : ℝ) ^ 8 := fun r => by field_simp [ne_of_gt hR_pos]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs2 := sum_Ico_pow_ge (a := a) (b := b) (k := 2) (by omega)
  have hs5 := sum_Ico_pow_ge (a := a) (b := b) (k := 5) (by omega)
  have hs8 := sum_Ico_pow_ge (a := a) (b := b) (k := 8) (by omega)
  -- Bound `a / R ≤ 1001 / 10000` and `9998 / 10000 ≤ b / R` (since `R ≥ 10000`)!
  have ha_le : (a : ℝ) / (R : ℝ) ≤ 1001 / 10000 := by
    rw [div_le_iff₀ hR_pos]
    have h1 : (a : ℝ) ≤ (R : ℝ) / 10 + 1 := by
      have : a * 10 ≤ R + 10 := by omega
      have hcast : (a : ℝ) * 10 ≤ (R : ℝ) + 10 := by exact_mod_cast this
      linarith
    linarith
  have hb_ge : (9998 / 10000 : ℝ) ≤ (b : ℝ) / (R : ℝ) := by
    rw [le_div_iff₀ hR_pos]
    have h1 : (b : ℝ) = (R : ℝ) - 2 := by
      rw [show b = R - 2 from rfl, Nat.cast_sub (by omega)]; norm_num
    linarith
  have hp_bound : ∀ (m : Nat), ((9998 / 10000 : ℝ) ^ m - (1001 / 10000 : ℝ) ^ m) * (R : ℝ) ^ m ≤
      (b : ℝ) ^ m - (a : ℝ) ^ m := by
    intro m
    have hb_m : ((9998 / 10000 : ℝ) * (R : ℝ)) ^ m ≤ (b : ℝ) ^ m :=
      pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hR_pos).mp hb_ge) m
    have ha_m : (a : ℝ) ^ m ≤ ((1001 / 10000 : ℝ) * (R : ℝ)) ^ m :=
      pow_le_pow_left₀ (Nat.cast_nonneg a) ((div_le_iff₀ hR_pos).mp ha_le) m
    rw [mul_pow] at hb_m ha_m
    linarith
  have hs2' : ((9998 / 10000 : ℝ) ^ 3 - (1001 / 10000 : ℝ) ^ 3) / 3 * (R : ℝ) ^ 3 ≤
      ∑ r ∈ Finset.Ico a (b + 1), (r : ℝ) ^ 2 := by
    have h1 := hp_bound 3
    have h2 : ((9998 / 10000 : ℝ) ^ 3 - (1001 / 10000 : ℝ) ^ 3) / 3 * (R : ℝ) ^ 3 ≤
        ((b : ℝ) ^ 3 - (a : ℝ) ^ 3) / 3 := by linarith
    exact le_trans h2 (by simpa using hs2)
  have hs5' : ((9998 / 10000 : ℝ) ^ 6 - (1001 / 10000 : ℝ) ^ 6) / 6 * (R : ℝ) ^ 6 ≤
      ∑ r ∈ Finset.Ico a (b + 1), (r : ℝ) ^ 5 := by
    have h1 := hp_bound 6
    have h2 : ((9998 / 10000 : ℝ) ^ 6 - (1001 / 10000 : ℝ) ^ 6) / 6 * (R : ℝ) ^ 6 ≤
        ((b : ℝ) ^ 6 - (a : ℝ) ^ 6) / 6 := by linarith
    exact le_trans h2 (by simpa using hs5)
  have hs8' : ((9998 / 10000 : ℝ) ^ 9 - (1001 / 10000 : ℝ) ^ 9) / 9 * (R : ℝ) ^ 9 ≤
      ∑ r ∈ Finset.Ico a (b + 1), (r : ℝ) ^ 8 := by
    have h1 := hp_bound 9
    have h2 : ((9998 / 10000 : ℝ) ^ 9 - (1001 / 10000 : ℝ) ^ 9) / 9 * (R : ℝ) ^ 9 ≤
        ((b : ℝ) ^ 9 - (a : ℝ) ^ 9) / 9 := by linarith
    exact le_trans h2 (by simpa using hs8)
  -- Put everything together and verify the exact rational constant `(1486 / 10000) < 0.14860...` by `norm_num`!
  have hnum_ge : (1486 / 10000 : ℝ) * (8 * (R : ℝ) ^ 3) ≤
      ∑ r ∈ Finset.Ico a (b + 1), 4 * (r : ℝ) ^ 2 * (c0 + c3 * ((r : ℝ) / (R : ℝ)) ^ 3) ^ 2 := by
    rw [hexp_sum]
    have ht1 := mul_le_mul_of_nonneg_left hs2' (by positivity : 0 ≤ 4 * c0 ^ 2)
    have ht2 := mul_le_mul_of_nonneg_left hs5' (by positivity : 0 ≤ 8 * c0 * c3 / (R : ℝ) ^ 3)
    have ht3 := mul_le_mul_of_nonneg_left hs8' (by positivity : 0 ≤ 4 * c3 ^ 2 / (R : ℝ) ^ 6)
    have hsimp2 : 8 * c0 * c3 / (R : ℝ) ^ 3 * (((9998 / 10000 : ℝ) ^ 6 - (1001 / 10000 : ℝ) ^ 6) / 6 * (R : ℝ) ^ 6) =
        8 * c0 * c3 * (((9998 / 10000 : ℝ) ^ 6 - (1001 / 10000 : ℝ) ^ 6) / 6) * (R : ℝ) ^ 3 := by
      field_simp [ne_of_gt hR_pos]; ring
    have hsimp3 : 4 * c3 ^ 2 / (R : ℝ) ^ 6 * (((9998 / 10000 : ℝ) ^ 9 - (1001 / 10000 : ℝ) ^ 9) / 9 * (R : ℝ) ^ 9) =
        4 * c3 ^ 2 * (((9998 / 10000 : ℝ) ^ 9 - (1001 / 10000 : ℝ) ^ 9) / 9) * (R : ℝ) ^ 3 := by
      field_simp [ne_of_gt hR_pos]; ring
    have hconst : (1486 / 10000 : ℝ) * 8 ≤
        4 * c0 ^ 2 * (((9998 / 10000 : ℝ) ^ 3 - (1001 / 10000 : ℝ) ^ 3) / 3) +
        8 * c0 * c3 * (((9998 / 10000 : ℝ) ^ 6 - (1001 / 10000 : ℝ) ^ 6) / 6) +
        4 * c3 ^ 2 * (((9998 / 10000 : ℝ) ^ 9 - (1001 / 10000 : ℝ) ^ 9) / 9) := by
      simp only [c0, c3]; norm_num
    have hmulR := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ (R : ℝ) ^ 3)
    linarith
  have h2R3 : ((2 * R : Nat) : ℝ) ^ 3 = 8 * (R : ℝ) ^ 3 := by push_cast; ring
  rw [h2R3, le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (R : ℝ) ^ 3)]
  exact le_trans hnum_ge (le_trans (Finset.sum_le_sum hterm_lb) hsub_outer)

/-! ### Part 6: Quantitative Finite-`M` Nonlinear Linearization Bridge & Finite-`M` Dominance Over `4/27` -/

/-- Exact finite-`M` per-level collision probability `p_r = min (r / M) 1` in the 5-state V3 dynamics. -/
noncomputable def v3Prob (M r : Nat) : ℝ :=
  min ((r : ℝ) / (M : ℝ)) 1

lemma v3Prob_bounds (M r : Nat) : 0 ≤ v3Prob M r ∧ v3Prob M r ≤ 1 := by
  unfold v3Prob; exact ⟨le_min (by positivity) (by norm_num), min_le_right _ _⟩

lemma v3Prob_eq_div {M r : Nat} (hM : 1 ≤ M) (hrM : r ≤ M) :
    v3Prob M r = (r : ℝ) / (M : ℝ) := by
  unfold v3Prob
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  exact min_eq_left ((div_le_one hM_pos).mpr (by exact_mod_cast hrM))

/-- Exact nonlinear finite-`M` collision probability produced by `v3Run (v3Prob M) θ (singleSwapEta T) T`. -/
noncomputable def v3FiniteMCollProb (M T : Nat) (θ : Nat → Nat → ℝ) : ℝ :=
  let st := v3Run (v3Prob M) θ (singleSwapEta T) T
  ∑ r ∈ Finset.Ico 1 T, (st.c1 r ^ 2 + st.ic r ^ 2)

private lemma one_sub_sqrt_one_sub_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ 1 - Real.sqrt (1 - p) ∧ 1 - Real.sqrt (1 - p) ≤ p := by
  have hsq_le : Real.sqrt (1 - p) ≤ 1 := by
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hnn : 0 ≤ 1 - Real.sqrt (1 - p) := by linarith
  have hs : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  have hsnn : 0 ≤ Real.sqrt (1 - p) := Real.sqrt_nonneg _
  exact ⟨hnn, by nlinarith only [hs, hsnn, hnn]⟩

private lemma abs_rot_sub_le (φ a b a' b' : ℝ) :
    |(Real.cos φ * a - Real.sin φ * b) - (Real.cos φ * a' - Real.sin φ * b')| ≤ |a - a'| + |b - b'| ∧
    |(Real.sin φ * a + Real.cos φ * b) - (Real.sin φ * a' + Real.cos φ * b')| ≤ |a - a'| + |b - b'| ∧
    |(-Real.cos φ * a + Real.sin φ * b) - (-Real.cos φ * a' + Real.sin φ * b')| ≤ |a - a'| + |b - b'| := by
  have hc : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
  have hs : |Real.sin φ| ≤ 1 := Real.abs_sin_le_one φ
  refine ⟨?_, ?_, ?_⟩
  · calc |(Real.cos φ * a - Real.sin φ * b) - (Real.cos φ * a' - Real.sin φ * b')|
        = |Real.cos φ * (a - a') - Real.sin φ * (b - b')| := by ring_nf
      _ ≤ |Real.cos φ * (a - a')| + |Real.sin φ * (b - b')| := abs_sub _ _
      _ = |Real.cos φ| * |a - a'| + |Real.sin φ| * |b - b'| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |a - a'| + 1 * |b - b'| := add_le_add
          (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
      _ = |a - a'| + |b - b'| := by ring
  · calc |(Real.sin φ * a + Real.cos φ * b) - (Real.sin φ * a' + Real.cos φ * b')|
        = |Real.sin φ * (a - a') + Real.cos φ * (b - b')| := by ring_nf
      _ ≤ |Real.sin φ * (a - a')| + |Real.cos φ * (b - b')| := abs_add_le _ _
      _ = |Real.sin φ| * |a - a'| + |Real.cos φ| * |b - b'| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |a - a'| + 1 * |b - b'| := add_le_add
          (mul_le_mul_of_nonneg_right hs (abs_nonneg _)) (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
      _ = |a - a'| + |b - b'| := by ring
  · calc |(-Real.cos φ * a + Real.sin φ * b) - (-Real.cos φ * a' + Real.sin φ * b')|
        = |-(Real.cos φ * (a - a')) + Real.sin φ * (b - b')| := by ring_nf
      _ ≤ |-(Real.cos φ * (a - a'))| + |Real.sin φ * (b - b')| := abs_add_le _ _
      _ = |Real.cos φ| * |a - a'| + |Real.sin φ| * |b - b'| := by rw [abs_neg, abs_mul, abs_mul]
      _ ≤ 1 * |a - a'| + 1 * |b - b'| := add_le_add
          (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
      _ = |a - a'| + |b - b'| := by ring

private lemma abs_rot_le (φ a b : ℝ) :
    |Real.cos φ * a - Real.sin φ * b| ≤ |a| + |b| ∧
    |Real.sin φ * a + Real.cos φ * b| ≤ |a| + |b| ∧
    |-Real.cos φ * a + Real.sin φ * b| ≤ |a| + |b| := by
  have h := abs_rot_sub_le φ a b 0 0
  simpa using h

/-- One-step nonlinear-vs-linearized `O_XOR` oracle transfer lemma at level `r ≤ T ≤ M`. -/
private lemma v3Oracle_lin_step {M T r : Nat} {uM vM c1M c0M icM uL vL c1L c0L icL E K : ℝ}
    (hT : 1 ≤ T) (hrT : r ≤ T) (hTM : T ≤ M) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (huE : |uM - uL| ≤ E / (M : ℝ)) (hvE : |vM - vL| ≤ E / (M : ℝ))
    (hc1E : |Real.sqrt (M : ℝ) * c1M - c1L| ≤ E / (M : ℝ))
    (hc0E : |Real.sqrt (M : ℝ) * c0M - c0L| ≤ E / (M : ℝ))
    (hicE : |Real.sqrt (M : ℝ) * icM - icL| ≤ E / (M : ℝ))
    (huK : |uM| ≤ K) (hvK : |vM| ≤ K)
    (hc1K : |Real.sqrt (M : ℝ) * c1M| ≤ K) (hc0K : |Real.sqrt (M : ℝ) * c0M| ≤ K) :
    let p := v3Prob M r
    let c := Real.sqrt (1 - p)
    let s := Real.sqrt p
    let B' := E + (T : ℝ) * E + 2 * (T : ℝ) * K
    |(c * vM + s * c1M) - vL| ≤ B' / (M : ℝ) ∧
    |(c * uM + s * c0M) - uL| ≤ B' / (M : ℝ) ∧
    |Real.sqrt (M : ℝ) * (s * uM - c * c0M) - (Real.sqrt (r : ℝ) * uL - c0L)| ≤ B' / (M : ℝ) ∧
    |Real.sqrt (M : ℝ) * (s * vM - c * c1M) - (Real.sqrt (r : ℝ) * vL - c1L)| ≤ B' / (M : ℝ) ∧
    |Real.sqrt (M : ℝ) * icM - icL| ≤ B' / (M : ℝ) := by
  dsimp only
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsM_pos : (0 : ℝ) < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hp_eq : v3Prob M r = (r : ℝ) / (M : ℝ) := v3Prob_eq_div (by omega) (by omega)
  have hp_b : 0 ≤ (r : ℝ) / (M : ℝ) ∧ (r : ℝ) / (M : ℝ) ≤ 1 :=
    ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast (by omega : r ≤ M))⟩
  have h1mc := one_sub_sqrt_one_sub_le hp_b.1 hp_b.2
  have h1mc_T : 1 - Real.sqrt (1 - v3Prob M r) ≤ (T : ℝ) / (M : ℝ) := by
    rw [hp_eq]
    exact le_trans h1mc.2 (div_le_div_of_nonneg_right (by exact_mod_cast hrT) (le_of_lt hM_pos))
  have h1mc_nn : 0 ≤ 1 - Real.sqrt (1 - v3Prob M r) := by rw [hp_eq]; exact h1mc.1
  have hsr_le_T : Real.sqrt (r : ℝ) ≤ (T : ℝ) := by
    have hr_le_T2 : (r : ℝ) ≤ (T : ℝ) ^ 2 := by
      have h1 : (r : ℝ) ≤ (T : ℝ) := by exact_mod_cast hrT
      have h2 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      nlinarith only [h1, h2]
    rw [← Real.sqrt_sq hT_nn]
    exact Real.sqrt_le_sqrt hr_le_T2
  have hs_mul : ∀ x : ℝ, Real.sqrt (v3Prob M r) * x =
      (Real.sqrt (r : ℝ) / (M : ℝ)) * (Real.sqrt (M : ℝ) * x) := by
    intro x
    rw [hp_eq, Real.sqrt_div (Nat.cast_nonneg r)]
    have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt (le_of_lt hM_pos)
    field_simp [ne_of_gt hsM_pos, ne_of_gt hM_pos]
    conv_lhs => rw [← hsq]
    ring
  have hsM_mul : ∀ x : ℝ, Real.sqrt (M : ℝ) * (Real.sqrt (v3Prob M r) * x) = Real.sqrt (r : ℝ) * x := by
    intro x
    rw [hp_eq, Real.sqrt_div (Nat.cast_nonneg r)]
    field_simp [ne_of_gt hsM_pos]
  have hTE_nn : 0 ≤ (T : ℝ) * E / (M : ℝ) := by positivity
  have hTK_nn : 0 ≤ (T : ℝ) * K / (M : ℝ) := by positivity
  have hB'_div : (E + (T : ℝ) * E + 2 * (T : ℝ) * K) / (M : ℝ) =
      E / (M : ℝ) + (T : ℝ) * E / (M : ℝ) + 2 * ((T : ℝ) * K / (M : ℝ)) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `u'`
    have hrew : Real.sqrt (1 - v3Prob M r) * vM + Real.sqrt (v3Prob M r) * c1M - vL =
        (vM - vL) - (1 - Real.sqrt (1 - v3Prob M r)) * vM +
          (Real.sqrt (r : ℝ) / (M : ℝ)) * (Real.sqrt (M : ℝ) * c1M) := by
      rw [hs_mul c1M]; ring
    rw [hrew]
    have h1 := abs_add_le ((vM - vL) - (1 - Real.sqrt (1 - v3Prob M r)) * vM)
      ((Real.sqrt (r : ℝ) / (M : ℝ)) * (Real.sqrt (M : ℝ) * c1M))
    have h2 := abs_sub (vM - vL) ((1 - Real.sqrt (1 - v3Prob M r)) * vM)
    rw [abs_mul, _root_.abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (r : ℝ) / (M : ℝ))] at h1
    rw [abs_mul, _root_.abs_of_nonneg h1mc_nn] at h2
    have hm1 : (1 - Real.sqrt (1 - v3Prob M r)) * |vM| ≤ (T : ℝ) / (M : ℝ) * K :=
      mul_le_mul h1mc_T hvK (abs_nonneg _) (by positivity)
    have hm2 : Real.sqrt (r : ℝ) / (M : ℝ) * |Real.sqrt (M : ℝ) * c1M| ≤ (T : ℝ) / (M : ℝ) * K :=
      mul_le_mul (div_le_div_of_nonneg_right hsr_le_T (le_of_lt hM_pos)) hc1K (abs_nonneg _) (by positivity)
    have hTK_eq : (T : ℝ) / (M : ℝ) * K = (T : ℝ) * K / (M : ℝ) := by ring
    linarith only [h1, h2, hvE, hm1, hm2, hTK_eq, hB'_div, hTE_nn]
  · -- `v'`
    have hrew : Real.sqrt (1 - v3Prob M r) * uM + Real.sqrt (v3Prob M r) * c0M - uL =
        (uM - uL) - (1 - Real.sqrt (1 - v3Prob M r)) * uM +
          (Real.sqrt (r : ℝ) / (M : ℝ)) * (Real.sqrt (M : ℝ) * c0M) := by
      rw [hs_mul c0M]; ring
    rw [hrew]
    have h1 := abs_add_le ((uM - uL) - (1 - Real.sqrt (1 - v3Prob M r)) * uM)
      ((Real.sqrt (r : ℝ) / (M : ℝ)) * (Real.sqrt (M : ℝ) * c0M))
    have h2 := abs_sub (uM - uL) ((1 - Real.sqrt (1 - v3Prob M r)) * uM)
    rw [abs_mul, _root_.abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (r : ℝ) / (M : ℝ))] at h1
    rw [abs_mul, _root_.abs_of_nonneg h1mc_nn] at h2
    have hm1 : (1 - Real.sqrt (1 - v3Prob M r)) * |uM| ≤ (T : ℝ) / (M : ℝ) * K :=
      mul_le_mul h1mc_T huK (abs_nonneg _) (by positivity)
    have hm2 : Real.sqrt (r : ℝ) / (M : ℝ) * |Real.sqrt (M : ℝ) * c0M| ≤ (T : ℝ) / (M : ℝ) * K :=
      mul_le_mul (div_le_div_of_nonneg_right hsr_le_T (le_of_lt hM_pos)) hc0K (abs_nonneg _) (by positivity)
    have hTK_eq : (T : ℝ) / (M : ℝ) * K = (T : ℝ) * K / (M : ℝ) := by ring
    linarith only [h1, h2, huE, hm1, hm2, hTK_eq, hB'_div, hTE_nn]
  · -- `c1'`
    have hrew : Real.sqrt (M : ℝ) * (Real.sqrt (v3Prob M r) * uM - Real.sqrt (1 - v3Prob M r) * c0M) -
        (Real.sqrt (r : ℝ) * uL - c0L) =
        Real.sqrt (r : ℝ) * (uM - uL) - (Real.sqrt (M : ℝ) * c0M - c0L) +
          (1 - Real.sqrt (1 - v3Prob M r)) * (Real.sqrt (M : ℝ) * c0M) := by
      rw [mul_sub, hsM_mul uM]; ring
    rw [hrew]
    have h1 := abs_add_le (Real.sqrt (r : ℝ) * (uM - uL) - (Real.sqrt (M : ℝ) * c0M - c0L))
      ((1 - Real.sqrt (1 - v3Prob M r)) * (Real.sqrt (M : ℝ) * c0M))
    have h2 := abs_sub (Real.sqrt (r : ℝ) * (uM - uL)) (Real.sqrt (M : ℝ) * c0M - c0L)
    rw [abs_mul, _root_.abs_of_nonneg h1mc_nn] at h1
    rw [abs_mul, _root_.abs_of_nonneg (Real.sqrt_nonneg _)] at h2
    have hm1 : Real.sqrt (r : ℝ) * |uM - uL| ≤ (T : ℝ) * (E / (M : ℝ)) :=
      mul_le_mul hsr_le_T huE (abs_nonneg _) hT_nn
    have hm2 : (1 - Real.sqrt (1 - v3Prob M r)) * |Real.sqrt (M : ℝ) * c0M| ≤ (T : ℝ) / (M : ℝ) * K :=
      mul_le_mul h1mc_T hc0K (abs_nonneg _) (by positivity)
    have hTE_eq : (T : ℝ) * (E / (M : ℝ)) = (T : ℝ) * E / (M : ℝ) := by ring
    have hTK_eq : (T : ℝ) / (M : ℝ) * K = (T : ℝ) * K / (M : ℝ) := by ring
    linarith only [h1, h2, hc0E, hm1, hm2, hTE_eq, hTK_eq, hB'_div, hTK_nn]
  · -- `c0'`
    have hrew : Real.sqrt (M : ℝ) * (Real.sqrt (v3Prob M r) * vM - Real.sqrt (1 - v3Prob M r) * c1M) -
        (Real.sqrt (r : ℝ) * vL - c1L) =
        Real.sqrt (r : ℝ) * (vM - vL) - (Real.sqrt (M : ℝ) * c1M - c1L) +
          (1 - Real.sqrt (1 - v3Prob M r)) * (Real.sqrt (M : ℝ) * c1M) := by
      rw [mul_sub, hsM_mul vM]; ring
    rw [hrew]
    have h1 := abs_add_le (Real.sqrt (r : ℝ) * (vM - vL) - (Real.sqrt (M : ℝ) * c1M - c1L))
      ((1 - Real.sqrt (1 - v3Prob M r)) * (Real.sqrt (M : ℝ) * c1M))
    have h2 := abs_sub (Real.sqrt (r : ℝ) * (vM - vL)) (Real.sqrt (M : ℝ) * c1M - c1L)
    rw [abs_mul, _root_.abs_of_nonneg h1mc_nn] at h1
    rw [abs_mul, _root_.abs_of_nonneg (Real.sqrt_nonneg _)] at h2
    have hm1 : Real.sqrt (r : ℝ) * |vM - vL| ≤ (T : ℝ) * (E / (M : ℝ)) :=
      mul_le_mul hsr_le_T hvE (abs_nonneg _) hT_nn
    have hm2 : (1 - Real.sqrt (1 - v3Prob M r)) * |Real.sqrt (M : ℝ) * c1M| ≤ (T : ℝ) / (M : ℝ) * K :=
      mul_le_mul h1mc_T hc1K (abs_nonneg _) (by positivity)
    have hTE_eq : (T : ℝ) * (E / (M : ℝ)) = (T : ℝ) * E / (M : ℝ) := by ring
    have hTK_eq : (T : ℝ) / (M : ℝ) * K = (T : ℝ) * K / (M : ℝ) := by ring
    linarith only [h1, h2, hc1E, hm1, hm2, hTE_eq, hTK_eq, hB'_div, hTK_nn]
  · -- `ic'`
    linarith only [hicE, hB'_div, hTE_nn, hTK_nn]

/-- **EXACT QUANTITATIVE FINITE-`M` LINEARIZATION BRIDGE THEOREM (Pure Standard Axioms):**
    For EVERY query count `T ≥ 2` and EVERY brickwork schedule `θ`, there exists a constant `C ≥ 0`
    (independent of `M`) such that for EVERY finite alphabet size `M ≥ T`, the exact nonlinear
    finite-`M` 5-state unitary V3 dynamics (`v3Run (v3Prob M) θ (singleSwapEta T) T`) matches
    its linearized small-epsilon score `v3SmallEpsScore T θ` up to `C / M`:
      `|M * v3FiniteMCollProb M T θ / T^3 - v3SmallEpsScore T θ| ≤ C / M`! -/
theorem v3FiniteM_lin_err_bound {T : Nat} (hT : 2 ≤ T) (θ : Nat → Nat → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : Nat, T ≤ M →
      |(M : ℝ) * v3FiniteMCollProb M T θ / (T : ℝ) ^ 3 - v3SmallEpsScore T θ| ≤ C / (M : ℝ) := by
  set η := singleSwapEta T
  -- Step 1: Prove `O(1/M)` state-vector error bound by induction on `t ≤ T`!
  have hind : ∀ t ≤ T, ∃ B : ℝ, 0 ≤ B ∧ ∀ M : Nat, T ≤ M → ∀ r ≤ T,
      |(v3Run (v3Prob M) θ η t).u r - (v3LinRun θ η t).u r| ≤ B / (M : ℝ) ∧
      |(v3Run (v3Prob M) θ η t).v r - (v3LinRun θ η t).v r| ≤ B / (M : ℝ) ∧
      |Real.sqrt (M : ℝ) * (v3Run (v3Prob M) θ η t).c1 r - (v3LinRun θ η t).c1 r| ≤ B / (M : ℝ) ∧
      |Real.sqrt (M : ℝ) * (v3Run (v3Prob M) θ η t).c0 r - (v3LinRun θ η t).c0 r| ≤ B / (M : ℝ) ∧
      |Real.sqrt (M : ℝ) * (v3Run (v3Prob M) θ η t).ic r - (v3LinRun θ η t).ic r| ≤ B / (M : ℝ) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨0, le_refl 0, fun M _ r _ => ?_⟩
      unfold v3Run v3LinRun v3Init
      simp
    | succ t ih =>
      intro ht1
      rcases ih (by omega) with ⟨B, hB_nn, hB⟩
      set stL := v3LinRun θ η t
      set L : ℝ := ∑ k ∈ Finset.range (T + 1),
        (|stL.u k| + |stL.v k| + |stL.c1 k| + |stL.c0 k| + |stL.ic k|)
      have hL_nn : 0 ≤ L := Finset.sum_nonneg (fun k _ => by positivity)
      have hL_bd : ∀ k ≤ T,
          |stL.u k| ≤ L ∧ |stL.v k| ≤ L ∧ |stL.c1 k| ≤ L ∧ |stL.c0 k| ≤ L ∧ |stL.ic k| ≤ L := by
        intro k hk
        have hmem : k ∈ Finset.range (T + 1) := Finset.mem_range.mpr (by omega)
        have htot : |stL.u k| + |stL.v k| + |stL.c1 k| + |stL.c0 k| + |stL.ic k| ≤ L :=
          Finset.single_le_sum (f := fun j => |stL.u j| + |stL.v j| + |stL.c1 j| + |stL.c0 j| + |stL.ic j|)
            (fun j _ => by positivity) hmem
        exact ⟨by linarith [abs_nonneg (stL.v k), abs_nonneg (stL.c1 k), abs_nonneg (stL.c0 k), abs_nonneg (stL.ic k)],
               by linarith [abs_nonneg (stL.u k), abs_nonneg (stL.c1 k), abs_nonneg (stL.c0 k), abs_nonneg (stL.ic k)],
               by linarith [abs_nonneg (stL.u k), abs_nonneg (stL.v k), abs_nonneg (stL.c0 k), abs_nonneg (stL.ic k)],
               by linarith [abs_nonneg (stL.u k), abs_nonneg (stL.v k), abs_nonneg (stL.c1 k), abs_nonneg (stL.ic k)],
               by linarith [abs_nonneg (stL.u k), abs_nonneg (stL.v k), abs_nonneg (stL.c1 k), abs_nonneg (stL.c0 k)]⟩
      set E : ℝ := 2 * B
      set K : ℝ := 2 * L + 2 * B
      refine ⟨E + (T : ℝ) * E + 2 * (T : ℝ) * K, by positivity, fun M hTM r hrT => ?_⟩
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      have hBM_le : E / (M : ℝ) ≤ E := div_le_self (by positivity) hM_ge1
      set stM := v3Run (v3Prob M) θ η t
      -- Algorithm-step 1 error and magnitude bounds at level `r ≤ T`:
      let u1M := if t = 0 then stM.u r else if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * stM.v (r - 1) + Real.cos (θ t r) * stM.u r else stM.u r
      let u1L := if t = 0 then stL.u r else if 1 ≤ r ∧ r ≤ t then Real.sin (θ t r) * stL.v (r - 1) + Real.cos (θ t r) * stL.u r else stL.u r
      let v1M := if t = 0 then stM.v r else if r < t then Real.cos (θ t (r + 1)) * stM.v r - Real.sin (θ t (r + 1)) * stM.u (r + 1) else stM.v r
      let v1L := if t = 0 then stL.v r else if r < t then Real.cos (θ t (r + 1)) * stL.v r - Real.sin (θ t (r + 1)) * stL.u (r + 1) else stL.v r
      let c0_1M := if t = 0 then stM.c0 r else -stM.c0 r
      let c0_1L := if t = 0 then stL.c0 r else -stL.c0 r
      let c1_1M := if t = 0 then stM.c1 r else if 1 ≤ r ∧ r ≤ t then -Real.cos (η t r) * stM.c1 r + Real.sin (η t r) * stM.ic r else stM.c1 r
      let c1_1L := if t = 0 then stL.c1 r else if 1 ≤ r ∧ r ≤ t then -Real.cos (η t r) * stL.c1 r + Real.sin (η t r) * stL.ic r else stL.c1 r
      let ic_1M := if t = 0 then stM.ic r else if 1 ≤ r ∧ r ≤ t then Real.sin (η t r) * stM.c1 r + Real.cos (η t r) * stM.ic r else stM.ic r
      let ic_1L := if t = 0 then stL.ic r else if 1 ≤ r ∧ r ≤ t then Real.sin (η t r) * stL.c1 r + Real.cos (η t r) * stL.ic r else stL.ic r
      have hBr := hB M hTM r hrT
      have hLr := hL_bd r hrT
      have hB_le_E : B / (M : ℝ) ≤ E / (M : ℝ) := by
        rw [show E / (M : ℝ) = 2 * (B / (M : ℝ)) by simp only [E]; ring]
        linarith only [div_nonneg hB_nn (le_of_lt hM_pos)]
      have huE : |u1M - u1L| ≤ E / (M : ℝ) := by
        simp only [u1M, u1L]; split_ifs
        · exact le_trans hBr.1 hB_le_E
        · have h1 := (abs_rot_sub_le (θ t r) (stM.v (r - 1)) (stM.u r) (stL.v (r - 1)) (stL.u r)).2.1
          have h2 := (hB M hTM (r - 1) (by omega)).2.1
          have hE2 : E / (M : ℝ) = B / (M : ℝ) + B / (M : ℝ) := by simp only [E]; ring
          linarith only [h1, h2, hBr.1, hE2]
        · exact le_trans hBr.1 hB_le_E
      have hvE : |v1M - v1L| ≤ E / (M : ℝ) := by
        simp only [v1M, v1L]; split_ifs with ht0 hlt
        · exact le_trans hBr.2.1 hB_le_E
        · have h1 := (abs_rot_sub_le (θ t (r + 1)) (stM.v r) (stM.u (r + 1)) (stL.v r) (stL.u (r + 1))).1
          have h2 := (hB M hTM (r + 1) (by omega)).1
          have hE2 : E / (M : ℝ) = B / (M : ℝ) + B / (M : ℝ) := by simp only [E]; ring
          linarith only [h1, h2, hBr.2.1, hE2]
        · exact le_trans hBr.2.1 hB_le_E
      have hc0E : |Real.sqrt (M : ℝ) * c0_1M - c0_1L| ≤ E / (M : ℝ) := by
        simp only [c0_1M, c0_1L]; split_ifs
        · exact le_trans hBr.2.2.2.1 hB_le_E
        · rw [show Real.sqrt (M : ℝ) * -stM.c0 r - -stL.c0 r = -(Real.sqrt (M : ℝ) * stM.c0 r - stL.c0 r) by ring, abs_neg]
          exact le_trans hBr.2.2.2.1 hB_le_E
      have hc1E : |Real.sqrt (M : ℝ) * c1_1M - c1_1L| ≤ E / (M : ℝ) := by
        simp only [c1_1M, c1_1L]; split_ifs
        · exact le_trans hBr.2.2.1 hB_le_E
        · rw [show Real.sqrt (M : ℝ) * (-Real.cos (η t r) * stM.c1 r + Real.sin (η t r) * stM.ic r) =
              -Real.cos (η t r) * (Real.sqrt (M : ℝ) * stM.c1 r) + Real.sin (η t r) * (Real.sqrt (M : ℝ) * stM.ic r) by ring]
          have h1 := (abs_rot_sub_le (η t r) (Real.sqrt (M : ℝ) * stM.c1 r) (Real.sqrt (M : ℝ) * stM.ic r) (stL.c1 r) (stL.ic r)).2.2
          have hE2 : E / (M : ℝ) = B / (M : ℝ) + B / (M : ℝ) := by simp only [E]; ring
          linarith only [h1, hBr.2.2.1, hBr.2.2.2.2, hE2]
        · exact le_trans hBr.2.2.1 hB_le_E
      have hicE : |Real.sqrt (M : ℝ) * ic_1M - ic_1L| ≤ E / (M : ℝ) := by
        simp only [ic_1M, ic_1L]; split_ifs
        · exact le_trans hBr.2.2.2.2 hB_le_E
        · rw [show Real.sqrt (M : ℝ) * (Real.sin (η t r) * stM.c1 r + Real.cos (η t r) * stM.ic r) =
              Real.sin (η t r) * (Real.sqrt (M : ℝ) * stM.c1 r) + Real.cos (η t r) * (Real.sqrt (M : ℝ) * stM.ic r) by ring]
          have h1 := (abs_rot_sub_le (η t r) (Real.sqrt (M : ℝ) * stM.c1 r) (Real.sqrt (M : ℝ) * stM.ic r) (stL.c1 r) (stL.ic r)).2.1
          have hE2 : E / (M : ℝ) = B / (M : ℝ) + B / (M : ℝ) := by simp only [E]; ring
          linarith only [h1, hBr.2.2.1, hBr.2.2.2.2, hE2]
        · exact le_trans hBr.2.2.2.2 hB_le_E
      have huL_le : |u1L| ≤ 2 * L := by
        simp only [u1L]; split_ifs
        · linarith only [hLr.1, hL_nn]
        · have h1 := (abs_rot_le (θ t r) (stL.v (r - 1)) (stL.u r)).2.1
          linarith only [h1, (hL_bd (r - 1) (by omega)).2.1, hLr.1]
        · linarith only [hLr.1, hL_nn]
      have hvL_le : |v1L| ≤ 2 * L := by
        simp only [v1L]; split_ifs with ht0 hlt
        · linarith only [hLr.2.1, hL_nn]
        · have h1 := (abs_rot_le (θ t (r + 1)) (stL.v r) (stL.u (r + 1))).1
          linarith only [h1, hLr.2.1, (hL_bd (r + 1) (by omega)).1]
        · linarith only [hLr.2.1, hL_nn]
      have hc0L_le : |c0_1L| ≤ 2 * L := by
        simp only [c0_1L]; split_ifs
        · linarith only [hLr.2.2.2.1, hL_nn]
        · rw [abs_neg]; linarith only [hLr.2.2.2.1, hL_nn]
      have hc1L_le : |c1_1L| ≤ 2 * L := by
        simp only [c1_1L]; split_ifs
        · linarith only [hLr.2.2.1, hL_nn]
        · have h1 := (abs_rot_le (η t r) (stL.c1 r) (stL.ic r)).2.2
          linarith only [h1, hLr.2.2.1, hLr.2.2.2.2]
        · linarith only [hLr.2.2.1, hL_nn]
      have htri : ∀ x y : ℝ, |x - y| ≤ E / (M : ℝ) → |y| ≤ 2 * L → |x| ≤ K := by
        intro x y hxy hy
        have h1 : |x| ≤ |x - y| + |y| := by simpa using abs_add_le (x - y) y
        simp only [K, E] at hBM_le ⊢
        linarith only [h1, hxy, hy, hBM_le]
      exact v3Oracle_lin_step (by omega) hrT hTM (by positivity) (by positivity)
        huE hvE hc1E hc0E hicE (htri _ _ huE huL_le) (htri _ _ hvE hvL_le)
        (htri _ _ hc1E hc1L_le) (htri _ _ hc0E hc0L_le)
  -- Step 2: Convert `O(1/M)` amplitude error at `t = T` into `O(1/M)` collision-probability error!
  rcases hind T (le_refl T) with ⟨B, hB_nn, hB⟩
  set stL := v3LinRun θ η T
  set L : ℝ := ∑ r ∈ Finset.range (T + 1), (|stL.c1 r| + |stL.ic r|)
  have hL_nn : 0 ≤ L := Finset.sum_nonneg (fun r _ => by positivity)
  set C : ℝ := 2 * (T : ℝ) * (B * (2 * L + B)) / (T : ℝ) ^ 3
  refine ⟨C, by positivity, fun M hTM => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hT3_pos : (0 : ℝ) < (T : ℝ) ^ 3 := by
    have : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    positivity
  unfold v3FiniteMCollProb v3SmallEpsScore
  dsimp only
  set stM := v3Run (v3Prob M) θ η T
  have hsum_rew : (M : ℝ) * (∑ r ∈ Finset.Ico 1 T, (stM.c1 r ^ 2 + stM.ic r ^ 2)) / (T : ℝ) ^ 3 -
      (∑ r ∈ Finset.Ico 1 T, (stL.c1 r ^ 2 + stL.ic r ^ 2)) / (T : ℝ) ^ 3 =
      (∑ r ∈ Finset.Ico 1 T, (((M : ℝ) * stM.c1 r ^ 2 - stL.c1 r ^ 2) + ((M : ℝ) * stM.ic r ^ 2 - stL.ic r ^ 2))) / (T : ℝ) ^ 3 := by
    rw [← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; apply Finset.sum_congr rfl; intro r _; ring
  rw [hsum_rew, abs_div, abs_of_pos hT3_pos]
  have hpt : ∀ r ∈ Finset.Ico 1 T,
      |((M : ℝ) * stM.c1 r ^ 2 - stL.c1 r ^ 2) + ((M : ℝ) * stM.ic r ^ 2 - stL.ic r ^ 2)| ≤
      2 * (B * (2 * L + B)) / (M : ℝ) := by
    intro r hr; simp only [Finset.mem_Ico] at hr
    have hBr := hB M hTM r (by omega)
    have hmem : r ∈ Finset.range (T + 1) := Finset.mem_range.mpr (by omega)
    have hLr : |stL.c1 r| + |stL.ic r| ≤ L :=
      Finset.single_le_sum (f := fun k => |stL.c1 k| + |stL.ic k|) (fun k _ => by positivity) hmem
    have hsq_diff : ∀ x y : ℝ, |Real.sqrt (M : ℝ) * x - y| ≤ B / (M : ℝ) → |y| ≤ L →
        |(M : ℝ) * x ^ 2 - y ^ 2| ≤ B * (2 * L + B) / (M : ℝ) := by
      intro x y hxy hy
      have hfac : (M : ℝ) * x ^ 2 - y ^ 2 = (Real.sqrt (M : ℝ) * x - y) * (Real.sqrt (M : ℝ) * x + y) := by
        have hsq : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt (le_of_lt hM_pos)
        nlinarith only [hsq]
      rw [hfac, abs_mul]
      have hsum_le : |Real.sqrt (M : ℝ) * x + y| ≤ 2 * L + B := by
        have h1 : |Real.sqrt (M : ℝ) * x + y| ≤ |Real.sqrt (M : ℝ) * x - y| + |2 * y| := by
          simpa [show Real.sqrt (M : ℝ) * x + y = (Real.sqrt (M : ℝ) * x - y) + 2 * y by ring] using
            abs_add_le (Real.sqrt (M : ℝ) * x - y) (2 * y)
        have h2 : |2 * y| = 2 * |y| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hBM : B / (M : ℝ) ≤ B := div_le_self hB_nn hM_ge1
        linarith only [h1, h2, hxy, hy, hBM]
      have hm := mul_le_mul hxy hsum_le (abs_nonneg _) (div_nonneg hB_nn (le_of_lt hM_pos))
      linarith only [hm, show B / (M : ℝ) * (2 * L + B) = B * (2 * L + B) / (M : ℝ) by ring]
    have hc1 := hsq_diff (stM.c1 r) (stL.c1 r) hBr.2.2.1 (by linarith [abs_nonneg (stL.ic r)])
    have hic := hsq_diff (stM.ic r) (stL.ic r) hBr.2.2.2.2 (by linarith [abs_nonneg (stL.c1 r)])
    have htri := abs_add_le ((M : ℝ) * stM.c1 r ^ 2 - stL.c1 r ^ 2) ((M : ℝ) * stM.ic r ^ 2 - stL.ic r ^ 2)
    have h2eq : 2 * (B * (2 * L + B)) / (M : ℝ) = B * (2 * L + B) / (M : ℝ) + B * (2 * L + B) / (M : ℝ) := by ring
    linarith only [htri, hc1, hic, h2eq]
  have hsum_le : |∑ r ∈ Finset.Ico 1 T, (((M : ℝ) * stM.c1 r ^ 2 - stL.c1 r ^ 2) + ((M : ℝ) * stM.ic r ^ 2 - stL.ic r ^ 2))| ≤
      2 * (T : ℝ) * (B * (2 * L + B)) / (M : ℝ) := by
    calc |∑ r ∈ Finset.Ico 1 T, (((M : ℝ) * stM.c1 r ^ 2 - stL.c1 r ^ 2) + ((M : ℝ) * stM.ic r ^ 2 - stL.ic r ^ 2))|
        ≤ ∑ r ∈ Finset.Ico 1 T, |((M : ℝ) * stM.c1 r ^ 2 - stL.c1 r ^ 2) + ((M : ℝ) * stM.ic r ^ 2 - stL.ic r ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.Ico 1 T, (2 * (B * (2 * L + B)) / (M : ℝ)) := Finset.sum_le_sum hpt
      _ = ((T - 1 : Nat) : ℝ) * (2 * (B * (2 * L + B)) / (M : ℝ)) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (T : ℝ) * (2 * (B * (2 * L + B)) / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le T 1)) (by positivity)
      _ = 2 * (T : ℝ) * (B * (2 * L + B)) / (M : ℝ) := by ring
  have hdiv := div_le_div_of_nonneg_right hsum_le (le_of_lt hT3_pos)
  have hC_eq : (2 * (T : ℝ) * (B * (2 * L + B)) / (M : ℝ)) / (T : ℝ) ^ 3 = C / (M : ℝ) := by
    simp only [C]; ring
  linarith only [hdiv, hC_eq]

/-- **EXACT NONLINEAR FINITE-`M` DOMINANCE OVER BHT'S `4/27` CONSTANT (Pure Standard Axioms):**
    For EVERY `R ≥ 10000` (`T = 2 * R`), there exists an explicit brickwork schedule `θ` AND an
    explicit threshold `M₀ : Nat` such that for EVERY finite alphabet size `M ≥ M₀`, the **EXACT
    NONLINEAR FINITE-`M` 5-STATE UNITARY V3 DYNAMICS** (`v3Run (v3Prob M) θ (singleSwapEta (2*R)) (2*R)`)
    achieves collision probability strictly beating BHT's `(4 / 27) * (2 * R)^3 / M`:
      `v3FiniteMCollProb M (2 * R) θ ≥ (1485 / 10000) * (2 * R)^3 / M > (4 / 27) * (2 * R)^3 / M`! -/
theorem stagCDF_finiteM_strictly_beats_BHT_4_27 (R : Nat) (hR : 10000 ≤ R) :
    ∃ (θ : Nat → Nat → ℝ) (M₀ : Nat), ∀ M : Nat, M₀ ≤ M →
      (4 / 27 : ℝ) * ((2 * R : Nat) : ℝ) ^ 3 / (M : ℝ) < v3FiniteMCollProb M (2 * R) θ ∧
      (1485 / 10000 : ℝ) * ((2 * R : Nat) : ℝ) ^ 3 / (M : ℝ) ≤ v3FiniteMCollProb M (2 * R) θ := by
  rcases stagCDF_strictly_beats_BHT_4_27 R hR with ⟨θ, _, _, h1486⟩
  rcases v3FiniteM_lin_err_bound (T := 2 * R) (by omega) θ with ⟨C, hC_nn, hC⟩
  refine ⟨θ, max (2 * R) (Nat.ceil (10000 * C) + 1), fun M hM => ?_⟩
  have hTM : 2 * R ≤ M := le_trans (le_max_left _ _) hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hT3_pos : (0 : ℝ) < ((2 * R : Nat) : ℝ) ^ 3 := by
    have : (0 : ℝ) < ((2 * R : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * R)
    positivity
  have herr := hC M hTM
  have hCM : C / (M : ℝ) ≤ 1 / 10000 := by
    rw [div_le_div_iff₀ hM_pos (by norm_num)]
    have h1 : 10000 * C ≤ (Nat.ceil (10000 * C) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (10000 * C) + 1 : Nat) ≤ M := le_trans (le_max_right _ _) hM
    have h3 : (Nat.ceil (10000 * C) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h2
    linarith only [h1, h3]
  have hlow : (1485 / 10000 : ℝ) ≤ (M : ℝ) * v3FiniteMCollProb M (2 * R) θ / ((2 * R : Nat) : ℝ) ^ 3 := by
    have h1 := (abs_le.mp herr).1
    linarith only [h1, h1486, hCM]
  have hmain : (1485 / 10000 : ℝ) * ((2 * R : Nat) : ℝ) ^ 3 / (M : ℝ) ≤ v3FiniteMCollProb M (2 * R) θ := by
    have h1 := (le_div_iff₀ hT3_pos).mp hlow
    have h2 : (1485 / 10000 : ℝ) * ((2 * R : Nat) : ℝ) ^ 3 ≤ v3FiniteMCollProb M (2 * R) θ * (M : ℝ) := by
      linarith only [h1]
    exact (div_le_iff₀ hM_pos).mpr h2
  have hstrict : (4 / 27 : ℝ) * ((2 * R : Nat) : ℝ) ^ 3 / (M : ℝ) <
      (1485 / 10000 : ℝ) * ((2 * R : Nat) : ℝ) ^ 3 / (M : ℝ) := by
    apply div_lt_div_of_pos_right _ hM_pos
    exact mul_lt_mul_of_pos_right (by norm_num) hT3_pos
  exact ⟨lt_of_lt_of_le hstrict hmain, hmain⟩

end QROMExactConstants.CoherentDynamicTableBHT
