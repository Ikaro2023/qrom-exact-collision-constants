/-
Regime2UncomputationBarrierAndTwoNinths.lean
Round 17 (Module 29) — Exact Phase-2 Uncomputation Barrier, Optimal `3/2` Quantum Hyperplane MGF,
and Exact Regime-1 vs Regime-2 Frozen-Table Phase Transitions (`4/27` and `2/9 < 8/27`)!

Proved exclusively in pure standard axioms (`[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `Lean.ofReduceBool`, zero `native_decide`, zero custom axioms).

Main theorems formalized directly on the literal standard `n`-bit bitstring XOR-QROM
(`stdBitstringXorOracle n` / `execStdBitstringXorQROM n`):

  1. **Part 1 — Universal Fixed-Target Phase-2 Uncomputation Barrier (`unconditional_std_xor_qrom_target_search_barrier`):**
     For EVERY `n, k : Nat`, EVERY finite workspace `A_alg` and domain `X`, EVERY target set
     `A : Finset (Fin n → Bool)`, EVERY `η ≥ 0` bounding `∀ γ ≠ 0, |∑_{h ∈ A} χ_γ(h)| ≤ η * |A|`,
     EVERY unitary algorithm `(U_init, U)`, EVERY normalized `v₀`, and EVERY output map `out : A_alg → X`:
       `stdTargetFindProb A out (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) k)`
       `  ≤ (|A| / 2^n) * (1 + k * √(1 + η)) ^ 2`.
     Equivalently, in terms of the maximum affine hyperplane count `H_max(A)` (`∀ γ ≠ 0, |A| + |S_A(γ)| ≤ 2 * H_max`):
       `stdTargetFindProb A out ψ_k ≤ (√(|A| / 2^n) + k * √(2 * H_max / 2^n)) ^ 2`.
     Consequence: for Fourier-pseudorandom targets (`η → 0`, Regime 2), the leading coefficient is
     `1 · k^2 · p` (matching 2-query-per-step Grover — proving uncomputation is unavoidable), whereas
     for subgroup/hyperplane targets (`η = 1`, Regime 1) it is `2 · k^2 · p` (achieved by Round 16
     Subspace-`|W⟩` Super-BHT).

  2. **Part 2 — Exact Optimal `3/2` Quantum Hyperplane MGF Operator & Multi-Slot Chernoff Bound:**
     For ANY `u ≥ 1`, let `a = u^4` and `b(u) = ((a - 1) + √((a - 1)^2 + 16 * a)) / 4`.
     We prove:
     - Exact algebraic characterization: `2 * b^2 - (a - 1) * b - 2 * a = 0`, `(a + 1)/2 ≤ b ≤ a`, `1 ≤ b`.
     - Zero-calculus polynomial rate bound (`optB_le_cube_mul`):
         `b(u) ≤ u^3 * (1 + (u - 1)^3 / 2)` for EVERY `u ≥ 1`!
       (Asymptotic rate `log(b(e^{λ/2})) / λ = 3/2 + O(λ^2)`, strictly beating both the golden-ratio
       rate `φ = (1 + √5)/2 ≈ 1.618034` of the raw compressed-oracle potential and Round 14's `1.5656`!)
     - Exact 4-projector orthogonal decomposition `(P₀, P_β, P_+, P_-)` on each slot and exact 1-slot
       operator bound (`optSlotQuad_xor_le`), lifted cleanly to `execStdBitstringXorQROM` across all
       slots (`unconditional_std_xor_qrom_opt_hyperplane_mgf` & `unconditional_std_xor_qrom_opt_hyperplane_chernoff`):
         `Pr_{D ~ comp(ψ_m)}[∃ β ≠ 0, max(r_+(D, β), r_-(D, β)) ≥ k] ≤ 2 * (2^n - 1) * b(u)^m / u^(4 * k)`.

  3. **Part 3 — Exact Truth-to-Compressed Readable-Table Transfer (`readable_table_truth_to_comp_bound`):**
     For ANY truth-basis global state `ψ` and ANY classical readout declaring a table `tab(a)` of at
     most `s_max` distinct input-output pairs `(x_i, y_i)`, the probability that ALL declared pairs are
     genuine (`H(x_i) = y_i`) AND satisfy any monotone compressed-database predicate `E` obeys:
       `√(validTableEventProb tab E ψ) ≤ √(compEventProb E ψ) + √(s_max / 2^n)`.

  4. **Part 4 — Headline Regime-2 vs Regime-1 Frozen-Table Phase-Transition Theorems:**
     - **Exact Quantum-Prepared Frozen-Table Ceiling (`quantum_prepared_frozen_table_two_ninths_bound`):**
       For ANY two-region frozen-table collision algorithm (`m` quantum XOR-QROM queries on `X₁`
       producing a classical table of `≤ m` distinct records, followed by `k = T - m` quantum XOR-QROM
       queries on independent `X₂` searching for a cross-collision), for EVERY `u > 1` and threshold `B`:
         `twoRegionCrossCollProb ≤ (√(m / 2^n) + k * √(B / 2^n))^2 + (√(2*(2^n - 1)*b(u)^m / u^(2*B)) + √(m / 2^n))^2`.
       Setting `B = (3/2 + ε) m` and maximizing `m (T - m)^2 ≤ (4/27) T^3` gives the Regime-2 ceiling
       **`(2/9 + o(1)) * T^3 / 2^n`** (`2/9 = 0.2222... < 8/27 = 0.2963...`, a strict 25% quantum-prepared
       phase separation below Regime 1's `8/27`!), including a certified concrete cryptographic theorem
       at `n = 256, T = 2^64` (`≤ (223 / 1000) * T^3 / 2^n < (8/27) * T^3 / 2^n`).
     - **Exact `4/27` vs `8/27` Classical-Table Ceiling Comparison & Clipped-Subspace Crossover Curve
       (`clipped_subspace_crossover_le_8_27`, `two_ninths_lt_eight_twenty_sevenths`).**
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import QROMExactConstants.FourierBiasChernoffBarrier

namespace QROMExactConstants.Regime2UncomputationBarrierAndTwoNinths

open Matrix BigOperators Real
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.ConcreteMultiSlotQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.ExactPhysical4x4Block
  QROMExactConstants.HypothesisFreeCollisionBound
  QROMExactConstants.StandardOracleCollisionFinding
  QROMExactConstants.FourierBiasChernoffBarrier

/-! ### Part 0: Elementary Helper Lemmas (Minkowski / Triangle Inequality on Finite `ℓ²`) -/

/-- Elementary finite-sum Minkowski inequality:
    `√(∑ i, ‖f i + g i‖²) ≤ √(∑ i, ‖f i‖²) + √(∑ i, ‖g i‖²)`. -/
private lemma sqrt_sum_norm_add_le {ι : Type*} [Fintype ι] (f g : ι → ℂ) :
    Real.sqrt (∑ i : ι, ‖f i + g i‖ ^ 2) ≤
      Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) + Real.sqrt (∑ i : ι, ‖g i‖ ^ 2) := by
  set Sf : ℝ := ∑ i : ι, ‖f i‖ ^ 2
  set Sg : ℝ := ∑ i : ι, ‖g i‖ ^ 2
  have hSf_nn : 0 ≤ Sf := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hSg_nn : 0 ≤ Sg := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hcs : ∑ i : ι, ‖f i‖ * ‖g i‖ ≤ Real.sqrt Sf * Real.sqrt Sg := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun i => ‖f i‖) (fun i => ‖g i‖)
    have hnn : 0 ≤ ∑ i : ι, ‖f i‖ * ‖g i‖ := Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    calc ∑ i : ι, ‖f i‖ * ‖g i‖
        = Real.sqrt ((∑ i : ι, ‖f i‖ * ‖g i‖) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (Sf * Sg) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt Sf * Real.sqrt Sg := Real.sqrt_mul hSf_nn Sg
  have hsum_le : ∑ i : ι, ‖f i + g i‖ ^ 2 ≤ (Real.sqrt Sf + Real.sqrt Sg) ^ 2 := by
    have hpt : ∀ i : ι, ‖f i + g i‖ ^ 2 ≤ ‖f i‖ ^ 2 + 2 * (‖f i‖ * ‖g i‖) + ‖g i‖ ^ 2 := fun i => by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f i) (g i)) 2
      linarith
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => hpt i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hsq_exp : (Real.sqrt Sf + Real.sqrt Sg) ^ 2 = Sf + 2 * (Real.sqrt Sf * Real.sqrt Sg) + Sg := by
      rw [add_sq, Real.sq_sqrt hSf_nn, Real.sq_sqrt hSg_nn]; ring
    linarith
  calc Real.sqrt (∑ i : ι, ‖f i + g i‖ ^ 2)
      ≤ Real.sqrt ((Real.sqrt Sf + Real.sqrt Sg) ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = Real.sqrt Sf + Real.sqrt Sg :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Elementary finite-sum Cauchy-Schwarz in real non-negative form:
    `∑ i, (a i + b i)^2 ≤ (√(∑ a^2) + √(∑ b^2))^2`. -/
private lemma sqrt_sum_real_add_le {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    Real.sqrt (∑ i : ι, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i : ι, a i ^ 2) + Real.sqrt (∑ i : ι, b i ^ 2) := by
  have h := sqrt_sum_norm_add_le (fun i => ((a i : ℝ) : ℂ)) (fun i => ((b i : ℝ) : ℂ))
  have h1 : ∀ i : ι, ‖((a i : ℝ) : ℂ) + ((b i : ℝ) : ℂ)‖ ^ 2 = (a i + b i) ^ 2 := fun i => by
    rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (add_nonneg (ha i) (hb i))]
  have h2 : ∀ i : ι, ‖((a i : ℝ) : ℂ)‖ ^ 2 = a i ^ 2 := fun i => by
    rw [Complex.norm_real, Real.norm_of_nonneg (ha i)]
  have h3 : ∀ i : ι, ‖((b i : ℝ) : ℂ)‖ ^ 2 = b i ^ 2 := fun i => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hb i)]
  simpa only [h1, h2, h3] using h

/-! ### Part 1: Universal Fixed-Target Phase-2 Uncomputation Barrier Directly on `execStdBitstringXorQROM` -/

section FixedTargetPhase2Barrier

variable {A_alg X : Type*} [Fintype A_alg] [DecidableEq A_alg] [Fintype X] [DecidableEq X]

/-- Literal standard-model fixed-target search success probability for a target set
    `A : Finset (Fin n → Bool)` and output extraction map `out : A_alg → X`:
    `Pr_{H ∼ Unif(X → {0,1}^n), measurement}[H (out a) ∈ A]`. -/
noncomputable def stdTargetFindProb {n : Nat} (A : Finset (Fin n → Bool))
    (out : A_alg → X) (ψ : GlobalState A_alg X (Fin n → Bool)) : ℝ :=
  ∑ a : A_alg, ∑ x : X, ∑ y : Fin n → Bool, ∑ H : X → (Fin n → Bool),
    if H (out a) ∈ A then ‖ψ ⟨a, x, y, H⟩‖ ^ 2 else 0

/-- Exact Fourier sum of target set `A` at character `γ`: `S_A(γ) = ∑_{h ∈ A} (-1)^{⟨γ, h⟩}`. -/
def targetFourierSum (n : Nat) (A : Finset (Fin n → Bool)) (γ : Fin n → Bool) : ℝ :=
  ∑ h ∈ A, bitstringXorChar n γ h

/-- Exact hyperplane identity: for EVERY `γ : Fin n → Bool`,
    - `|A| + S_A(γ) = 2 * |{h ∈ A : χ_γ(h) = 1}|`,
    - `|A| - S_A(γ) = 2 * |{h ∈ A : χ_γ(h) = -1}|`,
    and therefore `|A| + |S_A(γ)| = 2 * max(|A ∩ H_+|, |A ∩ H_-|)`. -/
theorem target_card_add_abs_fourier_eq_two_max_hyperplane (n : Nat)
    (A : Finset (Fin n → Bool)) (γ : Fin n → Bool) :
    (A.card : ℝ) + |targetFourierSum n A γ| =
      2 * max (((A.filter (fun h => bitstringXorChar n γ h = 1)).card : ℝ))
              (((A.filter (fun h => bitstringXorChar n γ h = -1)).card : ℝ)) := by
  set Ap := A.filter (fun h => bitstringXorChar n γ h = 1)
  set Am := A.filter (fun h => bitstringXorChar n γ h = -1)
  have hpart : ∀ h ∈ A, bitstringXorChar n γ h = 1 ∨ bitstringXorChar n γ h = -1 := fun h _ =>
    sq_eq_one_iff.mp (bitstringXorChar_sq n γ h)
  have hAm_eq : Am = A.filter (fun h => ¬(bitstringXorChar n γ h = 1)) := by
    ext h; simp only [Am, Finset.mem_filter]
    constructor
    · rintro ⟨hA, hm⟩; exact ⟨hA, by linarith⟩
    · rintro ⟨hA, hne⟩
      rcases hpart h hA with h1 | hm
      · exact absurd h1 hne
      · exact ⟨hA, hm⟩
  have hcard_sum : (Ap.card : ℝ) + (Am.card : ℝ) = (A.card : ℝ) := by
    rw [hAm_eq]
    exact_mod_cast Finset.filter_card_add_filter_neg_card_eq_card (s := A) (fun h => bitstringXorChar n γ h = 1)
  have hsum_eq : targetFourierSum n A γ = (Ap.card : ℝ) - (Am.card : ℝ) := by
    unfold targetFourierSum
    rw [← Finset.sum_filter_add_sum_filter_not A (fun h => bitstringXorChar n γ h = 1)]
    rw [← hAm_eq]
    have hp : ∑ h ∈ Ap, bitstringXorChar n γ h = (Ap.card : ℝ) := by
      have : ∀ h ∈ Ap, bitstringXorChar n γ h = 1 := fun h hh => (Finset.mem_filter.mp hh).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hm : ∑ h ∈ Am, bitstringXorChar n γ h = -(Am.card : ℝ) := by
      have : ∀ h ∈ Am, bitstringXorChar n γ h = -1 := fun h hh => (Finset.mem_filter.mp hh).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hp, hm]; ring
  rw [hsum_eq, ← hcard_sum]
  rcases le_total (Am.card : ℝ) (Ap.card : ℝ) with hle | hle
  · rw [abs_of_nonneg (by linarith), max_eq_left hle]; ring
  · rw [abs_of_nonpos (by linarith), max_eq_right hle]; ring

/-- Hadamard conjugation on the response register preserves `stdTargetFindProb` identically. -/
lemma stdTargetFindProb_hadamardAlg (n : Nat) (A : Finset (Fin n → Bool))
    (out : A_alg → X) (ψ : GlobalState A_alg X (Fin n → Bool)) :
    stdTargetFindProb A out (applyAlgUnitary (hadamardAlg n) ψ) = stdTargetFindProb A out ψ := by
  unfold stdTargetFindProb
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro H _
  by_cases hA : H (out a) ∈ A
  · simp only [if_pos hA]
    have hpt : ∀ c : Fin n → Bool,
        applyAlgUnitary (hadamardAlg n) ψ ⟨a, x, c, H⟩ =
          ∑ y : Fin n → Bool, hadamardY n c y * ψ ⟨a, x, y, H⟩ := fun c =>
      applyAlgUnitary_hadamardAlg n ψ a x c H
    simp_rw [hpt]
    -- Exact Parseval norm preservation of `hadamardY n` (`(hadamardY n)ᴴ * hadamardY n = 1`)
    have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (starRingEnd ℂ z * z).re := fun z => by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp_rw [hnorm_re]
    rw [← Complex.re_sum, ← Complex.re_sum]
    congr 1
    have hexp : ∀ c : Fin n → Bool,
        starRingEnd ℂ (∑ y : Fin n → Bool, hadamardY n c y * ψ ⟨a, x, y, H⟩) *
          (∑ y : Fin n → Bool, hadamardY n c y * ψ ⟨a, x, y, H⟩) =
        ∑ y₁ : Fin n → Bool, ∑ y₂ : Fin n → Bool,
          (starRingEnd ℂ (hadamardY n c y₁) * hadamardY n c y₂) *
            (starRingEnd ℂ (ψ ⟨a, x, y₁, H⟩) * ψ ⟨a, x, y₂, H⟩) := fun c => by
      rw [map_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro y₁ _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y₂ _
      rw [_root_.map_mul]; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ y₁ : Fin n → Bool,
        ∑ c : Fin n → Bool, ∑ y₂ : Fin n → Bool,
          (starRingEnd ℂ (hadamardY n c y₁) * hadamardY n c y₂) *
            (starRingEnd ℂ (ψ ⟨a, x, y₁, H⟩) * ψ ⟨a, x, y₂, H⟩) =
        starRingEnd ℂ (ψ ⟨a, x, y₁, H⟩) * ψ ⟨a, x, y₁, H⟩ := fun y₁ => by
      rw [Finset.sum_comm]
      have hcol : ∀ y₂ : Fin n → Bool,
          ∑ c : Fin n → Bool, (starRingEnd ℂ (hadamardY n c y₁) * hadamardY n c y₂) *
              (starRingEnd ℂ (ψ ⟨a, x, y₁, H⟩) * ψ ⟨a, x, y₂, H⟩) =
            (if y₁ = y₂ then (1 : ℂ) else 0) * (starRingEnd ℂ (ψ ⟨a, x, y₁, H⟩) * ψ ⟨a, x, y₂, H⟩) := fun y₂ => by
        rw [← Finset.sum_mul]
        congr 1
        have hunit : (hadamardY n)ᴴ * hadamardY n = 1 := by
          rw [hadamardY_conjTranspose]; exact hadamardY_mul_self n
        have hent := congrFun (congrFun hunit y₁) y₂
        simpa [Matrix.mul_apply, conjTranspose_apply, one_apply, Complex.star_def] using hent
      simp only [hcol, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner]
  · simp [hA]

/-- Uniform average projection `E_{x₀}` on truth-table slot `x₀`:
    `(slotAvg x₀ φ)(a, x, γ, H) = (1 / 2^n) ∑_{h} φ(a, x, γ, update H x₀ h)`. -/
noncomputable def slotAvg {n : Nat} (x₀ : X) (φ : GlobalState A_alg X (Fin n → Bool)) :
    GlobalState A_alg X (Fin n → Bool) :=
  fun ⟨a, x, γ, H⟩ =>
    (((1 / ((2 ^ n : Nat) : ℝ) : ℝ) : ℂ)) *
      ∑ h : Fin n → Bool, φ ⟨a, x, γ, Function.update H x₀ h⟩

/-- Direct-sum Fourier-commutator progress vector `targetProgVec n A φ`:
    component `(x₀, a, x, γ, H)` equals `1_{H x₀ ∈ A} * (φ - E_{x₀} φ)(a, x, γ, H)`. -/
noncomputable def targetProgVec (n : Nat) (A : Finset (Fin n → Bool))
    (φ : GlobalState A_alg X (Fin n → Bool)) :
    X × A_alg × X × (Fin n → Bool) × (X → Fin n → Bool) → ℂ :=
  fun ⟨x₀, a, x, γ, H⟩ =>
    if H x₀ ∈ A then φ ⟨a, x, γ, H⟩ - slotAvg x₀ φ ⟨a, x, γ, H⟩ else 0

/-- Direct-sum L2 norm `targetProgNorm n A φ = √(∑ ‖targetProgVec n A φ‖²)`. -/
noncomputable def targetProgNorm (n : Nat) (A : Finset (Fin n → Bool))
    (φ : GlobalState A_alg X (Fin n → Bool)) : ℝ :=
  Real.sqrt (∑ p : X × A_alg × X × (Fin n → Bool) × (X → Fin n → Bool),
    ‖targetProgVec n A φ p‖ ^ 2)

omit [Fintype A_alg] [DecidableEq A_alg] [Fintype X] in
/-- `slotAvg` fixes any state independent of `H` (such as `applyAlgUnitary U_init (uniformInitState v₀)`). -/
lemma slotAvg_of_const_H {n : Nat} (x₀ : X) (φ : GlobalState A_alg X (Fin n → Bool))
    (hconst : ∀ a x γ H₁ H₂, φ ⟨a, x, γ, H₁⟩ = φ ⟨a, x, γ, H₂⟩) :
    slotAvg x₀ φ = φ := by
  funext ⟨a, x, γ, H⟩
  unfold slotAvg; dsimp only
  have hpt : ∀ h : Fin n → Bool, φ ⟨a, x, γ, Function.update H x₀ h⟩ = φ ⟨a, x, γ, H⟩ :=
    fun h => hconst a x γ _ _
  simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin n → Bool) : ℂ) = (((2 ^ n : Nat) : ℝ) : ℂ) := by
    simp [Fintype.card_fun]
  have hpos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  rw [hcard, ← mul_assoc, ← Complex.ofReal_mul]
  have h1 : (1 / ((2 ^ n : Nat) : ℝ)) * ((2 ^ n : Nat) : ℝ) = 1 := by field_simp [ne_of_gt hpos]
  rw [h1]; simp

omit [DecidableEq A_alg] in
lemma targetProgNorm_init_eq_zero (n : Nat) (A : Finset (Fin n → Bool))
    (U_init : Matrix (AlgIdx A_alg X (Fin n → Bool)) (AlgIdx A_alg X (Fin n → Bool)) ℂ)
    (v₀ : AlgIdx A_alg X (Fin n → Bool) → ℂ) :
    targetProgNorm n A (applyAlgUnitary U_init (uniformInitState v₀)) = 0 := by
  have hconst : ∀ a x γ H₁ H₂,
      applyAlgUnitary U_init (uniformInitState v₀) ⟨a, x, γ, H₁⟩ =
        applyAlgUnitary U_init (uniformInitState v₀) ⟨a, x, γ, H₂⟩ := by
    intro a x γ H₁ H₂
    unfold applyAlgUnitary uniformInitState; rfl
  have hzero : ∀ p, targetProgVec n A (applyAlgUnitary U_init (uniformInitState v₀)) p = 0 := by
    rintro ⟨x₀, a, x, γ, H⟩
    unfold targetProgVec; dsimp only
    rw [slotAvg_of_const_H x₀ _ hconst, sub_self, ite_self]
  unfold targetProgNorm
  simp_rw [hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, Real.sqrt_zero]

omit [DecidableEq A_alg] in
/-- `slotAvg x₀` commutes with every algorithm-side matrix `applyAlgUnitary U`. -/
lemma slotAvg_applyAlgUnitary {n : Nat} (x₀ : X)
    (U : Matrix (AlgIdx A_alg X (Fin n → Bool)) (AlgIdx A_alg X (Fin n → Bool)) ℂ)
    (φ : GlobalState A_alg X (Fin n → Bool)) :
    slotAvg x₀ (applyAlgUnitary U φ) = applyAlgUnitary U (slotAvg x₀ φ) := by
  funext ⟨a, x, γ, H⟩
  unfold slotAvg applyAlgUnitary; dsimp only
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [← Finset.mul_sum]; ring

/-- Algorithm unitaries preserve `targetProgNorm n A` identically. -/
lemma targetProgNorm_applyAlgUnitary (n : Nat) (A : Finset (Fin n → Bool))
    (U : Matrix (AlgIdx A_alg X (Fin n → Bool)) (AlgIdx A_alg X (Fin n → Bool)) ℂ)
    (hU : Uᴴ * U = 1) (φ : GlobalState A_alg X (Fin n → Bool)) :
    targetProgNorm n A (applyAlgUnitary U φ) = targetProgNorm n A φ := by
  unfold targetProgNorm
  congr 1
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x₀ _
  let ψ : GlobalState A_alg X (Fin n → Bool) := fun s =>
    if s.2.2.2 x₀ ∈ A then φ s - slotAvg x₀ φ s else 0
  have hL : ∀ s : A_alg × X × (Fin n → Bool) × (X → Fin n → Bool),
      targetProgVec n A (applyAlgUnitary U φ) (x₀, s) = applyAlgUnitary U ψ s := by
    rintro ⟨a, x, γ, H⟩
    unfold targetProgVec ψ; dsimp only
    rw [slotAvg_applyAlgUnitary]
    by_cases hA : H x₀ ∈ A
    · rw [if_pos hA]
      unfold applyAlgUnitary; dsimp only
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro p _
      simp only [if_pos hA]; ring
    · rw [if_neg hA]
      unfold applyAlgUnitary; dsimp only
      symm; apply Finset.sum_eq_zero; intro p _
      simp [hA]
  have hR : ∀ s : A_alg × X × (Fin n → Bool) × (X → Fin n → Bool),
      targetProgVec n A φ (x₀, s) = ψ s := fun _ => rfl
  simp_rw [hL, hR]
  exact applyAlgUnitary_norm_sq U hU ψ

/-- Exact 1-slot Bessel / Parseval inequality for two orthonormal functions `1` and `χ` (`χ² = 1, ∑ χ = 0`):
    `M * (‖c₀‖² + ‖c₁‖²) ≤ ∑_h ‖f h‖²` where `c₀ = (1/M) ∑_h f h`, `c₁ = (1/M) ∑_h χ h * f h`. -/
private lemma bessel_two_chars {Y : Type*} [Fintype Y] [Nonempty Y]
    (χ : Y → ℝ) (hχ_sq : ∀ y, χ y ^ 2 = 1) (hχ_bal : ∑ y : Y, χ y = 0) (f : Y → ℂ) :
    let M : ℝ := (Fintype.card Y : ℝ)
    let c₀ : ℂ := ((1 / M : ℝ) : ℂ) * ∑ y : Y, f y
    let c₁ : ℂ := ((1 / M : ℝ) : ℂ) * ∑ y : Y, ((χ y : ℝ) : ℂ) * f y
    M * (‖c₀‖ ^ 2 + ‖c₁‖ ^ 2) ≤ ∑ y : Y, ‖f y‖ ^ 2 := by
  dsimp only
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  set c₀ : ℂ := ((1 / M : ℝ) : ℂ) * ∑ y : Y, f y
  set c₁ : ℂ := ((1 / M : ℝ) : ℂ) * ∑ y : Y, ((χ y : ℝ) : ℂ) * f y
  have hsum_f : ∑ y : Y, f y = ((M : ℝ) : ℂ) * c₀ := by
    simp only [c₀, ← mul_assoc, ← Complex.ofReal_mul]
    have : M * (1 / M) = 1 := by field_simp [hM_ne]
    rw [this]; simp
  have hsum_cf : ∑ y : Y, ((χ y : ℝ) : ℂ) * f y = ((M : ℝ) : ℂ) * c₁ := by
    simp only [c₁, ← mul_assoc, ← Complex.ofReal_mul]
    have : M * (1 / M) = 1 := by field_simp [hM_ne]
    rw [this]; simp
  -- Non-negativity of `∑_y ‖f y - c₀ - χ y * c₁‖²` expands identically to `∑ ‖f y‖² - M (‖c₀‖² + ‖c₁‖²)`!
  have hnn : 0 ≤ ∑ y : Y, ‖f y - c₀ - ((χ y : ℝ) : ℂ) * c₁‖ ^ 2 :=
    Finset.sum_nonneg (fun y _ => sq_nonneg _)
  have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (starRingEnd ℂ z * z).re := fun z => by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hexp_pt : ∀ y : Y,
      starRingEnd ℂ (f y - c₀ - ((χ y : ℝ) : ℂ) * c₁) * (f y - c₀ - ((χ y : ℝ) : ℂ) * c₁) =
      starRingEnd ℂ (f y) * f y + starRingEnd ℂ c₀ * c₀ + starRingEnd ℂ c₁ * c₁
      - starRingEnd ℂ c₀ * f y - starRingEnd ℂ (f y) * c₀
      - starRingEnd ℂ c₁ * (((χ y : ℝ) : ℂ) * f y) - starRingEnd ℂ (((χ y : ℝ) : ℂ) * f y) * c₁
      + ((χ y : ℝ) : ℂ) * (starRingEnd ℂ c₀ * c₁ + starRingEnd ℂ c₁ * c₀) := by
    intro y
    have hsqc : ((χ y : ℝ) : ℂ) * ((χ y : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← sq, hχ_sq y]; simp
    simp only [map_sub, _root_.map_mul, Complex.conj_ofReal]
    linear_combination (starRingEnd ℂ c₁ * c₁) * hsqc
  have hsum_ident :
      ∑ y : Y, ‖f y - c₀ - ((χ y : ℝ) : ℂ) * c₁‖ ^ 2 =
        (∑ y : Y, ‖f y‖ ^ 2) - M * (‖c₀‖ ^ 2 + ‖c₁‖ ^ 2) := by
    simp_rw [hnorm_re, hexp_pt]
    rw [← Complex.re_sum, ← Complex.re_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    have hbal_c : ∑ y : Y, ((χ y : ℝ) : ℂ) = 0 := by rw [← Complex.ofReal_sum, hχ_bal]; simp
    have hsum_conj_f : ∑ y : Y, starRingEnd ℂ (f y) = ((M : ℝ) : ℂ) * starRingEnd ℂ c₀ := by
      rw [← map_sum, hsum_f, _root_.map_mul, Complex.conj_ofReal]
    have hsum_conj_cf : ∑ y : Y, starRingEnd ℂ (((χ y : ℝ) : ℂ) * f y) = ((M : ℝ) : ℂ) * starRingEnd ℂ c₁ := by
      rw [← map_sum, hsum_cf, _root_.map_mul, Complex.conj_ofReal]
    rw [hsum_f, hsum_cf, hsum_conj_f, hsum_conj_cf, hbal_c, zero_mul, add_zero]
    have hM_c : (Fintype.card Y : ℂ) = ((M : ℝ) : ℂ) := rfl
    rw [hM_c]
    have halg : (∑ y : Y, starRingEnd ℂ (f y) * f y) + ((M : ℝ) : ℂ) * (starRingEnd ℂ c₀ * c₀) +
        ((M : ℝ) : ℂ) * (starRingEnd ℂ c₁ * c₁) - starRingEnd ℂ c₀ * (((M : ℝ) : ℂ) * c₀) -
        ((M : ℝ) : ℂ) * starRingEnd ℂ c₀ * c₀ - starRingEnd ℂ c₁ * (((M : ℝ) : ℂ) * c₁) -
        ((M : ℝ) : ℂ) * starRingEnd ℂ c₁ * c₁ =
        (∑ y : Y, starRingEnd ℂ (f y) * f y) -
          ((M : ℝ) : ℂ) * (starRingEnd ℂ c₀ * c₀ + starRingEnd ℂ c₁ * c₁) := by ring
    rw [halg, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_re]
  linarith

/-- Local 1-slot commutator norm bound: for fixed `γ ≠ 0` and any `f : (Fin n → Bool) → ℂ`,
    with `c₀ = (1/2^n) ∑ f`, `c_γ = (1/2^n) ∑ χ_γ * f`:
      `∑_{h ∈ A} ‖χ_γ(h) * c₀ - c_γ‖² ≤ ((|A| + |S_A(γ)|) / 2^n) * ∑_h ‖f h‖²`. -/
private lemma local_commutator_bound (n : Nat) (A : Finset (Fin n → Bool))
    (γ : Fin n → Bool) (hγ : γ ≠ fun _ => false) (f : (Fin n → Bool) → ℂ) :
    let N : ℝ := ((2 ^ n : Nat) : ℝ)
    let c₀ : ℂ := ((1 / N : ℝ) : ℂ) * ∑ h : Fin n → Bool, f h
    let cγ : ℂ := ((1 / N : ℝ) : ℂ) * ∑ h : Fin n → Bool, ((bitstringXorChar n γ h : ℝ) : ℂ) * f h
    ∑ h ∈ A, ‖((bitstringXorChar n γ h : ℝ) : ℂ) * c₀ - cγ‖ ^ 2 ≤
      (((A.card : ℝ) + |targetFourierSum n A γ|) / N) * ∑ h : Fin n → Bool, ‖f h‖ ^ 2 := by
  dsimp only
  set N : ℝ := ((2 ^ n : Nat) : ℝ)
  have hN_pos : 0 < N := by positivity
  set c₀ : ℂ := ((1 / N : ℝ) : ℂ) * ∑ h : Fin n → Bool, f h
  set cγ : ℂ := ((1 / N : ℝ) : ℂ) * ∑ h : Fin n → Bool, ((bitstringXorChar n γ h : ℝ) : ℂ) * f h
  -- First check `bitstringXorChar n γ` is balanced because `γ ≠ 0`
  have hbal : ∑ h : Fin n → Bool, bitstringXorChar n γ h = 0 := by
    rcases bitstringXorChar_balanced n γ with htriv | h0
    · exfalso
      have hex : ∃ k : Fin n, γ k = true := by
        by_contra h; push_neg at h; apply hγ; funext k
        cases hk : γ k
        · rfl
        · exact absurd hk (h k)
      rcases hex with ⟨k₀, hk₀⟩
      let y₀ : Fin n → Bool := fun k => if k = k₀ then true else false
      have h1 := htriv y₀
      unfold bitstringXorChar at h1
      have hf : Finset.univ.filter (fun k : Fin n => γ k && y₀ k) = {k₀} := by
        ext k; simp only [y₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hk : k = k₀
        · subst hk; simp [hk₀]
        · simp [hk]
      rw [hf] at h1; norm_num at h1
    · exact h0
  -- Expand `∑_{h ∈ A} ‖χ_γ(h) c₀ - c_γ‖² = |A| (‖c₀‖² + ‖c_γ‖²) - 2 S_A(γ) Re(conj c₀ * c_γ)`
  have hpt : ∀ h : Fin n → Bool,
      ‖((bitstringXorChar n γ h : ℝ) : ℂ) * c₀ - cγ‖ ^ 2 =
        ‖c₀‖ ^ 2 + ‖cγ‖ ^ 2 - 2 * bitstringXorChar n γ h * (starRingEnd ℂ c₀ * cγ).re := by
    intro h
    have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (starRingEnd ℂ z * z).re := fun z => by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hnorm_re, hnorm_re c₀, hnorm_re cγ]
    have hsqc : ((bitstringXorChar n γ h : ℝ) : ℂ) * ((bitstringXorChar n γ h : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← sq, bitstringXorChar_sq n γ h]; simp
    have hexp : starRingEnd ℂ (((bitstringXorChar n γ h : ℝ) : ℂ) * c₀ - cγ) *
        (((bitstringXorChar n γ h : ℝ) : ℂ) * c₀ - cγ) =
        starRingEnd ℂ c₀ * c₀ + starRingEnd ℂ cγ * cγ -
          ((bitstringXorChar n γ h : ℝ) : ℂ) * (starRingEnd ℂ c₀ * cγ + starRingEnd ℂ cγ * c₀) := by
      simp only [map_sub, _root_.map_mul, Complex.conj_ofReal]
      linear_combination (starRingEnd ℂ c₀ * c₀) * hsqc
    rw [hexp, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.add_re]
    have hconj_re : (starRingEnd ℂ cγ * c₀).re = (starRingEnd ℂ c₀ * cγ).re := by
      have h1 : starRingEnd ℂ (starRingEnd ℂ c₀ * cγ) = starRingEnd ℂ cγ * c₀ := by
        simp [_root_.map_mul, mul_comm]
      rw [← h1, Complex.conj_re]
    rw [hconj_re]; ring
  have hsum_A : ∑ h ∈ A, ‖((bitstringXorChar n γ h : ℝ) : ℂ) * c₀ - cγ‖ ^ 2 =
      (A.card : ℝ) * (‖c₀‖ ^ 2 + ‖cγ‖ ^ 2) -
        2 * targetFourierSum n A γ * (starRingEnd ℂ c₀ * cγ).re := by
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    unfold targetFourierSum
    have hr : ∑ h ∈ A, 2 * bitstringXorChar n γ h * (starRingEnd ℂ c₀ * cγ).re =
        2 * (∑ h ∈ A, bitstringXorChar n γ h) * (starRingEnd ℂ c₀ * cγ).re := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hr]
  -- Bound `-2 S_A(γ) Re(conj c₀ * c_γ) ≤ |S_A(γ)| * (‖c₀‖² + ‖c_γ‖²)`
  have hcross : -2 * targetFourierSum n A γ * (starRingEnd ℂ c₀ * cγ).re ≤
      |targetFourierSum n A γ| * (‖c₀‖ ^ 2 + ‖cγ‖ ^ 2) := by
    have hre_le : |(starRingEnd ℂ c₀ * cγ).re| ≤ ‖c₀‖ * ‖cγ‖ := by
      calc |(starRingEnd ℂ c₀ * cγ).re|
          ≤ Complex.abs (starRingEnd ℂ c₀ * cγ) := Complex.abs_re_le_abs _
        _ = ‖starRingEnd ℂ c₀ * cγ‖ := (Complex.norm_eq_abs _).symm
        _ = ‖starRingEnd ℂ c₀‖ * ‖cγ‖ := norm_mul _ _
        _ = ‖c₀‖ * ‖cγ‖ := by rw [Complex.norm_eq_abs, Complex.abs_conj, ← Complex.norm_eq_abs]
    have hamgm : 2 * (‖c₀‖ * ‖cγ‖) ≤ ‖c₀‖ ^ 2 + ‖cγ‖ ^ 2 := by nlinarith [sq_nonneg (‖c₀‖ - ‖cγ‖)]
    have habs : |-2 * targetFourierSum n A γ * (starRingEnd ℂ c₀ * cγ).re| ≤
        |targetFourierSum n A γ| * (‖c₀‖ ^ 2 + ‖cγ‖ ^ 2) := by
      rw [abs_mul, abs_mul, abs_neg, abs_two]
      have h1 : 2 * |targetFourierSum n A γ| * |(starRingEnd ℂ c₀ * cγ).re| ≤
          2 * |targetFourierSum n A γ| * (‖c₀‖ * ‖cγ‖) :=
        mul_le_mul_of_nonneg_left hre_le (by positivity)
      have h2 : 2 * |targetFourierSum n A γ| * (‖c₀‖ * ‖cγ‖) ≤
          |targetFourierSum n A γ| * (‖c₀‖ ^ 2 + ‖cγ‖ ^ 2) := by
        nlinarith [abs_nonneg (targetFourierSum n A γ)]
      exact le_trans h1 h2
    exact le_trans (le_abs_self _) habs
  -- Apply exact 2-character Bessel inequality
  have hbessel := bessel_two_chars (bitstringXorChar n γ) (bitstringXorChar_sq n γ) hbal f
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = N := by simp [N]
  rw [hcard] at hbessel
  have hsum_le1 : ∑ h ∈ A, ‖((bitstringXorChar n γ h : ℝ) : ℂ) * c₀ - cγ‖ ^ 2 ≤
      ((A.card : ℝ) + |targetFourierSum n A γ|) * (‖c₀‖ ^ 2 + ‖cγ‖ ^ 2) := by
    linarith [hsum_A, hcross]
  have hcn_nn : 0 ≤ (A.card : ℝ) + |targetFourierSum n A γ| := add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hcc_le : ‖c₀‖ ^ 2 + ‖cγ‖ ^ 2 ≤ (∑ h : Fin n → Bool, ‖f h‖ ^ 2) / N := by
    rw [le_div_iff₀ hN_pos]; linarith
  calc ∑ h ∈ A, ‖((bitstringXorChar n γ h : ℝ) : ℂ) * c₀ - cγ‖ ^ 2
      ≤ ((A.card : ℝ) + |targetFourierSum n A γ|) * (‖c₀‖ ^ 2 + ‖cγ‖ ^ 2) := hsum_le1
    _ ≤ ((A.card : ℝ) + |targetFourierSum n A γ|) * ((∑ h : Fin n → Bool, ‖f h‖ ^ 2) / N) :=
        mul_le_mul_of_nonneg_left hcc_le hcn_nn
    _ = (((A.card : ℝ) + |targetFourierSum n A γ|) / N) * ∑ h : Fin n → Bool, ‖f h‖ ^ 2 := by ring

omit [DecidableEq A_alg] in
/-- Exact one-query Fourier-commutator step bound on `targetProgNorm n A`:
    if `∀ γ ≠ 0, (A.card : ℝ) + |targetFourierSum n A γ| ≤ B` (with `0 ≤ B`), then
      `targetProgNorm n A (xorQuery (bitstringXorChar n) φ) ≤ targetProgNorm n A φ + √(B / 2^n) * ‖φ‖`. -/
lemma targetProgNorm_xorQuery_step (n : Nat) (A : Finset (Fin n → Bool))
    (B : ℝ) (hB_nn : 0 ≤ B)
    (hB : ∀ γ : Fin n → Bool, γ ≠ (fun _ => false) → (A.card : ℝ) + |targetFourierSum n A γ| ≤ B)
    (φ : GlobalState A_alg X (Fin n → Bool)) :
    targetProgNorm n A (xorQuery (bitstringXorChar n) φ) ≤
      targetProgNorm n A φ +
        Real.sqrt (B / ((2 ^ n : Nat) : ℝ)) *
          Real.sqrt (∑ s : A_alg × X × (Fin n → Bool) × (X → Fin n → Bool), ‖φ s‖ ^ 2) := by
  set Q := xorQuery (bitstringXorChar n) (A := A_alg) (X := X)
  set N : ℝ := ((2 ^ n : Nat) : ℝ)
  have hN_pos : 0 < N := by positivity
  -- Split `targetProgVec n A (Q φ) = v_rot + v_comm`!
  let v_rot : X × A_alg × X × (Fin n → Bool) × (X → Fin n → Bool) → ℂ :=
    fun ⟨x₀, a, x, γ, H⟩ =>
      ((bitstringXorChar n γ (H x) : ℝ) : ℂ) * targetProgVec n A φ ⟨x₀, a, x, γ, H⟩
  let v_comm : X × A_alg × X × (Fin n → Bool) × (X → Fin n → Bool) → ℂ :=
    fun ⟨x₀, a, x, γ, H⟩ =>
      if H x₀ ∈ A then
        Q (slotAvg x₀ φ) ⟨a, x, γ, H⟩ - slotAvg x₀ (Q φ) ⟨a, x, γ, H⟩
      else 0
  have hsplit : ∀ p, targetProgVec n A (Q φ) p = v_rot p + v_comm p := by
    rintro ⟨x₀, a, x, γ, H⟩
    simp only [targetProgVec, v_rot, v_comm, Q, xorQuery]
    split_ifs <;> ring
  have htri : targetProgNorm n A (Q φ) ≤
      Real.sqrt (∑ p, ‖v_rot p‖ ^ 2) + Real.sqrt (∑ p, ‖v_comm p‖ ^ 2) := by
    unfold targetProgNorm
    simp_rw [hsplit]
    exact sqrt_sum_norm_add_le v_rot v_comm
  -- First term equals `targetProgNorm n A φ` identically because `|χ_γ(H x)| = 1`!
  have hrot_eq : Real.sqrt (∑ p, ‖v_rot p‖ ^ 2) = targetProgNorm n A φ := by
    unfold targetProgNorm; congr 1
    apply Finset.sum_congr rfl; rintro ⟨x₀, a, x, γ, H⟩ _
    simp only [v_rot, norm_mul, Complex.norm_real, mul_pow]
    have h1 : |bitstringXorChar n γ (H x)| ^ 2 = 1 := by
      rw [sq_abs]; exact bitstringXorChar_sq n γ (H x)
    rw [Real.norm_eq_abs, h1, one_mul]
  -- Second term: `v_comm(x₀, a, x, γ, H) = 0` whenever `x ≠ x₀` or `γ = 0`!
  have hcomm_vanish_x : ∀ x₀ a x γ H, x ≠ x₀ → v_comm ⟨x₀, a, x, γ, H⟩ = 0 := by
    intro x₀ a x γ H hne
    simp only [v_comm, Q, xorQuery, slotAvg]
    split_ifs with hA
    · have hpt : ∀ h : Fin n → Bool,
          ((bitstringXorChar n γ (Function.update H x₀ h x) : ℝ) : ℂ) * φ ⟨a, x, γ, Function.update H x₀ h⟩ =
          ((bitstringXorChar n γ (H x) : ℝ) : ℂ) * φ ⟨a, x, γ, Function.update H x₀ h⟩ := fun h => by
        rw [Function.update_of_ne hne]
      simp_rw [hpt, ← Finset.mul_sum]; ring
    · rfl
  have hcomm_vanish_0 : ∀ x₀ a x H, v_comm ⟨x₀, a, x, fun _ => false, H⟩ = 0 := by
    intro x₀ a x H
    simp only [v_comm, Q, xorQuery, slotAvg]
    have h0 : ∀ y : Fin n → Bool, bitstringXorChar n (fun _ => false) y = 1 := fun y => by
      unfold bitstringXorChar
      have hf : Finset.univ.filter (fun k : Fin n => false && y k) = ∅ := by ext k; simp
      rw [hf]; simp
    split_ifs <;> simp [h0]
  -- Collapse the sum over `x₀` onto `x₀ = x`, then bound each fiber over `H x` by `local_commutator_bound`!
  have hcomm_sq_le : ∑ p, ‖v_comm p‖ ^ 2 ≤
      (B / N) * ∑ s : A_alg × X × (Fin n → Bool) × (X → Fin n → Bool), ‖φ s‖ ^ 2 := by
    -- Reorder `∑ x₀, ∑ a, ∑ x, ∑ γ, ∑ H` -> `∑ a, ∑ x, ∑ γ, ∑ H, ∑ x₀`
    have hreord : ∑ p : X × A_alg × X × (Fin n → Bool) × (X → Fin n → Bool), ‖v_comm p‖ ^ 2 =
        ∑ a : A_alg, ∑ x : X, ∑ γ : Fin n → Bool, ∑ H : X → Fin n → Bool,
          ‖v_comm ⟨x, a, x, γ, H⟩‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro γ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro H _
      have hsingle : ∀ x₀ : X, ‖v_comm ⟨x₀, a, x, γ, H⟩‖ ^ 2 =
          if x₀ = x then ‖v_comm ⟨x, a, x, γ, H⟩‖ ^ 2 else 0 := fun x₀ => by
        by_cases hx : x₀ = x
        · subst hx; rw [if_pos rfl]
        · rw [if_neg hx, hcomm_vanish_x x₀ a x γ H (Ne.symm hx), norm_zero, zero_pow (by norm_num)]
      rw [Finset.sum_congr rfl (fun x₀ _ => hsingle x₀)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hreord]
    -- Also nest the RHS sum
    have hrhs_nest : ∑ s : A_alg × X × (Fin n → Bool) × (X → Fin n → Bool), ‖φ s‖ ^ 2 =
        ∑ a : A_alg, ∑ x : X, ∑ γ : Fin n → Bool, ∑ H : X → Fin n → Bool, ‖φ ⟨a, x, γ, H⟩‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro a _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro x _
      rw [Fintype.sum_prod_type]
    rw [hrhs_nest, Finset.mul_sum]
    apply Finset.sum_le_sum; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro γ _
    by_cases hγ0 : γ = fun _ => false
    · subst hγ0
      have hz : ∑ H : X → Fin n → Bool, ‖v_comm ⟨x, a, x, fun _ => false, H⟩‖ ^ 2 = 0 :=
        Finset.sum_eq_zero (fun H _ => by rw [hcomm_vanish_0 x a x H, norm_zero, zero_pow (by norm_num)])
      rw [hz]
      exact mul_nonneg (div_nonneg hB_nn (le_of_lt hN_pos)) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    · -- Split `H : X → (Fin n → Bool)` into `(H_rest : {z // z ≠ x} → Y, h : Y)` via `Equiv.piSplitAt`!
      let e := Equiv.piSplitAt x (fun _ : X => Fin n → Bool)
      have hL_split : ∑ H : X → Fin n → Bool, ‖v_comm ⟨x, a, x, γ, H⟩‖ ^ 2 =
          ∑ H_rest : {z : X // z ≠ x} → (Fin n → Bool),
            ∑ h : Fin n → Bool, ‖v_comm ⟨x, a, x, γ, e.symm (h, H_rest)⟩‖ ^ 2 := by
        rw [← Fintype.sum_equiv e.symm (fun p => ‖v_comm ⟨x, a, x, γ, e.symm p⟩‖ ^ 2) _ (fun _ => rfl)]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hR_split : ∑ H : X → Fin n → Bool, ‖φ ⟨a, x, γ, H⟩‖ ^ 2 =
          ∑ H_rest : {z : X // z ≠ x} → (Fin n → Bool),
            ∑ h : Fin n → Bool, ‖φ ⟨a, x, γ, e.symm (h, H_rest)⟩‖ ^ 2 := by
        rw [← Fintype.sum_equiv e.symm (fun p => ‖φ ⟨a, x, γ, e.symm p⟩‖ ^ 2) _ (fun _ => rfl)]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [hL_split, hR_split, Finset.mul_sum]
      apply Finset.sum_le_sum; intro H_rest _
      let f : (Fin n → Bool) → ℂ := fun h => φ ⟨a, x, γ, e.symm (h, H_rest)⟩
      -- Verify `Function.update (e.symm (h, H_rest)) x h' = e.symm (h', H_rest)`!
      have hupd : ∀ h h' : Fin n → Bool,
          Function.update (e.symm (h, H_rest)) x h' = e.symm (h', H_rest) := fun h h' => by
        funext z
        by_cases hz : z = x
        · subst hz; simp [e]
        · simp [e, Function.update_of_ne hz, hz]
      have hval : ∀ h : Fin n → Bool, e.symm (h, H_rest) x = h := fun h => by simp [e]
      have hpt_comm : ∀ h : Fin n → Bool,
          ‖v_comm ⟨x, a, x, γ, e.symm (h, H_rest)⟩‖ ^ 2 =
            if h ∈ A then
              ‖((bitstringXorChar n γ h : ℝ) : ℂ) * (((1 / N : ℝ) : ℂ) * ∑ y, f y) -
                (((1 / N : ℝ) : ℂ) * ∑ y, ((bitstringXorChar n γ y : ℝ) : ℂ) * f y)‖ ^ 2
            else 0 := fun h => by
        simp only [v_comm, Q, xorQuery, slotAvg, hval, hupd, f]
        split_ifs <;> simp [N, mul_assoc]
      simp_rw [hpt_comm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hloc := local_commutator_bound n A γ hγ0 f
      have hBγ := hB γ hγ0
      have hle_B : (((A.card : ℝ) + |targetFourierSum n A γ|) / N) * ∑ h : Fin n → Bool, ‖f h‖ ^ 2 ≤
          (B / N) * ∑ h : Fin n → Bool, ‖f h‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hBγ (le_of_lt hN_pos))
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      exact le_trans hloc hle_B
  have hcomm_norm : Real.sqrt (∑ p, ‖v_comm p‖ ^ 2) ≤
      Real.sqrt (B / N) * Real.sqrt (∑ s, ‖φ s‖ ^ 2) := by
    calc Real.sqrt (∑ p, ‖v_comm p‖ ^ 2)
        ≤ Real.sqrt ((B / N) * ∑ s, ‖φ s‖ ^ 2) := Real.sqrt_le_sqrt hcomm_sq_le
      _ = Real.sqrt (B / N) * Real.sqrt (∑ s, ‖φ s‖ ^ 2) :=
          Real.sqrt_mul (div_nonneg hB_nn (le_of_lt hN_pos)) _
  linarith [htri, hrot_eq, hcomm_norm]

omit [DecidableEq A_alg] in
/-- Output readout bound from `targetProgNorm n A φ`:
    for ANY output map `out : A_alg → X`,
      `√(stdTargetFindProb A out φ) ≤ √(|A| / 2^n) * ‖φ‖ + targetProgNorm n A φ`. -/
lemma sqrt_stdTargetFindProb_le_add_targetProgNorm (n : Nat) (A : Finset (Fin n → Bool))
    (out : A_alg → X) (φ : GlobalState A_alg X (Fin n → Bool)) :
    Real.sqrt (stdTargetFindProb A out φ) ≤
      Real.sqrt ((A.card : ℝ) / ((2 ^ n : Nat) : ℝ)) *
        Real.sqrt (∑ s : A_alg × X × (Fin n → Bool) × (X → Fin n → Bool), ‖φ s‖ ^ 2) +
      targetProgNorm n A φ := by
  set N : ℝ := ((2 ^ n : Nat) : ℝ)
  have hN_pos : 0 < N := by positivity
  let f1 : A_alg × X × (Fin n → Bool) × (X → Fin n → Bool) → ℂ := fun ⟨a, x, γ, H⟩ =>
    if H (out a) ∈ A then slotAvg (out a) φ ⟨a, x, γ, H⟩ else 0
  let f2 : A_alg × X × (Fin n → Bool) × (X → Fin n → Bool) → ℂ := fun ⟨a, x, γ, H⟩ =>
    if H (out a) ∈ A then φ ⟨a, x, γ, H⟩ - slotAvg (out a) φ ⟨a, x, γ, H⟩ else 0
  have hP_eq : stdTargetFindProb A out φ = ∑ s, ‖f1 s + f2 s‖ ^ 2 := by
    unfold stdTargetFindProb
    rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro a _
    rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro x _
    rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro γ _
    apply Finset.sum_congr rfl; intro H _
    simp only [f1, f2]
    split_ifs <;> simp
  have htri : Real.sqrt (stdTargetFindProb A out φ) ≤
      Real.sqrt (∑ s, ‖f1 s‖ ^ 2) + Real.sqrt (∑ s, ‖f2 s‖ ^ 2) := by
    rw [hP_eq]; exact sqrt_sum_norm_add_le f1 f2
  -- Bound `∑ s, ‖f1 s‖² ≤ (|A| / 2^n) * ∑ s, ‖φ s‖²`!
  have hf1_le : ∑ s, ‖f1 s‖ ^ 2 ≤ ((A.card : ℝ) / N) * ∑ s, ‖φ s‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum; intro a _
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum; intro x _
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum; intro γ _
    let x₀ := out a
    let e := Equiv.piSplitAt x₀ (fun _ : X => Fin n → Bool)
    have hL_split : ∑ H : X → Fin n → Bool, ‖f1 ⟨a, x, γ, H⟩‖ ^ 2 =
        ∑ H_rest : {z : X // z ≠ x₀} → (Fin n → Bool),
          ∑ h : Fin n → Bool, ‖f1 ⟨a, x, γ, e.symm (h, H_rest)⟩‖ ^ 2 := by
      rw [← Fintype.sum_equiv e.symm (fun p => ‖f1 ⟨a, x, γ, e.symm p⟩‖ ^ 2) _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hR_split : ∑ H : X → Fin n → Bool, ‖φ ⟨a, x, γ, H⟩‖ ^ 2 =
        ∑ H_rest : {z : X // z ≠ x₀} → (Fin n → Bool),
          ∑ h : Fin n → Bool, ‖φ ⟨a, x, γ, e.symm (h, H_rest)⟩‖ ^ 2 := by
      rw [← Fintype.sum_equiv e.symm (fun p => ‖φ ⟨a, x, γ, e.symm p⟩‖ ^ 2) _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hL_split, hR_split, Finset.mul_sum]
    apply Finset.sum_le_sum; intro H_rest _
    let g : (Fin n → Bool) → ℂ := fun h => φ ⟨a, x, γ, e.symm (h, H_rest)⟩
    let c₀ : ℂ := ((1 / N : ℝ) : ℂ) * ∑ y : Fin n → Bool, g y
    have hupd : ∀ h h' : Fin n → Bool,
        Function.update (e.symm (h, H_rest)) x₀ h' = e.symm (h', H_rest) := fun h h' => by
      funext z
      by_cases hz : z = x₀
      · subst hz; simp [e]
      · simp [e, Function.update_of_ne hz, hz]
    have hval : ∀ h : Fin n → Bool, e.symm (h, H_rest) x₀ = h := fun h => by simp [e]
    have hpt1 : ∀ h : Fin n → Bool,
        ‖f1 ⟨a, x, γ, e.symm (h, H_rest)⟩‖ ^ 2 = if h ∈ A then ‖c₀‖ ^ 2 else 0 := fun h => by
      simp only [f1, slotAvg, x₀, hval, hupd, c₀, g, N]
      split_ifs <;> simp
    simp_rw [hpt1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    -- `N * ‖c₀‖² ≤ ∑_h ‖g h‖²` by Cauchy-Schwarz on `∑_h 1 * ‖g h‖`!
    have hcs : N * ‖c₀‖ ^ 2 ≤ ∑ h : Fin n → Bool, ‖g h‖ ^ 2 := by
      have hnorm : ‖c₀‖ ≤ (1 / N) * ∑ h : Fin n → Bool, ‖g h‖ := by
        simp only [c₀, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / N)]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      have hsq1 : ‖c₀‖ ^ 2 ≤ ((1 / N) * ∑ h : Fin n → Bool, ‖g h‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hsq2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
        (fun _ => (1 : ℝ)) (fun h => ‖g h‖)
      have hcard : (Fintype.card (Fin n → Bool) : ℝ) = N := by simp [N]
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard] at hsq2
      have h1 : N * ((1 / N) * ∑ h : Fin n → Bool, ‖g h‖) ^ 2 =
          ((∑ h : Fin n → Bool, ‖g h‖) ^ 2) / N := by field_simp [ne_of_gt hN_pos]; ring
      have h2 : ((∑ h : Fin n → Bool, ‖g h‖) ^ 2) / N ≤ ∑ h : Fin n → Bool, ‖g h‖ ^ 2 := by
        rw [div_le_iff₀ hN_pos]; linarith
      calc N * ‖c₀‖ ^ 2
          ≤ N * ((1 / N) * ∑ h : Fin n → Bool, ‖g h‖) ^ 2 := mul_le_mul_of_nonneg_left hsq1 (le_of_lt hN_pos)
        _ = ((∑ h : Fin n → Bool, ‖g h‖) ^ 2) / N := h1
        _ ≤ ∑ h : Fin n → Bool, ‖g h‖ ^ 2 := h2
    have hle : ‖c₀‖ ^ 2 ≤ (∑ h : Fin n → Bool, ‖g h‖ ^ 2) / N := by rw [le_div_iff₀ hN_pos]; linarith
    calc (A.card : ℝ) * ‖c₀‖ ^ 2
        ≤ (A.card : ℝ) * ((∑ h : Fin n → Bool, ‖g h‖ ^ 2) / N) :=
          mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      _ = ((A.card : ℝ) / N) * ∑ h : Fin n → Bool, ‖g h‖ ^ 2 := by ring
  -- Bound `∑ s, ‖f2 s‖² ≤ ∑ p, ‖targetProgVec n A φ p‖²` (selecting the single term `x₀ = out a`!)
  have hf2_le : ∑ s, ‖f2 s‖ ^ 2 ≤
      ∑ p : X × A_alg × X × (Fin n → Bool) × (X → Fin n → Bool), ‖targetProgVec n A φ p‖ ^ 2 := by
    have hreord_rhs :
        ∑ p : X × A_alg × X × (Fin n → Bool) × (X → Fin n → Bool), ‖targetProgVec n A φ p‖ ^ 2 =
        ∑ s : A_alg × X × (Fin n → Bool) × (X → Fin n → Bool),
          ∑ x₀ : X, ‖targetProgVec n A φ (x₀, s)‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hreord_rhs]
    apply Finset.sum_le_sum; rintro ⟨a, x, γ, H⟩ _
    have hmatch : ‖f2 ⟨a, x, γ, H⟩‖ ^ 2 = ‖targetProgVec n A φ (out a, a, x, γ, H)‖ ^ 2 := rfl
    rw [hmatch]
    exact Finset.single_le_sum (f := fun x₀ : X => ‖targetProgVec n A φ (x₀, a, x, γ, H)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (out a))
  have hs1 : Real.sqrt (∑ s, ‖f1 s‖ ^ 2) ≤
      Real.sqrt ((A.card : ℝ) / N) * Real.sqrt (∑ s, ‖φ s‖ ^ 2) := by
    calc Real.sqrt (∑ s, ‖f1 s‖ ^ 2)
        ≤ Real.sqrt (((A.card : ℝ) / N) * ∑ s, ‖φ s‖ ^ 2) := Real.sqrt_le_sqrt hf1_le
      _ = Real.sqrt ((A.card : ℝ) / N) * Real.sqrt (∑ s, ‖φ s‖ ^ 2) :=
          Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos)) _
  have hs2 : Real.sqrt (∑ s, ‖f2 s‖ ^ 2) ≤ targetProgNorm n A φ := Real.sqrt_le_sqrt hf2_le
  linarith

/-- **HEADLINE THEOREM 1A (Exact Hyperplane-Capacity Phase-2 Barrier Directly on `execStdBitstringXorQROM`):**
    For EVERY `n, k : Nat`, EVERY finite `A_alg, X`, EVERY target set `A : Finset (Fin n → Bool)`,
    EVERY hyperplane-capacity bound `B ≥ 0` satisfying `∀ γ ≠ 0, |A| + |S_A(γ)| ≤ B`,
    EVERY unitary `k`-query algorithm `(U_init, U)` in the literal standard bitstring XOR-QROM,
    EVERY normalized `v₀`, and EVERY output readout `out : A_alg → X`:
      `stdTargetFindProb A out (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) k)`
      `  ≤ (√(|A| / 2^n) + k * √(B / 2^n)) ^ 2`. -/
theorem unconditional_std_xor_qrom_target_search_hyperplane
    (n k : Nat) (A : Finset (Fin n → Bool))
    (B : ℝ) (hB_nn : 0 ≤ B)
    (hB : ∀ γ : Fin n → Bool, γ ≠ (fun _ => false) → (A.card : ℝ) + |targetFourierSum n A γ| ≤ B)
    (U_init : Matrix (AlgIdx A_alg X (Fin n → Bool)) (AlgIdx A_alg X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A_alg X (Fin n → Bool)) (AlgIdx A_alg X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A_alg X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A_alg X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1)
    (out : A_alg → X) :
    stdTargetFindProb A out
        (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) k) ≤
      (Real.sqrt ((A.card : ℝ) / ((2 ^ n : Nat) : ℝ)) +
        (k : ℝ) * Real.sqrt (B / ((2 ^ n : Nat) : ℝ))) ^ 2 := by
  -- Conjugate into the phase-oracle picture via `hadamardAlg_conj_execStdBitstringXorQROM`!
  set Hmat := hadamardAlg (A := A_alg) (X := X) n
  have hH_unit : Hmatᴴ * Hmat = 1 := by rw [hadamardAlg_conjTranspose]; exact hadamardAlg_mul_self n
  have hU_init' : (Hmat * U_init)ᴴ * (Hmat * U_init) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hmatᴴ, hH_unit, Matrix.one_mul, hU_init]
  have hU' : ∀ t, (Hmat * U t * Hmat)ᴴ * (Hmat * U t * Hmat) = 1 := fun t => by
    have hH_h : Hmatᴴ = Hmat := hadamardAlg_conjTranspose n
    calc (Hmat * U t * Hmat)ᴴ * (Hmat * U t * Hmat)
        = Hmatᴴ * (U t)ᴴ * Hmatᴴ * (Hmat * U t * Hmat) := by simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = Hmat * (U t)ᴴ * (Hmatᴴ * Hmat) * U t * Hmat := by rw [hH_h]; simp [Matrix.mul_assoc]
      _ = Hmat * ((U t)ᴴ * U t) * Hmat := by rw [hH_unit]; simp [Matrix.mul_assoc]
      _ = Hmat * Hmat := by rw [hU t, Matrix.mul_one]
      _ = 1 := hadamardAlg_mul_self n
  set ψ_std := execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) k
  set φ_t : Nat → GlobalState A_alg X (Fin n → Bool) := fun t =>
    execFixedQROM (bitstringXorChar n) (fun j => Hmat * U j * Hmat)
      (applyAlgUnitary (Hmat * U_init) (uniformInitState v₀)) t
  have hconj : applyAlgUnitary Hmat ψ_std = φ_t k :=
    hadamardAlg_conj_execStdBitstringXorQROM n U_init U v₀ k
  have hP_eq : stdTargetFindProb A out ψ_std = stdTargetFindProb A out (φ_t k) := by
    rw [← hconj, stdTargetFindProb_hadamardAlg]
  -- Exact norm conservation `∑ ‖φ_t t‖² = 1` and linear growth `targetProgNorm n A (φ_t t) ≤ t * √(B / 2^n)`!
  have hnorm_t : ∀ t : Nat, ∑ s : A_alg × X × (Fin n → Bool) × (X → Fin n → Bool), ‖φ_t t s‖ ^ 2 = 1 := by
    intro t
    induction t with
    | zero =>
      simp only [φ_t, execFixedQROM]
      rw [applyAlgUnitary_norm_sq _ hU_init', uniformInitState_norm_sq, hv₀]
    | succ m ih =>
      simp only [φ_t, execFixedQROM]
      rw [applyAlgUnitary_norm_sq _ (hU' m)]
      -- `xorQuery` preserves `‖·‖²` pointwise since `|χ| = 1`!
      have hq : ∑ s, ‖xorQuery (bitstringXorChar n) (φ_t m) s‖ ^ 2 = ∑ s, ‖φ_t m s‖ ^ 2 := by
        apply Finset.sum_congr rfl; rintro ⟨a, x, γ, H⟩ _
        simp only [xorQuery, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        have h1 : |bitstringXorChar n γ (H x)| ^ 2 = 1 := by rw [sq_abs]; exact bitstringXorChar_sq n γ (H x)
        rw [h1, one_mul]
      rw [hq, ih]
  have hprog_t : ∀ t : Nat, targetProgNorm n A (φ_t t) ≤ (t : ℝ) * Real.sqrt (B / ((2 ^ n : Nat) : ℝ)) := by
    intro t
    induction t with
    | zero =>
      simp only [φ_t, execFixedQROM, Nat.cast_zero, zero_mul]
      rw [targetProgNorm_init_eq_zero]
    | succ m ih =>
      simp only [φ_t, execFixedQROM]
      rw [targetProgNorm_applyAlgUnitary n A _ (hU' m)]
      have hstep := targetProgNorm_xorQuery_step n A B hB_nn hB (φ_t m)
      rw [hnorm_t m, Real.sqrt_one, mul_one] at hstep
      rw [Nat.cast_add, Nat.cast_one]
      have hle : targetProgNorm n A (xorQuery (bitstringXorChar n) (φ_t m)) ≤
          ((m : ℝ) + 1) * Real.sqrt (B / ((2 ^ n : Nat) : ℝ)) := by linarith
      exact hle
  -- Combine with output readout bound and square!
  have hsqrt : Real.sqrt (stdTargetFindProb A out (φ_t k)) ≤
      Real.sqrt ((A.card : ℝ) / ((2 ^ n : Nat) : ℝ)) + (k : ℝ) * Real.sqrt (B / ((2 ^ n : Nat) : ℝ)) := by
    have hout := sqrt_stdTargetFindProb_le_add_targetProgNorm n A out (φ_t k)
    rw [hnorm_t k, Real.sqrt_one, mul_one] at hout
    linarith [hprog_t k]
  have hP_nn : 0 ≤ stdTargetFindProb A out (φ_t k) := by
    unfold stdTargetFindProb
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))))
  rw [hP_eq, ← Real.sq_sqrt hP_nn]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2

/-- **HEADLINE THEOREM 1B (Exact Fourier-Bias Uncomputation Barrier — Eq. (1)):**
    For EVERY `n, k : Nat`, EVERY target set `A : Finset (Fin n → Bool)`, EVERY Fourier-bias bound
    `η ≥ 0` satisfying `∀ γ ≠ 0, |S_A(γ)| ≤ η * |A|`, and EVERY `k`-query algorithm directly in
    `execStdBitstringXorQROM`:
      `stdTargetFindProb A out ψ_k ≤ (|A| / 2^n) * (1 + k * √(1 + η)) ^ 2`.
    In particular:
    - When `η = 0` (ideal pseudorandom set): `≤ (k + 1)^2 * p` (leading coefficient `1`, matching 2q-Grover!).
    - When `η = 1` (arbitrary/subgroup set): `≤ (1 + k√2)^2 * p` (leading coefficient `2`, matching Round 16!). -/
theorem unconditional_std_xor_qrom_target_search_barrier
    (n k : Nat) (A : Finset (Fin n → Bool))
    (η : ℝ) (hη_nn : 0 ≤ η)
    (hη : ∀ γ : Fin n → Bool, γ ≠ (fun _ => false) → |targetFourierSum n A γ| ≤ η * (A.card : ℝ))
    (U_init : Matrix (AlgIdx A_alg X (Fin n → Bool)) (AlgIdx A_alg X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A_alg X (Fin n → Bool)) (AlgIdx A_alg X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A_alg X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A_alg X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1)
    (out : A_alg → X) :
    stdTargetFindProb A out
        (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) k) ≤
      ((A.card : ℝ) / ((2 ^ n : Nat) : ℝ)) * (1 + (k : ℝ) * Real.sqrt (1 + η)) ^ 2 := by
  set B : ℝ := (A.card : ℝ) * (1 + η)
  have hB_nn : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hB : ∀ γ : Fin n → Bool, γ ≠ (fun _ => false) → (A.card : ℝ) + |targetFourierSum n A γ| ≤ B := fun γ hγ => by
    have := hη γ hγ; simp only [B]; linarith
  have hmain := unconditional_std_xor_qrom_target_search_hyperplane n k A B hB_nn hB U_init hU_init U hU v₀ hv₀ out
  set p : ℝ := (A.card : ℝ) / ((2 ^ n : Nat) : ℝ)
  have hp_nn : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hB_div : B / ((2 ^ n : Nat) : ℝ) = p * (1 + η) := by simp only [B, p]; ring
  rw [hB_div, Real.sqrt_mul hp_nn] at hmain
  have hfac : (Real.sqrt p + (k : ℝ) * (Real.sqrt p * Real.sqrt (1 + η))) ^ 2 =
      p * (1 + (k : ℝ) * Real.sqrt (1 + η)) ^ 2 := by
    have h1 : Real.sqrt p + (k : ℝ) * (Real.sqrt p * Real.sqrt (1 + η)) =
        Real.sqrt p * (1 + (k : ℝ) * Real.sqrt (1 + η)) := by ring
    rw [h1, mul_pow, Real.sq_sqrt hp_nn]
  rw [hfac] at hmain
  exact hmain

end FixedTargetPhase2Barrier

/-! ### Part 2: Optimal Closed-Form `3/2` Quantum Hyperplane MGF Operator & Chernoff Bound -/

section OptimalThreeHalvesHyperplaneMGF

/-- Exact optimal single-query multiplier `optB u = ((u^4 - 1) + √((u^4 - 1)^2 + 16 u^4)) / 4`
    for single-slot hyperplane weight `a = u^4` (`u ≥ 1`). -/
noncomputable def optB (u : ℝ) : ℝ :=
  ((u ^ 4 - 1) + Real.sqrt ((u ^ 4 - 1) ^ 2 + 16 * u ^ 4)) / 4

/-- Exact quadratic identity: `2 * (optB u)^2 - (u^4 - 1) * optB u - 2 * u^4 = 0`. -/
lemma optB_quad_eq (u : ℝ) :
    2 * optB u ^ 2 - (u ^ 4 - 1) * optB u - 2 * u ^ 4 = 0 := by
  unfold optB
  have hnn : 0 ≤ (u ^ 4 - 1) ^ 2 + 16 * u ^ 4 := by positivity
  have hsq : Real.sqrt ((u ^ 4 - 1) ^ 2 + 16 * u ^ 4) ^ 2 = (u ^ 4 - 1) ^ 2 + 16 * u ^ 4 :=
    Real.sq_sqrt hnn
  linear_combination (1 / 8 : ℝ) * hsq

/-- Exact structural inequalities for `optB u` whenever `1 ≤ u`:
    `1 ≤ (u^4 + 1) / 2 ≤ optB u ≤ u^4`. -/
lemma optB_bounds {u : ℝ} (hu : 1 ≤ u) :
    1 ≤ (u ^ 4 + 1) / 2 ∧ (u ^ 4 + 1) / 2 ≤ optB u ∧ optB u ≤ u ^ 4 := by
  have hu4 : 1 ≤ u ^ 4 := one_le_pow₀ hu
  have hnn : 0 ≤ (u ^ 4 - 1) ^ 2 + 16 * u ^ 4 := by positivity
  have hlo : 1 ≤ (u ^ 4 + 1) / 2 := by linarith
  -- `(u^4 + 1)/2 ≤ optB u  <=>  u^4 + 3 ≤ √((u^4 - 1)^2 + 16 u^4)`
  have hmid : (u ^ 4 + 1) / 2 ≤ optB u := by
    unfold optB
    have hsq_le : (u ^ 4 + 3) ^ 2 ≤ (u ^ 4 - 1) ^ 2 + 16 * u ^ 4 := by
      have : ((u ^ 4 - 1) ^ 2 + 16 * u ^ 4) - (u ^ 4 + 3) ^ 2 = 8 * (u ^ 4 - 1) := by ring
      linarith
    have hsqrt : u ^ 4 + 3 ≤ Real.sqrt ((u ^ 4 - 1) ^ 2 + 16 * u ^ 4) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ u ^ 4 + 3)]
      exact Real.sqrt_le_sqrt hsq_le
    linarith
  -- `optB u ≤ u^4  <=>  √((u^4 - 1)^2 + 16 u^4) ≤ 3 u^4 + 1`
  have hhi : optB u ≤ u ^ 4 := by
    unfold optB
    have hsq_le : (u ^ 4 - 1) ^ 2 + 16 * u ^ 4 ≤ (3 * u ^ 4 + 1) ^ 2 := by
      have : (3 * u ^ 4 + 1) ^ 2 - ((u ^ 4 - 1) ^ 2 + 16 * u ^ 4) = 8 * u ^ 4 * (u ^ 4 - 1) := by ring
      nlinarith
    have hsqrt : Real.sqrt ((u ^ 4 - 1) ^ 2 + 16 * u ^ 4) ≤ 3 * u ^ 4 + 1 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 3 * u ^ 4 + 1)]
      exact Real.sqrt_le_sqrt hsq_le
    linarith
  exact ⟨hlo, hmid, hhi⟩

/-- **ZERO-CALCULUS POLYNOMIAL RATE BOUND (`3/2` EXACT ASYMPTOTIC RATE!):**
    For EVERY `u ≥ 1`:
      `optB u ≤ u^3 * (1 + (u - 1)^3 / 2)`.
    (Writing `u = e^{λ/2}`, `optB(e^{λ/2}) ≤ e^{(3/2)λ} * (1 + (e^{λ/2} - 1)^3 / 2)`, certifying
    exact asymptotic rate `3/2`, strictly beating ChatGPT's golden ratio `φ ≈ 1.618` and Round 14's `1.5656`!) -/
theorem optB_le_cube_mul {u : ℝ} (hu : 1 ≤ u) :
    optB u ≤ u ^ 3 * (1 + (u - 1) ^ 3 / 2) := by
  set x : ℝ := u - 1
  have hx : 0 ≤ x := by simp only [x]; linarith
  have hu_eq : u = 1 + x := by simp only [x]; ring
  set B : ℝ := u ^ 3 * (1 + x ^ 3 / 2)
  have hB_pos : 0 < B := by positivity
  -- Use `optB_quad_eq`: `2 B^2 - (u^4 - 1) B - 2 u^4 = u^3 * x^4 * (3 + 3x + x^2/2 + x^3 + 3x^4/2 + x^5/2) ≥ 0`!
  have hpoly : 0 ≤ 2 * B ^ 2 - (u ^ 4 - 1) * B - 2 * u ^ 4 := by
    have hid : 2 * B ^ 2 - (u ^ 4 - 1) * B - 2 * u ^ 4 =
        (1 + x) ^ 3 * (3 * x ^ 4 + 3 * x ^ 5 + x ^ 6 / 2 + x ^ 7 + 3 * x ^ 8 / 2 + x ^ 9 / 2) := by
      simp only [B, hu_eq]; ring
    rw [hid]
    positivity
  have hq0 := optB_quad_eq u
  have hdiff : (B - optB u) * (2 * (B + optB u) - (u ^ 4 - 1)) =
      2 * B ^ 2 - (u ^ 4 - 1) * B - 2 * u ^ 4 := by linarith [hq0]
  have hfac_pos : 0 < 2 * (B + optB u) - (u ^ 4 - 1) := by
    have hb_ge := (optB_bounds hu).2.1
    have hB_ge : u ^ 3 ≤ B := by
      have hx3 : 0 ≤ u ^ 3 * (x ^ 3 / 2) := by positivity
      simp only [B]; linarith
    -- `2 * (B + optB u) - (u^4 - 1) ≥ 2 u^3 + (u^4 + 1) - (u^4 - 1) = 2 u^3 + 2 > 0`!
    linarith [pow_nonneg (by linarith : 0 ≤ u) 3]
  by_contra hlt
  push_neg at hlt
  have hneg : (B - optB u) * (2 * (B + optB u) - (u ^ 4 - 1)) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hfac_pos
  linarith

/-! #### Exact 4-Projector Single-Slot Decomposition `(P₀, P_β, P_+, P_-)` -/

/-- Exact 4-tag orthogonal single-slot projector `slotProj χ₀ tag v`:
    - `tag = 0`: constant projection `P₀ v (y) = μ₀ = (1/M) ∑ z, v z` (eigenvalue `1`)
    - `tag = 1`: character projection `P_β v (y) = μ_c * χ₀ y` (eigenvalue `optB u`)
    - `tag = 2`: `H_+`-orthogonal projection `P_+ v (y) = 1_{χ₀ y = 1} * (v y - μ₀ - μ_c)` (eigenvalue `u^4`)
    - `tag = 3`: `H_-`-orthogonal projection `P_- v (y) = 1_{χ₀ y = -1} * (v y - μ₀ + μ_c)` (eigenvalue `1`) -/
noncomputable def slotProj {Y : Type*} [Fintype Y] (χ₀ : Y → ℝ) (tag : Fin 4) (v : Y → ℂ) : Y → ℂ :=
  let M : ℝ := (Fintype.card Y : ℝ)
  let μ₀ : ℂ := ((1 / M : ℝ) : ℂ) * ∑ z : Y, v z
  let μc : ℂ := ((1 / M : ℝ) : ℂ) * ∑ z : Y, ((χ₀ z : ℝ) : ℂ) * v z
  match tag.val with
  | 0 => fun _ => μ₀
  | 1 => fun y => ((χ₀ y : ℝ) : ℂ) * μc
  | 2 => fun y => if χ₀ y = 1 then v y - μ₀ - μc else 0
  | _ => fun y => if χ₀ y = -1 then v y - μ₀ + μc else 0

/-- Single-slot eigenvalues of the optimal hyperplane operator `M_u`: `(1, optB u, u^4, 1)`. -/
noncomputable def slotEig (u : ℝ) (tag : Fin 4) : ℝ :=
  match tag.val with
  | 0 => 1
  | 1 => optB u
  | 2 => u ^ 4
  | _ => 1

lemma slotEig_pos {u : ℝ} (hu : 1 ≤ u) (tag : Fin 4) : 0 < slotEig u tag := by
  fin_cases tag
  · simp [slotEig]
  · simp only [slotEig]; have := optB_bounds hu; linarith
  · simp only [slotEig]; positivity
  · simp [slotEig]

/-- Exact single-slot optimal hyperplane quadratic form on complex vectors `v : Y → ℂ`:
    `optSlotQuad u χ₀ v = ∑_{tag : Fin 4} slotEig u tag * ∑_y ‖slotProj χ₀ tag v y‖²`. -/
noncomputable def optSlotQuad {Y : Type*} [Fintype Y] (u : ℝ) (χ₀ : Y → ℝ) (v : Y → ℂ) : ℝ :=
  ∑ tag : Fin 4, slotEig u tag * ∑ y : Y, ‖slotProj χ₀ tag v y‖ ^ 2

/-- Real-valued single-slot optimal hyperplane quadratic form equals
    `singleSlotPotReal w_a 1 v + (optB u - (u^4 + 1)/2) * M * μ_c²`! -/
private lemma optSlotQuad_real_formula {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (u : ℝ) (χ₀ : Y → ℝ) (hχ₀_sq : ∀ y, χ₀ y ^ 2 = 1) (hχ₀_bal : ∑ y : Y, χ₀ y = 0) (v : Y → ℝ) :
    let M : ℝ := (Fintype.card Y : ℝ)
    let μc : ℝ := (∑ y : Y, χ₀ y * v y) / M
    let w : Y → ℝ := fun y => if χ₀ y = 1 then u ^ 4 else 1
    optSlotQuad u χ₀ (fun y => ((v y : ℝ) : ℂ)) =
      singleSlotPotReal w 1 v + (optB u - (u ^ 4 + 1) / 2) * M * μc ^ 2 := by
  dsimp only
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  set μ₀ : ℝ := (∑ y : Y, v y) / M
  set μc : ℝ := (∑ y : Y, χ₀ y * v y) / M
  have hM_def : (Fintype.card Y : ℝ) = M := rfl
  have hμ₀_c : ((1 / M : ℝ) : ℂ) * ∑ z : Y, ((v z : ℝ) : ℂ) = ((μ₀ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul]; congr 1; simp only [μ₀]; ring
  have hμc_c : ((1 / M : ℝ) : ℂ) * ∑ z : Y, ((χ₀ z : ℝ) : ℂ) * ((v z : ℝ) : ℂ) = ((μc : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]; rw [← Complex.ofReal_sum, ← Complex.ofReal_mul]
    congr 1; simp only [μc]; ring
  -- Evaluate each of the 4 Fin-4 terms!
  have h0 : ∑ y : Y, ‖slotProj χ₀ 0 (fun y => ((v y : ℝ) : ℂ)) y‖ ^ 2 = M * μ₀ ^ 2 := by
    have hpt : ∀ y : Y, ‖slotProj χ₀ 0 (fun y => ((v y : ℝ) : ℂ)) y‖ ^ 2 = μ₀ ^ 2 := fun y => by
      simp only [slotProj, Fin.val_zero, hM_def, hμ₀_c, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
  have h1 : ∑ y : Y, ‖slotProj χ₀ 1 (fun y => ((v y : ℝ) : ℂ)) y‖ ^ 2 = M * μc ^ 2 := by
    have hpt : ∀ y : Y, ‖slotProj χ₀ 1 (fun y => ((v y : ℝ) : ℂ)) y‖ ^ 2 = μc ^ 2 := fun y => by
      unfold slotProj; dsimp only
      rw [hM_def, hμc_c, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, hχ₀_sq y, one_mul]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
  have h2 : ∑ y : Y, ‖slotProj χ₀ 2 (fun y => ((v y : ℝ) : ℂ)) y‖ ^ 2 =
      ∑ y : Y, if χ₀ y = 1 then (v y - μ₀ - μc) ^ 2 else 0 := by
    apply Finset.sum_congr rfl; intro y _
    simp only [slotProj, Fin.val_two, hM_def, hμ₀_c, hμc_c]
    split_ifs with h
    · rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp
  have h3 : ∑ y : Y, ‖slotProj χ₀ 3 (fun y => ((v y : ℝ) : ℂ)) y‖ ^ 2 =
      ∑ y : Y, if χ₀ y = -1 then (v y - μ₀ + μc) ^ 2 else 0 := by
    apply Finset.sum_congr rfl; intro y _
    have h3v : (3 : Fin 4).val = 3 := rfl
    simp only [slotProj, h3v, hM_def, hμ₀_c, hμc_c]
    split_ifs with h
    · rw [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp
  -- Combine terms 2 and 3 into `∑_y w(y) (v y - μ₀ - χ₀ y * μc)²`!
  have h23 : u ^ 4 * (∑ y : Y, if χ₀ y = 1 then (v y - μ₀ - μc) ^ 2 else 0) +
      1 * (∑ y : Y, if χ₀ y = -1 then (v y - μ₀ + μc) ^ 2 else 0) =
      ∑ y : Y, (if χ₀ y = 1 then u ^ 4 else 1) * (v y - μ₀ - χ₀ y * μc) ^ 2 := by
    rw [one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _
    rcases sq_eq_one_iff.mp (hχ₀_sq y) with h | h
    · have hne : χ₀ y ≠ -1 := by linarith
      rw [if_pos h, if_neg hne, if_pos h, h]; ring
    · have hne : χ₀ y ≠ 1 := by linarith
      rw [if_neg hne, if_pos h, if_neg hne, h]; ring
  -- Expand `∑_y w(y) (v y - μ₀ - χ₀ y * μc)²` using `w(y) = (u^4+1)/2 + (u^4-1)/2 * χ₀ y`!
  have hsum_v : ∑ y : Y, v y = M * μ₀ := by simp only [μ₀]; field_simp [hM_ne]
  have hsum_cv : ∑ y : Y, χ₀ y * v y = M * μc := by simp only [μc]; field_simp [hM_ne]
  have h23_exp : ∑ y : Y, (if χ₀ y = 1 then u ^ 4 else 1) * (v y - μ₀ - χ₀ y * μc) ^ 2 =
      (∑ y : Y, (if χ₀ y = 1 then u ^ 4 else 1) * (v y - μ₀) ^ 2) - ((u ^ 4 + 1) / 2) * M * μc ^ 2 := by
    have hpt : ∀ y : Y,
        (if χ₀ y = 1 then u ^ 4 else 1) * (v y - μ₀ - χ₀ y * μc) ^ 2 -
        (if χ₀ y = 1 then u ^ 4 else 1) * (v y - μ₀) ^ 2 =
        -(u ^ 4 + 1) * μc * (χ₀ y * v y) + (u ^ 4 + 1) * μ₀ * μc * χ₀ y -
        (u ^ 4 - 1) * μc * (v y - μ₀) + ((u ^ 4 + 1) / 2) * μc ^ 2 +
        ((u ^ 4 - 1) / 2) * μc ^ 2 * χ₀ y := fun y => by
      rcases sq_eq_one_iff.mp (hχ₀_sq y) with h | h
      · rw [if_pos h, h]; ring
      · have hne : χ₀ y ≠ 1 := by linarith
        rw [if_neg hne, h]; ring
    have hdiff_sum :
        (∑ y : Y, (if χ₀ y = 1 then u ^ 4 else 1) * (v y - μ₀ - χ₀ y * μc) ^ 2) -
        (∑ y : Y, (if χ₀ y = 1 then u ^ 4 else 1) * (v y - μ₀) ^ 2) =
        -((u ^ 4 + 1) / 2) * M * μc ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun y _ => hpt y)]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hχ₀_bal, hsum_v, hsum_cv]
      ring
    linarith
  -- Assemble all 4 terms of `optSlotQuad`!
  unfold optSlotQuad
  rw [Fin.sum_univ_four]
  have h3val : slotEig u 3 = 1 := rfl
  simp only [slotEig, Fin.val_zero, Fin.val_one, Fin.val_two] at *
  rw [h0, h1, h2, h3]
  have hsp : singleSlotPotReal (fun y => if χ₀ y = 1 then u ^ 4 else 1) 1 v =
      (∑ y : Y, (if χ₀ y = 1 then u ^ 4 else 1) * (v y - μ₀) ^ 2) + M * μ₀ ^ 2 := by
    unfold singleSlotPotReal
    dsimp only
    have havg : (1 / M) * ∑ z : Y, v z = μ₀ := by simp only [μ₀]; ring
    change (∑ y : Y, (if χ₀ y = 1 then u ^ 4 else 1) * (v y - (1 / M) * ∑ z : Y, v z) ^ 2) +
        1 * (M * ((1 / M) * ∑ z : Y, v z) ^ 2) = _
    rw [havg]; ring
  change 1 * (M * μ₀ ^ 2) + optB u * (M * μc ^ 2) +
      u ^ 4 * (∑ y : Y, if χ₀ y = 1 then (v y - μ₀ - μc) ^ 2 else 0) +
      1 * (∑ y : Y, if χ₀ y = -1 then (v y - μ₀ + μc) ^ 2 else 0) = _
  linarith [h23, h23_exp, hsp]

/-- Complex-to-real splitting of `optSlotQuad`: `optSlotQuad u χ₀ v = optSlotQuad u χ₀ (Re v) + optSlotQuad u χ₀ (Im v)`. -/
private lemma optSlotQuad_complex_split {Y : Type*} [Fintype Y]
    (u : ℝ) (χ₀ : Y → ℝ) (v : Y → ℂ) :
    optSlotQuad u χ₀ v =
      optSlotQuad u χ₀ (fun y => ((v y).re : ℂ)) + optSlotQuad u χ₀ (fun y => ((v y).im : ℂ)) := by
  have hlin : ∀ tag : Fin 4, ∀ y : Y,
      (slotProj χ₀ tag v y).re = (slotProj χ₀ tag (fun z => ((v z).re : ℂ)) y).re ∧
      (slotProj χ₀ tag v y).im = (slotProj χ₀ tag (fun z => ((v z).im : ℂ)) y).re ∧
      (slotProj χ₀ tag (fun z => ((v z).re : ℂ)) y).im = 0 ∧
      (slotProj χ₀ tag (fun z => ((v z).im : ℂ)) y).im = 0 := by
    intro tag y
    fin_cases tag
    · simp only [slotProj, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_sum, Complex.im_sum]
      refine ⟨by ring, by ring, by simp, by simp⟩
    · simp only [slotProj, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_sum, Complex.im_sum]
      refine ⟨by simp, by simp, by simp, by simp⟩
    · simp only [slotProj]
      split_ifs
      · simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum, Complex.im_sum]
        refine ⟨by simp, by simp, by simp, by simp⟩
      · simp
    · simp only [slotProj]
      split_ifs
      · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.re_sum, Complex.im_sum]
        refine ⟨by simp, by simp, by simp, by simp⟩
      · simp
  unfold optSlotQuad
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro tag _
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl; intro y _
  rcases hlin tag y with ⟨hr, hi, h0r, h0i⟩
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, hr, hi, h0r, h0i]
  ring

/-- **EXACT 1-SLOT OPERATOR BOUND FOR THE OPTIMAL `3/2` HYPERPLANE POTENTIAL (Real Version):**
    For EVERY `u ≥ 1`, EVERY finite `Y`, EVERY balanced `±1` character `χ₀`, and EVERY `±1` query
    character `χ₁` with `χ₁ = 1 ∨ χ₁ = χ₀ ∨ χ₁ = -χ₀ ∨ (∑ χ₁ = 0 ∧ ∑ χ₀ * χ₁ = 0)`:
      `optSlotQuad u χ₀ (χ₁ * v) ≤ optB u * optSlotQuad u χ₀ v`. -/
lemma optSlotQuad_real_xor_le {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {u : ℝ} (hu : 1 ≤ u)
    (χ₀ χ₁ : Y → ℝ) (hχ₀_sq : ∀ y, χ₀ y ^ 2 = 1) (hχ₀_bal : ∑ y : Y, χ₀ y = 0)
    (hχ₁_sq : ∀ y, χ₁ y ^ 2 = 1)
    (hrel : (∀ y, χ₁ y = 1) ∨ (∀ y, χ₁ y = χ₀ y) ∨ (∀ y, χ₁ y = -χ₀ y) ∨
      ((∑ y : Y, χ₁ y = 0) ∧ (∑ y : Y, χ₀ y * χ₁ y = 0)))
    (v : Y → ℝ) :
    optSlotQuad u χ₀ (fun y => ((χ₁ y * v y : ℝ) : ℂ)) ≤
      optB u * optSlotQuad u χ₀ (fun y => ((v y : ℝ) : ℂ)) := by
  set a : ℝ := u ^ 4
  set b : ℝ := optB u
  have hb_bds := optB_bounds hu
  have hb_ge1 : 1 ≤ b := le_trans hb_bds.1 hb_bds.2.1
  have hb_ge_mid : (a + 1) / 2 ≤ b := hb_bds.2.1
  have hb_le_a : b ≤ a := hb_bds.2.2
  have ha_ge1 : 1 ≤ a := one_le_pow₀ hu
  have hquad : 2 * b ^ 2 - (a - 1) * b - 2 * a = 0 := optB_quad_eq u
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  -- Express `optSlotQuad` explicitly in terms of `∑ v²`, `∑ χ₀ v²`, `μ₀`, `μc`!
  have hform : ∀ g : Y → ℝ,
      optSlotQuad u χ₀ (fun y => ((g y : ℝ) : ℂ)) =
        ((a + 1) / 2) * (∑ y : Y, g y ^ 2) + ((a - 1) / 2) * (∑ y : Y, χ₀ y * g y ^ 2) -
        ((a - 1) / 2) * M * ((∑ y : Y, g y) / M) ^ 2 -
        (a - 1) * M * ((∑ y : Y, g y) / M) * ((∑ y : Y, χ₀ y * g y) / M) +
        (b - (a + 1) / 2) * M * ((∑ y : Y, χ₀ y * g y) / M) ^ 2 := by
    intro g
    rw [optSlotQuad_real_formula u χ₀ hχ₀_sq hχ₀_bal g]
    set μ₀ : ℝ := (∑ y : Y, g y) / M
    set μc : ℝ := (∑ y : Y, χ₀ y * g y) / M
    have hsum_g : ∑ y : Y, g y = M * μ₀ := by simp only [μ₀]; field_simp [hM_ne]
    have hsum_cg : ∑ y : Y, χ₀ y * g y = M * μc := by simp only [μc]; field_simp [hM_ne]
    have hw_eq : ∀ y : Y, (if χ₀ y = 1 then a else 1) = (a + 1) / 2 + ((a - 1) / 2) * χ₀ y := fun y => by
      rcases sq_eq_one_iff.mp (hχ₀_sq y) with h | h
      · rw [if_pos h, h]; ring
      · have hne : χ₀ y ≠ 1 := by linarith
        rw [if_neg hne, h]; ring
    unfold singleSlotPotReal
    dsimp only
    have havg : (1 / M) * ∑ z : Y, g z = μ₀ := by simp only [μ₀]; ring
    change (∑ y : Y, (if χ₀ y = 1 then a else 1) * (g y - (1 / M) * ∑ z : Y, g z) ^ 2) +
        1 * (M * ((1 / M) * ∑ z : Y, g z) ^ 2) + (b - (a + 1) / 2) * M * μc ^ 2 = _
    simp_rw [hw_eq, havg]
    have hexp : ∀ y : Y, ((a + 1) / 2 + ((a - 1) / 2) * χ₀ y) * (g y - μ₀) ^ 2 =
        ((a + 1) / 2) * g y ^ 2 - (a + 1) * μ₀ * g y + ((a + 1) / 2) * μ₀ ^ 2 +
        ((a - 1) / 2) * (χ₀ y * g y ^ 2) - (a - 1) * μ₀ * (χ₀ y * g y) +
        ((a - 1) / 2) * μ₀ ^ 2 * χ₀ y := fun y => by ring
    rw [Finset.sum_congr rfl (fun y _ => hexp y)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hχ₀_bal, mul_zero, add_zero, hsum_g, hsum_cg]
    ring
  have hQ_nn : 0 ≤ optSlotQuad u χ₀ (fun y => ((v y : ℝ) : ℂ)) := by
    unfold optSlotQuad
    exact Finset.sum_nonneg (fun tag _ => mul_nonneg (le_of_lt (slotEig_pos hu tag))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hsame : optSlotQuad u χ₀ (fun y => ((χ₀ y * v y : ℝ) : ℂ)) ≤
      optB u * optSlotQuad u χ₀ (fun y => ((v y : ℝ) : ℂ)) := by
    rw [hform (fun y => χ₀ y * v y), hform v]
    have hsq : ∀ y : Y, (χ₀ y * v y) ^ 2 = v y ^ 2 := fun y => by rw [mul_pow, hχ₀_sq y, one_mul]
    have hsum2 : ∑ y : Y, χ₀ y * (χ₀ y * v y) = ∑ y : Y, v y := Finset.sum_congr rfl (fun y _ => by
      calc χ₀ y * (χ₀ y * v y) = χ₀ y ^ 2 * v y := by ring
        _ = v y := by rw [hχ₀_sq y, one_mul])
    simp_rw [hsq]; rw [hsum2]
    set S2 : ℝ := ∑ y : Y, v y ^ 2
    set Sc2 : ℝ := ∑ y : Y, χ₀ y * v y ^ 2
    set μ₀ : ℝ := (∑ y : Y, v y) / M
    set μc : ℝ := (∑ y : Y, χ₀ y * v y) / M
    have hperp_nn : 0 ≤ ((a + 1) / 2) * S2 + ((a - 1) / 2) * Sc2 -
        ((a + 1) / 2) * M * (μ₀ ^ 2 + μc ^ 2) - (a - 1) * M * μ₀ * μc := by
      have hq_exp := hform v
      have : ((a + 1) / 2) * S2 + ((a - 1) / 2) * Sc2 -
          ((a + 1) / 2) * M * (μ₀ ^ 2 + μc ^ 2) - (a - 1) * M * μ₀ * μc =
          optSlotQuad u χ₀ (fun y => ((v y : ℝ) : ℂ)) - M * μ₀ ^ 2 - b * M * μc ^ 2 := by
        rw [hq_exp]; ring
      rw [this]; unfold optSlotQuad; rw [Fin.sum_univ_four]
      have hM_def : (Fintype.card Y : ℝ) = M := rfl
      have h0 : ∑ y : Y, ‖slotProj χ₀ 0 (fun y => ((v y : ℝ) : ℂ)) y‖ ^ 2 = M * μ₀ ^ 2 := by
        have hμ₀_c : ((1 / M : ℝ) : ℂ) * ∑ z : Y, ((v z : ℝ) : ℂ) = ((μ₀ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_sum, ← Complex.ofReal_mul]; congr 1; simp only [μ₀]; ring
        have hpt : ∀ y : Y, ‖slotProj χ₀ 0 (fun y => ((v y : ℝ) : ℂ)) y‖ ^ 2 = μ₀ ^ 2 := fun y => by
          simp only [slotProj, Fin.val_zero, hM_def, hμ₀_c, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
      have h1' : ∑ y : Y, ‖slotProj χ₀ 1 (fun y => ((v y : ℝ) : ℂ)) y‖ ^ 2 = M * μc ^ 2 := by
        have hμc_c : ((1 / M : ℝ) : ℂ) * ∑ z : Y, ((χ₀ z : ℝ) : ℂ) * ((v z : ℝ) : ℂ) = ((μc : ℝ) : ℂ) := by
          simp_rw [← Complex.ofReal_mul]; rw [← Complex.ofReal_sum, ← Complex.ofReal_mul]
          congr 1; simp only [μc]; ring
        have hpt : ∀ y : Y, ‖slotProj χ₀ 1 (fun y => ((v y : ℝ) : ℂ)) y‖ ^ 2 = μc ^ 2 := fun y => by
          unfold slotProj; dsimp only
          rw [hM_def, hμc_c, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, hχ₀_sq y, one_mul]
        simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
      rw [h0, h1']
      change 0 ≤ 1 * (M * μ₀ ^ 2) + b * (M * μc ^ 2) +
          u ^ 4 * (∑ y : Y, ‖slotProj χ₀ 2 (fun y => ((v y : ℝ) : ℂ)) y‖ ^ 2) +
          1 * (∑ y : Y, ‖slotProj χ₀ 3 (fun y => ((v y : ℝ) : ℂ)) y‖ ^ 2) - M * μ₀ ^ 2 - b * M * μc ^ 2
      have h2nn : 0 ≤ u ^ 4 * ∑ y : Y, ‖slotProj χ₀ 2 (fun y => ((v y : ℝ) : ℂ)) y‖ ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      have h3nn : 0 ≤ 1 * ∑ y : Y, ‖slotProj χ₀ 3 (fun y => ((v y : ℝ) : ℂ)) y‖ ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      linarith only [h2nn, h3nn]
    have hdiff_id :
        b * (((a + 1) / 2) * S2 + ((a - 1) / 2) * Sc2 - ((a - 1) / 2) * M * μ₀ ^ 2 -
            (a - 1) * M * μ₀ * μc + (b - (a + 1) / 2) * M * μc ^ 2) -
        (((a + 1) / 2) * S2 + ((a - 1) / 2) * Sc2 - ((a - 1) / 2) * M * μc ^ 2 -
            (a - 1) * M * μc * μ₀ + (b - (a + 1) / 2) * M * μ₀ ^ 2) =
        (b - 1) * (((a + 1) / 2) * S2 + ((a - 1) / 2) * Sc2 -
            ((a + 1) / 2) * M * (μ₀ ^ 2 + μc ^ 2) - (a - 1) * M * μ₀ * μc) +
        (b ^ 2 - 1) * M * μc ^ 2 := by ring
    have hnn1 : 0 ≤ (b - 1) * (((a + 1) / 2) * S2 + ((a - 1) / 2) * Sc2 -
        ((a + 1) / 2) * M * (μ₀ ^ 2 + μc ^ 2) - (a - 1) * M * μ₀ * μc) :=
      mul_nonneg (by linarith only [hb_ge1]) hperp_nn
    have hb2_nn : 0 ≤ b ^ 2 - 1 := by
      have : b ^ 2 - 1 = (b - 1) * (b + 1) := by ring
      rw [this]; exact mul_nonneg (by linarith only [hb_ge1]) (by linarith only [hb_ge1])
    have hnn2 : 0 ≤ (b ^ 2 - 1) * M * μc ^ 2 := mul_nonneg (mul_nonneg hb2_nn (le_of_lt hM_pos)) (sq_nonneg _)
    linarith only [hdiff_id, hnn1, hnn2]
  rcases hrel with h1 | h2 | h3 | ⟨hχ₁_bal, hχ₀₁_bal⟩
  · -- Case 1: `χ₁ = 1`
    have heq : (fun y => ((χ₁ y * v y : ℝ) : ℂ)) = (fun y => ((v y : ℝ) : ℂ)) := by
      funext y; simp [h1 y]
    rw [heq]
    have : (optB u - 1) * optSlotQuad u χ₀ (fun y => ((v y : ℝ) : ℂ)) ≥ 0 :=
      mul_nonneg (by linarith only [hb_ge1]) hQ_nn
    linarith only [this]
  · -- Case 2: `χ₁ = χ₀`
    have heq : (fun y => ((χ₁ y * v y : ℝ) : ℂ)) = (fun y => ((χ₀ y * v y : ℝ) : ℂ)) := by
      funext y; rw [h2 y]
    rw [heq]; exact hsame
  · -- Case 3: `χ₁ = -χ₀` (same as Case 2 up to global sign!)
    have hneg : ∀ y : Y, (χ₁ y * v y) = - (χ₀ y * v y) := fun y => by rw [h3 y]; ring
    have hsymm : optSlotQuad u χ₀ (fun y => ((χ₁ y * v y : ℝ) : ℂ)) =
        optSlotQuad u χ₀ (fun y => ((χ₀ y * v y : ℝ) : ℂ)) := by
      rw [hform (fun y => χ₁ y * v y), hform (fun y => χ₀ y * v y)]
      simp_rw [hneg]
      have hs1 : ∀ y : Y, (-(χ₀ y * v y)) ^ 2 = (χ₀ y * v y) ^ 2 := fun y => by ring
      have hs2 : ∑ y : Y, -(χ₀ y * v y) = -(∑ y : Y, χ₀ y * v y) := Finset.sum_neg_distrib
      have hs3 : ∑ y : Y, χ₀ y * -(χ₀ y * v y) = -(∑ y : Y, χ₀ y * (χ₀ y * v y)) := by
        simp_rw [mul_neg, Finset.sum_neg_distrib]
      simp_rw [hs1]; rw [hs2, hs3]; ring
    rw [hsymm]; exact hsame
  · -- Case 4: `χ₁ ⟂ {1, χ₀}` — the exact 4D orthogonal decomposition `{1, χ₀, χ₁, χ₀ χ₁}`!
    set α₀ : ℝ := (∑ y : Y, v y) / M
    set αc : ℝ := (∑ y : Y, χ₀ y * v y) / M
    set γ₀ : ℝ := (∑ y : Y, χ₁ y * v y) / M
    set γc : ℝ := (∑ y : Y, χ₀ y * χ₁ y * v y) / M
    -- Remainder `r(y) = v(y) - α₀ - αc χ₀(y) - γ₀ χ₁(y) - γc χ₀(y) χ₁(y)` is orthogonal to all 4!
    let r : Y → ℝ := fun y => v y - α₀ - αc * χ₀ y - γ₀ * χ₁ y - γc * (χ₀ y * χ₁ y)
    have hsum_v  : ∑ y : Y, v y = M * α₀ := by simp only [α₀]; field_simp [hM_ne]
    have hsum_0v : ∑ y : Y, χ₀ y * v y = M * αc := by simp only [αc]; field_simp [hM_ne]
    have hsum_1v : ∑ y : Y, χ₁ y * v y = M * γ₀ := by simp only [γ₀]; field_simp [hM_ne]
    have hsum_01v : ∑ y : Y, χ₀ y * χ₁ y * v y = M * γc := by simp only [γc]; field_simp [hM_ne]
    -- Compute `∑ w(y) * r(y)² ≥ 0` explicitly in terms of `S2, Sc2, α₀, αc, γ₀, γc`!
    have hr_nn : 0 ≤ ∑ y : Y, (if χ₀ y = 1 then a else 1) * r y ^ 2 :=
      Finset.sum_nonneg (fun y _ => mul_nonneg (by split_ifs <;> linarith) (sq_nonneg _))
    have hw_eq : ∀ y : Y, (if χ₀ y = 1 then a else 1) = (a + 1) / 2 + ((a - 1) / 2) * χ₀ y := fun y => by
      rcases sq_eq_one_iff.mp (hχ₀_sq y) with h | h
      · rw [if_pos h, h]; ring
      · have hne : χ₀ y ≠ 1 := by linarith
        rw [if_neg hne, h]; ring
    set S2 : ℝ := ∑ y : Y, v y ^ 2
    set Sc2 : ℝ := ∑ y : Y, χ₀ y * v y ^ 2
    -- Two exact orthogonal projections of `S2` and `Sc2` onto `{1, χ₀, χ₁, χ₀ χ₁}`:
    have hS2_rem : ∑ y : Y, r y ^ 2 = S2 - M * (α₀ ^ 2 + αc ^ 2 + γ₀ ^ 2 + γc ^ 2) := by
      have hpt : ∀ y : Y, r y ^ 2 =
          v y ^ 2 - 2 * α₀ * v y - 2 * αc * (χ₀ y * v y) - 2 * γ₀ * (χ₁ y * v y) -
          2 * γc * (χ₀ y * χ₁ y * v y) + (α₀ ^ 2 + αc ^ 2 + γ₀ ^ 2 + γc ^ 2) +
          (2 * α₀ * αc + 2 * γ₀ * γc) * χ₀ y + (2 * α₀ * γ₀ + 2 * αc * γc) * χ₁ y +
          (2 * α₀ * γc + 2 * αc * γ₀) * (χ₀ y * χ₁ y) := fun y => by
        simp only [r]
        have h0s := hχ₀_sq y; have h1s := hχ₁_sq y
        linear_combination (αc ^ 2 + γc ^ 2 * χ₁ y ^ 2) * h0s +
          (γ₀ ^ 2 + γc ^ 2) * h1s +
          2 * γ₀ * γc * χ₀ y * h1s + 2 * αc * γc * χ₁ y * h0s
      rw [Finset.sum_congr rfl (fun y _ => hpt y)]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hχ₀_bal, hχ₁_bal, hχ₀₁_bal,
        hsum_v, hsum_0v, hsum_1v, hsum_01v]
      ring
    have hSc2_rem : ∑ y : Y, χ₀ y * r y ^ 2 = Sc2 - 2 * M * (α₀ * αc + γ₀ * γc) := by
      have hpt : ∀ y : Y, χ₀ y * r y ^ 2 =
          χ₀ y * v y ^ 2 - 2 * α₀ * (χ₀ y * v y) - 2 * αc * v y -
          2 * γ₀ * (χ₀ y * χ₁ y * v y) - 2 * γc * (χ₁ y * v y) +
          2 * (α₀ * αc + γ₀ * γc) + (α₀ ^ 2 + αc ^ 2 + γ₀ ^ 2 + γc ^ 2) * χ₀ y +
          (2 * α₀ * γc + 2 * αc * γ₀) * χ₁ y + (2 * α₀ * γ₀ + 2 * αc * γc) * (χ₀ y * χ₁ y) := fun y => by
        simp only [r]
        have h0s := hχ₀_sq y; have h1s := hχ₁_sq y
        linear_combination
          (-2 * αc * v y - 2 * γc * χ₁ y * v y + 2 * α₀ * αc + 2 * γ₀ * γc * χ₁ y ^ 2 +
            2 * αc * γ₀ * χ₁ y + 2 * α₀ * γc * χ₁ y + 2 * αc * γc * χ₀ y * χ₁ y +
            (αc ^ 2 + γc ^ 2 * χ₁ y ^ 2) * χ₀ y) * h0s +
          (2 * γ₀ * γc + (γ₀ ^ 2 + γc ^ 2) * χ₀ y) * h1s
      rw [Finset.sum_congr rfl (fun y _ => hpt y)]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hχ₀_bal, hχ₁_bal, hχ₀₁_bal,
        hsum_v, hsum_0v, hsum_1v, hsum_01v]
      ring
    have hrem_nn : 0 ≤ ((a + 1) / 2) * (S2 - M * (α₀ ^ 2 + αc ^ 2 + γ₀ ^ 2 + γc ^ 2)) +
        ((a - 1) / 2) * (Sc2 - 2 * M * (α₀ * αc + γ₀ * γc)) := by
      rw [← hS2_rem, ← hSc2_rem]
      have hrew : ((a + 1) / 2) * (∑ y : Y, r y ^ 2) + ((a - 1) / 2) * (∑ y : Y, χ₀ y * r y ^ 2) =
          ∑ y : Y, (if χ₀ y = 1 then a else 1) * r y ^ 2 := by
        simp_rw [hw_eq, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hrew]; exact hr_nn
    -- Rewrite LHS and RHS via `hform`!
    rw [hform (fun y => χ₁ y * v y), hform v]
    have hsq : ∀ y : Y, (χ₁ y * v y) ^ 2 = v y ^ 2 := fun y => by rw [mul_pow, hχ₁_sq y, one_mul]
    have hmul_assoc : ∀ y : Y, χ₀ y * (χ₁ y * v y) = χ₀ y * χ₁ y * v y := fun y => by ring
    simp_rw [hsq]
    have hsum01 : ∑ y : Y, χ₀ y * (χ₁ y * v y) = ∑ y : Y, χ₀ y * χ₁ y * v y :=
      Finset.sum_congr rfl (fun y _ => hmul_assoc y)
    rw [hsum01]
    -- Now `b * RHS - LHS` splits cleanly into:
    --   `(b - 1) * rem_nn` + `M * Q_α(α₀, αc)` + `M * Q_γ(γ₀, γc)`!
    set R : ℝ := ((a + 1) / 2) * (S2 - M * (α₀ ^ 2 + αc ^ 2 + γ₀ ^ 2 + γc ^ 2)) +
        ((a - 1) / 2) * (Sc2 - 2 * M * (α₀ * αc + γ₀ * γc))
    set Qα : ℝ := (b - (a + 1) / 2) * α₀ ^ 2 - (a - 1) * α₀ * αc + (b ^ 2 - (a + 1) / 2) * αc ^ 2
    set Qγ : ℝ := (b * ((a + 1) / 2) - 1) * γ₀ ^ 2 + b * (a - 1) * γ₀ * γc +
        (b * ((a + 1) / 2) - b) * γc ^ 2
    have hsplit_id :
        b * (((a + 1) / 2) * S2 + ((a - 1) / 2) * Sc2 - ((a - 1) / 2) * M * α₀ ^ 2 -
            (a - 1) * M * α₀ * αc + (b - (a + 1) / 2) * M * αc ^ 2) -
        (((a + 1) / 2) * S2 + ((a - 1) / 2) * Sc2 - ((a - 1) / 2) * M * γ₀ ^ 2 -
            (a - 1) * M * γ₀ * γc + (b - (a + 1) / 2) * M * γc ^ 2) =
        (b - 1) * R + M * Qα + M * Qγ := by
      simp only [R, Qα, Qγ]; ring
    -- Prove `Qα ≥ 0` (exact single square from `2 b² - (a - 1) b - 2 a = 0`!)
    have hQα_nn : 0 ≤ Qα := by
      by_cases ha1 : a = 1
      · have hb1 : b = 1 := le_antisymm (by linarith only [hb_le_a, ha1]) hb_ge1
        simp only [Qα, ha1, hb1]; norm_num
      · have ha_gt1 : 1 < a := lt_of_le_of_ne ha_ge1 (Ne.symm ha1)
        have hcoef_pos : 0 < 4 * (b - (a + 1) / 2) := by
          by_contra hle; push_neg at hle
          have hbeq : b = (a + 1) / 2 := by linarith only [hb_ge_mid, hle]
          have hcontra : 2 * ((a + 1) / 2) ^ 2 - (a - 1) * ((a + 1) / 2) - 2 * a = 1 - a := by ring
          rw [hbeq] at hquad
          linarith only [hquad, hcontra, ha_gt1]
        have hdisc0 : 4 * (b - (a + 1) / 2) * Qα =
            (2 * (b - (a + 1) / 2) * α₀ - (a - 1) * αc) ^ 2 := by
          simp only [Qα]
          linear_combination (2 * (b - 1) * αc ^ 2) * hquad
        have hsq_nn : 0 ≤ 4 * (b - (a + 1) / 2) * Qα := by rw [hdisc0]; positivity
        exact nonneg_of_mul_nonneg_right hsq_nn hcoef_pos
    -- Prove `Qγ ≥ 0` (exact 2-square identity in `γ₀ + γc`, `γ₀ - γc`!)
    have hQγ_nn : 0 ≤ Qγ := by
      by_cases hb1 : b = 1
      · have ha1 : a = 1 := by
          rw [hb1] at hquad; linarith only [hquad]
        simp only [Qγ, hb1, ha1]; norm_num
      · have hb_gt1 : 1 < b := lt_of_le_of_ne hb_ge1 (Ne.symm hb1)
        have h2sq' : 8 * (b - 1) * Qγ =
            2 * ((b - 1) * (γ₀ - γc) + (b - 1) * (γ₀ + γc)) ^ 2 +
            4 * b * (b - 1) * (a - 1) * (γ₀ + γc) ^ 2 := by
          simp only [Qγ]; ring
        have hnn_rhs : 0 ≤ 8 * (b - 1) * Qγ := by
          rw [h2sq']
          have h1 : 0 ≤ 2 * ((b - 1) * (γ₀ - γc) + (b - 1) * (γ₀ + γc)) ^ 2 := by positivity
          have h2 : 0 ≤ 4 * b * (b - 1) * (a - 1) * (γ₀ + γc) ^ 2 :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hb_ge1]))
              (by linarith only [hb_ge1])) (by linarith only [ha_ge1])) (sq_nonneg _)
          linarith only [h1, h2]
        exact nonneg_of_mul_nonneg_right hnn_rhs (by linarith only [hb_gt1])
    have hnn_R : 0 ≤ (b - 1) * R := mul_nonneg (by linarith only [hb_ge1]) hrem_nn
    have hnn_a : 0 ≤ M * Qα := mul_nonneg (le_of_lt hM_pos) hQα_nn
    have hnn_g : 0 ≤ M * Qγ := mul_nonneg (le_of_lt hM_pos) hQγ_nn
    change ((a + 1) / 2) * S2 + ((a - 1) / 2) * Sc2 - ((a - 1) / 2) * M * γ₀ ^ 2 -
        (a - 1) * M * γ₀ * γc + (b - (a + 1) / 2) * M * γc ^ 2 ≤
      b * (((a + 1) / 2) * S2 + ((a - 1) / 2) * Sc2 - ((a - 1) / 2) * M * α₀ ^ 2 -
        (a - 1) * M * α₀ * αc + (b - (a + 1) / 2) * M * αc ^ 2)
    have hdiff_nn : 0 ≤ (b - 1) * R + M * Qα + M * Qγ := add_nonneg (add_nonneg hnn_R hnn_a) hnn_g
    rw [← hsplit_id] at hdiff_nn
    exact sub_nonneg.mp hdiff_nn

/-- Complex version of the exact 1-slot optimal `3/2` hyperplane operator bound! -/
lemma optSlotQuad_xor_le {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {u : ℝ} (hu : 1 ≤ u)
    (χ₀ χ₁ : Y → ℝ) (hχ₀_sq : ∀ y, χ₀ y ^ 2 = 1) (hχ₀_bal : ∑ y : Y, χ₀ y = 0)
    (hχ₁_sq : ∀ y, χ₁ y ^ 2 = 1)
    (hrel : (∀ y, χ₁ y = 1) ∨ (∀ y, χ₁ y = χ₀ y) ∨ (∀ y, χ₁ y = -χ₀ y) ∨
      ((∑ y : Y, χ₁ y = 0) ∧ (∑ y : Y, χ₀ y * χ₁ y = 0)))
    (v : Y → ℂ) :
    optSlotQuad u χ₀ (fun y => ((χ₁ y : ℝ) : ℂ) * v y) ≤ optB u * optSlotQuad u χ₀ v := by
  rw [optSlotQuad_complex_split u χ₀ (fun y => ((χ₁ y : ℝ) : ℂ) * v y),
      optSlotQuad_complex_split u χ₀ v, mul_add]
  have hre : (fun y => ((((χ₁ y : ℝ) : ℂ) * v y).re : ℂ)) = (fun y => ((χ₁ y * (v y).re : ℝ) : ℂ)) := by
    funext y; simp
  have him : (fun y => ((((χ₁ y : ℝ) : ℂ) * v y).im : ℂ)) = (fun y => ((χ₁ y * (v y).im : ℝ) : ℂ)) := by
    funext y; simp
  rw [hre, him]
  exact add_le_add
    (optSlotQuad_real_xor_le hu χ₀ χ₁ hχ₀_sq hχ₀_bal hχ₁_sq hrel (fun y => (v y).re))
    (optSlotQuad_real_xor_le hu χ₀ χ₁ hχ₀_sq hχ₀_bal hχ₁_sq hrel (fun y => (v y).im))

/-- Dominance over the raw compressed-database 1-slot MGF potential:
    `∑_{d : Option Y} w_a(d) * ‖singleSlotComp v d‖² ≤ optSlotQuad u χ₀ v`. -/
lemma singleSlotComp_mgf_le_optSlotQuad {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {u : ℝ} (hu : 1 ≤ u) (χ₀ : Y → ℝ) (hχ₀_sq : ∀ y, χ₀ y ^ 2 = 1) (hχ₀_bal : ∑ y : Y, χ₀ y = 0)
    (v : Y → ℂ) :
    ∑ d : Option Y, (match d with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
        ‖∑ y : Y, ((stdDecompIsom Y d y : ℝ) : ℂ) * v y‖ ^ 2 ≤
      optSlotQuad u χ₀ v := by
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  -- Both sides split cleanly into `Re v` + `Im v`!
  have hL_split : ∀ f : Y → ℂ,
      ∑ d : Option Y, (match d with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
          ‖∑ y : Y, ((stdDecompIsom Y d y : ℝ) : ℂ) * f y‖ ^ 2 =
      singleSlotPotReal (fun y => if χ₀ y = 1 then u ^ 4 else 1) 1 (fun y => (f y).re) +
      singleSlotPotReal (fun y => if χ₀ y = 1 then u ^ 4 else 1) 1 (fun y => (f y).im) := by
    intro f
    have hcomp_re : ∀ (g : Y → ℝ),
        ∑ d : Option Y, (match d with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
            (∑ y : Y, stdDecompIsom Y d y * g y) ^ 2 =
          singleSlotPotReal (fun y => if χ₀ y = 1 then u ^ 4 else 1) 1 g := by
      intro g
      rw [Fintype.sum_option]
      unfold singleSlotPotReal
      dsimp only
      have hnone : (∑ y : Y, stdDecompIsom Y none y * g y) ^ 2 = M * ((1 / M) * ∑ y : Y, g y) ^ 2 := by
        have hpt : ∀ y : Y, stdDecompIsom Y none y * g y = (1 / Real.sqrt M) * g y := fun y => by
          rw [StandardOracleCollisionFinding.stdDecompIsom_none]
        simp_rw [hpt, ← Finset.mul_sum, mul_pow, one_div, inv_pow, Real.sq_sqrt (le_of_lt hM_pos)]
        field_simp [hM_ne]; ring
      have hsome : ∀ y₀ : Y, ∑ y : Y, stdDecompIsom Y (some y₀) y * g y =
          g y₀ - (1 / M) * ∑ z : Y, g z := fun y₀ => by
        have hpt : ∀ y : Y, stdDecompIsom Y (some y₀) y * g y =
            (if y₀ = y then g y else 0) - (1 / M) * g y := fun y => by
          rw [StandardOracleCollisionFinding.stdDecompIsom_some]
          split_ifs <;> ring
        simp only [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hnone]
      simp_rw [hsome]
      ring
    have hsq_split : ∀ d : Option Y,
        ‖∑ y : Y, ((stdDecompIsom Y d y : ℝ) : ℂ) * f y‖ ^ 2 =
          (∑ y : Y, stdDecompIsom Y d y * (f y).re) ^ 2 +
          (∑ y : Y, stdDecompIsom Y d y * (f y).im) ^ 2 := fun d => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
      ring
    simp_rw [hsq_split, mul_add, Finset.sum_add_distrib, hcomp_re]
  rw [hL_split v, optSlotQuad_complex_split u χ₀ v,
      optSlotQuad_real_formula u χ₀ hχ₀_sq hχ₀_bal (fun y => (v y).re),
      optSlotQuad_real_formula u χ₀ hχ₀_sq hχ₀_bal (fun y => (v y).im)]
  have hdiff_nn : 0 ≤ optB u - (u ^ 4 + 1) / 2 := by have := (optB_bounds hu).2.1; linarith
  have h1 : 0 ≤ (optB u - (u ^ 4 + 1) / 2) * M * ((∑ y : Y, χ₀ y * (v y).re) / M) ^ 2 :=
    mul_nonneg (mul_nonneg hdiff_nn (le_of_lt hM_pos)) (sq_nonneg _)
  have h2 : 0 ≤ (optB u - (u ^ 4 + 1) / 2) * M * ((∑ y : Y, χ₀ y * (v y).im) / M) ^ 2 :=
    mul_nonneg (mul_nonneg hdiff_nn (le_of_lt hM_pos)) (sq_nonneg _)
  linarith

/-! #### Multi-Slot Tensor Lifting via Explicit 4-Tag Projections (Zero Spectral Theorem!) -/

section MultiSlotOptimalLift

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Explicit matrix entry of single-slot orthogonal projector `slotProj χ₀ tag` on `Y × Y`. -/
noncomputable def slotProjEntry (χ₀ : Y → ℝ) (tag : Fin 4) (y₁ y₂ : Y) : ℝ :=
  let M : ℝ := (Fintype.card Y : ℝ)
  match tag.val with
  | 0 => 1 / M
  | 1 => (χ₀ y₁ * χ₀ y₂) / M
  | 2 => if χ₀ y₁ = 1 then (if y₁ = y₂ then 1 else 0) - 1 / M - χ₀ y₂ / M else 0
  | _ => if χ₀ y₁ = -1 then (if y₁ = y₂ then 1 else 0) - 1 / M + χ₀ y₂ / M else 0

lemma slotProj_eq_sum_entry (χ₀ : Y → ℝ) (tag : Fin 4) (v : Y → ℂ) (y₁ : Y) :
    slotProj χ₀ tag v y₁ = ∑ y₂ : Y, ((slotProjEntry χ₀ tag y₁ y₂ : ℝ) : ℂ) * v y₂ := by
  fin_cases tag
  · simp only [slotProj, slotProjEntry, Fin.val_zero, Finset.mul_sum]
  · simp only [slotProj, slotProjEntry, Fin.val_one, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y₂ _
    simp only [Complex.ofReal_div, Complex.ofReal_mul, one_div, Complex.ofReal_inv]; ring
  · simp only [slotProj, slotProjEntry, Fin.val_two]
    split_ifs with h
    · have hdelta : ∀ y₂ : Y, (((if y₁ = y₂ then (1 : ℝ) else 0) : ℝ) : ℂ) = if y₁ = y₂ then 1 else 0 := fun y₂ => by
        split_ifs <;> simp
      simp only [Complex.ofReal_sub, hdelta, sub_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro y₂ _
      simp only [Complex.ofReal_div, one_div, Complex.ofReal_inv]; ring
    · simp
  · have h3 : (3 : Fin 4).val = 3 := rfl
    simp only [slotProj, slotProjEntry, h3]
    split_ifs with h
    · have hdelta : ∀ y₂ : Y, (((if y₁ = y₂ then (1 : ℝ) else 0) : ℝ) : ℂ) = if y₁ = y₂ then 1 else 0 := fun y₂ => by
        split_ifs <;> simp
      simp only [Complex.ofReal_add, Complex.ofReal_sub, hdelta, add_mul, sub_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro y₂ _
      simp only [Complex.ofReal_div, one_div, Complex.ofReal_inv]; ring
    · simp

/-- Hybrid multi-slot state map parameterized by a subset `S : Finset X` of slots using the
    optimal 4-tag projector (`τ : X → Fin 4`) and the complementary slots `x ∉ S` using the
    compressed-oracle transform `stdDecompIsom Y (D x) (H x)`. -/
noncomputable def hybridProj (χ₀ : Y → ℝ) (S : Finset X) (τ : X → Fin 4) (D : X → Option Y)
    (φ : (X → Y) → ℂ) (H₁ : X → Y) : ℂ :=
  ∑ H₂ : X → Y,
    (((∏ x ∈ S, slotProjEntry χ₀ (τ x) (H₁ x) (H₂ x)) *
      (∏ x ∈ Sᶜ, stdDecompIsom Y (D x) (H₂ x)) : ℝ) : ℂ) * φ H₂

/-- Pure optimal multi-slot quadratic form (`S = Finset.univ`):
    `multiOptQuad u χ₀ φ = ∑_{τ : X → Fin 4} (∏ x, slotEig u (τ x)) * ∑_{H₁} ‖P_τ φ H₁‖²`. -/
noncomputable def multiOptQuad (u : ℝ) (χ₀ : Y → ℝ) (φ : (X → Y) → ℂ) : ℝ :=
  ∑ τ : X → Fin 4, (∏ x : X, slotEig u (τ x)) *
    ∑ H₁ : X → Y, ‖∑ H₂ : X → Y, ((∏ x : X, slotProjEntry χ₀ (τ x) (H₁ x) (H₂ x) : ℝ) : ℂ) * φ H₂‖ ^ 2

/-- Hybrid multi-slot quadratic form interpolating between `multiOptQuad` (`S = univ`) and
    raw compressed-database MGF `∑_D w_a(D) ‖compMap φ D‖²` (`S = ∅`)! -/
noncomputable def hybridQuad (u : ℝ) (χ₀ : Y → ℝ) (S : Finset X) (φ : (X → Y) → ℂ) : ℝ :=
  ∑ τ : {x // x ∈ S} → Fin 4,
    ∑ D : {x // x ∉ S} → Option Y,
      (∏ x : {x // x ∈ S}, slotEig u (τ x)) *
      (∏ x : {x // x ∉ S}, match D x with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
      ∑ H₁ : {x // x ∈ S} → Y,
        ‖∑ H₂ : X → Y,
          (((∏ x : {x // x ∈ S}, slotProjEntry χ₀ (τ x) (H₁ x) (H₂ x.1)) *
            (∏ x : {x // x ∉ S}, stdDecompIsom Y (D x) (H₂ x.1)) : ℝ) : ℂ) * φ H₂‖ ^ 2

/-- At `S = ∅`, `hybridQuad` equals the exact compressed-database MGF `∑_D (∏_x w_a(D x)) ‖allSlotsComp φ D‖²`! -/
lemma hybridQuad_empty (u : ℝ) (χ₀ : Y → ℝ) (φ : (X → Y) → ℂ) :
    hybridQuad u χ₀ (∅ : Finset X) φ =
      ∑ D : X → Option Y,
        (∏ x : X, match D x with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
        ‖allSlotsComp φ D‖ ^ 2 := by
  unfold hybridQuad allSlotsComp
  -- Both `{x // x ∈ ∅} → Fin 4` and `{x // x ∈ ∅} → Y` are singletons (`Unique`)!
  have h1 : Unique ({x : X // x ∈ (∅ : Finset X)} → Fin 4) :=
    { default := fun x => absurd x.2 (Finset.not_mem_empty _)
      uniq := fun f => funext (fun x => absurd x.2 (Finset.not_mem_empty _)) }
  have h2 : Unique ({x : X // x ∈ (∅ : Finset X)} → Y) :=
    { default := fun x => absurd x.2 (Finset.not_mem_empty _)
      uniq := fun f => funext (fun x => absurd x.2 (Finset.not_mem_empty _)) }
  rw [Fintype.sum_unique]
  let eNotEmpty : {x : X // x ∉ (∅ : Finset X)} ≃ X :=
    { toFun := fun x => x.1
      invFun := fun x => ⟨x, Finset.not_mem_empty x⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  let eD : ({x : X // x ∉ (∅ : Finset X)} → Option Y) ≃ (X → Option Y) :=
    Equiv.piCongrLeft' (fun _ => Option Y) eNotEmpty
  refine Fintype.sum_equiv eD _ _ (fun D => ?_)
  rw [Fintype.sum_unique]
  have hp1 : (∏ x : {x : X // x ∈ (∅ : Finset X)}, slotEig u (h1.default x)) = 1 :=
    Finset.prod_eq_one (fun x _ => absurd x.2 (Finset.not_mem_empty _))
  have hp2 : ∀ H₂ : X → Y,
      (∏ x : {x : X // x ∈ (∅ : Finset X)}, slotProjEntry χ₀ (h1.default x) (h2.default x) (H₂ x.1)) = 1 :=
    fun _ => Finset.prod_eq_one (fun x _ => absurd x.2 (Finset.not_mem_empty _))
  rw [hp1, one_mul]
  congr 1
  · refine Fintype.prod_equiv eNotEmpty _ _ (fun x => ?_)
    have he : eD D (eNotEmpty x) = D x := by simp [eD, eNotEmpty]
    rw [he]
  · congr 2; apply Finset.sum_congr rfl; intro H₂ _
    rw [hp2 H₂, one_mul, Complex.ofReal_prod]
    congr 1
    refine Fintype.prod_equiv eNotEmpty _ _ (fun x => ?_)
    have he : eD D (eNotEmpty x) = D x := by simp [eD, eNotEmpty]
    rw [he]; rfl

/-- At `S = Finset.univ`, `hybridQuad` equals `multiOptQuad` identically! -/
lemma hybridQuad_univ (u : ℝ) (χ₀ : Y → ℝ) (φ : (X → Y) → ℂ) :
    hybridQuad u χ₀ (Finset.univ : Finset X) φ = multiOptQuad u χ₀ φ := by
  unfold hybridQuad multiOptQuad
  let eX : {x : X // x ∈ (Finset.univ : Finset X)} ≃ X :=
    { toFun := fun x => x.1, invFun := fun x => ⟨x, Finset.mem_univ x⟩,
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl }
  let eτ : ({x : X // x ∈ (Finset.univ : Finset X)} → Fin 4) ≃ (X → Fin 4) :=
    Equiv.piCongrLeft' (fun _ => Fin 4) eX
  let eH : ({x : X // x ∈ (Finset.univ : Finset X)} → Y) ≃ (X → Y) :=
    Equiv.piCongrLeft' (fun _ => Y) eX
  have hD : Unique ({x : X // x ∉ (Finset.univ : Finset X)} → Option Y) :=
    { default := fun x => absurd (Finset.mem_univ x.1) x.2
      uniq := fun f => funext (fun x => absurd (Finset.mem_univ x.1) x.2) }
  refine Fintype.sum_equiv eτ _ _ (fun τ => ?_)
  rw [Fintype.sum_unique]
  have hpD : (∏ x : {x : X // x ∉ (Finset.univ : Finset X)},
      match hD.default x with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) = 1 :=
    Finset.prod_eq_one (fun x _ => absurd (Finset.mem_univ x.1) x.2)
  rw [hpD, mul_one]
  congr 1
  · exact Fintype.prod_equiv eX _ _ (fun x => by simp [eτ, eX])
  · refine Fintype.sum_equiv eH _ _ (fun H₁ => ?_)
    congr 2; apply Finset.sum_congr rfl; intro H₂ _
    have hpD2 : (∏ x : {x : X // x ∉ (Finset.univ : Finset X)},
        stdDecompIsom Y (hD.default x) (H₂ x.1)) = 1 :=
      Finset.prod_eq_one (fun x _ => absurd (Finset.mem_univ x.1) x.2)
    rw [hpD2, mul_one]
    congr 1; congr 1
    exact Fintype.prod_equiv eX _ _ (fun x => by simp [eτ, eH, eX])

/-- One-slot insertion monotonicity of `hybridQuad`: replacing one slot `x₀ ∉ S` from compressed MGF
    to optimal 4-tag potential strictly increases (or preserves) `hybridQuad`! -/
lemma hybridQuad_le_insert [Nonempty Y] {u : ℝ} (hu : 1 ≤ u)
    (χ₀ : Y → ℝ) (hχ₀_sq : ∀ y, χ₀ y ^ 2 = 1) (hχ₀_bal : ∑ y : Y, χ₀ y = 0)
    (S : Finset X) (x₀ : X) (hx₀ : x₀ ∉ S) (φ : (X → Y) → ℂ) :
    hybridQuad u χ₀ S φ ≤ hybridQuad u χ₀ (insert x₀ S) φ := by
  unfold hybridQuad
  -- Split `{x // x ∉ S}` into `x₀` + `{x // x ∉ insert x₀ S}`, and `{x // x ∈ insert x₀ S}` into `x₀` + `{x // x ∈ S}`!
  let eNot : {x : X // x ∉ S} ≃ Unit ⊕ {x : X // x ∉ insert x₀ S} :=
    { toFun := fun x =>
        if h : x.1 = x₀ then Sum.inl ()
        else Sum.inr ⟨x.1, fun hm => by
          rcases Finset.mem_insert.mp hm with rfl | hS
          · exact h rfl
          · exact x.2 hS⟩
      invFun := fun s => match s with
        | Sum.inl () => ⟨x₀, hx₀⟩
        | Sum.inr x => ⟨x.1, fun hS => x.2 (Finset.mem_insert_of_mem hS)⟩
      left_inv := fun ⟨x, hx⟩ => by
        dsimp only; split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun s => by
        cases s with
        | inl u => cases u; simp
        | inr x =>
          have hne : x.1 ≠ x₀ := by
            intro h; exact x.2 (by rw [h]; exact Finset.mem_insert_self x₀ S)
          simp [hne] }
  let eIn : {x : X // x ∈ insert x₀ S} ≃ Unit ⊕ {x : X // x ∈ S} :=
    { toFun := fun x =>
        if h : x.1 = x₀ then Sum.inl ()
        else Sum.inr ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
      invFun := fun s => match s with
        | Sum.inl () => ⟨x₀, Finset.mem_insert_self x₀ S⟩
        | Sum.inr x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
      left_inv := fun ⟨x, hx⟩ => by
        dsimp only; split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun s => by
        cases s with
        | inl u => cases u; simp
        | inr x =>
          have hne : x.1 ≠ x₀ := fun h => hx₀ (h ▸ x.2)
          simp [hne] }
  let eD : ({x : X // x ∉ S} → Option Y) ≃ Option Y × ({x : X // x ∉ insert x₀ S} → Option Y) :=
    (Equiv.arrowCongr eNot (Equiv.refl _)).trans ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.funUnique Unit (Option Y)) (Equiv.refl _)))
  let eτ : ({x : X // x ∈ insert x₀ S} → Fin 4) ≃ Fin 4 × ({x : X // x ∈ S} → Fin 4) :=
    (Equiv.arrowCongr eIn (Equiv.refl _)).trans ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.funUnique Unit (Fin 4)) (Equiv.refl _)))
  let eH₁ : ({x : X // x ∈ insert x₀ S} → Y) ≃ Y × ({x : X // x ∈ S} → Y) :=
    (Equiv.arrowCongr eIn (Equiv.refl _)).trans ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.funUnique Unit Y) (Equiv.refl _)))
  let eH₂ := Equiv.piSplitAt x₀ (fun _ : X => Y)
  -- Helper: given `(τ_S, D_rest, H₁_S)`, define the 1-slot slice `v : Y → ℂ` on slot `x₀`!
  let slice : ({x : X // x ∈ S} → Fin 4) → ({x : X // x ∉ insert x₀ S} → Option Y) →
      ({x : X // x ∈ S} → Y) → Y → ℂ := fun τ_S D_rest H₁_S y =>
    ∑ H_rest : {z : X // z ≠ x₀} → Y,
      (((∏ x : {x : X // x ∈ S}, slotProjEntry χ₀ (τ_S x) (H₁_S x) (eH₂.symm (y, H_rest) x.1)) *
        (∏ x : {x : X // x ∉ insert x₀ S}, stdDecompIsom Y (D_rest x) (eH₂.symm (y, H_rest) x.1)) : ℝ) : ℂ) *
      φ (eH₂.symm (y, H_rest))
  -- Rewrite LHS in terms of `slice`
  have hLHS :
      ∑ τ : {x // x ∈ S} → Fin 4,
        ∑ D : {x // x ∉ S} → Option Y,
          (∏ x : {x // x ∈ S}, slotEig u (τ x)) *
          (∏ x : {x // x ∉ S}, match D x with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
          ∑ H₁ : {x // x ∈ S} → Y,
            ‖∑ H₂ : X → Y,
              (((∏ x : {x // x ∈ S}, slotProjEntry χ₀ (τ x) (H₁ x) (H₂ x.1)) *
                (∏ x : {x // x ∉ S}, stdDecompIsom Y (D x) (H₂ x.1)) : ℝ) : ℂ) * φ H₂‖ ^ 2 =
      ∑ τ_S : {x // x ∈ S} → Fin 4,
        ∑ D_rest : {x // x ∉ insert x₀ S} → Option Y,
          (∏ x : {x // x ∈ S}, slotEig u (τ_S x)) *
          (∏ x : {x // x ∉ insert x₀ S}, match D_rest x with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
          ∑ H₁_S : {x // x ∈ S} → Y,
            ∑ d₀ : Option Y,
              (match d₀ with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
              ‖∑ y : Y, ((stdDecompIsom Y d₀ y : ℝ) : ℂ) * slice τ_S D_rest H₁_S y‖ ^ 2 := by
    apply Finset.sum_congr rfl; intro τ_S _
    rw [← Fintype.sum_equiv eD.symm (fun p =>
          (∏ x : {x // x ∈ S}, slotEig u (τ_S x)) *
          (∏ x : {x // x ∉ S}, match eD.symm p x with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
          ∑ H₁ : {x // x ∈ S} → Y,
            ‖∑ H₂ : X → Y,
              (((∏ x : {x // x ∈ S}, slotProjEntry χ₀ (τ_S x) (H₁ x) (H₂ x.1)) *
                (∏ x : {x // x ∉ S}, stdDecompIsom Y (eD.symm p x) (H₂ x.1)) : ℝ) : ℂ) * φ H₂‖ ^ 2) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro D_rest _
    have hrhs_comm :
        (∏ x : {x // x ∈ S}, slotEig u (τ_S x)) *
        (∏ x : {x // x ∉ insert x₀ S}, match D_rest x with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
        ∑ H₁_S : {x // x ∈ S} → Y,
          ∑ d₀ : Option Y,
            (match d₀ with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
            ‖∑ y : Y, ((stdDecompIsom Y d₀ y : ℝ) : ℂ) * slice τ_S D_rest H₁_S y‖ ^ 2 =
        ∑ d₀ : Option Y,
          ((∏ x : {x // x ∈ S}, slotEig u (τ_S x)) *
           ∏ x : {x // x ∉ insert x₀ S}, match D_rest x with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
          ∑ H₁_S : {x // x ∈ S} → Y,
            (match d₀ with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
            ‖∑ y : Y, ((stdDecompIsom Y d₀ y : ℝ) : ℂ) * slice τ_S D_rest H₁_S y‖ ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [hrhs_comm]
    apply Finset.sum_congr rfl; intro d₀ _
    have hprod_D :
        (∏ x : {x // x ∉ S}, match eD.symm (d₀, D_rest) x with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) =
        (match d₀ with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
        (∏ x : {x // x ∉ insert x₀ S}, match D_rest x with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) := by
      rw [← Fintype.prod_equiv eNot.symm (fun s => match eD.symm (d₀, D_rest) (eNot.symm s) with
        | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) _ (fun _ => rfl)]
      rw [Fintype.prod_sum_type, Fintype.prod_unique]
      congr 1
      · simp [eD, eNot]
      · apply Finset.prod_congr rfl; intro x _
        have hne : x.1 ≠ x₀ := fun h => x.2 (by rw [h]; exact Finset.mem_insert_self x₀ S)
        simp [eD, eNot, hne]
    rw [hprod_D]
    have hmul_reord :
        ((∏ x : {x // x ∈ S}, slotEig u (τ_S x)) *
          ((match d₀ with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
           ∏ x : {x // x ∉ insert x₀ S}, match D_rest x with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1)) =
        ((∏ x : {x // x ∈ S}, slotEig u (τ_S x)) *
          ∏ x : {x // x ∉ insert x₀ S}, match D_rest x with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
          (match d₀ with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) := by ring
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro H₁_S _
    rw [hmul_reord, mul_assoc]
    congr 1; congr 1; congr 1; congr 1
    -- Show `∑ H₂, (...) = ∑ y, stdDecompIsom Y d₀ y * slice τ_S D_rest H₁_S y`!
    rw [← Fintype.sum_equiv eH₂.symm (fun p =>
      (((∏ x : {x // x ∈ S}, slotProjEntry χ₀ (τ_S x) (H₁_S x) (eH₂.symm p x.1)) *
        (∏ x : {x // x ∉ S}, stdDecompIsom Y (eD.symm (d₀, D_rest) x) (eH₂.symm p x.1)) : ℝ) : ℂ) *
      φ (eH₂.symm p)) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro y _
    simp only [slice, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro H_rest _
    have hprod_V :
        (∏ x : {x // x ∉ S}, stdDecompIsom Y (eD.symm (d₀, D_rest) x) (eH₂.symm (y, H_rest) x.1)) =
        stdDecompIsom Y d₀ y *
        ∏ x : {x // x ∉ insert x₀ S}, stdDecompIsom Y (D_rest x) (eH₂.symm (y, H_rest) x.1) := by
      rw [← Fintype.prod_equiv eNot.symm (fun s =>
        stdDecompIsom Y (eD.symm (d₀, D_rest) (eNot.symm s)) (eH₂.symm (y, H_rest) (eNot.symm s).1)) _ (fun _ => rfl)]
      rw [Fintype.prod_sum_type, Fintype.prod_unique]
      congr 1
      · simp [eD, eNot, eH₂]
      · apply Finset.prod_congr rfl; intro x _
        have hne : x.1 ≠ x₀ := fun h => x.2 (by rw [h]; exact Finset.mem_insert_self x₀ S)
        simp [eD, eNot, hne]
    rw [hprod_V]
    simp only [Complex.ofReal_mul]; ring
  -- Rewrite RHS in terms of `slice` and `optSlotQuad`!
  have hRHS :
      ∑ τ : {x // x ∈ insert x₀ S} → Fin 4,
        ∑ D : {x // x ∉ insert x₀ S} → Option Y,
          (∏ x : {x // x ∈ insert x₀ S}, slotEig u (τ x)) *
          (∏ x : {x // x ∉ insert x₀ S}, match D x with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
          ∑ H₁ : {x // x ∈ insert x₀ S} → Y,
            ‖∑ H₂ : X → Y,
              (((∏ x : {x // x ∈ insert x₀ S}, slotProjEntry χ₀ (τ x) (H₁ x) (H₂ x.1)) *
                (∏ x : {x // x ∉ insert x₀ S}, stdDecompIsom Y (D x) (H₂ x.1)) : ℝ) : ℂ) * φ H₂‖ ^ 2 =
      ∑ τ_S : {x // x ∈ S} → Fin 4,
        ∑ D_rest : {x // x ∉ insert x₀ S} → Option Y,
          (∏ x : {x // x ∈ S}, slotEig u (τ_S x)) *
          (∏ x : {x // x ∉ insert x₀ S}, match D_rest x with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
          ∑ H₁_S : {x // x ∈ S} → Y, optSlotQuad u χ₀ (slice τ_S D_rest H₁_S) := by
    rw [← Fintype.sum_equiv eτ.symm (fun p =>
          ∑ D : {x // x ∉ insert x₀ S} → Option Y,
            (∏ x : {x // x ∈ insert x₀ S}, slotEig u (eτ.symm p x)) *
            (∏ x : {x // x ∉ insert x₀ S}, match D x with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
            ∑ H₁ : {x // x ∈ insert x₀ S} → Y,
              ‖∑ H₂ : X → Y,
                (((∏ x : {x // x ∈ insert x₀ S}, slotProjEntry χ₀ (eτ.symm p x) (H₁ x) (H₂ x.1)) *
                  (∏ x : {x // x ∉ insert x₀ S}, stdDecompIsom Y (D x) (H₂ x.1)) : ℝ) : ℂ) * φ H₂‖ ^ 2) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro τ_S _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro D_rest _
    have hrhs_rew :
        (∏ x : {x // x ∈ S}, slotEig u (τ_S x)) *
        (∏ x : {x // x ∉ insert x₀ S}, match D_rest x with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
        ∑ H₁_S : {x // x ∈ S} → Y, optSlotQuad u χ₀ (slice τ_S D_rest H₁_S) =
        ∑ tag : Fin 4,
          ((∏ x : {x // x ∈ S}, slotEig u (τ_S x)) * slotEig u tag) *
          (∏ x : {x // x ∉ insert x₀ S}, match D_rest x with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
          ∑ H₁_S : {x // x ∈ S} → Y, ∑ y₁ : Y, ‖slotProj χ₀ tag (slice τ_S D_rest H₁_S) y₁‖ ^ 2 := by
      unfold optSlotQuad
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro tag _
      rw [← Finset.mul_sum]; ring
    rw [hrhs_rew]
    apply Finset.sum_congr rfl; intro tag _
    have hprod_eig :
        (∏ x : {x // x ∈ insert x₀ S}, slotEig u (eτ.symm (tag, τ_S) x)) =
        (∏ x : {x // x ∈ S}, slotEig u (τ_S x)) * slotEig u tag := by
      rw [← Fintype.prod_equiv eIn.symm (fun s => slotEig u (eτ.symm (tag, τ_S) (eIn.symm s))) _ (fun _ => rfl)]
      rw [Fintype.prod_sum_type, Fintype.prod_unique, mul_comm]
      congr 1
      · apply Finset.prod_congr rfl; intro x _
        have hne : x.1 ≠ x₀ := fun h => hx₀ (h ▸ x.2)
        simp [eτ, eIn, hne]
      · simp [eτ, eIn]
    rw [hprod_eig]
    congr 1
    rw [← Fintype.sum_equiv eH₁.symm (fun p =>
      ‖∑ H₂ : X → Y,
        (((∏ x : {x // x ∈ insert x₀ S}, slotProjEntry χ₀ (eτ.symm (tag, τ_S) x) (eH₁.symm p x) (H₂ x.1)) *
          (∏ x : {x // x ∉ insert x₀ S}, stdDecompIsom Y (D_rest x) (H₂ x.1)) : ℝ) : ℂ) * φ H₂‖ ^ 2) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro H₁_S _
    apply Finset.sum_congr rfl; intro y₁ _
    congr 2
    rw [slotProj_eq_sum_entry]
    rw [← Fintype.sum_equiv eH₂.symm (fun p =>
      (((∏ x : {x // x ∈ insert x₀ S}, slotProjEntry χ₀ (eτ.symm (tag, τ_S) x) (eH₁.symm (y₁, H₁_S) x) (eH₂.symm p x.1)) *
        (∏ x : {x // x ∉ insert x₀ S}, stdDecompIsom Y (D_rest x) (eH₂.symm p x.1)) : ℝ) : ℂ) * φ (eH₂.symm p)) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro y₂ _
    simp only [slice, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro H_rest _
    have hprod_P :
        (∏ x : {x // x ∈ insert x₀ S}, slotProjEntry χ₀ (eτ.symm (tag, τ_S) x) (eH₁.symm (y₁, H₁_S) x) (eH₂.symm (y₂, H_rest) x.1)) =
        slotProjEntry χ₀ tag y₁ y₂ *
        ∏ x : {x // x ∈ S}, slotProjEntry χ₀ (τ_S x) (H₁_S x) (eH₂.symm (y₂, H_rest) x.1) := by
      rw [← Fintype.prod_equiv eIn.symm (fun s =>
        slotProjEntry χ₀ (eτ.symm (tag, τ_S) (eIn.symm s)) (eH₁.symm (y₁, H₁_S) (eIn.symm s))
          (eH₂.symm (y₂, H_rest) (eIn.symm s).1)) _ (fun _ => rfl)]
      rw [Fintype.prod_sum_type, Fintype.prod_unique]
      congr 1
      · simp [eτ, eH₁, eIn, eH₂]
      · apply Finset.prod_congr rfl; intro x _
        have hne : x.1 ≠ x₀ := fun h => hx₀ (h ▸ x.2)
        simp [eτ, eH₁, eIn, hne]
    rw [hprod_P]; simp only [Complex.ofReal_mul]; ring
  rw [hLHS, hRHS]
  apply Finset.sum_le_sum; intro τ_S _
  apply Finset.sum_le_sum; intro D_rest _
  have hwt_nn : 0 ≤ (∏ x : {x // x ∈ S}, slotEig u (τ_S x)) *
      (∏ x : {x // x ∉ insert x₀ S}, match D_rest x with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) := by
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun x _ => le_of_lt (slotEig_pos hu (τ_S x)))
    · exact Finset.prod_nonneg (fun x _ => by cases hD : D_rest x with | none => simp | some y => simp only []; split_ifs <;> positivity)
  apply mul_le_mul_of_nonneg_left _ hwt_nn
  apply Finset.sum_le_sum; intro H₁_S _
  exact singleSlotComp_mgf_le_optSlotQuad hu χ₀ hχ₀_sq hχ₀_bal (slice τ_S D_rest H₁_S)

/-- Full multi-slot dominance: compressed-database MGF `≤ multiOptQuad u χ₀ φ`! -/
theorem comp_mgf_le_multiOptQuad [Nonempty Y] {u : ℝ} (hu : 1 ≤ u)
    (χ₀ : Y → ℝ) (hχ₀_sq : ∀ y, χ₀ y ^ 2 = 1) (hχ₀_bal : ∑ y : Y, χ₀ y = 0) (φ : (X → Y) → ℂ) :
    ∑ D : X → Option Y,
        (∏ x : X, match D x with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
        ‖allSlotsComp φ D‖ ^ 2 ≤
      multiOptQuad u χ₀ φ := by
  rw [← hybridQuad_empty u χ₀ φ, ← hybridQuad_univ u χ₀ φ]
  have hind : ∀ S : Finset X, hybridQuad u χ₀ ∅ φ ≤ hybridQuad u χ₀ S φ := fun S =>
    Finset.induction_on S (le_refl _) (fun a s ha ih => le_trans ih (hybridQuad_le_insert hu χ₀ hχ₀_sq hχ₀_bal s a ha φ))
  exact hind Finset.univ

/-- Exact vacuum value of `multiOptQuad`: for a constant state `φ(H) = c` (independent of `H`),
    `multiOptQuad u χ₀ φ = |Y|^{|X|} * ‖c‖² = ∑_H ‖φ H‖²`! -/
theorem multiOptQuad_const [Nonempty Y] (u : ℝ)
    (χ₀ : Y → ℝ) (hχ₀_bal : ∑ y : Y, χ₀ y = 0) (c : ℂ) :
    multiOptQuad u χ₀ (fun _ : X → Y => c) = ∑ _H : X → Y, ‖c‖ ^ 2 := by
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  -- Sum of `slotProjEntry χ₀ tag y₁ y₂` over `y₂` is `1` if `tag = 0`, else `0`!
  have hrow : ∀ (tag : Fin 4) (y₁ : Y), ∑ y₂ : Y, slotProjEntry χ₀ tag y₁ y₂ = if tag = 0 then 1 else 0 := by
    intro tag y₁
    fin_cases tag
    · simp only [slotProjEntry, Fin.val_zero, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hM_ne]
    · change ∑ y₂ : Y, (χ₀ y₁ * χ₀ y₂) / M = 0
      have hfac : ∀ y₂ : Y, (χ₀ y₁ * χ₀ y₂) / M = (χ₀ y₁ / M) * χ₀ y₂ := fun y₂ => by ring
      simp_rw [hfac, ← Finset.mul_sum, hχ₀_bal, mul_zero]
    · change ∑ y₂ : Y, (if χ₀ y₁ = 1 then (if y₁ = y₂ then 1 else 0) - 1 / M - χ₀ y₂ / M else 0) = 0
      split_ifs with h
      · simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, hχ₀_bal, zero_div, sub_zero]
        have hMc : (Fintype.card Y : ℝ) = M := rfl
        rw [hMc]; field_simp [hM_ne]
      · simp
    · change ∑ y₂ : Y, (if χ₀ y₁ = -1 then (if y₁ = y₂ then 1 else 0) - 1 / M + χ₀ y₂ / M else 0) = 0
      split_ifs with h
      · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, hχ₀_bal, zero_div, add_zero]
        have hMc : (Fintype.card Y : ℝ) = M := rfl
        rw [hMc]; field_simp [hM_ne]
      · simp
  unfold multiOptQuad
  have hterm : ∀ τ : X → Fin 4,
      (∏ x : X, slotEig u (τ x)) *
        ∑ H₁ : X → Y, ‖∑ H₂ : X → Y, ((∏ x : X, slotProjEntry χ₀ (τ x) (H₁ x) (H₂ x) : ℝ) : ℂ) * c‖ ^ 2 =
      if τ = (fun _ => 0) then ∑ _H : X → Y, ‖c‖ ^ 2 else 0 := by
    intro τ
    have hinner : ∀ H₁ : X → Y,
        ∑ H₂ : X → Y, ((∏ x : X, slotProjEntry χ₀ (τ x) (H₁ x) (H₂ x) : ℝ) : ℂ) * c =
        ((∏ x : X, if τ x = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) * c := fun H₁ => by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum]
      congr 2
      rw [← Fintype.prod_sum (fun x y₂ => slotProjEntry χ₀ (τ x) (H₁ x) y₂)]
      apply Finset.prod_congr rfl; intro x _; exact hrow (τ x) (H₁ x)
    simp_rw [hinner]
    by_cases hτ0 : τ = fun _ => 0
    · subst hτ0
      rw [if_pos rfl]
      have hp1 : (∏ x : X, slotEig u 0) = 1 := Finset.prod_eq_one (fun _ _ => rfl)
      have hp2 : (∏ x : X, if (0 : Fin 4) = 0 then (1 : ℝ) else 0) = 1 := Finset.prod_eq_one (fun _ _ => by simp)
      rw [hp1, hp2, one_mul]; simp
    · rw [if_neg hτ0]
      have hex : ∃ x₀ : X, τ x₀ ≠ 0 := by
        by_contra h; push_neg at h; exact hτ0 (funext h)
      rcases hex with ⟨x₀, hx₀⟩
      have hp0 : (∏ x : X, if τ x = 0 then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ x₀) (if_neg hx₀)
      rw [hp0]; simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact 1-slot query step bound lifted to `multiOptQuad`:
    multiplying `φ` by `χ₁(H x₀)` increases `multiOptQuad` by at most `optB u`! -/
theorem multiOptQuad_singleSlot_xor_le [Nonempty Y] {u : ℝ} (hu : 1 ≤ u)
    (χ₀ χ₁ : Y → ℝ) (hχ₀_sq : ∀ y, χ₀ y ^ 2 = 1) (hχ₀_bal : ∑ y : Y, χ₀ y = 0)
    (hχ₁_sq : ∀ y, χ₁ y ^ 2 = 1)
    (hrel : (∀ y, χ₁ y = 1) ∨ (∀ y, χ₁ y = χ₀ y) ∨ (∀ y, χ₁ y = -χ₀ y) ∨
      ((∑ y : Y, χ₁ y = 0) ∧ (∑ y : Y, χ₀ y * χ₁ y = 0)))
    (x₀ : X) (φ : (X → Y) → ℂ) :
    multiOptQuad u χ₀ (fun H => ((χ₁ (H x₀) : ℝ) : ℂ) * φ H) ≤ optB u * multiOptQuad u χ₀ φ := by
  let eτ := Equiv.piSplitAt x₀ (fun _ : X => Fin 4)
  let eH := Equiv.piSplitAt x₀ (fun _ : X => Y)
  let slice : ({z : X // z ≠ x₀} → Fin 4) → ({z : X // z ≠ x₀} → Y) → Y → ℂ := fun τ_r H₁_r y =>
    ∑ H₂_r : {z : X // z ≠ x₀} → Y,
      ((∏ z : {z : X // z ≠ x₀}, slotProjEntry χ₀ (τ_r z) (H₁_r z) (H₂_r z) : ℝ) : ℂ) *
      φ (eH.symm (y, H₂_r))
  have hfactor : ∀ ψ : (X → Y) → ℂ,
      multiOptQuad u χ₀ ψ =
      ∑ τ_r : {z : X // z ≠ x₀} → Fin 4,
        (∏ z : {z : X // z ≠ x₀}, slotEig u (τ_r z)) *
        ∑ H₁_r : {z : X // z ≠ x₀} → Y,
          optSlotQuad u χ₀ (fun y =>
            ∑ H₂_r : {z : X // z ≠ x₀} → Y,
              ((∏ z : {z : X // z ≠ x₀}, slotProjEntry χ₀ (τ_r z) (H₁_r z) (H₂_r z) : ℝ) : ℂ) *
              ψ (eH.symm (y, H₂_r))) := by
    intro ψ
    unfold multiOptQuad
    rw [← Fintype.sum_equiv eτ.symm (fun p =>
      (∏ x : X, slotEig u (eτ.symm p x)) *
      ∑ H₁ : X → Y, ‖∑ H₂ : X → Y, ((∏ x : X, slotProjEntry χ₀ (eτ.symm p x) (H₁ x) (H₂ x) : ℝ) : ℂ) * ψ H₂‖ ^ 2) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro τ_r _
    unfold optSlotQuad
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro tag _
    have hpe : (∏ x : X, slotEig u (eτ.symm (tag, τ_r) x)) =
        (∏ z : {z : X // z ≠ x₀}, slotEig u (τ_r z)) * slotEig u tag := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₀), mul_comm]
      congr 1
      · let eEr : {z : X // z ≠ x₀} ≃ {z : X // z ∈ Finset.univ.erase x₀} :=
          { toFun := fun z => ⟨z.1, Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩⟩
            invFun := fun z => ⟨z.1, (Finset.mem_erase.mp z.2).1⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [← Finset.prod_coe_sort (Finset.univ.erase x₀)]
        exact (Fintype.prod_equiv eEr
          (fun z : {z : X // z ≠ x₀} => slotEig u (τ_r z))
          (fun z : {z : X // z ∈ Finset.univ.erase x₀} => slotEig u (eτ.symm (tag, τ_r) z.1))
          (fun z => by simp [eEr, eτ, z.2])).symm
      · simp [eτ]
    rw [hpe, ← Finset.mul_sum, mul_assoc]
    congr 2
    rw [← Fintype.sum_equiv eH.symm (fun p =>
      ‖∑ H₂ : X → Y, ((∏ x : X, slotProjEntry χ₀ (eτ.symm (tag, τ_r) x) (eH.symm p x) (H₂ x) : ℝ) : ℂ) * ψ H₂‖ ^ 2) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro H₁_r _
    apply Finset.sum_congr rfl; intro y₁ _
    congr 2
    rw [slotProj_eq_sum_entry]
    rw [← Fintype.sum_equiv eH.symm (fun p =>
      ((∏ x : X, slotProjEntry χ₀ (eτ.symm (tag, τ_r) x) (eH.symm (y₁, H₁_r) x) (eH.symm p x) : ℝ) : ℂ) *
      ψ (eH.symm p)) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro y₂ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro H₂_r _
    have hpP : (∏ x : X, slotProjEntry χ₀ (eτ.symm (tag, τ_r) x) (eH.symm (y₁, H₁_r) x) (eH.symm (y₂, H₂_r) x)) =
        slotProjEntry χ₀ tag y₁ y₂ *
        ∏ z : {z : X // z ≠ x₀}, slotProjEntry χ₀ (τ_r z) (H₁_r z) (H₂_r z) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₀)]
      congr 1
      · simp [eτ, eH]
      · let eEr : {z : X // z ≠ x₀} ≃ {z : X // z ∈ Finset.univ.erase x₀} :=
          { toFun := fun z => ⟨z.1, Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩⟩
            invFun := fun z => ⟨z.1, (Finset.mem_erase.mp z.2).1⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [← Finset.prod_coe_sort (Finset.univ.erase x₀)]
        exact (Fintype.prod_equiv eEr
          (fun z : {z : X // z ≠ x₀} => slotProjEntry χ₀ (τ_r z) (H₁_r z) (H₂_r z))
          (fun z : {z : X // z ∈ Finset.univ.erase x₀} =>
            slotProjEntry χ₀ (eτ.symm (tag, τ_r) z.1) (eH.symm (y₁, H₁_r) z.1) (eH.symm (y₂, H₂_r) z.1))
          (fun z => by simp [eEr, eτ, eH, z.2])).symm
    rw [hpP, Complex.ofReal_mul]; ring
  rw [hfactor (fun H => ((χ₁ (H x₀) : ℝ) : ℂ) * φ H), hfactor φ, Finset.mul_sum]
  apply Finset.sum_le_sum; intro τ_r _
  rw [← mul_assoc, mul_comm (optB u), mul_assoc]
  have hwt_nn : 0 ≤ ∏ z : {z : X // z ≠ x₀}, slotEig u (τ_r z) :=
    Finset.prod_nonneg (fun z _ => le_of_lt (slotEig_pos hu (τ_r z)))
  apply mul_le_mul_of_nonneg_left _ hwt_nn
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro H₁_r _
  have hslice_eq :
      (fun y => ∑ H₂_r : {z : X // z ≠ x₀} → Y,
        ((∏ z : {z : X // z ≠ x₀}, slotProjEntry χ₀ (τ_r z) (H₁_r z) (H₂_r z) : ℝ) : ℂ) *
        (((χ₁ (eH.symm (y, H₂_r) x₀) : ℝ) : ℂ) * φ (eH.symm (y, H₂_r)))) =
      (fun y => ((χ₁ y : ℝ) : ℂ) * slice τ_r H₁_r y) := by
    funext y; simp only [slice, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro H₂_r _
    have hy : eH.symm (y, H₂_r) x₀ = y := by simp [eH]
    rw [hy]; ring
  rw [hslice_eq]
  exact optSlotQuad_xor_le hu χ₀ χ₁ hχ₀_sq hχ₀_bal hχ₁_sq hrel (slice τ_r H₁_r)

/-- Global expectation of `multiOptQuad` on a `GlobalState A_alg X Y`: invariant under algorithm unitaries! -/
noncomputable def globalMultiOptQuad {A_alg : Type*} [Fintype A_alg]
    (u : ℝ) (χ₀ : Y → ℝ) (ψ : GlobalState A_alg X Y) : ℝ :=
  ∑ a : A_alg, ∑ x : X, ∑ c : Y, multiOptQuad u χ₀ (fun H => ψ ⟨a, x, c, H⟩)

lemma globalMultiOptQuad_applyAlgUnitary {A_alg : Type*} [Fintype A_alg] [DecidableEq A_alg]
    (u : ℝ) (χ₀ : Y → ℝ)
    (U : Matrix (AlgIdx A_alg X Y) (AlgIdx A_alg X Y) ℂ) (hU : Uᴴ * U = 1)
    (ψ : GlobalState A_alg X Y) :
    globalMultiOptQuad u χ₀ (applyAlgUnitary U ψ) = globalMultiOptQuad u χ₀ ψ := by
  unfold globalMultiOptQuad multiOptQuad
  have hreord : ∀ φ : GlobalState A_alg X Y,
      ∑ a : A_alg, ∑ x : X, ∑ c : Y,
        ∑ τ : X → Fin 4, (∏ z : X, slotEig u (τ z)) *
          ∑ H₁ : X → Y, ‖∑ H₂ : X → Y, ((∏ z : X, slotProjEntry χ₀ (τ z) (H₁ z) (H₂ z) : ℝ) : ℂ) * φ ⟨a, x, c, H₂⟩‖ ^ 2 =
      ∑ τ : X → Fin 4, (∏ z : X, slotEig u (τ z)) *
        ∑ H₁ : X → Y, ∑ p : AlgIdx A_alg X Y,
          ‖∑ H₂ : X → Y, ((∏ z : X, slotProjEntry χ₀ (τ z) (H₁ z) (H₂ z) : ℝ) : ℂ) * φ ⟨p.1, p.2.1, p.2.2, H₂⟩‖ ^ 2 := by
    intro φ
    have h1 : ∑ a : A_alg, ∑ x : X, ∑ c : Y,
        ∑ τ : X → Fin 4, (∏ z : X, slotEig u (τ z)) *
          ∑ H₁ : X → Y, ‖∑ H₂ : X → Y, ((∏ z : X, slotProjEntry χ₀ (τ z) (H₁ z) (H₂ z) : ℝ) : ℂ) * φ ⟨a, x, c, H₂⟩‖ ^ 2 =
        ∑ p : AlgIdx A_alg X Y, ∑ τ : X → Fin 4, (∏ z : X, slotEig u (τ z)) *
          ∑ H₁ : X → Y, ‖∑ H₂ : X → Y, ((∏ z : X, slotProjEntry χ₀ (τ z) (H₁ z) (H₂ z) : ℝ) : ℂ) * φ ⟨p.1, p.2.1, p.2.2, H₂⟩‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro a _
      rw [Fintype.sum_prod_type]
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro τ _
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hreord (applyAlgUnitary U ψ), hreord ψ]
  apply Finset.sum_congr rfl; intro τ _
  congr 1
  apply Finset.sum_congr rfl; intro H₁ _
  -- For fixed `(τ, H₁)`, define `w : AlgIdx A_alg X Y → ℂ` and observe the inner vector is literally `U.mulVec w`!
  let w : AlgIdx A_alg X Y → ℂ := fun p =>
    ∑ H₂ : X → Y, ((∏ z : X, slotProjEntry χ₀ (τ z) (H₁ z) (H₂ z) : ℝ) : ℂ) * ψ ⟨p.1, p.2.1, p.2.2, H₂⟩
  have hmul : ∀ p : AlgIdx A_alg X Y,
      ∑ H₂ : X → Y, ((∏ z : X, slotProjEntry χ₀ (τ z) (H₁ z) (H₂ z) : ℝ) : ℂ) * applyAlgUnitary U ψ ⟨p.1, p.2.1, p.2.2, H₂⟩ =
        ∑ q : AlgIdx A_alg X Y, U p q * w q := fun p => by
    unfold applyAlgUnitary
    have hpt : ∀ H₂ : X → Y,
        ((∏ z : X, slotProjEntry χ₀ (τ z) (H₁ z) (H₂ z) : ℝ) : ℂ) *
          (∑ q : AlgIdx A_alg X Y, U p q * ψ ⟨q.1, q.2.1, q.2.2, H₂⟩) =
        ∑ q : AlgIdx A_alg X Y, U p q *
          (((∏ z : X, slotProjEntry χ₀ (τ z) (H₁ z) (H₂ z) : ℝ) : ℂ) * ψ ⟨q.1, q.2.1, q.2.2, H₂⟩) := fun H₂ => by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q _
    rw [← Finset.mul_sum]
  simp_rw [hmul]
  -- Exact Parseval norm preservation of `U` (`Uᴴ * U = 1`)!
  have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (starRingEnd ℂ z * z).re := fun z => by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [hnorm_re]
  rw [← Complex.re_sum, ← Complex.re_sum]
  congr 1
  have hexp : ∀ p : AlgIdx A_alg X Y,
      starRingEnd ℂ (∑ q : AlgIdx A_alg X Y, U p q * w q) * (∑ q : AlgIdx A_alg X Y, U p q * w q) =
      ∑ q₁ : AlgIdx A_alg X Y, ∑ q₂ : AlgIdx A_alg X Y,
        (starRingEnd ℂ (U p q₁) * U p q₂) * (starRingEnd ℂ (w q₁) * w q₂) := fun p => by
    rw [map_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro q₁ _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q₂ _
    rw [_root_.map_mul]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ q₁ : AlgIdx A_alg X Y,
      ∑ p : AlgIdx A_alg X Y, ∑ q₂ : AlgIdx A_alg X Y,
        (starRingEnd ℂ (U p q₁) * U p q₂) * (starRingEnd ℂ (w q₁) * w q₂) =
      starRingEnd ℂ (w q₁) * w q₁ := fun q₁ => by
    rw [Finset.sum_comm]
    have hcol : ∀ q₂ : AlgIdx A_alg X Y,
        ∑ p : AlgIdx A_alg X Y, (starRingEnd ℂ (U p q₁) * U p q₂) * (starRingEnd ℂ (w q₁) * w q₂) =
        (if q₁ = q₂ then (1 : ℂ) else 0) * (starRingEnd ℂ (w q₁) * w q₂) := fun q₂ => by
      rw [← Finset.sum_mul]
      congr 1
      have hent := congrFun (congrFun hU q₁) q₂
      simpa [Matrix.mul_apply, conjTranspose_apply, one_apply, Complex.star_def] using hent
    simp only [hcol, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]; rfl

end MultiSlotOptimalLift

private lemma xorChar_rel_four (n : Nat) (c₀ c : Fin n → Bool)
    (hc₀ : c₀ ≠ fun _ => false) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let χ₀ : (Fin n → Bool) → ℝ := fun y => s * bitstringXorChar n c₀ y
    let χ₁ : (Fin n → Bool) → ℝ := fun y => bitstringXorChar n c y
    (∀ y, χ₀ y ^ 2 = 1) ∧ (∑ y : Fin n → Bool, χ₀ y = 0) ∧
    ((∀ y, χ₁ y = 1) ∨ (∀ y, χ₁ y = χ₀ y) ∨ (∀ y, χ₁ y = -χ₀ y) ∨
      ((∑ y : Fin n → Bool, χ₁ y = 0) ∧ (∑ y : Fin n → Bool, χ₀ y * χ₁ y = 0))) := by
  dsimp only
  have hbal_ne : ∀ d : Fin n → Bool, d ≠ (fun _ => false) → ∑ y : Fin n → Bool, bitstringXorChar n d y = 0 := by
    intro d hd
    rcases bitstringXorChar_balanced n d with htriv | hbal
    · exfalso
      have hex : ∃ k : Fin n, d k = true := by
        by_contra hall; push_neg at hall
        exact hd (funext (fun k => Bool.eq_false_iff.mpr (hall k)))
      rcases hex with ⟨k₀, hk₀⟩
      let y₀ : Fin n → Bool := fun k => decide (k = k₀)
      have hval := htriv y₀
      have hcard1 : (Finset.univ.filter (fun k : Fin n => d k && y₀ k)).card = 1 := by
        have hfeq : Finset.univ.filter (fun k : Fin n => d k && y₀ k) = {k₀} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, y₀]
          by_cases hk : k = k₀
          · subst hk; simp [hk₀]
          · simp [hk]
        rw [hfeq, Finset.card_singleton]
      unfold bitstringXorChar at hval
      rw [hcard1] at hval
      norm_num at hval
    · exact hbal
  refine ⟨?_, ?_, ?_⟩
  · intro y; rw [mul_pow, bitstringXorChar_sq n c₀ y, mul_one]; rcases hs with rfl | rfl <;> norm_num
  · rw [← Finset.mul_sum, hbal_ne c₀ hc₀, mul_zero]
  · by_cases hc0 : c = fun _ => false
    · left; intro y; subst hc0
      unfold bitstringXorChar; simp
    · by_cases hcc0 : c = c₀
      · subst hcc0
        rcases hs with rfl | rfl
        · right; left; intro y; ring
        · right; right; left; intro y; ring
      · right; right; right
        refine ⟨hbal_ne c hc0, ?_⟩
        have hxor_ne : (fun k => xor (c₀ k) (c k)) ≠ (fun _ => false) := by
          intro heq; apply hcc0; funext k
          have hk := congrFun heq k
          cases h1 : c₀ k <;> cases h2 : c k <;> simp [h1, h2] at hk ⊢
        have hmul : ∑ y : Fin n → Bool, s * bitstringXorChar n c₀ y * bitstringXorChar n c y =
            s * ∑ y : Fin n → Bool, bitstringXorChar n (fun k => xor (c₀ k) (c k)) y := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
          rw [bitstringXorChar_xor_left]; ring
        rw [hmul, hbal_ne _ hxor_ne, mul_zero]

/-- **HEADLINE THEOREM 2A (Unconditional Optimal `3/2` Quantum Hyperplane MGF Bound):**
    For EVERY `n, m : Nat`, EVERY nonzero character `c₀ ≠ 0`, EVERY sign `s ∈ {1, -1}`,
    EVERY real `u ≥ 1`, and EVERY `m`-query algorithm state `ψ_std` directly in the literal
    standard bitstring XOR-QROM (`execStdBitstringXorQROM`):
      `E_{D ~ comp(ψ_std)}[(u^4)^{halfspaceCount n c₀ s D}] ≤ (optB u)^m ≤ u^{3m} * (1 + (u - 1)^3 / 2)^m`. -/
theorem unconditional_std_xor_qrom_opt_hyperplane_mgf
    {A_alg X : Type*} [Fintype A_alg] [DecidableEq A_alg] [Fintype X] [DecidableEq X]
    (n : Nat) (c₀ : Fin n → Bool) (hc₀ : c₀ ≠ fun _ => false)
    (s : ℝ) (hs : s = 1 ∨ s = -1) {u : ℝ} (hu : 1 ≤ u)
    (U_init : Matrix (AlgIdx A_alg X (Fin n → Bool)) (AlgIdx A_alg X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A_alg X (Fin n → Bool)) (AlgIdx A_alg X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A_alg X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A_alg X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1)
    (m : Nat) :
    let ψ_std := execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) m
    globalExp (globalCompPot (fun D => (u ^ 4) ^ (halfspaceCount n c₀ s D))) ψ_std ≤ (optB u) ^ m := by
  dsimp only
  set χ₀ : (Fin n → Bool) → ℝ := fun y => s * bitstringXorChar n c₀ y
  have hrel0 := xorChar_rel_four n c₀ (fun _ => false) hc₀ s hs
  have hχ₀_sq : ∀ y, χ₀ y ^ 2 = 1 := hrel0.1
  have hχ₀_bal : ∑ y : Fin n → Bool, χ₀ y = 0 := hrel0.2.1
  -- Conjugate into the phase-oracle picture via `hadamardAlg_conj_execStdBitstringXorQROM`!
  set Hmat := hadamardAlg (A := A_alg) (X := X) n
  have hH_unit : Hmatᴴ * Hmat = 1 := by rw [hadamardAlg_conjTranspose]; exact hadamardAlg_mul_self n
  have hU_init' : (Hmat * U_init)ᴴ * (Hmat * U_init) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hmatᴴ, hH_unit, Matrix.one_mul, hU_init]
  have hU' : ∀ t, (Hmat * U t * Hmat)ᴴ * (Hmat * U t * Hmat) = 1 := fun t => by
    have hH_h : Hmatᴴ = Hmat := hadamardAlg_conjTranspose n
    calc (Hmat * U t * Hmat)ᴴ * (Hmat * U t * Hmat)
        = Hmatᴴ * (U t)ᴴ * Hmatᴴ * (Hmat * U t * Hmat) := by simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = Hmat * (U t)ᴴ * (Hmatᴴ * Hmat) * U t * Hmat := by rw [hH_h]; simp [Matrix.mul_assoc]
      _ = Hmat * ((U t)ᴴ * U t) * Hmat := by rw [hH_unit]; simp [Matrix.mul_assoc]
      _ = Hmat * Hmat := by rw [hU t, Matrix.mul_one]
      _ = 1 := hadamardAlg_mul_self n
  set ψ_std := execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) m
  set φ_t : Nat → GlobalState A_alg X (Fin n → Bool) := fun t =>
    execFixedQROM (bitstringXorChar n) (fun j => Hmat * U j * Hmat)
      (applyAlgUnitary (Hmat * U_init) (uniformInitState v₀)) t
  have hconj : applyAlgUnitary Hmat ψ_std = φ_t m :=
    hadamardAlg_conj_execStdBitstringXorQROM n U_init U v₀ m
  -- `globalCompPot` is invariant under `applyAlgUnitary Hmat`!
  have hexp_eq :
      globalExp (globalCompPot (fun D => (u ^ 4) ^ (halfspaceCount n c₀ s D))) ψ_std =
      globalExp (globalCompPot (fun D => (u ^ 4) ^ (halfspaceCount n c₀ s D))) (φ_t m) := by
    rw [← hconj]
    exact (globalExp_algUnitary_inv Hmat hH_unit (fun D => (u ^ 4) ^ (halfspaceCount n c₀ s D)) ψ_std).symm
  -- Step 1: compressed-database MGF `≤ globalMultiOptQuad u χ₀ (φ_t m)`!
  have hdom : globalExp (globalCompPot (fun D => (u ^ 4) ^ (halfspaceCount n c₀ s D))) (φ_t m) ≤
      globalMultiOptQuad u χ₀ (φ_t m) := by
    unfold globalExp globalCompPot globalMultiOptQuad
    apply Finset.sum_le_sum; intro a _
    apply Finset.sum_le_sum; intro x _
    apply Finset.sum_le_sum; intro c _
    have hprod_eq : ∀ D : X → Option (Fin n → Bool),
        (u ^ 4) ^ (halfspaceCount n c₀ s D) =
        ∏ z : X, match D z with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1 := by
      intro D
      unfold halfspaceCount
      letI : DecidablePred (fun z : X => match D z with | some y => bitstringXorChar n c₀ y = s | none => false) :=
        Classical.decPred _
      have hite : ∀ z : X,
          (match D z with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) =
          if (match D z with | some y => bitstringXorChar n c₀ y = s | none => false) then u ^ 4 else 1 := by
        intro z
        by_cases hp : (match D z with | some y => bitstringXorChar n c₀ y = s | none => false)
        · rw [if_pos hp]
          cases hDz : D z with
          | none => rw [hDz] at hp; simp at hp
          | some y =>
            rw [hDz] at hp
            have hiff : χ₀ y = 1 ↔ bitstringXorChar n c₀ y = s := by
              simp only [χ₀]; rcases hs with rfl | rfl <;> [simp; exact ⟨fun h => by linarith, fun h => by linarith⟩]
            simp [hiff.mpr hp]
        · rw [if_neg hp]
          cases hDz : D z with
          | none => rfl
          | some y =>
            rw [hDz] at hp
            have hiff : χ₀ y = 1 ↔ bitstringXorChar n c₀ y = s := by
              simp only [χ₀]; rcases hs with rfl | rfl <;> [simp; exact ⟨fun h => by linarith, fun h => by linarith⟩]
            simp [mt hiff.mp hp]
      simp_rw [hite]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 2
    have hsum_eq :
        ∑ D : X → Option (Fin n → Bool),
          (u ^ 4) ^ (halfspaceCount n c₀ s D) * ‖allSlotsComp (fun H => φ_t m ⟨a, x, c, H⟩) D‖ ^ 2 =
        ∑ D : X → Option (Fin n → Bool),
          (∏ z : X, match D z with | none => (1 : ℝ) | some y => if χ₀ y = 1 then u ^ 4 else 1) *
          ‖allSlotsComp (fun H => φ_t m ⟨a, x, c, H⟩) D‖ ^ 2 :=
      Finset.sum_congr rfl (fun D _ => by rw [hprod_eq D])
    rw [hsum_eq]
    have hcm := comp_mgf_le_multiOptQuad hu χ₀ hχ₀_sq hχ₀_bal (fun H => φ_t m ⟨a, x, c, H⟩)
    refine le_trans (le_of_eq ?_) hcm
    apply Finset.sum_congr rfl; intro D _; congr 1
    apply Finset.prod_congr rfl; intro z _
    cases D z with
    | none => rfl
    | some y => by_cases h : χ₀ y = 1 <;> simp [h]
  -- Step 2: Induction on `t`: `globalMultiOptQuad u χ₀ (φ_t t) ≤ (optB u)^t`!
  have hind : ∀ t : Nat, globalMultiOptQuad u χ₀ (φ_t t) ≤ (optB u) ^ t := by
    intro t
    induction t with
    | zero =>
      simp only [φ_t, execFixedQROM, pow_zero]
      rw [globalMultiOptQuad_applyAlgUnitary u χ₀ _ hU_init']
      unfold globalMultiOptQuad
      have hpt : ∀ a x c,
          multiOptQuad u χ₀ (fun H => uniformInitState v₀ ⟨a, x, c, H⟩) =
          ∑ _H : X → (Fin n → Bool), ‖uniformInitState v₀ ⟨a, x, c, _H⟩‖ ^ 2 := fun a x c => by
        exact multiOptQuad_const u χ₀ hχ₀_bal _
      simp_rw [hpt]
      have hnest : ∑ a : A_alg, ∑ x : X, ∑ c : Fin n → Bool, ∑ H : X → Fin n → Bool,
          ‖uniformInitState v₀ ⟨a, x, c, H⟩‖ ^ 2 =
          ∑ s : A_alg × X × (Fin n → Bool) × (X → Fin n → Bool), ‖uniformInitState v₀ s‖ ^ 2 := by
        rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro a _
        rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro x _
        rw [Fintype.sum_prod_type]
      rw [hnest, uniformInitState_norm_sq, hv₀]
    | succ r ih =>
      simp only [φ_t, execFixedQROM]
      rw [globalMultiOptQuad_applyAlgUnitary u χ₀ _ (hU' r)]
      have hq_le : globalMultiOptQuad u χ₀ (xorQuery (bitstringXorChar n) (φ_t r)) ≤
          optB u * globalMultiOptQuad u χ₀ (φ_t r) := by
        unfold globalMultiOptQuad
        rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro a _
        rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro x _
        rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro c _
        have hrel := xorChar_rel_four n c₀ c hc₀ s hs
        exact multiOptQuad_singleSlot_xor_le hu χ₀ (bitstringXorChar n c) hχ₀_sq hχ₀_bal
          (bitstringXorChar_sq n c) hrel.2.2 x (fun H => φ_t r ⟨a, x, c, H⟩)
      have hb_nn : 0 ≤ optB u := by have := optB_bounds hu; linarith
      calc globalMultiOptQuad u χ₀ (xorQuery (bitstringXorChar n) (φ_t r))
          ≤ optB u * globalMultiOptQuad u χ₀ (φ_t r) := hq_le
        _ ≤ optB u * (optB u) ^ r := mul_le_mul_of_nonneg_left ih hb_nn
        _ = (optB u) ^ (r + 1) := by rw [pow_succ']
  rw [hexp_eq]
  exact le_trans hdom (hind m)

/-- **HEADLINE THEOREM 2B (Optimal `3/2`-Rate Simultaneous Multi-Hyperplane Quantum Chernoff Bound):**
    For EVERY `n, m, k : Nat`, EVERY `u ≥ 1`, and EVERY `m`-query algorithm state `ψ_std` directly
    in `execStdBitstringXorQROM`:
      `Pr_{D ~ comp(ψ_std)}[∃ c₀ ≠ 0, k ≤ halfspaceCount n c₀ 1 D ∨ k ≤ halfspaceCount n c₀ (-1) D]`
      `  ≤ 2 * (2^n - 1) * (optB u)^m / u^(4 * k)`. -/
theorem unconditional_std_xor_qrom_opt_hyperplane_chernoff
    {A_alg X : Type*} [Fintype A_alg] [DecidableEq A_alg] [Fintype X] [DecidableEq X]
    (n m k : Nat) {u : ℝ} (hu : 1 ≤ u)
    (U_init : Matrix (AlgIdx A_alg X (Fin n → Bool)) (AlgIdx A_alg X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A_alg X (Fin n → Bool)) (AlgIdx A_alg X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A_alg X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A_alg X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1) :
    let ψ_std := execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) m
    let highBias : (X → Option (Fin n → Bool)) → Prop := fun D =>
      ∃ c₀ : Fin n → Bool, c₀ ≠ (fun _ => false) ∧
        (k ≤ halfspaceCount n c₀ 1 D ∨ k ≤ halfspaceCount n c₀ (-1) D)
    letI : DecidablePred highBias := Classical.decPred _
    globalExp (globalCompPot (fun D => if highBias D then (1 : ℝ) else 0)) ψ_std ≤
      2 * ((2 ^ n : Nat) - 1 : ℝ) * (optB u) ^ m / u ^ (4 * k) := by
  dsimp only
  letI : DecidablePred (fun D : X → Option (Fin n → Bool) =>
      ∃ c₀ : Fin n → Bool, c₀ ≠ (fun _ => false) ∧
        (k ≤ halfspaceCount n c₀ 1 D ∨ k ≤ halfspaceCount n c₀ (-1) D)) := Classical.decPred _
  set ψ_std := execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) m
  set nzChars : Finset (Fin n → Bool) := Finset.univ.filter (fun c₀ : Fin n → Bool => c₀ ≠ fun _ => false)
  have hnz_card : (nzChars.card : ℝ) = ((2 ^ n : Nat) - 1 : ℝ) := by
    have h1 : nzChars = Finset.univ.erase (fun _ : Fin n => false) := by
      ext c; simp [nzChars, Finset.mem_erase]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    rw [hcard, Nat.cast_sub hpos, Nat.cast_one]
  have hu4_ge1 : 1 ≤ u ^ 4 := one_le_pow₀ hu
  have hu4k_eq : (u ^ 4) ^ k = u ^ (4 * k) := by rw [← pow_mul]
  have hu4k_pos : 0 < u ^ (4 * k) := by positivity
  -- Pointwise Markov inequality over all `2 * (2^n - 1)` affine hyperplanes!
  have hpt : ∀ D : X → Option (Fin n → Bool),
      (if (∃ c₀ : Fin n → Bool, c₀ ≠ (fun _ => false) ∧
          (k ≤ halfspaceCount n c₀ 1 D ∨ k ≤ halfspaceCount n c₀ (-1) D)) then (1 : ℝ) else 0) ≤
      (∑ c₀ ∈ nzChars, ((u ^ 4) ^ (halfspaceCount n c₀ 1 D) + (u ^ 4) ^ (halfspaceCount n c₀ (-1) D))) /
        u ^ (4 * k) := by
    intro D
    split_ifs with hhb
    · rw [le_div_iff₀ hu4k_pos, one_mul, ← hu4k_eq]
      rcases hhb with ⟨c₀, hc₀, hle⟩
      have hmem : c₀ ∈ nzChars := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀⟩
      have hterm_le : (u ^ 4) ^ k ≤ (u ^ 4) ^ (halfspaceCount n c₀ 1 D) + (u ^ 4) ^ (halfspaceCount n c₀ (-1) D) := by
        rcases hle with h1 | h2
        · have hp := pow_le_pow_right₀ hu4_ge1 h1
          have hnn : 0 ≤ (u ^ 4) ^ (halfspaceCount n c₀ (-1) D) := by positivity
          linarith
        · have hp := pow_le_pow_right₀ hu4_ge1 h2
          have hnn : 0 ≤ (u ^ 4) ^ (halfspaceCount n c₀ 1 D) := by positivity
          linarith
      exact le_trans hterm_le
        (Finset.single_le_sum (f := fun c : Fin n → Bool =>
          (u ^ 4) ^ (halfspaceCount n c 1 D) + (u ^ 4) ^ (halfspaceCount n c (-1) D))
          (fun c _ => by positivity) hmem)
    · exact div_nonneg (Finset.sum_nonneg (fun c _ => by positivity)) (le_of_lt hu4k_pos)
  have hsum_step : globalExp (globalCompPot (fun D => if (∃ c₀ : Fin n → Bool, c₀ ≠ (fun _ => false) ∧
      (k ≤ halfspaceCount n c₀ 1 D ∨ k ≤ halfspaceCount n c₀ (-1) D)) then (1 : ℝ) else 0)) ψ_std ≤
      (∑ c₀ ∈ nzChars,
        (globalExp (globalCompPot (fun D => (u ^ 4) ^ (halfspaceCount n c₀ 1 D))) ψ_std +
         globalExp (globalCompPot (fun D => (u ^ 4) ^ (halfspaceCount n c₀ (-1) D))) ψ_std)) / u ^ (4 * k) := by
    unfold globalExp globalCompPot
    rw [Finset.sum_div]
    have hrhs_eq : ∑ c₀ ∈ nzChars,
        ((∑ a : A_alg, ∑ x : X, ∑ c : Fin n → Bool, ∑ D : X → Option (Fin n → Bool),
            (u ^ 4) ^ halfspaceCount n c₀ 1 D * ‖allSlotsComp (fun H => ψ_std ⟨a, x, c, H⟩) D‖ ^ 2) +
         (∑ a : A_alg, ∑ x : X, ∑ c : Fin n → Bool, ∑ D : X → Option (Fin n → Bool),
            (u ^ 4) ^ halfspaceCount n c₀ (-1) D * ‖allSlotsComp (fun H => ψ_std ⟨a, x, c, H⟩) D‖ ^ 2)) / u ^ (4 * k) =
        ∑ a : A_alg, ∑ x : X, ∑ c : Fin n → Bool, ∑ D : X → Option (Fin n → Bool),
          ((∑ c₀ ∈ nzChars, ((u ^ 4) ^ halfspaceCount n c₀ 1 D + (u ^ 4) ^ halfspaceCount n c₀ (-1) D)) / u ^ (4 * k)) *
            ‖allSlotsComp (fun H => ψ_std ⟨a, x, c, H⟩) D‖ ^ 2 := by
      have hinner : ∀ c₀ : Fin n → Bool,
          ((∑ a : A_alg, ∑ x : X, ∑ c : Fin n → Bool, ∑ D : X → Option (Fin n → Bool),
              (u ^ 4) ^ halfspaceCount n c₀ 1 D * ‖allSlotsComp (fun H => ψ_std ⟨a, x, c, H⟩) D‖ ^ 2) +
           (∑ a : A_alg, ∑ x : X, ∑ c : Fin n → Bool, ∑ D : X → Option (Fin n → Bool),
              (u ^ 4) ^ halfspaceCount n c₀ (-1) D * ‖allSlotsComp (fun H => ψ_std ⟨a, x, c, H⟩) D‖ ^ 2)) / u ^ (4 * k) =
          ∑ a : A_alg, ∑ x : X, ∑ c : Fin n → Bool, ∑ D : X → Option (Fin n → Bool),
            (((u ^ 4) ^ halfspaceCount n c₀ 1 D + (u ^ 4) ^ halfspaceCount n c₀ (-1) D) / u ^ (4 * k)) *
              ‖allSlotsComp (fun H => ψ_std ⟨a, x, c, H⟩) D‖ ^ 2 := fun c₀ => by
        simp_rw [← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro c _
        apply Finset.sum_congr rfl; intro D _
        ring
      simp_rw [hinner]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro c _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro D _
      rw [← Finset.sum_mul, Finset.sum_div]
    rw [hrhs_eq]
    apply Finset.sum_le_sum; intro a _
    apply Finset.sum_le_sum; intro x _
    apply Finset.sum_le_sum; intro c _
    apply Finset.sum_le_sum; intro D _
    exact mul_le_mul_of_nonneg_right (hpt D) (sq_nonneg _)
  have hbound_sum : ∑ c₀ ∈ nzChars,
      (globalExp (globalCompPot (fun D => (u ^ 4) ^ (halfspaceCount n c₀ 1 D))) ψ_std +
       globalExp (globalCompPot (fun D => (u ^ 4) ^ (halfspaceCount n c₀ (-1) D))) ψ_std) ≤
      2 * ((2 ^ n : Nat) - 1 : ℝ) * (optB u) ^ m := by
    calc ∑ c₀ ∈ nzChars,
          (globalExp (globalCompPot (fun D => (u ^ 4) ^ (halfspaceCount n c₀ 1 D))) ψ_std +
           globalExp (globalCompPot (fun D => (u ^ 4) ^ (halfspaceCount n c₀ (-1) D))) ψ_std)
        ≤ ∑ _c₀ ∈ nzChars, ((optB u) ^ m + (optB u) ^ m) := by
          apply Finset.sum_le_sum; intro c₀ hc₀
          have hne : c₀ ≠ fun _ => false := (Finset.mem_filter.mp hc₀).2
          exact add_le_add
            (unconditional_std_xor_qrom_opt_hyperplane_mgf n c₀ hne 1 (Or.inl rfl) hu U_init hU_init U hU v₀ hv₀ m)
            (unconditional_std_xor_qrom_opt_hyperplane_mgf n c₀ hne (-1) (Or.inr rfl) hu U_init hU_init U hU v₀ hv₀ m)
      _ = (nzChars.card : ℝ) * ((optB u) ^ m + (optB u) ^ m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * ((2 ^ n : Nat) - 1 : ℝ) * (optB u) ^ m := by rw [hnz_card]; ring
  exact le_trans hsum_step (div_le_div_of_nonneg_right hbound_sum (le_of_lt hu4k_pos))

end OptimalThreeHalvesHyperplaneMGF

/-! ### Part 3: Exact Truth-to-Compressed Readable-Table Transfer (`√(s_max / |Y|)`) -/

section ReadableTableTransfer

variable {A_alg X Y : Type*} [Fintype A_alg] [DecidableEq A_alg] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

/-- A declared classical table `tab : A_alg → Finset (X × Y)` is valid on oracle `H` iff
    every declared pair `(x, y) ∈ tab a` satisfies `H x = y`. -/
def tableValid (tab : A_alg → Finset (X × Y)) (a : A_alg) (H : X → Y) : Prop :=
  ∀ p ∈ tab a, H p.1 = p.2

/-- Single-slice exact truth-to-compressed error bound on a finite set `S : Finset X` of declared
    slots with fixed values `f : X → Y`:
      `√(∑_{H : ∀ x ∈ S, H x = f x} ‖φ H‖²) ≤ √(∑_{D : ∀ x ∈ S, D x = some (f x)} ‖allSlotsComp φ D‖²) + √(S.card / |Y|) * √(∑_H ‖φ H‖²)`. -/
theorem slice_table_truth_to_comp_bound [Nonempty Y] (S : Finset X) (f : X → Y) (φ : (X → Y) → ℂ) :
    Real.sqrt (∑ H : X → Y, if (∀ x ∈ S, H x = f x) then ‖φ H‖ ^ 2 else 0) ≤
      Real.sqrt (∑ D : X → Option Y, if (∀ x ∈ S, D x = some (f x)) then ‖allSlotsComp φ D‖ ^ 2 else 0) +
      Real.sqrt ((S.card : ℝ) / (Fintype.card Y : ℝ)) * Real.sqrt (∑ H : X → Y, ‖φ H‖ ^ 2) := by
  set N : ℝ := (Fintype.card Y : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  -- Split `X` into `S` and `Sᶜ` via `Equiv`!
  let eX : X ≃ {x // x ∈ S} ⊕ {x // x ∉ S} :=
    { toFun := fun x => if h : x ∈ S then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x, h⟩
      invFun := fun s => match s with | Sum.inl x => x.1 | Sum.inr x => x.1
      left_inv := fun x => by dsimp only; split_ifs <;> rfl
      right_inv := fun s => by
        cases s with
        | inl x => simp [x.2]
        | inr x => simp [x.2] }
  let eH : (X → Y) ≃ ({x // x ∈ S} → Y) × ({x // x ∉ S} → Y) :=
    (Equiv.arrowCongr eX (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let eD : (X → Option Y) ≃ ({x // x ∈ S} → Option Y) × ({x // x ∉ S} → Option Y) :=
    (Equiv.arrowCongr eX (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let fS : {x // x ∈ S} → Y := fun x => f x.1
  let fS_opt : {x // x ∈ S} → Option Y := fun x => some (f x.1)
  -- For each `H_out : {x // x ∉ S} → Y`:
  --   `a(H_out) = φ(fS, H_out)` (exact truth projection!)
  --   `b(H_out) = ∑_{H_in} (∏_{x ∈ S} stdDecompIsom Y (some (f x)) (H_in x)) * φ(H_in, H_out)` (partial compressed projection on `S`!)
  -- Note by Parseval on `Sᶜ`, `∑_{H_out} ‖b(H_out)‖² = ∑_{D_out} ‖allSlotsComp φ (fS_opt, D_out)‖²`!
  let aVec : ({x // x ∉ S} → Y) → ℂ := fun H_out => φ (eH.symm (fS, H_out))
  let bVec : ({x // x ∉ S} → Y) → ℂ := fun H_out =>
    ∑ H_in : {x // x ∈ S} → Y,
      ((∏ x : {x // x ∈ S}, stdDecompIsom Y (some (f x.1)) (H_in x) : ℝ) : ℂ) * φ (eH.symm (H_in, H_out))
  -- 1. LHS sum equals `∑ H_out, ‖aVec H_out‖²`!
  have hLHS : (∑ H : X → Y, if (∀ x ∈ S, H x = f x) then ‖φ H‖ ^ 2 else 0) =
      ∑ H_out : {x // x ∉ S} → Y, ‖aVec H_out‖ ^ 2 := by
    rw [← Fintype.sum_equiv eH.symm (fun p => if (∀ x ∈ S, eH.symm p x = f x) then ‖φ (eH.symm p)‖ ^ 2 else 0) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro H_out _
    have hiff : ∀ H_in : {x // x ∈ S} → Y, (∀ x ∈ S, eH.symm (H_in, H_out) x = f x) ↔ H_in = fS := fun H_in => by
      constructor
      · intro h; funext ⟨x, hx⟩; simpa [eH, eX, hx, fS] using h x hx
      · rintro rfl x hx; simp [eH, eX, hx, fS]
    simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, aVec]
  -- 2. Compressed sum equals `∑ H_out, ‖bVec H_out‖²` via `compMap_norm_sq` on `{x // x ∉ S}`!
  have hComp : (∑ D : X → Option Y, if (∀ x ∈ S, D x = some (f x)) then ‖allSlotsComp φ D‖ ^ 2 else 0) =
      ∑ H_out : {x // x ∉ S} → Y, ‖bVec H_out‖ ^ 2 := by
    rw [← Fintype.sum_equiv eD.symm (fun p => if (∀ x ∈ S, eD.symm p x = some (f x)) then ‖allSlotsComp φ (eD.symm p)‖ ^ 2 else 0) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hiff : ∀ (D_out : {x // x ∉ S} → Option Y) (D_in : {x // x ∈ S} → Option Y),
        (∀ x ∈ S, eD.symm (D_in, D_out) x = some (f x)) ↔ D_in = fS_opt := fun D_out D_in => by
      constructor
      · intro h; funext ⟨x, hx⟩; simpa [eD, eX, hx, fS_opt] using h x hx
      · rintro rfl x hx; simp [eD, eX, hx, fS_opt]
    simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hmatch : ∀ D_out : {x // x ∉ S} → Option Y,
        allSlotsComp φ (eD.symm (fS_opt, D_out)) = compMap {x // x ∉ S} bVec D_out := fun D_out => by
      unfold allSlotsComp compMap
      rw [← Fintype.sum_equiv eH.symm (fun p =>
        (∏ x : X, ((stdDecompIsom Y (eD.symm (fS_opt, D_out) x) (eH.symm p x) : ℝ) : ℂ)) * φ (eH.symm p)) _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro H_out _
      simp only [bVec, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro H_in _
      have hprod :
          (∏ x : X, ((stdDecompIsom Y (eD.symm (fS_opt, D_out) x) (eH.symm (H_in, H_out) x) : ℝ) : ℂ)) =
          ((∏ x : {x // x ∉ S}, stdDecompIsom Y (D_out x) (H_out x) : ℝ) : ℂ) *
          ((∏ x : {x // x ∈ S}, stdDecompIsom Y (some (f x.1)) (H_in x) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_prod, ← Complex.ofReal_mul]
        congr 1
        rw [← Fintype.prod_equiv eX.symm (fun s => stdDecompIsom Y (eD.symm (fS_opt, D_out) (eX.symm s))
          (eH.symm (H_in, H_out) (eX.symm s))) _ (fun _ => rfl)]
        rw [Fintype.prod_sum_type, mul_comm]
        congr 1
        · apply Finset.prod_congr rfl; intro x _; simp [eD, eH, eX, x.2]
        · apply Finset.prod_congr rfl; intro x _; simp [eD, eH, eX, x.2, fS_opt]
      rw [hprod]; ring
    simp_rw [hmatch]
    exact compMap_norm_sq {x // x ∉ S} bVec
  -- 3. Bound `‖aVec H_out - bVec H_out‖² ≤ (S.card / N) * ∑_{H_in} ‖φ(H_in, H_out)‖²` by Cauchy-Schwarz!
  have hdiff_pt : ∀ H_out : {x // x ∉ S} → Y,
      ‖aVec H_out - bVec H_out‖ ^ 2 ≤
        ((S.card : ℝ) / N) * ∑ H_in : {x // x ∈ S} → Y, ‖φ (eH.symm (H_in, H_out))‖ ^ 2 := by
    intro H_out
    -- Define the difference weight `w(H_in) = 1_{H_in = fS} - ∏_{x ∈ S} stdDecompIsom Y (some (f x)) (H_in x)`!
    let w : ({x // x ∈ S} → Y) → ℝ := fun H_in =>
      (if H_in = fS then 1 else 0) - ∏ x : {x // x ∈ S}, stdDecompIsom Y (some (f x.1)) (H_in x)
    have hdiff_eq : aVec H_out - bVec H_out =
        ∑ H_in : {x // x ∈ S} → Y, ((w H_in : ℝ) : ℂ) * φ (eH.symm (H_in, H_out)) := by
      have hdelta : ∀ H_in : {x // x ∈ S} → Y, (((if H_in = fS then (1 : ℝ) else 0) : ℝ) : ℂ) = if H_in = fS then 1 else 0 :=
        fun H_in => by split_ifs <;> simp
      simp only [w, Complex.ofReal_sub, hdelta,
        sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, aVec, bVec]
    -- Compute `∑_{H_in} w(H_in)² = 1 - (1 - 1/N)^{S.card} ≤ S.card / N`!
    have hnorm_w : ∑ H_in : {x // x ∈ S} → Y, w H_in ^ 2 ≤ (S.card : ℝ) / N := by
      -- For a single slot `x`: `∑_y (stdDecompIsom Y (some y₀) y)² = 1 - 1/N` AND `stdDecompIsom Y (some y₀) y₀ = 1 - 1/N`!
      have h1slot_sq : ∀ y₀ : Y, ∑ y : Y, (stdDecompIsom Y (some y₀) y) ^ 2 = 1 - 1 / N := fun y₀ => by
        have hpt : ∀ y : Y, (stdDecompIsom Y (some y₀) y) ^ 2 =
            (if y₀ = y then 1 - 2 / N else 0) + 1 / N ^ 2 := fun y => by
          rw [StandardOracleCollisionFinding.stdDecompIsom_some]
          change ((if y₀ = y then (1 : ℝ) else 0) - 1 / N) ^ 2 = _
          split_ifs <;> ring
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard : (Fintype.card Y : ℝ) = N := rfl
        rw [hcard]; field_simp [ne_of_gt hN_pos]; ring
      have h1slot_diag : ∀ y₀ : Y, stdDecompIsom Y (some y₀) y₀ = 1 - 1 / N := fun y₀ => by
        rw [StandardOracleCollisionFinding.stdDecompIsom_some]; simp [N]
      have hsum_prod_sq : ∑ H_in : {x // x ∈ S} → Y,
          (∏ x : {x // x ∈ S}, stdDecompIsom Y (some (f x.1)) (H_in x)) ^ 2 =
          (1 - 1 / N) ^ S.card := by
        have hsq : ∀ H_in : {x // x ∈ S} → Y,
            (∏ x : {x // x ∈ S}, stdDecompIsom Y (some (f x.1)) (H_in x)) ^ 2 =
            ∏ x : {x // x ∈ S}, (stdDecompIsom Y (some (f x.1)) (H_in x)) ^ 2 := fun H_in =>
          (Finset.prod_pow Finset.univ 2 (fun x : {x // x ∈ S} => stdDecompIsom Y (some (f x.1)) (H_in x))).symm
        simp_rw [hsq]
        rw [← Fintype.prod_sum (fun (x : {x // x ∈ S}) (y : Y) => (stdDecompIsom Y (some (f x.1)) y) ^ 2)]
        simp_rw [h1slot_sq, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      have hprod_diag : ∏ x : {x // x ∈ S}, stdDecompIsom Y (some (f x.1)) (fS x) = (1 - 1 / N) ^ S.card := by
        simp_rw [fS, h1slot_diag, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      have hexp_w : ∑ H_in : {x // x ∈ S} → Y, w H_in ^ 2 = 1 - (1 - 1 / N) ^ S.card := by
        have hpt : ∀ H_in : {x // x ∈ S} → Y, w H_in ^ 2 =
            (if H_in = fS then 1 else 0) -
            2 * (if H_in = fS then ∏ x : {x // x ∈ S}, stdDecompIsom Y (some (f x.1)) (H_in x) else 0) +
            (∏ x : {x // x ∈ S}, stdDecompIsom Y (some (f x.1)) (H_in x)) ^ 2 := fun H_in => by
          simp only [w]; split_ifs <;> ring
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hprod_diag, hsum_prod_sq]
        ring
      rw [hexp_w]
      -- Elementary Bernoulli inequality: `1 - S.card / N ≤ (1 - 1 / N)^{S.card}`!
      have hbern : ∀ k : Nat, 1 - (k : ℝ) / N ≤ (1 - 1 / N) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          have h1m_nn : 0 ≤ 1 - 1 / N := by
            have hN_ge1 : (1 : ℝ) ≤ N := by
              simp only [N]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Fintype.card_pos (α := Y)))
            rw [sub_nonneg, div_le_one hN_pos]; exact hN_ge1
          have hstep : (1 - (m : ℝ) / N) * (1 - 1 / N) ≤ (1 - 1 / N) ^ (m + 1) := by
            rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih h1m_nn
          have hrem : 1 - ((m + 1 : Nat) : ℝ) / N ≤ (1 - (m : ℝ) / N) * (1 - 1 / N) := by
            push_cast
            have : (1 - (m : ℝ) / N) * (1 - 1 / N) - (1 - ((m : ℝ) + 1) / N) = (m : ℝ) / N ^ 2 := by
              field_simp [ne_of_gt hN_pos]; ring
            have hnn : 0 ≤ (m : ℝ) / N ^ 2 := by positivity
            linarith
          exact le_trans hrem hstep
      linarith [hbern S.card]
    -- Apply Cauchy-Schwarz: `‖∑ w H_in * φ(H_in, H_out)‖² ≤ (∑ w²) * (∑ ‖φ‖²)`!
    have hnorm_le : ‖aVec H_out - bVec H_out‖ ≤
        ∑ H_in : {x // x ∈ S} → Y, |w H_in| * ‖φ (eH.symm (H_in, H_out))‖ := by
      rw [hdiff_eq]
      calc ‖∑ H_in : {x // x ∈ S} → Y, ((w H_in : ℝ) : ℂ) * φ (eH.symm (H_in, H_out))‖
          ≤ ∑ H_in : {x // x ∈ S} → Y, ‖((w H_in : ℝ) : ℂ) * φ (eH.symm (H_in, H_out))‖ := norm_sum_le _ _
        _ = ∑ H_in : {x // x ∈ S} → Y, |w H_in| * ‖φ (eH.symm (H_in, H_out))‖ := by
            apply Finset.sum_congr rfl; intro H_in _
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ({x // x ∈ S} → Y))
      (fun H_in => |w H_in|) (fun H_in => ‖φ (eH.symm (H_in, H_out))‖)
    simp_rw [sq_abs] at hcs
    calc ‖aVec H_out - bVec H_out‖ ^ 2
        ≤ (∑ H_in : {x // x ∈ S} → Y, |w H_in| * ‖φ (eH.symm (H_in, H_out))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ (∑ H_in : {x // x ∈ S} → Y, w H_in ^ 2) *
          (∑ H_in : {x // x ∈ S} → Y, ‖φ (eH.symm (H_in, H_out))‖ ^ 2) := hcs
      _ ≤ ((S.card : ℝ) / N) * ∑ H_in : {x // x ∈ S} → Y, ‖φ (eH.symm (H_in, H_out))‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hnorm_w (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  -- 4. Combine via Minkowski on `aVec = bVec + (aVec - bVec)`!
  rw [hLHS, hComp]
  have hsplit : ∀ H_out, aVec H_out = bVec H_out + (aVec H_out - bVec H_out) := fun _ => by ring
  have htri : Real.sqrt (∑ H_out, ‖aVec H_out‖ ^ 2) ≤
      Real.sqrt (∑ H_out, ‖bVec H_out‖ ^ 2) + Real.sqrt (∑ H_out, ‖aVec H_out - bVec H_out‖ ^ 2) := by
    have hrew : (∑ H_out, ‖aVec H_out‖ ^ 2) = ∑ H_out, ‖bVec H_out + (aVec H_out - bVec H_out)‖ ^ 2 :=
      Finset.sum_congr rfl (fun H_out _ => by congr 2; exact hsplit H_out)
    rw [hrew]; exact sqrt_sum_norm_add_le bVec (fun H_out => aVec H_out - bVec H_out)
  have hsum_diff : ∑ H_out, ‖aVec H_out - bVec H_out‖ ^ 2 ≤ ((S.card : ℝ) / N) * ∑ H : X → Y, ‖φ H‖ ^ 2 := by
    have htot : ∑ H : X → Y, ‖φ H‖ ^ 2 =
        ∑ H_out : {x // x ∉ S} → Y, ∑ H_in : {x // x ∈ S} → Y, ‖φ (eH.symm (H_in, H_out))‖ ^ 2 := by
      rw [← Fintype.sum_equiv eH.symm (fun p => ‖φ (eH.symm p)‖ ^ 2) _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [htot, Finset.mul_sum]
    exact Finset.sum_le_sum (fun H_out _ => hdiff_pt H_out)
  have hsqrt_diff : Real.sqrt (∑ H_out, ‖aVec H_out - bVec H_out‖ ^ 2) ≤
      Real.sqrt ((S.card : ℝ) / N) * Real.sqrt (∑ H : X → Y, ‖φ H‖ ^ 2) := by
    calc Real.sqrt (∑ H_out, ‖aVec H_out - bVec H_out‖ ^ 2)
        ≤ Real.sqrt (((S.card : ℝ) / N) * ∑ H : X → Y, ‖φ H‖ ^ 2) := Real.sqrt_le_sqrt hsum_diff
      _ = Real.sqrt ((S.card : ℝ) / N) * Real.sqrt (∑ H : X → Y, ‖φ H‖ ^ 2) :=
          Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos)) _
  linarith

omit [DecidableEq A_alg] in
/-- **HEADLINE THEOREM 3 (Exact Global Truth-to-Compressed Readable-Table Transfer):**
    Suppose a classical table readout assigns to each workspace outcome `a : A_alg` a set of slots
    `dom a : Finset X` (with `(dom a).card ≤ s_max`) and declared values `val a : X → Y`, and let
    `badAlg : A_alg → Prop` be any workspace predicate whose truth implies a compressed-database
    predicate `badComp : (X → Option Y) → Prop` whenever the compressed database matches `(dom a, val a)`.
    Then for ANY normalized `ψ : GlobalState A_alg X Y`:
      `√(Pr[badAlg a ∧ ∀ x ∈ dom a, H x = val a x]) ≤ √(Pr_{D ~ comp(ψ)}[badComp D]) + √(s_max / |Y|)`. -/
theorem readable_table_truth_to_comp_bound [Nonempty Y]
    (dom : A_alg → Finset X) (val : A_alg → X → Y) (s_max : Nat) (hs : ∀ a, (dom a).card ≤ s_max)
    (badAlg : A_alg → Prop) [DecidablePred badAlg]
    (badComp : (X → Option Y) → Prop) [DecidablePred badComp]
    (himp : ∀ a D, badAlg a → (∀ x ∈ dom a, D x = some (val a x)) → badComp D)
    (ψ : GlobalState A_alg X Y)
    (hnorm : ∑ a : A_alg, ∑ x : X, ∑ y : Y, ∑ H : X → Y, ‖ψ ⟨a, x, y, H⟩‖ ^ 2 = 1) :
    Real.sqrt (∑ a : A_alg, ∑ x : X, ∑ y : Y, ∑ H : X → Y,
        if badAlg a ∧ (∀ z ∈ dom a, H z = val a z) then ‖ψ ⟨a, x, y, H⟩‖ ^ 2 else 0) ≤
      Real.sqrt (globalExp (globalCompPot (fun D => if badComp D then (1 : ℝ) else 0)) ψ) +
      Real.sqrt ((s_max : ℝ) / (Fintype.card Y : ℝ)) := by
  set N : ℝ := (Fintype.card Y : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  -- Index triples `p = (a, x, y) : AlgIdx A_alg X Y`!
  let L_sq : AlgIdx A_alg X Y → ℝ := fun ⟨a, x, y⟩ =>
    ∑ H : X → Y, if badAlg a ∧ (∀ z ∈ dom a, H z = val a z) then ‖ψ ⟨a, x, y, H⟩‖ ^ 2 else 0
  let C_sq : AlgIdx A_alg X Y → ℝ := fun ⟨a, x, y⟩ =>
    ∑ D : X → Option Y, if badComp D then ‖allSlotsComp (fun H => ψ ⟨a, x, y, H⟩) D‖ ^ 2 else 0
  let E_sq : AlgIdx A_alg X Y → ℝ := fun ⟨a, x, y⟩ =>
    ((s_max : ℝ) / N) * ∑ H : X → Y, ‖ψ ⟨a, x, y, H⟩‖ ^ 2
  have hpt : ∀ p : AlgIdx A_alg X Y, Real.sqrt (L_sq p) ≤ Real.sqrt (C_sq p) + Real.sqrt (E_sq p) := by
    rintro ⟨a, x, y⟩
    by_cases hba : badAlg a
    · have hL_eq : L_sq (a, x, y) = ∑ H : X → Y, if (∀ z ∈ dom a, H z = val a z) then ‖ψ ⟨a, x, y, H⟩‖ ^ 2 else 0 := by
        simp only [L_sq, hba, true_and]
      have hslice := slice_table_truth_to_comp_bound (dom a) (val a) (fun H => ψ ⟨a, x, y, H⟩)
      have hC_ge : (∑ D : X → Option Y, if (∀ z ∈ dom a, D z = some (val a z)) then ‖allSlotsComp (fun H => ψ ⟨a, x, y, H⟩) D‖ ^ 2 else 0) ≤
          C_sq (a, x, y) := by
        apply Finset.sum_le_sum; intro D _
        split_ifs with h1 h2
        · exact le_refl _
        · exact absurd (himp a D hba h1) h2
        · exact sq_nonneg _
        · exact le_refl _
      have hE_ge : Real.sqrt (((dom a).card : ℝ) / N) * Real.sqrt (∑ H : X → Y, ‖ψ ⟨a, x, y, H⟩‖ ^ 2) ≤
          Real.sqrt (E_sq (a, x, y)) := by
        have hcard_le : ((dom a).card : ℝ) / N ≤ (s_max : ℝ) / N :=
          div_le_div_of_nonneg_right (by exact_mod_cast hs a) (le_of_lt hN_pos)
        rw [Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos))]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcard_le) (Real.sqrt_nonneg _)
      rw [hL_eq]
      exact le_trans hslice (add_le_add (Real.sqrt_le_sqrt hC_ge) hE_ge)
    · have hL0 : L_sq (a, x, y) = 0 := by simp [L_sq, hba]
      rw [hL0, Real.sqrt_zero]
      exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hL_tot : (∑ a : A_alg, ∑ x : X, ∑ y : Y, ∑ H : X → Y,
      if badAlg a ∧ (∀ z ∈ dom a, H z = val a z) then ‖ψ ⟨a, x, y, H⟩‖ ^ 2 else 0) =
      ∑ p : AlgIdx A_alg X Y, L_sq p := by
    rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro a _
    rw [Fintype.sum_prod_type]
  have hC_tot : globalExp (globalCompPot (fun D => if badComp D then (1 : ℝ) else 0)) ψ =
      ∑ p : AlgIdx A_alg X Y, C_sq p := by
    unfold globalExp globalCompPot
    rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro a _
    rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro D _
    by_cases h : badComp D <;> simp [h]
  have hE_tot : ∑ p : AlgIdx A_alg X Y, E_sq p = (s_max : ℝ) / N := by
    simp only [E_sq, ← Finset.mul_sum]
    have hsum1 : ∑ p : AlgIdx A_alg X Y, ∑ H : X → Y, ‖ψ ⟨p.1, p.2.1, p.2.2, H⟩‖ ^ 2 = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      exact hnorm
    rw [hsum1, mul_one]
  have hL_le_sq : ∑ p : AlgIdx A_alg X Y, L_sq p ≤
      ∑ p : AlgIdx A_alg X Y, (Real.sqrt (C_sq p) + Real.sqrt (E_sq p)) ^ 2 := by
    apply Finset.sum_le_sum; intro p _
    have hLnn : 0 ≤ L_sq p := Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
    rw [← Real.sq_sqrt hLnn]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hpt p) 2
  have htri := sqrt_sum_real_add_le (fun p => Real.sqrt (C_sq p)) (fun p => Real.sqrt (E_sq p))
    (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
  have hsqC : ∀ p, Real.sqrt (C_sq p) ^ 2 = C_sq p := fun p =>
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
  have hsqE : ∀ p, Real.sqrt (E_sq p) ^ 2 = E_sq p := fun p =>
    Real.sq_sqrt (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  simp_rw [hsqC, hsqE] at htri
  rw [hL_tot, hC_tot, ← hE_tot]
  exact le_trans (Real.sqrt_le_sqrt hL_le_sq) htri

end ReadableTableTransfer

/-! ### Part 4: Headline Regime-2 vs Regime-1 Frozen-Table Phase-Transition Theorems (`4/27`, `2/9 < 8/27`) -/

section TwoRegionPhaseTransition

variable {A₁ A₂ X₁ X₂ : Type*} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
  [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]

/-- Exact two-region frozen-table cross-collision probability in the literal standard bitstring XOR-QROM:
    - Phase 1 executes `m` quantum XOR-QROM queries on region `X₁` (independent oracle `H₁`), measures
      workspace outcome `a₁ : A₁`, declaring a table of slots `dom a₁ : Finset X₁` with values `val a₁`.
    - Phase 2 (conditioned on `a₁`, with `H₂ : X₂ → {0,1}^n` independent and uniform) executes `k`
      quantum XOR-QROM queries on region `X₂`, outputting `out₂ a₁ a₂ : X₂`.
    - Success occurs iff ALL declared Phase-1 entries are genuine (`∀ z ∈ dom a₁, H₁ z = val a₁ z`)
      AND `H₂ (out₂ a₁ a₂)` hits the Phase-1 value set `A(a₁) = (dom a₁).image (val a₁)`. -/
noncomputable def twoRegionCrossCollProb (n : Nat)
    (ψ₁ : GlobalState A₁ X₁ (Fin n → Bool))
    (dom : A₁ → Finset X₁) (val : A₁ → X₁ → (Fin n → Bool))
    (ψ₂ : A₁ → GlobalState A₂ X₂ (Fin n → Bool))
    (out₂ : A₁ → A₂ → X₂) : ℝ :=
  ∑ a₁ : A₁,
    (∑ x₁ : X₁, ∑ y₁ : Fin n → Bool, ∑ H₁ : X₁ → (Fin n → Bool),
      if (∀ z ∈ dom a₁, H₁ z = val a₁ z) then ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2 else 0) *
    stdTargetFindProb ((dom a₁).image (val a₁)) (out₂ a₁) (ψ₂ a₁)

/-- **HEADLINE THEOREM 4A (Unconditional Quantum-Prepared Frozen-Table Ceiling — Exact `2/9` Family!):**
    For EVERY `n, m, k : Nat`, EVERY threshold `K_thresh : Nat` (representing half-hyperplane count `B = 2 * K_thresh`),
    EVERY real `u ≥ 1`, EVERY `m`-query Phase-1 quantum XOR-QROM algorithm on `X₁` declaring at most `m`
    records (`∀ a₁, (dom a₁).card ≤ m`), and EVERY adaptive `k`-query Phase-2 quantum XOR-QROM algorithm on
    disjoint `X₂`:
      `twoRegionCrossCollProb ≤ (√(m / 2^n) + k * √(2 * K_thresh / 2^n))^2`
      `                         + (√(2 * (2^n - 1) * (optB u)^m / u^(4 * K_thresh)) + √(m / 2^n))^2`. -/
theorem quantum_prepared_frozen_table_two_ninths_bound
    (n m k K_thresh : Nat) {u : ℝ} (hu : 1 ≤ u)
    (U₁_init : Matrix (AlgIdx A₁ X₁ (Fin n → Bool)) (AlgIdx A₁ X₁ (Fin n → Bool)) ℂ) (hU₁_init : U₁_initᴴ * U₁_init = 1)
    (U₁ : Nat → Matrix (AlgIdx A₁ X₁ (Fin n → Bool)) (AlgIdx A₁ X₁ (Fin n → Bool)) ℂ) (hU₁ : ∀ t, (U₁ t)ᴴ * U₁ t = 1)
    (v₁ : AlgIdx A₁ X₁ (Fin n → Bool) → ℂ) (hv₁ : ∑ p : AlgIdx A₁ X₁ (Fin n → Bool), ‖v₁ p‖ ^ 2 = 1)
    (dom : A₁ → Finset X₁) (val : A₁ → X₁ → (Fin n → Bool)) (hdom_le : ∀ a₁, (dom a₁).card ≤ m)
    (U₂_init : A₁ → Matrix (AlgIdx A₂ X₂ (Fin n → Bool)) (AlgIdx A₂ X₂ (Fin n → Bool)) ℂ) (hU₂_init : ∀ a₁, (U₂_init a₁)ᴴ * U₂_init a₁ = 1)
    (U₂ : A₁ → Nat → Matrix (AlgIdx A₂ X₂ (Fin n → Bool)) (AlgIdx A₂ X₂ (Fin n → Bool)) ℂ) (hU₂ : ∀ a₁ t, (U₂ a₁ t)ᴴ * U₂ a₁ t = 1)
    (v₂ : A₁ → AlgIdx A₂ X₂ (Fin n → Bool) → ℂ) (hv₂ : ∀ a₁, ∑ p : AlgIdx A₂ X₂ (Fin n → Bool), ‖v₂ a₁ p‖ ^ 2 = 1)
    (out₂ : A₁ → A₂ → X₂) :
    let ψ₁ := execStdBitstringXorQROM n U₁ (applyAlgUnitary U₁_init (uniformInitState v₁)) m
    let ψ₂ : A₁ → GlobalState A₂ X₂ (Fin n → Bool) := fun a₁ =>
      execStdBitstringXorQROM n (U₂ a₁) (applyAlgUnitary (U₂_init a₁) (uniformInitState (v₂ a₁))) k
    twoRegionCrossCollProb n ψ₁ dom val ψ₂ out₂ ≤
      (Real.sqrt ((m : ℝ) / ((2 ^ n : Nat) : ℝ)) +
        (k : ℝ) * Real.sqrt ((2 * (K_thresh : ℝ)) / ((2 ^ n : Nat) : ℝ))) ^ 2 +
      (Real.sqrt (2 * ((2 ^ n : Nat) - 1 : ℝ) * (optB u) ^ m / u ^ (4 * K_thresh)) +
        Real.sqrt ((m : ℝ) / ((2 ^ n : Nat) : ℝ))) ^ 2 := by
  dsimp only
  set ψ₁ := execStdBitstringXorQROM n U₁ (applyAlgUnitary U₁_init (uniformInitState v₁)) m
  set ψ₂ : A₁ → GlobalState A₂ X₂ (Fin n → Bool) := fun a₁ =>
    execStdBitstringXorQROM n (U₂ a₁) (applyAlgUnitary (U₂_init a₁) (uniformInitState (v₂ a₁))) k
  set N : ℝ := ((2 ^ n : Nat) : ℝ)
  have hN_pos : 0 < N := by positivity
  -- Split outcomes `a₁` into `badAlg a₁` (∃ γ ≠ 0, |A(a₁)| + |S_A(γ)| > 2 * K_thresh) vs good!
  let badAlg : A₁ → Prop := fun a₁ =>
    ∃ γ : Fin n → Bool, γ ≠ (fun _ => false) ∧
      (2 * (K_thresh : ℝ)) < (((dom a₁).image (val a₁)).card : ℝ) + |targetFourierSum n ((dom a₁).image (val a₁)) γ|
  letI : DecidablePred badAlg := Classical.decPred _
  let badComp : (X₁ → Option (Fin n → Bool)) → Prop := fun D =>
    ∃ γ : Fin n → Bool, γ ≠ (fun _ => false) ∧
      (K_thresh ≤ halfspaceCount n γ 1 D ∨ K_thresh ≤ halfspaceCount n γ (-1) D)
  letI : DecidablePred badComp := Classical.decPred _
  -- Key implication: `badAlg a₁` + compressed match on `dom a₁` implies `badComp D`!
  have himp : ∀ a₁ D, badAlg a₁ → (∀ z ∈ dom a₁, D z = some (val a₁ z)) → badComp D := by
    intro a₁ D ⟨γ, hγ, hgt⟩ hmatch
    refine ⟨γ, hγ, ?_⟩
    set A := (dom a₁).image (val a₁)
    rw [target_card_add_abs_fourier_eq_two_max_hyperplane] at hgt
    have hmax_gt : (K_thresh : ℝ) <
        max (((A.filter (fun h => bitstringXorChar n γ h = 1)).card : ℝ))
            (((A.filter (fun h => bitstringXorChar n γ h = -1)).card : ℝ)) := by linarith
    -- For either sign `s ∈ {1, -1}`, `|{h ∈ A : χ_γ(h) = s}| ≤ halfspaceCount n γ s D`!
    have hcard_le_hc : ∀ s : ℝ,
        (A.filter (fun h => bitstringXorChar n γ h = s)).card ≤ halfspaceCount n γ s D := by
      intro s
      set S_dom := (dom a₁).filter (fun z => bitstringXorChar n γ (val a₁ z) = s)
      have hsub_img : A.filter (fun h => bitstringXorChar n γ h = s) ⊆ S_dom.image (val a₁) := by
        intro h hh
        rcases Finset.mem_filter.mp hh with ⟨hA, hs⟩
        rcases Finset.mem_image.mp hA with ⟨z, hz, rfl⟩
        exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hs⟩, rfl⟩
      have hle1 : (A.filter (fun h => bitstringXorChar n γ h = s)).card ≤ S_dom.card :=
        le_trans (Finset.card_le_card hsub_img) Finset.card_image_le
      unfold halfspaceCount
      letI : DecidablePred (fun z : X₁ => match D z with | some y => bitstringXorChar n γ y = s | none => false) :=
        Classical.decPred _
      have hsub_hc : S_dom ⊆ Finset.univ.filter (fun z : X₁ =>
          match D z with | some y => bitstringXorChar n γ y = s | none => false) := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hz_dom, hzs⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hmatch z hz_dom]
        exact hzs
      exact le_trans hle1 (Finset.card_le_card hsub_hc)
    rcases lt_max_iff.mp hmax_gt with h1 | h2
    · left
      have hnat : K_thresh < (A.filter (fun h => bitstringXorChar n γ h = 1)).card := by exact_mod_cast h1
      exact le_trans (le_of_lt hnat) (hcard_le_hc 1)
    · right
      have hnat : K_thresh < (A.filter (fun h => bitstringXorChar n γ h = -1)).card := by exact_mod_cast h2
      exact le_trans (le_of_lt hnat) (hcard_le_hc (-1))
  -- Phase-1 normalization and Phase-2 upper bounds (`≤ 1` always, and Theorem 1A on good `a₁`!)
  have hnorm1 : ∑ a₁ : A₁, ∑ x₁ : X₁, ∑ y₁ : Fin n → Bool, ∑ H₁ : X₁ → (Fin n → Bool),
      ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2 = 1 :=
    execStdBitstringXorQROM_norm_sq n U₁_init hU₁_init U₁ hU₁ v₁ hv₁ m
  have hP2_le1 : ∀ a₁ : A₁, stdTargetFindProb ((dom a₁).image (val a₁)) (out₂ a₁) (ψ₂ a₁) ≤ 1 := by
    intro a₁
    have hnorm2 := execStdBitstringXorQROM_norm_sq n (U₂_init a₁) (hU₂_init a₁) (U₂ a₁) (hU₂ a₁) (v₂ a₁) (hv₂ a₁) k
    calc stdTargetFindProb ((dom a₁).image (val a₁)) (out₂ a₁) (ψ₂ a₁)
        ≤ ∑ a₂ : A₂, ∑ x₂ : X₂, ∑ y₂ : Fin n → Bool, ∑ H₂ : X₂ → (Fin n → Bool),
            ‖ψ₂ a₁ ⟨a₂, x₂, y₂, H₂⟩‖ ^ 2 := by
          unfold stdTargetFindProb
          apply Finset.sum_le_sum; intro a₂ _
          apply Finset.sum_le_sum; intro x₂ _
          apply Finset.sum_le_sum; intro y₂ _
          apply Finset.sum_le_sum; intro H₂ _
          split_ifs <;> [exact le_refl _; exact sq_nonneg _]
      _ = 1 := hnorm2
  set G_bound : ℝ := (Real.sqrt ((m : ℝ) / N) + (k : ℝ) * Real.sqrt ((2 * (K_thresh : ℝ)) / N)) ^ 2
  have hP2_good : ∀ a₁ : A₁, ¬ badAlg a₁ →
      stdTargetFindProb ((dom a₁).image (val a₁)) (out₂ a₁) (ψ₂ a₁) ≤ G_bound := by
    intro a₁ hgood
    have hB : ∀ γ : Fin n → Bool, γ ≠ (fun _ => false) →
        (((dom a₁).image (val a₁)).card : ℝ) + |targetFourierSum n ((dom a₁).image (val a₁)) γ| ≤
          2 * (K_thresh : ℝ) := by
      intro γ hγ; by_contra hgt; push_neg at hgt; exact hgood ⟨γ, hγ, hgt⟩
    have hthm1 := unconditional_std_xor_qrom_target_search_hyperplane n k ((dom a₁).image (val a₁))
      (2 * (K_thresh : ℝ)) (by positivity) hB (U₂_init a₁) (hU₂_init a₁) (U₂ a₁) (hU₂ a₁) (v₂ a₁) (hv₂ a₁) (out₂ a₁)
    have hcard_le : (((dom a₁).image (val a₁)).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast le_trans Finset.card_image_le (hdom_le a₁)
    have hsqrt_le : Real.sqrt ((((dom a₁).image (val a₁)).card : ℝ) / N) ≤ Real.sqrt ((m : ℝ) / N) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hcard_le (le_of_lt hN_pos))
    have hsq_le :
        (Real.sqrt ((((dom a₁).image (val a₁)).card : ℝ) / N) + (k : ℝ) * Real.sqrt ((2 * (K_thresh : ℝ)) / N)) ^ 2 ≤
        G_bound := by
      apply pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
      linarith
    exact le_trans hthm1 hsq_le
  -- Split `twoRegionCrossCollProb` into good `a₁` (bounded by `G_bound`) + bad `a₁` (bounded by `valid & bad` prob)!
  let W_valid : A₁ → ℝ := fun a₁ =>
    ∑ x₁ : X₁, ∑ y₁ : Fin n → Bool, ∑ H₁ : X₁ → (Fin n → Bool),
      if (∀ z ∈ dom a₁, H₁ z = val a₁ z) then ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2 else 0
  have hW_nn : ∀ a₁, 0 ≤ W_valid a₁ := fun a₁ =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)))
  have hW_le_tot : ∀ a₁, W_valid a₁ ≤
      ∑ x₁ : X₁, ∑ y₁ : Fin n → Bool, ∑ H₁ : X₁ → (Fin n → Bool), ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2 := fun a₁ =>
    Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ =>
      Finset.sum_le_sum (fun _ _ => by split_ifs <;> [exact le_refl _; exact sq_nonneg _])))
  have hsplit_sum : twoRegionCrossCollProb n ψ₁ dom val ψ₂ out₂ ≤
      G_bound + (∑ a₁ : A₁, ∑ x₁ : X₁, ∑ y₁ : Fin n → Bool, ∑ H₁ : X₁ → (Fin n → Bool),
        if badAlg a₁ ∧ (∀ z ∈ dom a₁, H₁ z = val a₁ z) then ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2 else 0) := by
    unfold twoRegionCrossCollProb
    have hpt_a : ∀ a₁ : A₁,
        W_valid a₁ * stdTargetFindProb ((dom a₁).image (val a₁)) (out₂ a₁) (ψ₂ a₁) ≤
        G_bound * (∑ x₁ : X₁, ∑ y₁ : Fin n → Bool, ∑ H₁ : X₁ → (Fin n → Bool), ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2) +
        (∑ x₁ : X₁, ∑ y₁ : Fin n → Bool, ∑ H₁ : X₁ → (Fin n → Bool),
          if badAlg a₁ ∧ (∀ z ∈ dom a₁, H₁ z = val a₁ z) then ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2 else 0) := by
      intro a₁
      by_cases hba : badAlg a₁
      · have h2 : (∑ x₁ : X₁, ∑ y₁ : Fin n → Bool, ∑ H₁ : X₁ → (Fin n → Bool),
            if badAlg a₁ ∧ (∀ z ∈ dom a₁, H₁ z = val a₁ z) then ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2 else 0) = W_valid a₁ := by
          simp only [W_valid, hba, true_and]
        rw [h2]
        have h1 : W_valid a₁ * stdTargetFindProb ((dom a₁).image (val a₁)) (out₂ a₁) (ψ₂ a₁) ≤ W_valid a₁ := by
          calc W_valid a₁ * stdTargetFindProb ((dom a₁).image (val a₁)) (out₂ a₁) (ψ₂ a₁)
              ≤ W_valid a₁ * 1 := mul_le_mul_of_nonneg_left (hP2_le1 a₁) (hW_nn a₁)
            _ = W_valid a₁ := mul_one _
        have hnn_g : 0 ≤ G_bound * (∑ x₁ : X₁, ∑ y₁ : Fin n → Bool, ∑ H₁ : X₁ → (Fin n → Bool), ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2) :=
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
            Finset.sum_nonneg (fun _ _ => sq_nonneg _))))
        linarith
      · have h2 : (∑ x₁ : X₁, ∑ y₁ : Fin n → Bool, ∑ H₁ : X₁ → (Fin n → Bool),
            if badAlg a₁ ∧ (∀ z ∈ dom a₁, H₁ z = val a₁ z) then ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2 else 0) = 0 := by
          simp [hba]
        rw [h2, add_zero]
        calc W_valid a₁ * stdTargetFindProb ((dom a₁).image (val a₁)) (out₂ a₁) (ψ₂ a₁)
            ≤ W_valid a₁ * G_bound := mul_le_mul_of_nonneg_left (hP2_good a₁ hba) (hW_nn a₁)
          _ = G_bound * W_valid a₁ := mul_comm _ _
          _ ≤ G_bound * (∑ x₁ : X₁, ∑ y₁ : Fin n → Bool, ∑ H₁ : X₁ → (Fin n → Bool), ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hW_le_tot a₁) (sq_nonneg _)
    calc ∑ a₁ : A₁, W_valid a₁ * stdTargetFindProb ((dom a₁).image (val a₁)) (out₂ a₁) (ψ₂ a₁)
        ≤ ∑ a₁ : A₁, (G_bound * (∑ x₁ : X₁, ∑ y₁ : Fin n → Bool, ∑ H₁ : X₁ → (Fin n → Bool), ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2) +
            (∑ x₁ : X₁, ∑ y₁ : Fin n → Bool, ∑ H₁ : X₁ → (Fin n → Bool),
              if badAlg a₁ ∧ (∀ z ∈ dom a₁, H₁ z = val a₁ z) then ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2 else 0)) :=
          Finset.sum_le_sum (fun a₁ _ => hpt_a a₁)
      _ = G_bound * (∑ a₁ : A₁, ∑ x₁ : X₁, ∑ y₁ : Fin n → Bool, ∑ H₁ : X₁ → (Fin n → Bool), ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2) +
          (∑ a₁ : A₁, ∑ x₁ : X₁, ∑ y₁ : Fin n → Bool, ∑ H₁ : X₁ → (Fin n → Bool),
            if badAlg a₁ ∧ (∀ z ∈ dom a₁, H₁ z = val a₁ z) then ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2 else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = G_bound + _ := by rw [hnorm1, mul_one]
  -- Bound the bad-genuine-table probability by Theorem 3 + Theorem 2B!
  have hbad_tr := readable_table_truth_to_comp_bound dom val m hdom_le badAlg badComp himp ψ₁ hnorm1
  have hcardY : (Fintype.card (Fin n → Bool) : ℝ) = N := by simp [N]
  rw [hcardY] at hbad_tr
  have hchern := unconditional_std_xor_qrom_opt_hyperplane_chernoff n m K_thresh hu U₁_init hU₁_init U₁ hU₁ v₁ hv₁
  have hbad_sqrt :
      Real.sqrt (∑ a₁ : A₁, ∑ x₁ : X₁, ∑ y₁ : Fin n → Bool, ∑ H₁ : X₁ → (Fin n → Bool),
        if badAlg a₁ ∧ (∀ z ∈ dom a₁, H₁ z = val a₁ z) then ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2 else 0) ≤
      Real.sqrt (2 * ((2 ^ n : Nat) - 1 : ℝ) * (optB u) ^ m / u ^ (4 * K_thresh)) +
        Real.sqrt ((m : ℝ) / N) :=
    le_trans hbad_tr (add_le_add_right (Real.sqrt_le_sqrt hchern) _)
  have hbad_nn : 0 ≤ ∑ a₁ : A₁, ∑ x₁ : X₁, ∑ y₁ : Fin n → Bool, ∑ H₁ : X₁ → (Fin n → Bool),
      if badAlg a₁ ∧ (∀ z ∈ dom a₁, H₁ z = val a₁ z) then ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2 else 0 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))))
  have hbad_sq : (∑ a₁ : A₁, ∑ x₁ : X₁, ∑ y₁ : Fin n → Bool, ∑ H₁ : X₁ → (Fin n → Bool),
      if badAlg a₁ ∧ (∀ z ∈ dom a₁, H₁ z = val a₁ z) then ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2 else 0) ≤
      (Real.sqrt (2 * ((2 ^ n : Nat) - 1 : ℝ) * (optB u) ^ m / u ^ (4 * K_thresh)) +
        Real.sqrt ((m : ℝ) / N)) ^ 2 := by
    rw [← Real.sq_sqrt hbad_nn]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hbad_sqrt 2
  linarith

/-- Exact elementary cubic ceiling: `m * (T - m)^2 ≤ (4 / 27) * T^3` for all `0 ≤ m ≤ T`. -/
theorem cubic_allocation_le_four_twenty_sevenths {m T : ℝ} (hm : 0 ≤ m) (hT : m ≤ T) :
    m * (T - m) ^ 2 ≤ (4 / 27 : ℝ) * T ^ 3 := by
  have hid : (4 / 27 : ℝ) * T ^ 3 - m * (T - m) ^ 2 = (T - 3 * m) ^ 2 * (4 * T - 3 * m) / 27 := by ring
  have h43 : 0 ≤ 4 * T - 3 * m := by linarith
  have hnn : 0 ≤ (T - 3 * m) ^ 2 * (4 * T - 3 * m) / 27 := by
    exact div_nonneg (mul_nonneg (sq_nonneg _) h43) (by norm_num)
  linarith

/-- **EXACT `4/27 < 2/9 < 8/27` PHASE-TRANSITION CONSTANT ORDERING:**
    - Classical frozen-table Regime-2 ceiling: `(4/27) * T^3 / 2^n` (`≈ 0.1481`, exact via BHT 1998)
    - Quantum-prepared frozen-table Regime-2 ceiling: `(2/9) * T^3 / 2^n` (`≈ 0.2222`, strictly 25% below `8/27`!)
    - Regime-1 Subspace-`|W⟩` Super-BHT ceiling & lower bound: `(8/27) * T^3 / 2^n` (`≈ 0.2963`, exact in Round 16!). -/
theorem phase_transition_constants_strict_ordering :
    (4 / 27 : ℝ) < (2 / 9 : ℝ) ∧ (2 / 9 : ℝ) < (8 / 27 : ℝ) ∧
      (3 / 2 : ℝ) * (4 / 27 : ℝ) = (2 / 9 : ℝ) ∧
      (2 / 9 : ℝ) / (8 / 27 : ℝ) = (3 / 4 : ℝ) := by
  norm_num

/-- **CONTINUOUS REGIME-1 → REGIME-2 CLIPPED-SUBSPACE CROSSOVER CURVE (`2 a (1 - a)^2`):**
    For ratio `ρ = T / n > 0`, choosing table fraction `a = min(1/3, 1/ρ)` yields
    `c_clipped(ρ) = 2 * a * (1 - a)^2`:
    - For `0 < ρ ≤ 3` (Regime 1): equals `8/27` identically.
    - For `ρ > 3` (crossover into Regime 2): equals `2 * (1 - 1/ρ)^2 / ρ < 8/27` and decays as `2/ρ → 0`! -/
noncomputable def clippedSubspaceCoeff (ρ : ℝ) : ℝ :=
  let a := min (1 / 3 : ℝ) (1 / ρ)
  2 * a * (1 - a) ^ 2

theorem clippedSubspaceCoeff_regime1 {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 3) :
    clippedSubspaceCoeff ρ = (8 / 27 : ℝ) := by
  unfold clippedSubspaceCoeff
  have hle : (1 / 3 : ℝ) ≤ 1 / ρ := by
    rw [one_div_le_one_div (by norm_num) hρ_pos]; exact hρ_le
  rw [min_eq_left hle]; norm_num

theorem clippedSubspaceCoeff_crossover {ρ : ℝ} (hρ_gt : 3 < ρ) :
    clippedSubspaceCoeff ρ = 2 * (1 - 1 / ρ) ^ 2 / ρ ∧ clippedSubspaceCoeff ρ < (8 / 27 : ℝ) := by
  unfold clippedSubspaceCoeff
  have hρ_pos : 0 < ρ := by linarith
  have hlt : 1 / ρ < (1 / 3 : ℝ) := by
    rw [one_div_lt_one_div hρ_pos (by norm_num)]; exact hρ_gt
  rw [min_eq_right (le_of_lt hlt)]
  constructor
  · ring
  · set a : ℝ := 1 / ρ
    have ha_pos : 0 < a := by positivity
    have ha_lt : a < 1 / 3 := hlt
    have hid : (8 / 27 : ℝ) - 2 * a * (1 - a) ^ 2 = 2 * (1 - 3 * a) ^ 2 * (4 - 3 * a) / 27 := by ring
    have hpos : 0 < 2 * (1 - 3 * a) ^ 2 * (4 - 3 * a) / 27 := by
      have h1 : 0 < (1 - 3 * a) ^ 2 := sq_pos_of_pos (by linarith)
      have h2 : 0 < 4 - 3 * a := by linarith
      positivity
    linarith

private lemma bernoulli_1001_ge_two : (2 : ℝ) ≤ (1001 / 1000 : ℝ) ^ 1000 := by
  have hbern : ∀ j : Nat, 1 + (j : ℝ) * (1 / 1000 : ℝ) ≤ (1001 / 1000 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ i ih =>
      have h1 : (1 + (i : ℝ) * (1 / 1000 : ℝ)) * (1001 / 1000 : ℝ) ≤ (1001 / 1000 : ℝ) ^ (i + 1) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by norm_num)
      have h2 : 1 + ((i + 1 : Nat) : ℝ) * (1 / 1000 : ℝ) ≤
          (1 + (i : ℝ) * (1 / 1000 : ℝ)) * (1001 / 1000 : ℝ) := by
        have hrem : (1 + (i : ℝ) * (1 / 1000 : ℝ)) * (1001 / 1000 : ℝ) -
            (1 + ((i : ℝ) + 1) * (1 / 1000 : ℝ)) = (i : ℝ) / 1000000 := by ring
        have hnn : 0 ≤ (i : ℝ) / 1000000 := div_nonneg (Nat.cast_nonneg i) (by norm_num)
        rw [Nat.cast_add, Nat.cast_one]; linarith only [hrem, hnn]
      exact le_trans h2 h1
  have h2eq : (2 : ℝ) = 1 + ((1000 : Nat) : ℝ) * (1 / 1000 : ℝ) := by norm_num
  rw [h2eq]; exact hbern 1000

private lemma bernoulli_eps_1000_le :
    (1 + ((1001 / 1000 : ℝ) - 1) ^ 3 / 2) ^ 1000 ≤ (1001 / 1000 : ℝ) := by
  set ε : ℝ := ((1001 / 1000 : ℝ) - 1) ^ 3 / 2
  have hε_eq : ε = 1 / 2000000000 := by norm_num [ε]
  have hbern_gen : ∀ r : Nat, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 1 - (r : ℝ) * t ≤ (1 - t) ^ r := by
    intro r t ht0 ht1
    induction r with
    | zero => simp
    | succ j ih =>
      have h1 : (1 - (j : ℝ) * t) * (1 - t) ≤ (1 - t) ^ (j + 1) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith only [ht1])
      have h2 : 1 - ((j + 1 : Nat) : ℝ) * t ≤ (1 - (j : ℝ) * t) * (1 - t) := by
        have hrem : (1 - (j : ℝ) * t) * (1 - t) - (1 - ((j : ℝ) + 1) * t) = (j : ℝ) * t ^ 2 := by ring
        have hnn : 0 ≤ (j : ℝ) * t ^ 2 := mul_nonneg (Nat.cast_nonneg j) (sq_nonneg t)
        rw [Nat.cast_add, Nat.cast_one]; linarith only [hrem, hnn]
      exact le_trans h2 h1
  have hbern := hbern_gen 1000 ε (by rw [hε_eq]; norm_num) (by rw [hε_eq]; norm_num)
  have hprod : ((1 + ε) * (1 - ε)) ^ 1000 ≤ 1 := by
    apply pow_le_one₀ <;> (rw [hε_eq]; norm_num)
  rw [mul_pow] at hprod
  have hlow : (1000 / 1001 : ℝ) ≤ (1 - ε) ^ 1000 := le_trans (by rw [hε_eq]; norm_num) hbern
  have hmul_le : (1 + ε) ^ 1000 * (1000 / 1001 : ℝ) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hlow (by rw [hε_eq]; positivity)) hprod
  linarith only [hmul_le]

/-- Fast pure-real helper avoiding `Nat` reduction of `2^256`:
    for `u = 1001 / 1000`, `2^50 ≤ m ≤ 2^64`, `K = (751 * m) / 1000 + 1`,
    `(Real.sqrt (m / N) + k * Real.sqrt (2 * K / N))^2 + (Real.sqrt (2 * (N - 1) * (optB u)^m / u^(4*K)) + Real.sqrt (m / N))^2 ≤ (223 / 1000) * (T^3 / N)`. -/
private lemma concrete_256bit_macro_arith (m : Nat) (hm_lo : 2 ^ 50 ≤ m) (hm_hi : m ≤ 2 ^ 64) :
    let T : ℝ := (2 : ℝ) ^ (64 : Nat)
    let N : ℝ := (2 : ℝ) ^ (256 : Nat)
    let k : Nat := 2 ^ 64 - m
    let u : ℝ := 1001 / 1000
    let K_thresh : Nat := (751 * m) / 1000 + 1
    (Real.sqrt ((m : ℝ) / N) + (k : ℝ) * Real.sqrt ((2 * (K_thresh : ℝ)) / N)) ^ 2 +
      (Real.sqrt (2 * (N - 1) * (optB u) ^ m / u ^ (4 * K_thresh)) +
        Real.sqrt ((m : ℝ) / N)) ^ 2 ≤
      (223 / 1000 : ℝ) * (T ^ 3 / N) := by
  dsimp only
  set T : ℝ := (2 : ℝ) ^ (64 : Nat)
  set N : ℝ := (2 : ℝ) ^ (256 : Nat)
  set k : Nat := 2 ^ 64 - m
  set u : ℝ := 1001 / 1000
  set K_thresh : Nat := (751 * m) / 1000 + 1
  have hu : (1 : ℝ) ≤ u := by norm_num [u]
  have hN_pos : 0 < N := by positivity
  have hm_r : (m : ℝ) ≤ T := by
    have h := (Nat.cast_le (α := ℝ)).mpr hm_hi
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have hk_r : (k : ℝ) = T - (m : ℝ) := by
    simp only [k]; rw [Nat.cast_sub hm_hi, Nat.cast_pow, Nat.cast_ofNat]
  -- Bound 1: `2 * K_thresh ≤ (1503 / 1000) * m`!
  have hK_hi : 2 * (K_thresh : ℝ) ≤ (1503 / 1000 : ℝ) * (m : ℝ) := by
    have h2000 : 2000 ≤ m := le_trans (le_trans (by norm_num : 2000 ≤ 2 ^ 11) (Nat.pow_le_pow_right (by omega) (by omega))) hm_lo
    have hnat : 1000 * (2 * K_thresh) ≤ 1503 * m := by simp only [K_thresh]; omega
    have hreal : (1000 : ℝ) * (2 * (K_thresh : ℝ)) ≤ 1503 * (m : ℝ) := by exact_mod_cast hnat
    linarith only [hreal]
  -- Bound 2: Good-table term `≤ (2228 / 10000) * (T^3 / N)`!
  have hG_le : (Real.sqrt ((m : ℝ) / N) + (k : ℝ) * Real.sqrt ((2 * (K_thresh : ℝ)) / N)) ^ 2 ≤
      (2228 / 10000 : ℝ) * (T ^ 3 / N) := by
    have hcubic := cubic_allocation_le_four_twenty_sevenths (Nat.cast_nonneg m) hm_r
    have hcs_eps : ∀ x y : ℝ, (x + y) ^ 2 ≤ (10001 / 10000 : ℝ) * y ^ 2 + 10001 * x ^ 2 := fun x y => by
      have h : (10001 / 10000 : ℝ) * y ^ 2 + 10001 * x ^ 2 - (x + y) ^ 2 = (100 * x - y / 100) ^ 2 := by ring
      have hsq : 0 ≤ (100 * x - y / 100) ^ 2 := sq_nonneg _
      linarith only [h, hsq]
    have h1 := hcs_eps (Real.sqrt ((m : ℝ) / N)) ((k : ℝ) * Real.sqrt ((2 * (K_thresh : ℝ)) / N))
    rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos)),
        Real.sq_sqrt (div_nonneg (by positivity) (le_of_lt hN_pos))] at h1
    have h2 : (10001 / 10000 : ℝ) * ((k : ℝ) ^ 2 * (2 * (K_thresh : ℝ) / N)) ≤
        (10001 / 10000 : ℝ) * (1503 / 1000 : ℝ) * (4 / 27 : ℝ) * (T ^ 3 / N) := by
      have hmk : (k : ℝ) ^ 2 * (2 * (K_thresh : ℝ)) ≤ (1503 / 1000 : ℝ) * ((4 / 27 : ℝ) * T ^ 3) := by
        calc (k : ℝ) ^ 2 * (2 * (K_thresh : ℝ))
            ≤ (k : ℝ) ^ 2 * ((1503 / 1000 : ℝ) * (m : ℝ)) := mul_le_mul_of_nonneg_left hK_hi (sq_nonneg _)
          _ = (1503 / 1000 : ℝ) * ((m : ℝ) * (T - (m : ℝ)) ^ 2) := by rw [hk_r]; ring
          _ ≤ (1503 / 1000 : ℝ) * ((4 / 27 : ℝ) * T ^ 3) := mul_le_mul_of_nonneg_left hcubic (by norm_num)
      have hdiv := div_le_div_of_nonneg_right hmk (le_of_lt hN_pos)
      calc (10001 / 10000 : ℝ) * ((k : ℝ) ^ 2 * (2 * (K_thresh : ℝ) / N))
          = (10001 / 10000 : ℝ) * (((k : ℝ) ^ 2 * (2 * (K_thresh : ℝ))) / N) := by ring
        _ ≤ (10001 / 10000 : ℝ) * (((1503 / 1000 : ℝ) * ((4 / 27 : ℝ) * T ^ 3)) / N) :=
            mul_le_mul_of_nonneg_left hdiv (by norm_num)
        _ = (10001 / 10000 : ℝ) * (1503 / 1000 : ℝ) * (4 / 27 : ℝ) * (T ^ 3 / N) := by ring
    have h3 : 10001 * ((m : ℝ) / N) ≤ (1 / 10000 : ℝ) * (T ^ 3 / N) := by
      have hT3 : T ^ 3 = (2 : ℝ) ^ (128 : Nat) * T := by
        have he : 64 * 3 = 128 + 64 := rfl
        simp only [T]; rw [← pow_mul, he, pow_add]
      have h128 : (10001 : ℝ) * 10000 ≤ (2 : ℝ) ^ (128 : Nat) :=
        le_trans (by norm_num : (10001 : ℝ) * 10000 ≤ (2 : ℝ) ^ (27 : Nat))
          (pow_le_pow_right₀ (by norm_num) (by omega))
      have hT_nn : 0 ≤ T := by positivity
      have hmT : 10001 * (m : ℝ) ≤ (1 / 10000 : ℝ) * T ^ 3 := by
        rw [hT3]
        have hstep1 : 10001 * (m : ℝ) ≤ 10001 * T := by linarith only [hm_r]
        have hstep2 : 10001 * T ≤ (1 / 10000 : ℝ) * ((2 : ℝ) ^ (128 : Nat) * T) := by
          have : (10001 : ℝ) ≤ (1 / 10000 : ℝ) * (2 : ℝ) ^ (128 : Nat) := by linarith only [h128]
          calc (10001 : ℝ) * T ≤ ((1 / 10000 : ℝ) * (2 : ℝ) ^ (128 : Nat)) * T :=
                mul_le_mul_of_nonneg_right this hT_nn
            _ = (1 / 10000 : ℝ) * ((2 : ℝ) ^ (128 : Nat) * T) := by ring
        exact le_trans hstep1 hstep2
      calc 10001 * ((m : ℝ) / N) = (10001 * (m : ℝ)) / N := by ring
        _ ≤ ((1 / 10000 : ℝ) * T ^ 3) / N := div_le_div_of_nonneg_right hmT (le_of_lt hN_pos)
        _ = (1 / 10000 : ℝ) * (T ^ 3 / N) := by ring
    have hcoeff : (10001 / 10000 : ℝ) * (1503 / 1000 : ℝ) * (4 / 27 : ℝ) + (1 / 10000 : ℝ) ≤ (2228 / 10000 : ℝ) := by
      norm_num
    have hT3N_nn : 0 ≤ T ^ 3 / N := by positivity
    have hcombG : ((10001 / 10000 : ℝ) * (1503 / 1000 : ℝ) * (4 / 27 : ℝ)) * (T ^ 3 / N) +
        (1 / 10000 : ℝ) * (T ^ 3 / N) ≤ (2228 / 10000 : ℝ) * (T ^ 3 / N) := by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right hcoeff hT3N_nn
    linarith only [h1, h2, h3, hcombG]
  -- Bound 3: Chernoff tail `2 * (N - 1) * (optB u)^m / u^(4 * K_thresh) ≤ 1 / N`!
  have hchern_le : 2 * (N - 1) * (optB u) ^ m / u ^ (4 * K_thresh) ≤ 1 / N := by
    have hb_le := optB_le_cube_mul hu
    have hb_pos : 0 < optB u := by have := optB_bounds hu; linarith only [this.1, this.2.1]
    have hblock : (optB u) ^ 1000 ≤ u ^ 3001 := by
      have h3000 : 3 * 1000 = 3000 := rfl
      have h3001 : 3000 + 1 = 3001 := rfl
      calc (optB u) ^ 1000
          ≤ (u ^ 3 * (1 + (u - 1) ^ 3 / 2)) ^ 1000 := pow_le_pow_left₀ (le_of_lt hb_pos) hb_le 1000
        _ = u ^ 3000 * (1 + (u - 1) ^ 3 / 2) ^ 1000 := by rw [mul_pow, ← pow_mul, h3000]
        _ ≤ u ^ 3000 * u := mul_le_mul_of_nonneg_left bernoulli_eps_1000_le (by positivity)
        _ = u ^ 3001 := by rw [← pow_succ, h3001]
    set q : Nat := m / 1000
    set r : Nat := m % 1000
    have hmr : 1000 * q + r = m := Nat.div_add_mod m 1000
    have hr_lt : r < 1000 := Nat.mod_lt m (by norm_num)
    have hq_big : 1000000 ≤ q := by
      have h1e9 : 1000 * 1000000 ≤ m :=
        le_trans (le_trans (by norm_num : 1000 * 1000000 ≤ 2 ^ 30) (Nat.pow_le_pow_right (by omega) (by omega))) hm_lo
      omega
    have hK_q : 3004 * q ≤ 4 * K_thresh := by
      have h1 : 751 * q ≤ (751 * m) / 1000 :=
        (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
      simp only [K_thresh]; omega
    have hpow_m : (optB u) ^ m ≤ u ^ (3001 * q + 4000) := by
      rw [← hmr, pow_add, pow_mul]
      have hr_le : (optB u) ^ r ≤ u ^ 4000 := by
        have hb_u4 : optB u ≤ u ^ 4 := (optB_bounds hu).2.2
        calc (optB u) ^ r ≤ (u ^ 4) ^ r := pow_le_pow_left₀ (le_of_lt hb_pos) hb_u4 r
          _ = u ^ (4 * r) := by rw [← pow_mul]
          _ ≤ u ^ 4000 := pow_le_pow_right₀ hu (by omega)
      calc ((optB u) ^ 1000) ^ q * (optB u) ^ r
          ≤ (u ^ 3001) ^ q * u ^ 4000 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hblock q) hr_le (by positivity) (by positivity)
        _ = u ^ (3001 * q + 4000) := by rw [← pow_mul, ← pow_add]
    have hratio : (optB u) ^ m / u ^ (4 * K_thresh) ≤ 1 / u ^ 2996000 := by
      have hden_ge : u ^ (3004 * q) ≤ u ^ (4 * K_thresh) := pow_le_pow_right₀ hu hK_q
      have hq_ge : 3001 * q + 4000 + 2996000 ≤ 3004 * q := by omega
      have hnum_mul : (optB u) ^ m * u ^ 2996000 ≤ u ^ (4 * K_thresh) := by
        calc (optB u) ^ m * u ^ 2996000
            ≤ u ^ (3001 * q + 4000) * u ^ 2996000 := mul_le_mul_of_nonneg_right hpow_m (by positivity)
          _ = u ^ (3001 * q + 4000 + 2996000) := by rw [← pow_add]
          _ ≤ u ^ (3004 * q) := pow_le_pow_right₀ hu hq_ge
          _ ≤ u ^ (4 * K_thresh) := hden_ge
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact hnum_mul
    have hu_huge : (2 : ℝ) ^ (513 : Nat) ≤ u ^ 2996000 := by
      have h2996 : 1000 * 2996 = 2996000 := rfl
      calc (2 : ℝ) ^ (513 : Nat)
          ≤ (2 : ℝ) ^ (2996 : Nat) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (u ^ 1000) ^ 2996 := pow_le_pow_left₀ (by norm_num) bernoulli_1001_ge_two 2996
        _ = u ^ 2996000 := by rw [← pow_mul, h2996]
    have h2N : 2 * (N - 1) * N ≤ (2 : ℝ) ^ (513 : Nat) := by
      have h512 : (256 : Nat) + 256 = 512 := rfl
      have h513n : (512 : Nat) + 1 = 513 := rfl
      have h513 : (2 : ℝ) ^ (513 : Nat) = 2 * N * N := by
        simp only [N]; rw [mul_assoc, ← pow_add, h512, ← pow_succ', h513n]
      have hsub : 2 * (N - 1) * N = 2 * N * N - 2 * N := by ring
      rw [h513, hsub]; linarith only [hN_pos]
    have h2N_nn : 0 ≤ 2 * (N - 1) := by
      have h1 : (1 : ℝ) ≤ N := one_le_pow₀ (by norm_num)
      linarith only [h1]
    calc 2 * (N - 1) * (optB u) ^ m / u ^ (4 * K_thresh)
        = (2 * (N - 1)) * ((optB u) ^ m / u ^ (4 * K_thresh)) := by ring
      _ ≤ (2 * (N - 1)) * (1 / u ^ 2996000) := mul_le_mul_of_nonneg_left hratio h2N_nn
      _ ≤ 1 / N := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) hN_pos, one_mul]
          exact le_trans h2N hu_huge
  -- Bound 4: Bad-table term `≤ (2 / 10000) * (T^3 / N)`!
  have hBad_le :
      (Real.sqrt (2 * (N - 1) * (optB u) ^ m / u ^ (4 * K_thresh)) + Real.sqrt ((m : ℝ) / N)) ^ 2 ≤
      (2 / 10000 : ℝ) * (T ^ 3 / N) := by
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
      have h1m : 1 ≤ m := le_trans (Nat.one_le_pow 50 2 (by omega)) hm_lo
      exact_mod_cast h1m
    have h1 : Real.sqrt (2 * (N - 1) * (optB u) ^ m / u ^ (4 * K_thresh)) ≤ Real.sqrt ((m : ℝ) / N) :=
      Real.sqrt_le_sqrt (le_trans hchern_le (div_le_div_of_nonneg_right hm_ge1 (le_of_lt hN_pos)))
    have h2 : (Real.sqrt (2 * (N - 1) * (optB u) ^ m / u ^ (4 * K_thresh)) + Real.sqrt ((m : ℝ) / N)) ^ 2 ≤
        4 * ((m : ℝ) / N) := by
      have hsum : Real.sqrt (2 * (N - 1) * (optB u) ^ m / u ^ (4 * K_thresh)) + Real.sqrt ((m : ℝ) / N) ≤
          2 * Real.sqrt ((m : ℝ) / N) := by linarith only [h1]
      have hsq := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsum 2
      rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos))] at hsq
      have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [h22] at hsq; exact hsq
    have h3 : 4 * (m : ℝ) ≤ (2 / 10000 : ℝ) * T ^ 3 := by
      have hT3 : T ^ 3 = (2 : ℝ) ^ (128 : Nat) * T := by
        have he : 64 * 3 = 128 + 64 := rfl
        simp only [T]; rw [← pow_mul, he, pow_add]
      have h128 : (4 : ℝ) * 5000 ≤ (2 : ℝ) ^ (128 : Nat) :=
        le_trans (by norm_num : (4 : ℝ) * 5000 ≤ (2 : ℝ) ^ (15 : Nat))
          (pow_le_pow_right₀ (by norm_num) (by omega))
      have hT_nn : 0 ≤ T := by positivity
      rw [hT3]
      have hstep1 : 4 * (m : ℝ) ≤ 4 * T := by linarith only [hm_r]
      have hstep2 : 4 * T ≤ (2 / 10000 : ℝ) * ((2 : ℝ) ^ (128 : Nat) * T) := by
        have : (4 : ℝ) ≤ (2 / 10000 : ℝ) * (2 : ℝ) ^ (128 : Nat) := by linarith only [h128]
        calc (4 : ℝ) * T ≤ ((2 / 10000 : ℝ) * (2 : ℝ) ^ (128 : Nat)) * T :=
              mul_le_mul_of_nonneg_right this hT_nn
          _ = (2 / 10000 : ℝ) * ((2 : ℝ) ^ (128 : Nat) * T) := by ring
      exact le_trans hstep1 hstep2
    calc (Real.sqrt (2 * (N - 1) * (optB u) ^ m / u ^ (4 * K_thresh)) + Real.sqrt ((m : ℝ) / N)) ^ 2
        ≤ 4 * ((m : ℝ) / N) := h2
      _ = (4 * (m : ℝ)) / N := by ring
      _ ≤ ((2 / 10000 : ℝ) * T ^ 3) / N := div_le_div_of_nonneg_right h3 (le_of_lt hN_pos)
      _ = (2 / 10000 : ℝ) * (T ^ 3 / N) := by ring
  have hcomb : (2228 / 10000 : ℝ) * (T ^ 3 / N) + (2 / 10000 : ℝ) * (T ^ 3 / N) =
      (223 / 1000 : ℝ) * (T ^ 3 / N) := by ring
  linarith only [hG_le, hBad_le, hcomb]

/-- **CERTIFIED CRYPTOGRAPHIC REGIME-2 `2/9 < 8/27` SEPARATION AT `n = 256, T = 2^64`:**
    For EVERY `m ≤ T = 2^64` and `k = T - m` (total `T = m + k = 2^64` queries at `n = 256`),
    for ANY quantum-prepared frozen-table collision algorithm (`m` quantum queries on `X₁` producing
    at most `m` genuine records, followed by `k` quantum queries on disjoint `X₂`),
      `twoRegionCrossCollProb ≤ (223 / 1000) * T^3 / 2^256`
    which is **strictly below** Regime 1's `(8 / 27) * T^3 / 2^256 ≈ 0.2963 * T^3 / 2^256` by **> 24.7%**! -/
theorem concrete_256bit_regime2_quantum_frozen_table_below_8_27
    (m : Nat) (hm : m ≤ 2 ^ 64)
    (U₁_init : Matrix (AlgIdx A₁ X₁ (Fin 256 → Bool)) (AlgIdx A₁ X₁ (Fin 256 → Bool)) ℂ) (hU₁_init : U₁_initᴴ * U₁_init = 1)
    (U₁ : Nat → Matrix (AlgIdx A₁ X₁ (Fin 256 → Bool)) (AlgIdx A₁ X₁ (Fin 256 → Bool)) ℂ) (hU₁ : ∀ t, (U₁ t)ᴴ * U₁ t = 1)
    (v₁ : AlgIdx A₁ X₁ (Fin 256 → Bool) → ℂ) (hv₁ : ∑ p : AlgIdx A₁ X₁ (Fin 256 → Bool), ‖v₁ p‖ ^ 2 = 1)
    (dom : A₁ → Finset X₁) (val : A₁ → X₁ → (Fin 256 → Bool)) (hdom_le : ∀ a₁, (dom a₁).card ≤ m)
    (U₂_init : A₁ → Matrix (AlgIdx A₂ X₂ (Fin 256 → Bool)) (AlgIdx A₂ X₂ (Fin 256 → Bool)) ℂ) (hU₂_init : ∀ a₁, (U₂_init a₁)ᴴ * U₂_init a₁ = 1)
    (U₂ : A₁ → Nat → Matrix (AlgIdx A₂ X₂ (Fin 256 → Bool)) (AlgIdx A₂ X₂ (Fin 256 → Bool)) ℂ) (hU₂ : ∀ a₁ t, (U₂ a₁ t)ᴴ * U₂ a₁ t = 1)
    (v₂ : A₁ → AlgIdx A₂ X₂ (Fin 256 → Bool) → ℂ) (hv₂ : ∀ a₁, ∑ p : AlgIdx A₂ X₂ (Fin 256 → Bool), ‖v₂ a₁ p‖ ^ 2 = 1)
    (out₂ : A₁ → A₂ → X₂) :
    let T : Nat := 2 ^ 64
    let k : Nat := T - m
    let ψ₁ := execStdBitstringXorQROM 256 U₁ (applyAlgUnitary U₁_init (uniformInitState v₁)) m
    let ψ₂ : A₁ → GlobalState A₂ X₂ (Fin 256 → Bool) := fun a₁ =>
      execStdBitstringXorQROM 256 (U₂ a₁) (applyAlgUnitary (U₂_init a₁) (uniformInitState (v₂ a₁))) k
    twoRegionCrossCollProb 256 ψ₁ dom val ψ₂ out₂ ≤
      (223 / 1000 : ℝ) * ((T : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ)) := by
  dsimp only
  have hT_cast : ((2 ^ 64 : Nat) : ℝ) = (2 : ℝ) ^ (64 : Nat) := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have hN_cast : ((2 ^ 256 : Nat) : ℝ) = (2 : ℝ) ^ (256 : Nat) := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [hT_cast, hN_cast]
  set N : ℝ := (2 : ℝ) ^ (256 : Nat)
  have hN_pos : 0 < N := by positivity
  by_cases hm_small : m < 2 ^ 50
  · set ψ₁ := execStdBitstringXorQROM 256 U₁ (applyAlgUnitary U₁_init (uniformInitState v₁)) m
    set k : Nat := 2 ^ 64 - m
    set ψ₂ : A₁ → GlobalState A₂ X₂ (Fin 256 → Bool) := fun a₁ =>
      execStdBitstringXorQROM 256 (U₂ a₁) (applyAlgUnitary (U₂_init a₁) (uniformInitState (v₂ a₁))) k
    have hnorm1 := execStdBitstringXorQROM_norm_sq 256 U₁_init hU₁_init U₁ hU₁ v₁ hv₁ m
    have hP2_all : ∀ a₁ : A₁,
        stdTargetFindProb ((dom a₁).image (val a₁)) (out₂ a₁) (ψ₂ a₁) ≤
          (Real.sqrt ((m : ℝ) / N) + (k : ℝ) * Real.sqrt ((2 * (m : ℝ)) / N)) ^ 2 := by
      intro a₁
      set A := (dom a₁).image (val a₁)
      have hcard_le : (A.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans Finset.card_image_le (hdom_le a₁)
      have hB : ∀ γ : Fin 256 → Bool, γ ≠ (fun _ => false) →
          (A.card : ℝ) + |targetFourierSum 256 A γ| ≤ 2 * (m : ℝ) := by
        intro γ _
        have hS_le : |targetFourierSum 256 A γ| ≤ (A.card : ℝ) := by
          unfold targetFourierSum
          calc |∑ h ∈ A, bitstringXorChar 256 γ h|
              ≤ ∑ h ∈ A, |bitstringXorChar 256 γ h| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ _h ∈ A, (1 : ℝ) := by
                apply Finset.sum_congr rfl; intro h _
                rcases sq_eq_one_iff.mp (bitstringXorChar_sq 256 γ h) with h1 | h1 <;> simp [h1]
            _ = (A.card : ℝ) := by simp
        linarith
      have hthm := unconditional_std_xor_qrom_target_search_hyperplane 256 k A (2 * (m : ℝ)) (by positivity) hB
        (U₂_init a₁) (hU₂_init a₁) (U₂ a₁) (hU₂ a₁) (v₂ a₁) (hv₂ a₁) (out₂ a₁)
      rw [hN_cast] at hthm
      have hsq : (Real.sqrt ((A.card : ℝ) / N) + (k : ℝ) * Real.sqrt ((2 * (m : ℝ)) / N)) ^ 2 ≤
          (Real.sqrt ((m : ℝ) / N) + (k : ℝ) * Real.sqrt ((2 * (m : ℝ)) / N)) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        linarith [Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hcard_le (le_of_lt hN_pos))]
      exact le_trans hthm hsq
    have htot : twoRegionCrossCollProb 256 ψ₁ dom val ψ₂ out₂ ≤
        (Real.sqrt ((m : ℝ) / N) + (k : ℝ) * Real.sqrt ((2 * (m : ℝ)) / N)) ^ 2 := by
      unfold twoRegionCrossCollProb
      set G := (Real.sqrt ((m : ℝ) / N) + (k : ℝ) * Real.sqrt ((2 * (m : ℝ)) / N)) ^ 2
      calc ∑ a₁ : A₁, (∑ x₁ : X₁, ∑ y₁ : Fin 256 → Bool, ∑ H₁ : X₁ → (Fin 256 → Bool),
              if (∀ z ∈ dom a₁, H₁ z = val a₁ z) then ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2 else 0) *
              stdTargetFindProb ((dom a₁).image (val a₁)) (out₂ a₁) (ψ₂ a₁)
          ≤ ∑ a₁ : A₁, (∑ x₁ : X₁, ∑ y₁ : Fin 256 → Bool, ∑ H₁ : X₁ → (Fin 256 → Bool),
              ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2) * G := by
            apply Finset.sum_le_sum; intro a₁ _
            have hW_le : (∑ x₁ : X₁, ∑ y₁ : Fin 256 → Bool, ∑ H₁ : X₁ → (Fin 256 → Bool),
                if (∀ z ∈ dom a₁, H₁ z = val a₁ z) then ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2 else 0) ≤
                ∑ x₁ : X₁, ∑ y₁ : Fin 256 → Bool, ∑ H₁ : X₁ → (Fin 256 → Bool), ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2 :=
              Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ =>
                Finset.sum_le_sum (fun _ _ => by split_ifs <;> [exact le_refl _; exact sq_nonneg _])))
            exact mul_le_mul hW_le (hP2_all a₁)
              (by unfold stdTargetFindProb; exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
                Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact sq_nonneg _; exact le_refl 0])))))
              (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))))
        _ = (∑ a₁ : A₁, ∑ x₁ : X₁, ∑ y₁ : Fin 256 → Bool, ∑ H₁ : X₁ → (Fin 256 → Bool),
              ‖ψ₁ ⟨a₁, x₁, y₁, H₁⟩‖ ^ 2) * G := by rw [← Finset.sum_mul]
        _ = G := by rw [hnorm1, one_mul]
    have hsq_bound : (Real.sqrt ((m : ℝ) / N) + (k : ℝ) * Real.sqrt ((2 * (m : ℝ)) / N)) ^ 2 ≤
        (2 * (m : ℝ) + 4 * (m : ℝ) * (k : ℝ) ^ 2) / N := by
      have hab : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y => by nlinarith [sq_nonneg (x - y)]
      have h1 := hab (Real.sqrt ((m : ℝ) / N)) ((k : ℝ) * Real.sqrt ((2 * (m : ℝ)) / N))
      rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos)),
          Real.sq_sqrt (div_nonneg (by positivity) (le_of_lt hN_pos))] at h1
      linarith
    have hnum : 2 * (m : ℝ) + 4 * (m : ℝ) * (k : ℝ) ^ 2 ≤ (223 / 1000 : ℝ) * ((2 : ℝ) ^ (64 : Nat)) ^ 3 := by
      have hm_r : (m : ℝ) ≤ (2 : ℝ) ^ (50 : Nat) := by
        have h := (Nat.cast_le (α := ℝ)).mpr (le_of_lt hm_small)
        rwa [Nat.cast_pow, Nat.cast_ofNat] at h
      have hk_r : (k : ℝ) ≤ (2 : ℝ) ^ (64 : Nat) := by
        have h := (Nat.cast_le (α := ℝ)).mpr (Nat.sub_le (2 ^ 64) m)
        rwa [Nat.cast_pow, Nat.cast_ofNat] at h
      have h1 : 2 * (m : ℝ) + 4 * (m : ℝ) * (k : ℝ) ^ 2 ≤
          2 * (2 : ℝ) ^ (50 : Nat) + 4 * ((2 : ℝ) ^ (50 : Nat) * ((2 : ℝ) ^ (64 : Nat)) ^ 2) := by
        nlinarith [sq_nonneg (k : ℝ), pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 50,
          pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 64]
      have hp1 : (2 : ℝ) ^ (50 : Nat) ≤ (2 : ℝ) ^ (178 : Nat) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hp2 : ((2 : ℝ) ^ (64 : Nat)) ^ 2 = (2 : ℝ) ^ (128 : Nat) := by rw [← pow_mul]
      have hp3 : (2 : ℝ) ^ (50 : Nat) * (2 : ℝ) ^ (128 : Nat) = (2 : ℝ) ^ (178 : Nat) := by rw [← pow_add]
      have hp4 : ((2 : ℝ) ^ (64 : Nat)) ^ 3 = (2 : ℝ) ^ (14 : Nat) * (2 : ℝ) ^ (178 : Nat) := by
        rw [← pow_mul, ← pow_add]
      have h2 : 2 * (2 : ℝ) ^ (50 : Nat) + 4 * ((2 : ℝ) ^ (50 : Nat) * ((2 : ℝ) ^ (64 : Nat)) ^ 2) ≤
          (223 / 1000 : ℝ) * ((2 : ℝ) ^ (64 : Nat)) ^ 3 := by
        rw [hp2, hp3, hp4]
        have hsmall : (6 : ℝ) ≤ (223 / 1000 : ℝ) * (2 : ℝ) ^ (14 : Nat) := by norm_num
        have hpos178 : (0 : ℝ) ≤ (2 : ℝ) ^ (178 : Nat) := by positivity
        nlinarith
      linarith
    calc twoRegionCrossCollProb 256 ψ₁ dom val ψ₂ out₂
        ≤ (2 * (m : ℝ) + 4 * (m : ℝ) * (k : ℝ) ^ 2) / N := le_trans htot hsq_bound
      _ ≤ ((223 / 1000 : ℝ) * ((2 : ℝ) ^ (64 : Nat)) ^ 3) / N := div_le_div_of_nonneg_right hnum (le_of_lt hN_pos)
      _ = (223 / 1000 : ℝ) * (((2 : ℝ) ^ (64 : Nat)) ^ 3 / N) := by ring
  · push_neg at hm_small
    have hmain := quantum_prepared_frozen_table_two_ninths_bound 256 m (2 ^ 64 - m) ((751 * m) / 1000 + 1)
      (by norm_num : (1 : ℝ) ≤ 1001 / 1000)
      U₁_init hU₁_init U₁ hU₁ v₁ hv₁ dom val hdom_le U₂_init hU₂_init U₂ hU₂ v₂ hv₂ out₂
    rw [hN_cast] at hmain
    exact le_trans hmain (concrete_256bit_macro_arith m hm_small hm)

end TwoRegionPhaseTransition

end QROMExactConstants.Regime2UncomputationBarrierAndTwoNinths
