/-
SubspaceSuperBHTEightTwentySevenths.lean
Round 16 Query-Complexity Result — Subspace-`|W⟩` Super-BHT on Ideal Random Oracles
`H : Fin (2^n) → {0,1}^n` in the Regime-1 Limit `n ≥ subspaceThreshold T := T/3 + 4·⌊log₂ T⌋ + 16`
(`2^{⌊T/3⌋} ≪ 2^n`), Achieving `(8/27 - 1/T) · T^3 / 2^n` for Every `T ≥ 8` (Even and Odd).

Scope & Honest Caveats:
- **Query complexity only:** All unitaries `supAlgUnitary` are arbitrary H-independent unitary matrices
  counted purely by oracle query count `T = r + k + 1`; circuit/gate complexity of preparing `|W⟩`,
  reflecting about `spanW`, and checking `hasTabColl` is NOT formalized.
- **Asymptotic leading constant vs finite-`T` gap:** As `T → ∞` in Regime 1 (`2^{⌊T/3⌋} ≪ 2^n`), the
  leading constant approaches `8/27 ≈ 0.2963` — exactly `2×` standard 2-query-per-Grover-step BHT's
  asymptotic `4/27 ≈ 0.1481` — narrowing the **asymptotic leading-constant** bracket against Round 15's
  universal `7/20 = 0.350` upper bound to `[8/27, 7/20]` (`1.18×`). At finite `T`, the upper bound
  carries the Zhandry readout term `+√(12/2^n)`, so exact finite-`T` ratios are wider (`T = 8`: ~3.2×;
  `T = 12`: `[0.22, 0.456]` ≈ 2.1×; `T = 100`: ~1.24×).
- **Regime 1 (`2^{⌊T/3⌋} ≪ 2^n`) vs Regime 2 (`T ≫ n`):** The condition `n ≥ subspaceThreshold T`
  implies `2^n ≥ 3600 · T^4 · 2^{⌊T/3⌋}` (so `P_succ ≪ 1`; e.g., at `n = 256` this covers `8 ≤ T ≤ 614`,
  with `T = 100` yielding `≥ 285/1000 · 100^3 / 2^256 ≈ 2^{-238}`). In the cryptanalytic constant-
  probability regime `T ≫ n` (e.g., `T = 2^{64}` at `n = 256`), `spanW` saturates to `{0,1}^n` and
  this construction yields no advantage over BHT; Round 15's V3 (`CryptoHashV3DominanceAndSandwich`,
  finite-`T` constant `0.159` at `T = 12` / asymptotic `~0.1604`) remains the applicable lower bound there.

Proved exclusively in pure standard axioms (`[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, zero `Lean.ofReduceBool`, zero `native_decide`).

Mathematical Architecture:
  1. **Part 1 — `𝔽₂`-Linear Span Subgroup `spanW`:**
     For any Phase-1 table `tab : Fin r → (Fin n → Bool)`, define the `𝔽₂`-linear span subgroup
     `spanW tab := Finset.univ.image (xorSum tab) ⊆ (Fin n → Bool)`. Proves:
     - `zeroY n ∈ spanW tab`, `∀ i, tab i ∈ spanW tab`, subgroup closure under `xorVec`,
     - `1 ≤ (spanW tab).card ≤ 2^r` (regardless of linear dependence of `tab` entries!),
     - Exact coset partition counts `|(spanW tab) ⊕ h| = d_W` and `|Y \ (W ∪ (W ⊕ h))| = 2^n - 2 d_W`
       for every `h ∉ spanW tab`.
  2. **Part 2 — Exact 5-State Finite-`p` Dynamics & Period-2 Ideal Approximation:**
     Models the `Obas5 p` oracle step as the exact rank-1 reflection `v ↦ v - 2 ⟨u5Vec p, v⟩ u5Vec p`
     and `U5step k s` as the Phase-2 unitary on `(gN0, gNp, gS0, gSp1, gSp2)`. Proves:
     - Exact norm preservation of `Obas5 p` and `U5step k s`,
     - Exact 1-step residual bound `‖U5step k s (Obas5 p (vid5 p k s)) - vid5 p k (s + 1)‖₂ ≤ 6 (s + 1) p`
       for ALL `0 < p ≤ 1/16`, `k ≥ 2`, `s < k`,
     - Cumulative `L²` bound `‖psi5 p k t - vid5 p k t‖₂ ≤ 3 t (t + 1) p`,
     - Active non-uniform amplitude bound `√(c_s² + d_s²) ≤ 2 (s + 1) √p`,
     - Final target-sector lower bound `√(2 p) · k - 4 k (k + 1) p ≤ orig0 p (psi5 p k k)`.
  3. **Part 3 — Concrete H-Independent Query-Model Unitary Sequence on Literal `X = Fin (2^n)`:**
     Defines `SupAnc r n`, `supInitVec r n`, `supAlgUnitary r k hrN`, and `supOut hrN` with
     `∀ t, (U t)ᴴ * U t = 1` and `∑ ‖v₀‖² = 1`:
     - Phase 1 (`r` queries): deterministic table load `H(0), …, H(r - 1)`, collision-freeze flag
       (`done := ¬ Injective tab`), and single-Householder state prep `|u_rem⟩ ⊗ (|W⟩ + |+_W⟩)/√2`.
     - Phase 2 (`k` queries): Step 2a `I_X ⊗ (2 P_{W, +_W} - I_Y)` on ALL of `X_rem` (gives EXACT `= 0`
       global error on `|N₀⟩, |N₊⟩, |S₊₂⟩`) + Step 2b 2×2 `ortho2DMat` on `span(|u_rem, W⟩, |u_rem, +_W⟩)`.
     - Phase 3 (`1` query): literal XOR readout of `H(x)` for collision verification (`T = r + k + 1`).
  4. **Part 4 — Exact `tab`-Conditioned Global 5-Vector Bridge & Master Lower Bound:**
     Decomposes `H : Fin (2^n) → {0,1}^n` into `(tab, H_rem)`. Colliding `tab` wins with probability `1`.
     For every collision-free `tab` (with ANY `1 ≤ d_W ≤ 2^r`), `stdBitstringXorOracle` and Step 2a
     act with EXACT `= 0` error on all 5 global basis vectors, while Step 2b has exact pairwise-independence
     `L²` error `≤ (2 / √(2^n - r)) √(c² + d²)`. The `d_W` factor cancels identically via
     `√(r / d_W) · √(2 d_W / 2^n) · k = √(2 r / 2^n) · k`.
  5. **Part 5 — Headline Regime-1 Theorems & Asymptotic `[8/27, 7/20]` Sandwich:**
     - `unconditional_crypto_hash_8_27_all_T`: every `T ≥ 8` (even & odd) and every
       `n ≥ subspaceThreshold T := T / 3 + 4 * Nat.log 2 T + 16` (`2^{⌊T/3⌋} ≪ 2^n`):
       `≥ (8 / 27 - 1 / T) · T^3 / 2^n > (4 / 27) · T^3 / 2^n`.
     - `unconditional_crypto_hash_T8_super_bht` (`T = 8, n ≥ 25`: `≥ 19/100 · 8^3 / 2^n`),
     - `unconditional_crypto_hash_T12_super_bht` (`T = 12, n ≥ 28`: `≥ 22/100 · 12^3 / 2^n`),
     - `unconditional_crypto_hash_T100_sha256_super_bht` (`T = 100, n ≥ 68`, explicitly instantiated at
       ideal 256-bit random oracle `n = 256`: `≥ 285/1000 · 100^3 / 2^256 ≈ 2^{-238}`),
     - `unconditional_crypto_hash_collapsed_sandwich_8_27_to_7_20`: unified literal `X = Fin (2^n)`
       sandwich pairing our Regime-1 `(8/27 - 1/T)` lower bound with Round 15's universal `7/20`
       upper bound (`(√((7/20) T^3 / 2^n) + √(12 / 2^n))²`).
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import QROMExactConstants.V3CircuitUnitary
import QROMExactConstants.ExactSevenTwentiethsCurveBound

namespace QROMExactConstants.SubspaceSuperBHTEightTwentySevenths

open Matrix BigOperators Real Complex
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.StandardOracleCollisionFinding
  QROMExactConstants.ExactSevenTwentiethsCurveBound
  QROMExactConstants.V3CircuitUnitary

/-! ### Part 1: Bitwise XOR and `𝔽₂`-Linear Span Subgroup `spanW` -/

/-- Bitwise XOR on `n`-bit strings `Fin n → Bool`. -/
def xorVec {n : Nat} (a b : Fin n → Bool) : Fin n → Bool :=
  fun k => xor (a k) (b k)

lemma xorVec_comm {n : Nat} (a b : Fin n → Bool) : xorVec a b = xorVec b a := by
  funext k; unfold xorVec; exact Bool.xor_comm (a k) (b k)

lemma xorVec_assoc {n : Nat} (a b c : Fin n → Bool) :
    xorVec (xorVec a b) c = xorVec a (xorVec b c) := by
  funext k; unfold xorVec; exact Bool.xor_assoc (a k) (b k) (c k)

lemma xorVec_self {n : Nat} (a : Fin n → Bool) : xorVec a a = zeroY n := by
  funext k; unfold xorVec zeroY; exact Bool.xor_self (a k)

lemma xorVec_zero_left {n : Nat} (a : Fin n → Bool) : xorVec (zeroY n) a = a := by
  funext k; unfold xorVec zeroY; exact Bool.false_xor (a k)

lemma xorVec_zero_right {n : Nat} (a : Fin n → Bool) : xorVec a (zeroY n) = a := by
  funext k; unfold xorVec zeroY; exact Bool.xor_false (a k)

lemma xorVec_cancel_right {n : Nat} (a b : Fin n → Bool) :
    xorVec (xorVec a b) b = a := by
  rw [xorVec_assoc, xorVec_self, xorVec_zero_right]

lemma xorVec_cancel_left {n : Nat} (a b : Fin n → Bool) :
    xorVec a (xorVec a b) = b := by
  rw [← xorVec_assoc, xorVec_self, xorVec_zero_left]

/-- `𝔽₂`-linear combination of table entries `tab : Fin r → (Fin n → Bool)` selected by `c : Fin r → Bool`,
    computed coordinatewise as the parity of `{i : Fin r | c i && tab i k}`. -/
def xorSum {r n : Nat} (tab : Fin r → (Fin n → Bool)) (c : Fin r → Bool) : Fin n → Bool :=
  fun k => decide (((Finset.univ.filter (fun i : Fin r => c i && tab i k)).card) % 2 = 1)

lemma xorSum_zero {r n : Nat} (tab : Fin r → (Fin n → Bool)) :
    xorSum tab (fun _ => false) = zeroY n := by
  funext k; unfold xorSum zeroY
  have hf : Finset.univ.filter (fun i : Fin r => false && tab i k) = ∅ := by ext i; simp
  rw [hf]; simp

lemma xorSum_single {r n : Nat} (tab : Fin r → (Fin n → Bool)) (i₀ : Fin r) :
    xorSum tab (fun i => decide (i = i₀)) = tab i₀ := by
  funext k; unfold xorSum
  by_cases h : tab i₀ k = true
  · have hf : Finset.univ.filter (fun i : Fin r => decide (i = i₀) && tab i k) = {i₀} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hi : i = i₀
      · subst hi; simp [h]
      · simp [hi]
    rw [hf, h]; simp
  · have hf0 : tab i₀ k = false := by cases ht : tab i₀ k <;> simp_all
    have hf : Finset.univ.filter (fun i : Fin r => decide (i = i₀) && tab i k) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
      by_cases hi : i = i₀
      · subst hi; simp [hf0]
      · simp [hi]
    rw [hf, hf0]; simp

lemma xorSum_xor {r n : Nat} (tab : Fin r → (Fin n → Bool)) (c₁ c₂ : Fin r → Bool) :
    xorSum tab (fun i => xor (c₁ i) (c₂ i)) = xorVec (xorSum tab c₁) (xorSum tab c₂) := by
  funext k; unfold xorSum xorVec
  set S1 := Finset.univ.filter (fun i : Fin r => c₁ i && tab i k)
  set S2 := Finset.univ.filter (fun i : Fin r => c₂ i && tab i k)
  set S12 := Finset.univ.filter (fun i : Fin r => xor (c₁ i) (c₂ i) && tab i k)
  have hS12 : S12 = (S1 \ S2) ∪ (S2 \ S1) := by
    ext i
    simp only [S12, S1, S2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    cases c₁ i <;> cases c₂ i <;> cases tab i k <;> decide
  have hdisj : Disjoint (S1 \ S2) (S2 \ S1) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hc12 : S12.card = (S1 \ S2).card + (S2 \ S1).card := by
    rw [hS12, Finset.card_union_of_disjoint hdisj]
  have hc1 : (S1 \ S2).card + (S1 ∩ S2).card = S1.card := Finset.card_sdiff_add_card_inter S1 S2
  have hc2 : (S2 \ S1).card + (S2 ∩ S1).card = S2.card := Finset.card_sdiff_add_card_inter S2 S1
  have hinter : (S2 ∩ S1).card = (S1 ∩ S2).card := by rw [Finset.inter_comm]
  have h1 : S1.card % 2 = 0 ∨ S1.card % 2 = 1 := Nat.mod_two_eq_zero_or_one S1.card
  have h2 : S2.card % 2 = 0 ∨ S2.card % 2 = 1 := Nat.mod_two_eq_zero_or_one S2.card
  change decide (S12.card % 2 = 1) = xor (decide (S1.card % 2 = 1)) (decide (S2.card % 2 = 1))
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have : S12.card % 2 = 0 := by omega
    simp [this, h1, h2]
  · have : S12.card % 2 = 1 := by omega
    simp [this, h1, h2]
  · have : S12.card % 2 = 1 := by omega
    simp [this, h1, h2]
  · have : S12.card % 2 = 0 := by omega
    simp [this, h1, h2]

/-- The `𝔽₂`-linear span subgroup `W = span_{𝔽₂}(tab 0, …, tab (r-1)) ⊆ (Fin n → Bool)`. -/
def spanW {r n : Nat} (tab : Fin r → (Fin n → Bool)) : Finset (Fin n → Bool) :=
  (Finset.univ : Finset (Fin r → Bool)).image (xorSum tab)

lemma zeroY_mem_spanW {r n : Nat} (tab : Fin r → (Fin n → Bool)) : zeroY n ∈ spanW tab := by
  unfold spanW; rw [Finset.mem_image]
  exact ⟨fun _ => false, Finset.mem_univ _, xorSum_zero tab⟩

lemma tab_mem_spanW {r n : Nat} (tab : Fin r → (Fin n → Bool)) (i : Fin r) : tab i ∈ spanW tab := by
  unfold spanW; rw [Finset.mem_image]
  exact ⟨fun j => decide (j = i), Finset.mem_univ _, xorSum_single tab i⟩

lemma xorVec_mem_spanW {r n : Nat} (tab : Fin r → (Fin n → Bool))
    {u v : Fin n → Bool} (hu : u ∈ spanW tab) (hv : v ∈ spanW tab) :
    xorVec u v ∈ spanW tab := by
  unfold spanW at hu hv ⊢
  rw [Finset.mem_image] at hu hv ⊢
  rcases hu with ⟨c₁, _, rfl⟩
  rcases hv with ⟨c₂, _, rfl⟩
  exact ⟨fun i => xor (c₁ i) (c₂ i), Finset.mem_univ _, xorSum_xor tab c₁ c₂⟩

lemma xorVec_mem_spanW_iff {r n : Nat} (tab : Fin r → (Fin n → Bool))
    {h : Fin n → Bool} (hh : h ∈ spanW tab) (y : Fin n → Bool) :
    xorVec y h ∈ spanW tab ↔ y ∈ spanW tab := by
  constructor
  · intro hyh
    have h1 := xorVec_mem_spanW tab hyh hh
    rwa [xorVec_cancel_right] at h1
  · intro hy
    exact xorVec_mem_spanW tab hy hh

lemma not_mem_spanW_disjoint_coset {r n : Nat} (tab : Fin r → (Fin n → Bool))
    {h : Fin n → Bool} (hh : h ∉ spanW tab) {y : Fin n → Bool} (hy : y ∈ spanW tab) :
    xorVec y h ∉ spanW tab := by
  intro hyh
  have h1 := xorVec_mem_spanW tab hy hyh
  rw [xorVec_cancel_left] at h1
  exact hh h1

lemma card_spanW_pos {r n : Nat} (tab : Fin r → (Fin n → Bool)) : 0 < (spanW tab).card :=
  Finset.card_pos.mpr ⟨zeroY n, zeroY_mem_spanW tab⟩

lemma card_spanW_le {r n : Nat} (tab : Fin r → (Fin n → Bool)) : (spanW tab).card ≤ 2 ^ r := by
  unfold spanW
  calc ((Finset.univ : Finset (Fin r → Bool)).image (xorSum tab)).card
      ≤ (Finset.univ : Finset (Fin r → Bool)).card := Finset.card_image_le
    _ = 2 ^ r := by simp

lemma card_spanW_le_two_pow {r n : Nat} (tab : Fin r → (Fin n → Bool)) : (spanW tab).card ≤ 2 ^ n := by
  calc (spanW tab).card ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ _
    _ = 2 ^ n := by simp

lemma card_compl_spanW {r n : Nat} (tab : Fin r → (Fin n → Bool)) :
    (Finset.univ.filter (fun y : Fin n → Bool => y ∉ spanW tab)).card = 2 ^ n - (spanW tab).card := by
  have hdisj : Disjoint (Finset.univ.filter (fun y : Fin n → Bool => y ∈ spanW tab))
      (Finset.univ.filter (fun y : Fin n → Bool => y ∉ spanW tab)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : Finset.univ.filter (fun y : Fin n → Bool => y ∈ spanW tab) ∪
      Finset.univ.filter (fun y : Fin n → Bool => y ∉ spanW tab) = Finset.univ := by
    ext y; simp [em]
  have h1 : (Finset.univ.filter (fun y : Fin n → Bool => y ∈ spanW tab)).card = (spanW tab).card := by
    have : Finset.univ.filter (fun y : Fin n → Bool => y ∈ spanW tab) = spanW tab := by ext y; simp
    rw [this]
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, h1, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
  omega

lemma card_coset_spanW {r n : Nat} (tab : Fin r → (Fin n → Bool)) (h : Fin n → Bool) :
    (Finset.univ.filter (fun y : Fin n → Bool => xorVec y h ∈ spanW tab)).card = (spanW tab).card := by
  have heq : Finset.univ.filter (fun y : Fin n → Bool => xorVec y h ∈ spanW tab) =
      (spanW tab).image (fun w => xorVec w h) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hy; exact ⟨xorVec y h, hy, xorVec_cancel_right y h⟩
    · rintro ⟨w, hw, rfl⟩; rwa [xorVec_cancel_right]
  rw [heq, Finset.card_image_of_injective]
  intro w₁ w₂ hw
  have := congrArg (fun z => xorVec z h) hw
  simpa only [xorVec_cancel_right] using this

lemma card_rest_spanW {r n : Nat} (tab : Fin r → (Fin n → Bool)) {h : Fin n → Bool}
    (hh : h ∉ spanW tab) :
    (Finset.univ.filter (fun y : Fin n → Bool => y ∉ spanW tab ∧ xorVec y h ∉ spanW tab)).card =
      2 ^ n - 2 * (spanW tab).card := by
  set S_W := Finset.univ.filter (fun y : Fin n → Bool => y ∈ spanW tab)
  set S_h := Finset.univ.filter (fun y : Fin n → Bool => xorVec y h ∈ spanW tab)
  set S_r := Finset.univ.filter (fun y : Fin n → Bool => y ∉ spanW tab ∧ xorVec y h ∉ spanW tab)
  have hd1 : Disjoint S_W S_h := Finset.disjoint_filter.mpr (fun y _ hy hyh =>
    not_mem_spanW_disjoint_coset tab hh hy hyh)
  have hd2 : Disjoint (S_W ∪ S_h) S_r := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    simp only [S_W, S_h, S_r, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
    rcases hy1 with hyW | hyh
    · exact hy2.1 hyW
    · exact hy2.2 hyh
  have hunion : (S_W ∪ S_h) ∪ S_r = Finset.univ := by
    ext y
    simp only [S_W, S_h, S_r, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h1 : y ∈ spanW tab
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : xorVec y h ∈ spanW tab
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨h1, h2⟩
  have hcW : S_W.card = (spanW tab).card := by
    have : S_W = spanW tab := by ext y; simp [S_W]
    rw [this]
  have hch : S_h.card = (spanW tab).card := card_coset_spanW tab h
  have htot := Finset.card_union_of_disjoint hd2
  rw [hunion, Finset.card_union_of_disjoint hd1, hcW, hch,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
  omega

lemma image_tab_subset_spanW {r n : Nat} (tab : Fin r → (Fin n → Bool)) :
    (Finset.univ : Finset (Fin r)).image tab ⊆ spanW tab := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
  exact tab_mem_spanW tab i

lemma card_image_tab_eq {r n : Nat} {tab : Fin r → (Fin n → Bool)}
    (hinj : Function.Injective tab) :
    ((Finset.univ : Finset (Fin r)).image tab).card = r := by
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

lemma card_spanW_ge_r {r n : Nat} {tab : Fin r → (Fin n → Bool)}
    (hinj : Function.Injective tab) :
    r ≤ (spanW tab).card :=
  calc r = ((Finset.univ : Finset (Fin r)).image tab).card := (card_image_tab_eq hinj).symm
    _ ≤ (spanW tab).card := Finset.card_le_card (image_tab_subset_spanW tab)

/-! ### Part 2: Exact 5-State Finite-`p` Dynamics & Period-2 Ideal Approximation -/

/-- The unit reflection vector `u(p) = (1/√2) (√(1-p), -√p, -√p, p/√(1-p), -√((1-2p)/(1-p)))`
    such that `Obas5 p v = v - 2 ⟨u(p), v⟩ u(p)` is the exact rotated oracle operator! -/
noncomputable def u5Vec (p : ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => (1 / Real.sqrt 2) * Real.sqrt (1 - p)
  | ⟨1, _⟩ => -(1 / Real.sqrt 2) * Real.sqrt p
  | ⟨2, _⟩ => -(1 / Real.sqrt 2) * Real.sqrt p
  | ⟨3, _⟩ => (1 / Real.sqrt 2) * (p / Real.sqrt (1 - p))
  | ⟨4, _⟩ => -(1 / Real.sqrt 2) * Real.sqrt ((1 - 2 * p) / (1 - p))

lemma u5Vec_norm_sq {p : ℝ} (hp0 : 0 ≤ p) (hp2 : 2 * p ≤ 1) :
    ∑ i : Fin 5, u5Vec p i ^ 2 = 1 := by
  have h1mp_pos : 0 < 1 - p := by linarith
  have h1m2p_nn : 0 ≤ 1 - 2 * p := by linarith
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
  have hsq : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt (le_of_lt h1mp_pos)
  have hrq : Real.sqrt ((1 - 2 * p) / (1 - p)) ^ 2 = (1 - 2 * p) / (1 - p) :=
    Real.sq_sqrt (div_nonneg h1m2p_nn (le_of_lt h1mp_pos))
  rw [Fin.sum_univ_five]
  dsimp only [u5Vec]
  have h0 : ((1 / Real.sqrt 2) * Real.sqrt (1 - p)) ^ 2 = (1 - p) / 2 := by
    rw [mul_pow, div_pow, one_pow, hs2, hsq]; ring
  have h1 : (-(1 / Real.sqrt 2) * Real.sqrt p) ^ 2 = p / 2 := by
    rw [mul_pow, neg_sq, div_pow, one_pow, hs2, hsp]; ring
  have h3 : ((1 / Real.sqrt 2) * (p / Real.sqrt (1 - p))) ^ 2 = p ^ 2 / (2 * (1 - p)) := by
    rw [mul_pow, div_pow, div_pow, one_pow, hs2, hsq]; field_simp [ne_of_gt h1mp_pos]
  have h4 : (-(1 / Real.sqrt 2) * Real.sqrt ((1 - 2 * p) / (1 - p))) ^ 2 = (1 - 2 * p) / (2 * (1 - p)) := by
    rw [mul_pow, neg_sq, div_pow, one_pow, hs2, hrq]; field_simp [ne_of_gt h1mp_pos]
  rw [h0, h1, h3, h4]
  field_simp [ne_of_gt h1mp_pos]; ring

/-- Exact 5-state rotated oracle step `Obas5 p v = v - 2 ⟨u5Vec p, v⟩ u5Vec p`. -/
noncomputable def Obas5 (p : ℝ) (v : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let α := 2 * ∑ i : Fin 5, u5Vec p i * v i
  fun i => v i - α * u5Vec p i

lemma Obas5_sub (p : ℝ) (v w : Fin 5 → ℝ) (i : Fin 5) :
    Obas5 p v i - Obas5 p w i = Obas5 p (fun j => v j - w j) i := by
  unfold Obas5
  have hsum : ∑ j : Fin 5, u5Vec p j * (v j - w j) =
      (∑ j : Fin 5, u5Vec p j * v j) - (∑ j : Fin 5, u5Vec p j * w j) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
  rw [hsum]; ring

lemma Obas5_norm_sq {p : ℝ} (hp0 : 0 ≤ p) (hp2 : 2 * p ≤ 1) (v : Fin 5 → ℝ) :
    ∑ i : Fin 5, Obas5 p v i ^ 2 = ∑ i : Fin 5, v i ^ 2 := by
  unfold Obas5
  set dot := ∑ i : Fin 5, u5Vec p i * v i
  have hpt : ∀ i : Fin 5, (v i - 2 * dot * u5Vec p i) ^ 2 =
      v i ^ 2 - 4 * dot * (u5Vec p i * v i) + 4 * dot ^ 2 * u5Vec p i ^ 2 := fun i => by ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [u5Vec_norm_sq hp0 hp2]; ring

/-- Exact 5-state Phase-2 algorithm unitary `U5step k s` (`0 ≤ s < k`). -/
def U5step (k s : Nat) (v : Fin 5 → ℝ) : Fin 5 → ℝ :=
  if s = 0 then
    fun i => match i with
      | 0 => v 1
      | 1 => v 0
      | 2 => v 2
      | 3 => v 3
      | 4 => -v 4
  else if s + 1 < k then
    fun i => match i with
      | 0 => -v 0
      | 1 => -v 1
      | 2 => v 2
      | 3 => v 3
      | 4 => -v 4
  else
    fun i => match i with
      | 0 => -v 0
      | 1 => v 1
      | 2 => v 2
      | 3 => v 3
      | 4 => v 4

lemma U5step_sub (k s : Nat) (v w : Fin 5 → ℝ) (i : Fin 5) :
    U5step k s v i - U5step k s w i = U5step k s (fun j => v j - w j) i := by
  unfold U5step
  split_ifs <;> fin_cases i <;> dsimp only <;> ring

lemma U5step_norm_sq (k s : Nat) (v : Fin 5 → ℝ) :
    ∑ i : Fin 5, U5step k s v i ^ 2 = ∑ i : Fin 5, v i ^ 2 := by
  unfold U5step
  split_ifs <;> (rw [Fin.sum_univ_five, Fin.sum_univ_five]; dsimp only; ring)

/-- Initial 5-state vector `(1/√2, 1/√2, 0, 0, 0)` representing `|u_rem⟩ ⊗ (|W⟩ + |+_W⟩)/√2`. -/
noncomputable def init5 : Fin 5 → ℝ
  | ⟨0, _⟩ => 1 / Real.sqrt 2
  | ⟨1, _⟩ => 1 / Real.sqrt 2
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 0

/-- Exact 5-state evolution after `t` Phase-2 queries (`0 ≤ t ≤ k`). -/
noncomputable def psi5 (p : ℝ) (k : Nat) : Nat → (Fin 5 → ℝ)
  | 0 => init5
  | t + 1 => U5step k t (Obas5 p (psi5 p k t))

/-- Period-2 ideal 5-state sequence `vid5 p k t` (`s₂ = 1/√2`, `s = √(p/2)`). -/
noncomputable def vid5 (p : ℝ) (k t : Nat) : Fin 5 → ℝ :=
  let s2 := 1 / Real.sqrt 2
  let s := Real.sqrt p / Real.sqrt 2
  if t = 0 then init5
  else if t < k then
    if t % 2 = 1 then
      fun i => match i with
        | ⟨0, _⟩ => s2 + s
        | ⟨1, _⟩ => s
        | ⟨2, _⟩ => (2 * (t : ℝ) - 1) * s
        | ⟨3, _⟩ => 0
        | ⟨4, _⟩ => -s2 + s
    else
      fun i => match i with
        | ⟨0, _⟩ => s2 - s
        | ⟨1, _⟩ => -3 * s
        | ⟨2, _⟩ => (2 * (t : ℝ) - 1) * s
        | ⟨3, _⟩ => 0
        | ⟨4, _⟩ => -s2 - s
  else
    if t % 2 = 1 then
      fun i => match i with
        | ⟨0, _⟩ => s2 + s
        | ⟨1, _⟩ => -s
        | ⟨2, _⟩ => (2 * (t : ℝ) - 1) * s
        | ⟨3, _⟩ => 0
        | ⟨4, _⟩ => s2 - s
    else
      fun i => match i with
        | ⟨0, _⟩ => s2 - s
        | ⟨1, _⟩ => 3 * s
        | ⟨2, _⟩ => (2 * (t : ℝ) - 1) * s
        | ⟨3, _⟩ => 0
        | ⟨4, _⟩ => s2 + s

/-- Target `|G₀⟩` (`H(x) ∈ W, y ∈ W`) amplitude `orig0 p v = √p · v₀ + √(1 - p) · v₂`. -/
noncomputable def orig0 (p : ℝ) (v : Fin 5 → ℝ) : ℝ :=
  Real.sqrt p * v 0 + Real.sqrt (1 - p) * v 2

private lemma sqrt_aux_bounds {p : ℝ} (hp0 : 0 < p) (hp16 : p ≤ 1 / 16) :
    (0 < Real.sqrt p ∧ Real.sqrt p ≤ 1 / 4) ∧
    (1 - p ≤ Real.sqrt (1 - p) ∧ Real.sqrt (1 - p) ≤ 1 ∧ 3 / 4 ≤ Real.sqrt (1 - p)) ∧
    (1 - 2 * p ≤ Real.sqrt ((1 - 2 * p) / (1 - p)) ∧ Real.sqrt ((1 - 2 * p) / (1 - p)) ≤ 1) ∧
    (0 < 1 / Real.sqrt 2 ∧ (1 / Real.sqrt 2) ^ 2 = 1 / 2 ∧ 1 / Real.sqrt 2 ≤ 1) := by
  have h1mp_pos : 0 < 1 - p := by linarith
  have hsp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hsp_le : Real.sqrt p ≤ 1 / 4 := by
    calc Real.sqrt p ≤ Real.sqrt ((1 / 4 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num; linarith)
      _ = 1 / 4 := Real.sqrt_sq (by norm_num)
  have hsq_le1 : Real.sqrt (1 - p) ≤ 1 := by
    calc Real.sqrt (1 - p) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hsq_ge : 1 - p ≤ Real.sqrt (1 - p) := by
    calc 1 - p = Real.sqrt ((1 - p) ^ 2) := (Real.sqrt_sq (le_of_lt h1mp_pos)).symm
      _ ≤ Real.sqrt (1 - p) := Real.sqrt_le_sqrt (by nlinarith)
  have hsq_34 : 3 / 4 ≤ Real.sqrt (1 - p) := by linarith
  have hrq_le1 : Real.sqrt ((1 - 2 * p) / (1 - p)) ≤ 1 := by
    have hdiv : (1 - 2 * p) / (1 - p) ≤ 1 := by
      rw [div_le_one h1mp_pos]; linarith
    calc Real.sqrt ((1 - 2 * p) / (1 - p)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hdiv
      _ = 1 := Real.sqrt_one
  have hrq_ge : 1 - 2 * p ≤ Real.sqrt ((1 - 2 * p) / (1 - p)) := by
    have hdiv : (1 - 2 * p) ^ 2 ≤ (1 - 2 * p) / (1 - p) := by
      rw [le_div_iff₀ h1mp_pos]
      nlinarith
    calc 1 - 2 * p = Real.sqrt ((1 - 2 * p) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt ((1 - 2 * p) / (1 - p)) := Real.sqrt_le_sqrt hdiv
  have hs2_pos : 0 < 1 / Real.sqrt 2 := by positivity
  have hs2_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hs2_le1 : 1 / Real.sqrt 2 ≤ 1 := by
    have : 1 ≤ Real.sqrt 2 := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    exact div_le_one_of_le₀ this (Real.sqrt_nonneg 2)
  exact ⟨⟨hsp_pos, hsp_le⟩, ⟨hsq_ge, hsq_le1, hsq_34⟩, ⟨hrq_ge, hrq_le1⟩, ⟨hs2_pos, hs2_sq, hs2_le1⟩⟩

private lemma half_mul_sq_le {s2 x B c k : ℝ} (hs2 : s2 ^ 2 = 1 / 2)
    (h1 : -(c * B) ≤ x) (h2 : x ≤ c * B) (hck : c ^ 2 / 2 ≤ k) :
    (s2 * x) ^ 2 ≤ k * B ^ 2 := by
  have hsq : x ^ 2 ≤ (c * B) ^ 2 := by nlinarith only [h1, h2]
  rw [mul_pow, hs2]
  have hpow : (c * B) ^ 2 = c ^ 2 * B ^ 2 := mul_pow c B 2
  have hmul : (1 / 2 : ℝ) * x ^ 2 ≤ (c ^ 2 / 2) * B ^ 2 := by linarith only [hsq, hpow]
  have h2' : (c ^ 2 / 2) * B ^ 2 ≤ k * B ^ 2 := mul_le_mul_of_nonneg_right hck (sq_nonneg B)
  linarith only [hmul, h2']

private lemma Obas5_eq_of_alpha (p : ℝ) (v : Fin 5 → ℝ) (α : ℝ)
    (hα : 2 * (u5Vec p 0 * v 0 + u5Vec p 1 * v 1 + u5Vec p 2 * v 2 + u5Vec p 3 * v 3 + u5Vec p 4 * v 4) = α)
    (i : Fin 5) : Obas5 p v i = v i - α * u5Vec p i := by
  unfold Obas5; rw [Fin.sum_univ_five, hα]

private lemma vid5_step_zero_sq {p : ℝ} (hp0 : 0 < p) (hp16 : p ≤ 1 / 16)
    {k : Nat} (hk : 2 ≤ k) :
    ∑ i : Fin 5, (U5step k 0 (Obas5 p (vid5 p k 0)) i - vid5 p k 1 i) ^ 2 ≤
      (6 * (((0 : Nat) : ℝ) + 1) * p) ^ 2 := by
  rcases sqrt_aux_bounds hp0 hp16 with
    ⟨⟨hsp_pos, hsp_le⟩, ⟨hsq_ge, hsq_le1, hsq_34⟩, ⟨hrq_ge, hrq_le1⟩, ⟨hs2_pos, hs2_sq, hs2_le1⟩⟩
  set s2 := 1 / Real.sqrt 2
  set sp := Real.sqrt p
  set sq := Real.sqrt (1 - p)
  set rq := Real.sqrt ((1 - 2 * p) / (1 - p))
  have hsp_sq : sp ^ 2 = p := Real.sq_sqrt (le_of_lt hp0)
  have hsq_sq : sq ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  have hsq_pos : 0 < sq := by linarith
  have hp_div_sq : p / sq ≤ 4 / 3 * p := by
    rw [div_le_iff₀ hsq_pos]; nlinarith only [hp0, hsq_34]
  have hp_div_sq_nn : 0 ≤ p / sq := div_nonneg (le_of_lt hp0) (le_of_lt hsq_pos)
  have h1lt : 1 < k := by omega
  have hdiv_eq : sp / Real.sqrt 2 = sp * s2 := by dsimp only [s2]; ring
  set α := sq - sp
  have hα_eq : 2 * (u5Vec p 0 * vid5 p k 0 0 + u5Vec p 1 * vid5 p k 0 1 + u5Vec p 2 * vid5 p k 0 2 +
      u5Vec p 3 * vid5 p k 0 3 + u5Vec p 4 * vid5 p k 0 4) = α := by
    simp only [vid5, init5, u5Vec, ↓reduceIte]
    have h2s2 : 2 * (s2 * s2) = 1 := by nlinarith only [hs2_sq]
    change 2 * (s2 * sq * s2 + -s2 * sp * s2 + -s2 * sp * 0 + s2 * (p / sq) * 0 + -s2 * rq * 0) = sq - sp
    linear_combination (sq - sp) * h2s2
  have hob : ∀ i : Fin 5, Obas5 p (vid5 p k 0) i = vid5 p k 0 i - α * u5Vec p i :=
    Obas5_eq_of_alpha p (vid5 p k 0) α hα_eq
  rw [Fin.sum_univ_five]
  unfold U5step
  simp only [↓reduceIte, hob]
  simp only [vid5, init5, u5Vec, ↓reduceIte, h1lt, show (1 : Nat) ≠ 0 by omega, show (1 : Nat) % 2 = 1 by omega]
  have hα_pos : 0 ≤ α := by dsimp only [α]; linarith only [hsq_34, hsp_le]
  have hα_le1 : α ≤ 1 := by dsimp only [α]; linarith only [hsq_le1, hsp_pos]
  change (s2 - α * (-s2 * sp) - (s2 + sp / Real.sqrt 2)) ^ 2 +
         (s2 - α * (s2 * sq) - sp / Real.sqrt 2) ^ 2 +
         (0 - α * (-s2 * sp) - (2 * ((1 : Nat) : ℝ) - 1) * (sp / Real.sqrt 2)) ^ 2 +
         (0 - α * (s2 * (p / sq)) - 0) ^ 2 +
         (-(0 - α * (-s2 * rq)) - (-s2 + sp / Real.sqrt 2)) ^ 2 ≤ _
  rw [hdiv_eq]
  have hr0 : s2 - α * (-s2 * sp) - (s2 + sp * s2) = s2 * (sp * (sq - 1) - p) := by
    dsimp only [α]; linear_combination -s2 * hsp_sq
  have hr1 : s2 - α * (s2 * sq) - sp * s2 = s2 * (p + sp * (sq - 1)) := by
    dsimp only [α]; linear_combination -s2 * hsq_sq
  have hr2 : 0 - α * (-s2 * sp) - (2 * ((1 : Nat) : ℝ) - 1) * (sp * s2) = s2 * (sp * (sq - 1) - p) := by
    dsimp only [α]; push_cast; linear_combination -s2 * hsp_sq
  have hr3 : 0 - α * (s2 * (p / sq)) - 0 = -(α * s2 * (p / sq)) := by ring
  have hr4 : -(0 - α * (-s2 * rq)) - (-s2 + sp * s2) = s2 * ((1 - sq * rq) + sp * (rq - 1)) := by
    dsimp only [α]; ring
  rw [hr0, hr1, hr2, hr3, hr4]
  have hb0 : (s2 * (sp * (sq - 1) - p)) ^ 2 ≤ 2 * p ^ 2 := by
    have h1 : -2 * p ≤ sp * (sq - 1) - p ∧ sp * (sq - 1) - p ≤ 2 * p :=
      ⟨by nlinarith only [hp0, hsp_pos, hsp_le, hsq_ge, hsq_le1],
       by nlinarith only [hp0, hsp_pos, hsp_le, hsq_ge, hsq_le1]⟩
    rw [mul_pow, hs2_sq]; nlinarith only [h1.1, h1.2]
  have hb1 : (s2 * (p + sp * (sq - 1))) ^ 2 ≤ 2 * p ^ 2 := by
    have h1 : -2 * p ≤ p + sp * (sq - 1) ∧ p + sp * (sq - 1) ≤ 2 * p :=
      ⟨by nlinarith only [hp0, hsp_pos, hsp_le, hsq_ge, hsq_le1],
       by nlinarith only [hp0, hsp_pos, hsp_le, hsq_ge, hsq_le1]⟩
    rw [mul_pow, hs2_sq]; nlinarith only [h1.1, h1.2]
  have hb3 : (-(α * s2 * (p / sq))) ^ 2 ≤ 2 * p ^ 2 := by
    have h1 : 0 ≤ α * (p / sq) ∧ α * (p / sq) ≤ 2 * p :=
      ⟨mul_nonneg hα_pos hp_div_sq_nn, by
        calc α * (p / sq) ≤ 1 * (4 / 3 * p) := mul_le_mul hα_le1 hp_div_sq hp_div_sq_nn zero_le_one
          _ ≤ 2 * p := by linarith only [hp0]⟩
    have hrew : (-(α * s2 * (p / sq))) ^ 2 = s2 ^ 2 * (α * (p / sq)) ^ 2 := by ring
    rw [hrew, hs2_sq]; nlinarith only [h1.1, h1.2]
  have hb4 : (s2 * ((1 - sq * rq) + sp * (rq - 1))) ^ 2 ≤ 8 * p ^ 2 := by
    have hsr : 1 - 3 * p ≤ sq * rq ∧ sq * rq ≤ 1 :=
      ⟨by nlinarith only [hp0, hp16, hsq_ge, hrq_ge], by nlinarith only [hsq_34, hsq_le1, hrq_le1, hrq_ge, hp16]⟩
    have h1 : -4 * p ≤ (1 - sq * rq) + sp * (rq - 1) ∧ (1 - sq * rq) + sp * (rq - 1) ≤ 4 * p :=
      ⟨by nlinarith only [hp0, hsp_pos, hsp_le, hrq_ge, hrq_le1, hsr.1, hsr.2],
       by nlinarith only [hp0, hsp_pos, hsp_le, hrq_ge, hrq_le1, hsr.1, hsr.2]⟩
    rw [mul_pow, hs2_sq]; nlinarith only [h1.1, h1.2]
  push_cast
  nlinarith only [hb0, hb1, hb3, hb4, hp0]

private lemma vid5_mid_eq_last_sq (p : ℝ) {k s : Nat} (hs1 : 1 ≤ s) (w : Fin 5 → ℝ) :
    let s2 := 1 / Real.sqrt 2
    let st := Real.sqrt p * s2
    ∑ i : Fin 5, (U5step k s w i - vid5 p k (s + 1) i) ^ 2 =
      if (s + 1) % 2 = 1 then
        (-w 0 - (s2 + st)) ^ 2 + (-w 1 - st) ^ 2 +
        (w 2 - (2 * ((s + 1 : Nat) : ℝ) - 1) * st) ^ 2 +
        (w 3 - 0) ^ 2 + (-w 4 - (-s2 + st)) ^ 2
      else
        (-w 0 - (s2 - st)) ^ 2 + (-w 1 - -3 * st) ^ 2 +
        (w 2 - (2 * ((s + 1 : Nat) : ℝ) - 1) * st) ^ 2 +
        (w 3 - 0) ^ 2 + (-w 4 - (-s2 - st)) ^ 2 := by
  dsimp only
  have hsn0 : s ≠ 0 := by omega
  have hs1n0 : s + 1 ≠ 0 := by omega
  have hdiv : Real.sqrt p / Real.sqrt 2 = Real.sqrt p * (1 / Real.sqrt 2) := by ring
  rw [Fin.sum_univ_five]
  unfold U5step vid5
  by_cases hlt : s + 1 < k <;> by_cases hpar : (s + 1) % 2 = 1 <;>
    simp only [hsn0, hs1n0, hlt, hpar, ↓reduceIte, hdiv] <;> ring

private lemma vid5_step_odd_sq {p : ℝ} (hp0 : 0 < p) (hp16 : p ≤ 1 / 16)
    {k s : Nat} (hs : s < k) (hs1 : 1 ≤ s) (hspar : s % 2 = 1) :
    ∑ i : Fin 5, (U5step k s (Obas5 p (vid5 p k s)) i - vid5 p k (s + 1) i) ^ 2 ≤
      (6 * ((s : ℝ) + 1) * p) ^ 2 := by
  rcases sqrt_aux_bounds hp0 hp16 with
    ⟨⟨hsp_pos, hsp_le⟩, ⟨hsq_ge, hsq_le1, hsq_34⟩, ⟨hrq_ge, hrq_le1⟩, ⟨hs2_pos, hs2_sq, hs2_le1⟩⟩
  set s2 := 1 / Real.sqrt 2
  set sp := Real.sqrt p
  set sq := Real.sqrt (1 - p)
  set rq := Real.sqrt ((1 - 2 * p) / (1 - p))
  set st := sp * s2
  have hsp_sq : sp ^ 2 = p := Real.sq_sqrt (le_of_lt hp0)
  have hsq_pos : 0 < sq := by linarith
  have hp_div_sq : p / sq ≤ 4 / 3 * p := by rw [div_le_iff₀ hsq_pos]; nlinarith only [hp0, hsq_34]
  have hp_div_sq_nn : 0 ≤ p / sq := div_nonneg (le_of_lt hp0) (le_of_lt hsq_pos)
  have hsn0 : s ≠ 0 := by omega
  have hs1par : ¬ ((s + 1) % 2 = 1) := by omega
  have hdiv_eq : sp / Real.sqrt 2 = sp * s2 := by dsimp only [s2]; ring
  set α := (sq + rq) + sp * (sq - rq) - 2 * (s : ℝ) * p
  have hα_eq : 2 * (u5Vec p 0 * vid5 p k s 0 + u5Vec p 1 * vid5 p k s 1 + u5Vec p 2 * vid5 p k s 2 +
      u5Vec p 3 * vid5 p k s 3 + u5Vec p 4 * vid5 p k s 4) = α := by
    simp only [vid5, u5Vec, hsn0, hs, hspar, ↓reduceIte]
    change 2 * (s2 * sq * (s2 + sp / Real.sqrt 2) + -s2 * sp * (sp / Real.sqrt 2) +
                -s2 * sp * ((2 * (s : ℝ) - 1) * (sp / Real.sqrt 2)) +
                s2 * (p / sq) * 0 + -s2 * rq * (-s2 + sp / Real.sqrt 2)) = α
    rw [hdiv_eq]
    have h2s2 : 2 * (s2 * s2) = 1 := by nlinarith only [hs2_sq]
    have h2s2p : 2 * (s2 * s2) * sp ^ 2 = p := by rw [h2s2, one_mul, hsp_sq]
    dsimp only [α]
    linear_combination (sq + rq + sp * (sq - rq)) * h2s2 - (2 * (s : ℝ)) * h2s2p
  have hob : ∀ i : Fin 5, Obas5 p (vid5 p k s) i = vid5 p k s i - α * u5Vec p i :=
    Obas5_eq_of_alpha p (vid5 p k s) α hα_eq
  rw [vid5_mid_eq_last_sq p hs1, if_neg hs1par]
  simp_rw [hob]
  simp only [vid5, u5Vec, hsn0, hs, hspar, ↓reduceIte]
  have hcast_s1 : ((s + 1 : Nat) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
  rw [hcast_s1]
  change (-(s2 + sp / Real.sqrt 2 - α * (s2 * sq)) - (s2 - st)) ^ 2 +
         (-(sp / Real.sqrt 2 - α * (-s2 * sp)) - -3 * st) ^ 2 +
         ((2 * (s : ℝ) - 1) * (sp / Real.sqrt 2) - α * (-s2 * sp) - (2 * ((s : ℝ) + 1) - 1) * st) ^ 2 +
         (0 - α * (s2 * (p / sq)) - 0) ^ 2 +
         (-(-s2 + sp / Real.sqrt 2 - α * (-s2 * rq)) - (-s2 - st)) ^ 2 ≤ _
  rw [hdiv_eq]
  set dA := α - 2
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hdA_abs : -(2 * (s : ℝ) + 4) * p ≤ dA ∧ dA ≤ (2 * (s : ℝ) + 4) * p := by
    have hdA_eq : dA = (sq - 1) + (rq - 1) + sp * (sq - rq) - 2 * (s : ℝ) * p := by
      dsimp only [dA, α]; ring
    rw [hdA_eq]
    have hdiff : -2 * p ≤ sq - rq ∧ sq - rq ≤ 2 * p :=
      ⟨by linarith only [hsq_ge, hrq_le1, hp0], by linarith only [hsq_le1, hrq_ge, hp0]⟩
    constructor <;> nlinarith only [hp0, hsp_pos, hsp_le, hsq_ge, hsq_le1, hrq_ge, hrq_le1, hdiff.1, hdiff.2, hs_ge1]
  have hα_abs : -3 * ((s : ℝ) + 1) ≤ α ∧ α ≤ 3 * ((s : ℝ) + 1) := by
    have h1 : (2 * (s : ℝ) + 4) * p ≤ (s : ℝ) + 1 := by nlinarith only [hp0, hp16, hs_ge1]
    dsimp only [dA] at hdA_abs
    constructor <;> linarith only [hdA_abs.1, hdA_abs.2, h1, hs_ge1]
  have hr0 : -(s2 + sp * s2 - α * (s2 * sq)) - (s2 - st) = s2 * (dA * sq + 2 * (sq - 1)) := by
    dsimp only [dA, st]; ring
  have hr1 : -(sp * s2 - α * (-s2 * sp)) - -3 * st = -(s2 * (sp * dA)) := by
    dsimp only [dA, st]; ring
  have hr2 : (2 * (s : ℝ) - 1) * (sp * s2) - α * (-s2 * sp) - (2 * ((s : ℝ) + 1) - 1) * st =
      s2 * (sp * dA) := by dsimp only [dA, st]; ring
  have hr3 : 0 - α * (s2 * (p / sq)) - 0 = -(s2 * (α * (p / sq))) := by ring
  have hr4 : -(-s2 + sp * s2 - α * (-s2 * rq)) - (-s2 - st) =
      s2 * (2 * (1 - rq) - dA * rq) := by dsimp only [dA, st]; ring
  rw [hr0, hr1, hr2, hr3, hr4]
  have hb0 : (s2 * (dA * sq + 2 * (sq - 1))) ^ 2 ≤ 8 * (((s : ℝ) + 1) * p) ^ 2 :=
    half_mul_sq_le (c := 4) hs2_sq
      (by nlinarith only [hdA_abs.1, hdA_abs.2, hsq_ge, hsq_le1, hsq_34, hp0, hs_ge1])
      (by nlinarith only [hdA_abs.1, hdA_abs.2, hsq_ge, hsq_le1, hsq_34, hp0, hs_ge1])
      (by norm_num)
  have hb1 : (-(s2 * (sp * dA))) ^ 2 ≤ 1 * (((s : ℝ) + 1) * p) ^ 2 := by
    rw [neg_sq]
    exact half_mul_sq_le (c := 1) hs2_sq
      (by nlinarith only [hdA_abs.1, hdA_abs.2, hsp_pos, hsp_le, hp0, hs_ge1])
      (by nlinarith only [hdA_abs.1, hdA_abs.2, hsp_pos, hsp_le, hp0, hs_ge1])
      (by norm_num)
  have hb2 : (s2 * (sp * dA)) ^ 2 ≤ 1 * (((s : ℝ) + 1) * p) ^ 2 := by
    simpa only [neg_sq] using hb1
  have hb3 : (-(s2 * (α * (p / sq)))) ^ 2 ≤ 8 * (((s : ℝ) + 1) * p) ^ 2 := by
    have hα_abs' : |α| ≤ 3 * ((s : ℝ) + 1) := abs_le.mpr ⟨by linarith only [hα_abs.1], hα_abs.2⟩
    have habs_prod : |α * (p / sq)| ≤ 4 * (((s : ℝ) + 1) * p) := by
      rw [abs_mul, _root_.abs_of_nonneg hp_div_sq_nn]
      calc |α| * (p / sq) ≤ (3 * ((s : ℝ) + 1)) * (4 / 3 * p) :=
            mul_le_mul hα_abs' hp_div_sq hp_div_sq_nn (by linarith only [hs_ge1])
        _ = 4 * (((s : ℝ) + 1) * p) := by ring
    have h1 := abs_le.mp habs_prod
    rw [neg_sq]
    exact half_mul_sq_le (c := 4) hs2_sq h1.1 h1.2 (by norm_num)
  have hb4 : (s2 * (2 * (1 - rq) - dA * rq)) ^ 2 ≤ 13 * (((s : ℝ) + 1) * p) ^ 2 := by
    have hrq_nn : 0 ≤ rq := by linarith only [hrq_ge, hp16]
    exact half_mul_sq_le (c := 5) hs2_sq
      (by nlinarith only [hdA_abs.1, hdA_abs.2, hrq_ge, hrq_le1, hrq_nn, hp0, hs_ge1])
      (by nlinarith only [hdA_abs.1, hdA_abs.2, hrq_ge, hrq_le1, hrq_nn, hp0, hs_ge1])
      (by norm_num)
  have hrhs : (6 * ((s : ℝ) + 1) * p) ^ 2 = 36 * (((s : ℝ) + 1) * p) ^ 2 := by ring
  rw [hrhs]
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add hb0 hb1) hb2) hb3) hb4
  have hnn : 0 ≤ (((s : ℝ) + 1) * p) ^ 2 := sq_nonneg _
  linarith only [hsum, hnn]

private lemma vid5_step_even_sq {p : ℝ} (hp0 : 0 < p) (hp16 : p ≤ 1 / 16)
    {k s : Nat} (hs : s < k) (hs2 : 2 ≤ s) (hspar : ¬ (s % 2 = 1)) :
    ∑ i : Fin 5, (U5step k s (Obas5 p (vid5 p k s)) i - vid5 p k (s + 1) i) ^ 2 ≤
      (6 * ((s : ℝ) + 1) * p) ^ 2 := by
  rcases sqrt_aux_bounds hp0 hp16 with
    ⟨⟨hsp_pos, hsp_le⟩, ⟨hsq_ge, hsq_le1, hsq_34⟩, ⟨hrq_ge, hrq_le1⟩, ⟨hs2_pos, hs2_sq, hs2_le1⟩⟩
  set s2 := 1 / Real.sqrt 2
  set sp := Real.sqrt p
  set sq := Real.sqrt (1 - p)
  set rq := Real.sqrt ((1 - 2 * p) / (1 - p))
  set st := sp * s2
  have hsp_sq : sp ^ 2 = p := Real.sq_sqrt (le_of_lt hp0)
  have hsq_pos : 0 < sq := by linarith
  have hp_div_sq : p / sq ≤ 4 / 3 * p := by rw [div_le_iff₀ hsq_pos]; nlinarith only [hp0, hsq_34]
  have hp_div_sq_nn : 0 ≤ p / sq := div_nonneg (le_of_lt hp0) (le_of_lt hsq_pos)
  have hsn0 : s ≠ 0 := by omega
  have hs1par : (s + 1) % 2 = 1 := by omega
  have hdiv_eq : sp / Real.sqrt 2 = sp * s2 := by dsimp only [s2]; ring
  set α := (sq + rq) - sp * (sq - rq) - (2 * (s : ℝ) - 4) * p
  have hα_eq : 2 * (u5Vec p 0 * vid5 p k s 0 + u5Vec p 1 * vid5 p k s 1 + u5Vec p 2 * vid5 p k s 2 +
      u5Vec p 3 * vid5 p k s 3 + u5Vec p 4 * vid5 p k s 4) = α := by
    simp only [vid5, u5Vec, hsn0, hs, hspar, ↓reduceIte]
    change 2 * (s2 * sq * (s2 - sp / Real.sqrt 2) + -s2 * sp * (-3 * (sp / Real.sqrt 2)) +
                -s2 * sp * ((2 * (s : ℝ) - 1) * (sp / Real.sqrt 2)) +
                s2 * (p / sq) * 0 + -s2 * rq * (-s2 - sp / Real.sqrt 2)) = α
    rw [hdiv_eq]
    have h2s2 : 2 * (s2 * s2) = 1 := by nlinarith only [hs2_sq]
    have h2s2p : 2 * (s2 * s2) * sp ^ 2 = p := by rw [h2s2, one_mul, hsp_sq]
    dsimp only [α]
    linear_combination (sq + rq - sp * (sq - rq)) * h2s2 - (2 * (s : ℝ) - 4) * h2s2p
  have hob : ∀ i : Fin 5, Obas5 p (vid5 p k s) i = vid5 p k s i - α * u5Vec p i :=
    Obas5_eq_of_alpha p (vid5 p k s) α hα_eq
  rw [vid5_mid_eq_last_sq p (by omega : 1 ≤ s), if_pos hs1par]
  simp_rw [hob]
  simp only [vid5, u5Vec, hsn0, hs, hspar, ↓reduceIte]
  have hcast_s1 : ((s + 1 : Nat) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
  rw [hcast_s1]
  change (-(s2 - sp / Real.sqrt 2 - α * (s2 * sq)) - (s2 + st)) ^ 2 +
         (-(-3 * (sp / Real.sqrt 2) - α * (-s2 * sp)) - st) ^ 2 +
         ((2 * (s : ℝ) - 1) * (sp / Real.sqrt 2) - α * (-s2 * sp) - (2 * ((s : ℝ) + 1) - 1) * st) ^ 2 +
         (0 - α * (s2 * (p / sq)) - 0) ^ 2 +
         (-(-s2 - sp / Real.sqrt 2 - α * (-s2 * rq)) - (-s2 + st)) ^ 2 ≤ _
  rw [hdiv_eq]
  set dA := α - 2
  have hs_ge2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have hdA_abs : -(2 * ((s : ℝ) + 1)) * p ≤ dA ∧ dA ≤ (2 * ((s : ℝ) + 1)) * p := by
    have hdA_eq : dA = (sq - 1) + (rq - 1) - sp * (sq - rq) - (2 * (s : ℝ) - 4) * p := by
      dsimp only [dA, α]; ring
    rw [hdA_eq]
    have hdiff : -2 * p ≤ sq - rq ∧ sq - rq ≤ 2 * p :=
      ⟨by linarith only [hsq_ge, hrq_le1, hp0], by linarith only [hsq_le1, hrq_ge, hp0]⟩
    constructor <;> nlinarith only [hp0, hsp_pos, hsp_le, hsq_ge, hsq_le1, hrq_ge, hrq_le1, hdiff.1, hdiff.2, hs_ge2]
  have hα_abs : -3 * ((s : ℝ) + 1) ≤ α ∧ α ≤ 3 * ((s : ℝ) + 1) := by
    have h1 : (2 * ((s : ℝ) + 1)) * p ≤ (s : ℝ) + 1 := by nlinarith only [hp0, hp16, hs_ge2]
    dsimp only [dA] at hdA_abs
    constructor <;> linarith only [hdA_abs.1, hdA_abs.2, h1, hs_ge2]
  have hr0 : -(s2 - sp * s2 - α * (s2 * sq)) - (s2 + st) = s2 * (dA * sq + 2 * (sq - 1)) := by
    dsimp only [dA, st]; ring
  have hr1 : -(-3 * (sp * s2) - α * (-s2 * sp)) - st = -(s2 * (sp * dA)) := by
    dsimp only [dA, st]; ring
  have hr2 : (2 * (s : ℝ) - 1) * (sp * s2) - α * (-s2 * sp) - (2 * ((s : ℝ) + 1) - 1) * st =
      s2 * (sp * dA) := by dsimp only [dA, st]; ring
  have hr3 : 0 - α * (s2 * (p / sq)) - 0 = -(s2 * (α * (p / sq))) := by ring
  have hr4 : -(-s2 - sp * s2 - α * (-s2 * rq)) - (-s2 + st) =
      s2 * (2 * (1 - rq) - dA * rq) := by dsimp only [dA, st]; ring
  rw [hr0, hr1, hr2, hr3, hr4]
  have hb0 : (s2 * (dA * sq + 2 * (sq - 1))) ^ 2 ≤ 8 * (((s : ℝ) + 1) * p) ^ 2 :=
    half_mul_sq_le (c := 4) hs2_sq
      (by nlinarith only [hdA_abs.1, hdA_abs.2, hsq_ge, hsq_le1, hsq_34, hp0, hs_ge2])
      (by nlinarith only [hdA_abs.1, hdA_abs.2, hsq_ge, hsq_le1, hsq_34, hp0, hs_ge2])
      (by norm_num)
  have hb1 : (-(s2 * (sp * dA))) ^ 2 ≤ 1 * (((s : ℝ) + 1) * p) ^ 2 := by
    rw [neg_sq]
    exact half_mul_sq_le (c := 1) hs2_sq
      (by nlinarith only [hdA_abs.1, hdA_abs.2, hsp_pos, hsp_le, hp0, hs_ge2])
      (by nlinarith only [hdA_abs.1, hdA_abs.2, hsp_pos, hsp_le, hp0, hs_ge2])
      (by norm_num)
  have hb2 : (s2 * (sp * dA)) ^ 2 ≤ 1 * (((s : ℝ) + 1) * p) ^ 2 := by
    simpa only [neg_sq] using hb1
  have hb3 : (-(s2 * (α * (p / sq)))) ^ 2 ≤ 8 * (((s : ℝ) + 1) * p) ^ 2 := by
    have hα_abs' : |α| ≤ 3 * ((s : ℝ) + 1) := abs_le.mpr ⟨by linarith only [hα_abs.1], hα_abs.2⟩
    have habs_prod : |α * (p / sq)| ≤ 4 * (((s : ℝ) + 1) * p) := by
      rw [abs_mul, _root_.abs_of_nonneg hp_div_sq_nn]
      calc |α| * (p / sq) ≤ (3 * ((s : ℝ) + 1)) * (4 / 3 * p) :=
            mul_le_mul hα_abs' hp_div_sq hp_div_sq_nn (by linarith only [hs_ge2])
        _ = 4 * (((s : ℝ) + 1) * p) := by ring
    have h1 := abs_le.mp habs_prod
    rw [neg_sq]
    exact half_mul_sq_le (c := 4) hs2_sq h1.1 h1.2 (by norm_num)
  have hb4 : (s2 * (2 * (1 - rq) - dA * rq)) ^ 2 ≤ 13 * (((s : ℝ) + 1) * p) ^ 2 := by
    have hrq_nn : 0 ≤ rq := by linarith only [hrq_ge, hp16]
    exact half_mul_sq_le (c := 5) hs2_sq
      (by nlinarith only [hdA_abs.1, hdA_abs.2, hrq_ge, hrq_le1, hrq_nn, hp0, hs_ge2])
      (by nlinarith only [hdA_abs.1, hdA_abs.2, hrq_ge, hrq_le1, hrq_nn, hp0, hs_ge2])
      (by norm_num)
  have hrhs : (6 * ((s : ℝ) + 1) * p) ^ 2 = 36 * (((s : ℝ) + 1) * p) ^ 2 := by ring
  rw [hrhs]
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add hb0 hb1) hb2) hb3) hb4
  have hnn : 0 ≤ (((s : ℝ) + 1) * p) ^ 2 := sq_nonneg _
  linarith only [hsum, hnn]

/-- **Exact 1-Step Residual Bound for `vid5` (`≤ 6 (s + 1) p`):**
    For EVERY `0 < p ≤ 1/16`, `k ≥ 2`, and `s < k`,
      `∑ i : Fin 5, (U5step k s (Obas5 p (vid5 p k s)) i - vid5 p k (s + 1) i)² ≤ (6 (s + 1) p)²`! -/
theorem vid5_one_step_residual_sq {p : ℝ} (hp0 : 0 < p) (hp16 : p ≤ 1 / 16)
    {k s : Nat} (hk : 2 ≤ k) (hs : s < k) :
    ∑ i : Fin 5, (U5step k s (Obas5 p (vid5 p k s)) i - vid5 p k (s + 1) i) ^ 2 ≤
      (6 * ((s : ℝ) + 1) * p) ^ 2 := by
  by_cases hs0 : s = 0
  · subst hs0; exact vid5_step_zero_sq hp0 hp16 hk
  · by_cases hspar : s % 2 = 1
    · exact vid5_step_odd_sq hp0 hp16 hs (by omega) hspar
    · exact vid5_step_even_sq hp0 hp16 hs (by omega) hspar

/-- Triangle inequality for Euclidean `L²` norm on `Fin 5 → ℝ`. -/
private lemma sqrt_sum5_add_le (a b : Fin 5 → ℝ) :
    Real.sqrt (∑ i : Fin 5, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i : Fin 5, a i ^ 2) + Real.sqrt (∑ i : Fin 5, b i ^ 2) := by
  have ha_nn : 0 ≤ ∑ i : Fin 5, a i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb_nn : 0 ≤ ∑ i : Fin 5, b i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 5)) a b
  have hcross : ∑ i : Fin 5, a i * b i ≤
      Real.sqrt (∑ i : Fin 5, a i ^ 2) * Real.sqrt (∑ i : Fin 5, b i ^ 2) := by
    by_cases hnn : 0 ≤ ∑ i : Fin 5, a i * b i
    · have hsq : (∑ i : Fin 5, a i * b i) ^ 2 ≤
          (Real.sqrt (∑ i : Fin 5, a i ^ 2) * Real.sqrt (∑ i : Fin 5, b i ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]; exact hcs
      calc ∑ i : Fin 5, a i * b i
          = Real.sqrt ((∑ i : Fin 5, a i * b i) ^ 2) := (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt ((Real.sqrt (∑ i : Fin 5, a i ^ 2) * Real.sqrt (∑ i : Fin 5, b i ^ 2)) ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (∑ i : Fin 5, a i ^ 2) * Real.sqrt (∑ i : Fin 5, b i ^ 2) :=
            Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · exact le_trans (le_of_not_ge hnn) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hexp : ∑ i : Fin 5, (a i + b i) ^ 2 =
      (∑ i : Fin 5, a i ^ 2) + 2 * (∑ i : Fin 5, a i * b i) + (∑ i : Fin 5, b i ^ 2) := by
    have hpt : ∀ i : Fin 5, (a i + b i) ^ 2 = a i ^ 2 + 2 * (a i * b i) + b i ^ 2 := fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq_le : ∑ i : Fin 5, (a i + b i) ^ 2 ≤
      (Real.sqrt (∑ i : Fin 5, a i ^ 2) + Real.sqrt (∑ i : Fin 5, b i ^ 2)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]; linarith only [hcross]
  calc Real.sqrt (∑ i : Fin 5, (a i + b i) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ i : Fin 5, a i ^ 2) + Real.sqrt (∑ i : Fin 5, b i ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (∑ i : Fin 5, a i ^ 2) + Real.sqrt (∑ i : Fin 5, b i ^ 2) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- **Cumulative 5-State `L²` Tracking Bound (`≤ 3 t (t + 1) p`):** -/
theorem psi5_sub_vid5_norm_le {p : ℝ} (hp0 : 0 < p) (hp16 : p ≤ 1 / 16)
    {k : Nat} (hk : 2 ≤ k) :
    ∀ t ≤ k,
      Real.sqrt (∑ i : Fin 5, (psi5 p k t i - vid5 p k t i) ^ 2) ≤
        3 * (t : ℝ) * ((t : ℝ) + 1) * p := by
  intro t
  induction t with
  | zero =>
    intro _; unfold psi5 vid5; simp
  | succ t ih =>
    intro ht1
    have hih := ih (by omega)
    have hsplit : ∀ i : Fin 5,
        psi5 p k (t + 1) i - vid5 p k (t + 1) i =
          U5step k t (Obas5 p (fun j => psi5 p k t j - vid5 p k t j)) i +
          (U5step k t (Obas5 p (vid5 p k t)) i - vid5 p k (t + 1) i) := fun i => by
      change U5step k t (Obas5 p (psi5 p k t)) i - vid5 p k (t + 1) i = _
      have hob : Obas5 p (fun j => psi5 p k t j - vid5 p k t j) =
          fun j => Obas5 p (psi5 p k t) j - Obas5 p (vid5 p k t) j :=
        funext (fun j => (Obas5_sub p (psi5 p k t) (vid5 p k t) j).symm)
      rw [hob, ← U5step_sub]; ring
    simp_rw [hsplit]
    have htri := sqrt_sum5_add_le
      (fun i => U5step k t (Obas5 p (fun j => psi5 p k t j - vid5 p k t j)) i)
      (fun i => U5step k t (Obas5 p (vid5 p k t)) i - vid5 p k (t + 1) i)
    rw [U5step_norm_sq, Obas5_norm_sq (le_of_lt hp0) (by linarith)] at htri
    have hstep : Real.sqrt (∑ i : Fin 5, (U5step k t (Obas5 p (vid5 p k t)) i - vid5 p k (t + 1) i) ^ 2) ≤
        6 * ((t : ℝ) + 1) * p := by
      calc Real.sqrt (∑ i : Fin 5, (U5step k t (Obas5 p (vid5 p k t)) i - vid5 p k (t + 1) i) ^ 2)
          ≤ Real.sqrt ((6 * ((t : ℝ) + 1) * p) ^ 2) :=
            Real.sqrt_le_sqrt (vid5_one_step_residual_sq hp0 hp16 hk (by omega))
        _ = 6 * ((t : ℝ) + 1) * p := Real.sqrt_sq (by positivity)
    have halg : 3 * (t : ℝ) * ((t : ℝ) + 1) * p + 6 * ((t : ℝ) + 1) * p =
        3 * ((t + 1 : Nat) : ℝ) * (((t + 1 : Nat) : ℝ) + 1) * p := by push_cast; ring
    linarith only [htri, hih, hstep, halg]

/-- **Active Non-Uniform Amplitude Bound (`√(c² + d²) ≤ 2 (s + 1) √p`):**
    Bounds the `(gS0, gSp1)` coordinates of `Obas5 p (psi5 p k s)` (which equal coords `2, 3` of
    `psi5 p k (s + 1)` since `U5step k s` acts as identity on coords `2, 3`!). -/
theorem obas5_cd_norm_le {p : ℝ} (hp0 : 0 < p) (hp16 : p ≤ 1 / 16)
    {k s : Nat} (hk : 2 ≤ k) (hs : s < k)
    (hkp : ((k : ℝ) + 1) * Real.sqrt p ≤ 1 / 6) :
    Real.sqrt (Obas5 p (psi5 p k s) 2 ^ 2 + Obas5 p (psi5 p k s) 3 ^ 2) ≤
      2 * ((s : ℝ) + 1) * Real.sqrt p := by
  have h2_eq : Obas5 p (psi5 p k s) 2 = psi5 p k (s + 1) 2 := by
    change _ = U5step k s (Obas5 p (psi5 p k s)) 2
    unfold U5step; split_ifs <;> rfl
  have h3_eq : Obas5 p (psi5 p k s) 3 = psi5 p k (s + 1) 3 := by
    change _ = U5step k s (Obas5 p (psi5 p k s)) 3
    unfold U5step; split_ifs <;> rfl
  rw [h2_eq, h3_eq]
  have hvid2 : vid5 p k (s + 1) 2 = (2 * ((s : ℝ) + 1) - 1) * (Real.sqrt p / Real.sqrt 2) := by
    unfold vid5
    have hne : s + 1 ≠ 0 := by omega
    rw [if_neg hne]
    have hcast : ((s + 1 : Nat) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
    split_ifs <;> simp [hcast]
  have hvid3 : vid5 p k (s + 1) 3 = 0 := by
    unfold vid5
    have hne : s + 1 ≠ 0 := by omega
    rw [if_neg hne]
    split_ifs <;> rfl
  -- Apply triangle inequality via 5-vector embedding!
  let a : Fin 5 → ℝ := fun i =>
    if i = 2 then vid5 p k (s + 1) i else 0
  let b : Fin 5 → ℝ := fun i =>
    if i = 2 ∨ i = 3 then psi5 p k (s + 1) i - vid5 p k (s + 1) i else 0
  have hsum_ab : ∑ i : Fin 5, (a i + b i) ^ 2 =
      psi5 p k (s + 1) 2 ^ 2 + psi5 p k (s + 1) 3 ^ 2 := by
    rw [Fin.sum_univ_five]; dsimp only [a, b]; simp [hvid3]
  have hsum_a : ∑ i : Fin 5, a i ^ 2 = ((2 * ((s : ℝ) + 1) - 1) * (Real.sqrt p / Real.sqrt 2)) ^ 2 := by
    rw [Fin.sum_univ_five]; dsimp only [a]; simp [hvid2]
  have hsum_b : ∑ i : Fin 5, b i ^ 2 ≤ ∑ i : Fin 5, (psi5 p k (s + 1) i - vid5 p k (s + 1) i) ^ 2 := by
    apply Finset.sum_le_sum; intro i _; dsimp only [b]
    split_ifs
    · exact le_refl _
    · simpa using sq_nonneg (psi5 p k (s + 1) i - vid5 p k (s + 1) i)
  have htri := sqrt_sum5_add_le a b
  rw [hsum_ab, hsum_a] at htri
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hsp_nn : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hna : Real.sqrt (((2 * ((s : ℝ) + 1) - 1) * (Real.sqrt p / Real.sqrt 2)) ^ 2) =
      (2 * ((s : ℝ) + 1) - 1) * (Real.sqrt p / Real.sqrt 2) :=
    Real.sqrt_sq (mul_nonneg (by linarith only [hs_nn]) (div_nonneg hsp_nn (Real.sqrt_nonneg 2)))
  have hnb : Real.sqrt (∑ i : Fin 5, b i ^ 2) ≤ 3 * ((s : ℝ) + 1) * ((s : ℝ) + 2) * p := by
    have h1 := le_trans (Real.sqrt_le_sqrt hsum_b) (psi5_sub_vid5_norm_le hp0 hp16 hk (s + 1) (by omega))
    push_cast at h1; linarith only [h1]
  have hs2_le : 1 / Real.sqrt 2 ≤ 3 / 4 := by
    have hsq : (1 / Real.sqrt 2) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at h1
  have hterm1 : (2 * ((s : ℝ) + 1) - 1) * (Real.sqrt p / Real.sqrt 2) ≤
      (3 / 2) * ((s : ℝ) + 1) * Real.sqrt p := by
    have h1 : Real.sqrt p / Real.sqrt 2 ≤ (3 / 4) * Real.sqrt p := by
      have hrew : Real.sqrt p / Real.sqrt 2 = Real.sqrt p * (1 / Real.sqrt 2) := by ring
      rw [hrew]; nlinarith only [hs2_le, hsp_nn]
    have h2 : (2 * ((s : ℝ) + 1) - 1) * (Real.sqrt p / Real.sqrt 2) ≤
        (2 * ((s : ℝ) + 1) - 1) * ((3 / 4) * Real.sqrt p) :=
      mul_le_mul_of_nonneg_left h1 (by linarith only [hs_nn])
    nlinarith only [h2, hsp_nn]
  have hterm2 : 3 * ((s : ℝ) + 1) * ((s : ℝ) + 2) * p ≤ (1 / 2) * ((s : ℝ) + 1) * Real.sqrt p := by
    have hs2_le_k1 : (s : ℝ) + 2 ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : s + 2 ≤ k + 1)
    have hsp_sq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (le_of_lt hp0)
    have hs1_nn : 0 ≤ (s : ℝ) + 1 := by positivity
    have h1 : ((s : ℝ) + 2) * Real.sqrt p ≤ 1 / 6 :=
      le_trans (mul_le_mul_of_nonneg_right hs2_le_k1 hsp_nn) hkp
    have hrew : 3 * ((s : ℝ) + 1) * ((s : ℝ) + 2) * p =
        (3 * ((s : ℝ) + 1) * Real.sqrt p) * (((s : ℝ) + 2) * Real.sqrt p) := by
      calc 3 * ((s : ℝ) + 1) * ((s : ℝ) + 2) * p
          = 3 * ((s : ℝ) + 1) * ((s : ℝ) + 2) * (Real.sqrt p * Real.sqrt p) := by rw [hsp_sq]
        _ = (3 * ((s : ℝ) + 1) * Real.sqrt p) * (((s : ℝ) + 2) * Real.sqrt p) := by ring
    rw [hrew]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hs1_nn) hsp_nn)
    linarith only [h2]
  linarith only [htri, hna, hnb, hterm1, hterm2]

/-- **Final Target-Sector Lower Bound (`√(2p) · k - 4 k (k + 1) p ≤ orig0 p (psi5 p k k)`):** -/
theorem orig0_psi5_ge {p : ℝ} (hp0 : 0 < p) (hp16 : p ≤ 1 / 16)
    {k : Nat} (hk : 2 ≤ k) :
    Real.sqrt (2 * p) * (k : ℝ) - 4 * (k : ℝ) * ((k : ℝ) + 1) * p ≤ orig0 p (psi5 p k k) := by
  rcases sqrt_aux_bounds hp0 hp16 with
    ⟨⟨hsp_pos, hsp_le⟩, ⟨hsq_ge, hsq_le1, _⟩, _, ⟨hs2_pos, hs2_sq, hs2_le1⟩⟩
  have hdiff_le : |orig0 p (psi5 p k k) - orig0 p (vid5 p k k)| ≤ 3 * (k : ℝ) * ((k : ℝ) + 1) * p := by
    have hsub : orig0 p (psi5 p k k) - orig0 p (vid5 p k k) =
        Real.sqrt p * (psi5 p k k 0 - vid5 p k k 0) +
        Real.sqrt (1 - p) * (psi5 p k k 2 - vid5 p k k 2) := by
      unfold orig0; ring
    rw [hsub]
    have hcs : (Real.sqrt p * (psi5 p k k 0 - vid5 p k k 0) +
        Real.sqrt (1 - p) * (psi5 p k k 2 - vid5 p k k 2)) ^ 2 ≤
        ((psi5 p k k 0 - vid5 p k k 0) ^ 2 + (psi5 p k k 2 - vid5 p k k 2) ^ 2) := by
      have hsp_sq : Real.sqrt p ^ 2 = p := Real.sq_sqrt (le_of_lt hp0)
      have hsq_sq : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
      have hnn : 0 ≤ (Real.sqrt (1 - p) * (psi5 p k k 0 - vid5 p k k 0) -
                      Real.sqrt p * (psi5 p k k 2 - vid5 p k k 2)) ^ 2 := sq_nonneg _
      nlinarith only [hnn, hsp_sq, hsq_sq]
    have hsum_le : (psi5 p k k 0 - vid5 p k k 0) ^ 2 + (psi5 p k k 2 - vid5 p k k 2) ^ 2 ≤
        ∑ i : Fin 5, (psi5 p k k i - vid5 p k k i) ^ 2 := by
      rw [Fin.sum_univ_five]
      linarith only [sq_nonneg (psi5 p k k 1 - vid5 p k k 1),
                     sq_nonneg (psi5 p k k 3 - vid5 p k k 3),
                     sq_nonneg (psi5 p k k 4 - vid5 p k k 4)]
    calc |Real.sqrt p * (psi5 p k k 0 - vid5 p k k 0) +
          Real.sqrt (1 - p) * (psi5 p k k 2 - vid5 p k k 2)|
        = Real.sqrt ((Real.sqrt p * (psi5 p k k 0 - vid5 p k k 0) +
            Real.sqrt (1 - p) * (psi5 p k k 2 - vid5 p k k 2)) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (∑ i : Fin 5, (psi5 p k k i - vid5 p k k i) ^ 2) :=
          Real.sqrt_le_sqrt (le_trans hcs hsum_le)
      _ ≤ 3 * (k : ℝ) * ((k : ℝ) + 1) * p := psi5_sub_vid5_norm_le hp0 hp16 hk k (le_refl k)
  -- Lower bound `orig0 p (vid5 p k k) ≥ √(2p) * k - k * (k + 1) * p`!
  have hvid_ge : Real.sqrt (2 * p) * (k : ℝ) - (k : ℝ) * ((k : ℝ) + 1) * p ≤ orig0 p (vid5 p k k) := by
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsqrt2p : Real.sqrt (2 * p) = 2 * (Real.sqrt p / Real.sqrt 2) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hs2_ne]
      calc Real.sqrt 2 * Real.sqrt p * Real.sqrt 2 = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt p := by ring
        _ = 2 * Real.sqrt p := by rw [hsq2]
    have hsp_sq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (le_of_lt hp0)
    have hsp_s2_nn : 0 ≤ Real.sqrt p / Real.sqrt 2 := div_nonneg (le_of_lt hsp_pos) (Real.sqrt_nonneg 2)
    have h0_ge : 1 / Real.sqrt 2 - Real.sqrt p / Real.sqrt 2 ≤ vid5 p k k 0 := by
      unfold vid5
      have hk0 : k ≠ 0 := by omega
      have hkn : ¬ k < k := by omega
      rw [if_neg hk0, if_neg hkn]
      split_ifs <;> dsimp only <;> linarith only [hsp_s2_nn]
    have h2_eq : vid5 p k k 2 = (2 * (k : ℝ) - 1) * (Real.sqrt p / Real.sqrt 2) := by
      unfold vid5
      have hk0 : k ≠ 0 := by omega
      have hkn : ¬ k < k := by omega
      rw [if_neg hk0, if_neg hkn]
      split_ifs <;> rfl
    unfold orig0
    rw [h2_eq, hsqrt2p]
    have hterm0 : Real.sqrt p * (1 / Real.sqrt 2 - Real.sqrt p / Real.sqrt 2) ≤
        Real.sqrt p * vid5 p k k 0 :=
      mul_le_mul_of_nonneg_left h0_ge (le_of_lt hsp_pos)
    have hterm2 : (1 - p) * ((2 * (k : ℝ) - 1) * (Real.sqrt p / Real.sqrt 2)) ≤
        Real.sqrt (1 - p) * ((2 * (k : ℝ) - 1) * (Real.sqrt p / Real.sqrt 2)) :=
      mul_le_mul_of_nonneg_right hsq_ge (mul_nonneg (by linarith only [hk_ge2]) hsp_s2_nn)
    have hdiv_rew : Real.sqrt p / Real.sqrt 2 = Real.sqrt p * (1 / Real.sqrt 2) := by ring
    have hsp_s2_le : Real.sqrt p / Real.sqrt 2 ≤ 1 / 4 := by
      rw [hdiv_rew]; nlinarith only [hsp_pos, hsp_le, hs2_pos, hs2_le1]
    have hrem_bound : Real.sqrt p * (Real.sqrt p / Real.sqrt 2) +
        p * ((2 * (k : ℝ) - 1) * (Real.sqrt p / Real.sqrt 2)) ≤ (k : ℝ) * ((k : ℝ) + 1) * p := by
      have hA : Real.sqrt p * (Real.sqrt p / Real.sqrt 2) ≤ p := by
        rw [hdiv_rew]
        have : Real.sqrt p * (Real.sqrt p * (1 / Real.sqrt 2)) = p * (1 / Real.sqrt 2) := by
          rw [← mul_assoc, hsp_sq]
        rw [this]; nlinarith only [hp0, hs2_le1]
      have hB : p * ((2 * (k : ℝ) - 1) * (Real.sqrt p / Real.sqrt 2)) ≤ (k : ℝ) * p := by
        have h1 : (2 * (k : ℝ) - 1) * (Real.sqrt p / Real.sqrt 2) ≤ (2 * (k : ℝ) - 1) * (1 / 4) :=
          mul_le_mul_of_nonneg_left hsp_s2_le (by linarith only [hk_ge2])
        have h2 : (2 * (k : ℝ) - 1) * (Real.sqrt p / Real.sqrt 2) ≤ (k : ℝ) := by
          linarith only [h1, hk_ge2]
        have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hp0)
        linarith only [h3]
      have hC : (1 + (k : ℝ)) * p ≤ (k : ℝ) * ((k : ℝ) + 1) * p := by
        have h1 : 1 + (k : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith only [hk_ge2]
        exact mul_le_mul_of_nonneg_right h1 (le_of_lt hp0)
      linarith only [hA, hB, hC]
    have halg : 2 * (Real.sqrt p / Real.sqrt 2) * (k : ℝ) -
        (Real.sqrt p * (Real.sqrt p / Real.sqrt 2) + p * ((2 * (k : ℝ) - 1) * (Real.sqrt p / Real.sqrt 2))) =
        Real.sqrt p * (1 / Real.sqrt 2 - Real.sqrt p / Real.sqrt 2) +
        (1 - p) * ((2 * (k : ℝ) - 1) * (Real.sqrt p / Real.sqrt 2)) := by ring
    linarith only [hterm0, hterm2, hrem_bound, halg]
  have habs := abs_le.mp hdiff_le
  linarith only [habs.1, hvid_ge]

/-! ### Part 3: Concrete H-Independent Unitary Circuit on Literal `X = Fin (2^n)` -/

/-- Concrete finite ancilla register for Subspace-`|W⟩` Super-BHT on `X = Fin (2^n)`. -/
structure SupAnc (r n : Nat) where
  tab     : Fin r → (Fin n → Bool)
  y_save  : Fin n → Bool
  x_save  : Fin (2 ^ n)
  y_found : Fin n → Bool
  done    : Bool
  deriving DecidableEq

instance instFintypeSupAnc (r n : Nat) : Fintype (SupAnc r n) :=
  Fintype.ofEquiv ((Fin r → (Fin n → Bool)) × (Fin n → Bool) × Fin (2 ^ n) × (Fin n → Bool) × Bool)
    { toFun := fun ⟨t, ys, xs, yf, d⟩ => ⟨t, ys, xs, yf, d⟩
      invFun := fun a => ⟨a.tab, a.y_save, a.x_save, a.y_found, a.done⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }

/-- Shorthand for the algorithm Hilbert space index `AlgIdx (SupAnc r n) (Fin (2^n)) (Fin n → Bool)`. -/
abbrev SupIdx (r n : Nat) := AlgIdx (SupAnc r n) (Fin (2 ^ n)) (Fin n → Bool)

/-- Initial ancilla state `(0, 0, 0, 0, false)`. -/
def supAnc0 (r n : Nat) : SupAnc r n :=
  ⟨fun _ => zeroY n, zeroY n, ⟨0, Nat.one_le_two_pow⟩, zeroY n, false⟩

/-- Active Phase-2 ancilla storing `tab` with clean scratch registers and `done = false`. -/
def activeAnc {r n : Nat} (tab : Fin r → (Fin n → Bool)) : SupAnc r n :=
  ⟨tab, zeroY n, ⟨0, Nat.one_le_two_pow⟩, zeroY n, false⟩

/-- Normalized initial algorithm state `|(supAnc0 r n, 0, 0^n)⟩`. -/
noncomputable def supInitVec (r n : Nat) : SupIdx r n → ℂ :=
  fun p => if p = (supAnc0 r n, ⟨0, Nat.one_le_two_pow⟩, zeroY n) then 1 else 0

theorem supInitVec_norm_sq (r n : Nat) : ∑ p : SupIdx r n, ‖supInitVec r n p‖ ^ 2 = 1 := by
  have hpt : ∀ p : SupIdx r n, ‖supInitVec r n p‖ ^ 2 =
      if p = (supAnc0 r n, ⟨0, Nat.one_le_two_pow⟩, zeroY n) then (1 : ℝ) else 0 := fun p => by
    unfold supInitVec; split_ifs <;> simp
  simp_rw [hpt]; simp

/-- Decidable check whether `tab : Fin r → (Fin n → Bool)` already contains a collision. -/
def hasTabColl {r n : Nat} (tab : Fin r → (Fin n → Bool)) : Bool :=
  decide (∃ i j : Fin r, i ≠ j ∧ tab i = tab j)

lemma hasTabColl_eq_false_iff {r n : Nat} (tab : Fin r → (Fin n → Bool)) :
    hasTabColl tab = false ↔ Function.Injective tab := by
  unfold hasTabColl
  simp only [decide_eq_false_iff_not, not_exists, not_and]
  constructor
  · intro h i j hij; by_contra hne; exact h i j hne hij
  · intro hinj i j hne hij; exact hne (hinj hij)

lemma hasTabColl_eq_true_iff {r n : Nat} (tab : Fin r → (Fin n → Bool)) :
    hasTabColl tab = true ↔ ∃ i j : Fin r, i ≠ j ∧ tab i = tab j := by
  unfold hasTabColl; simp

/-- Active Phase-2 ancilla check: clean registers, `done = false`, collision-free `tab`, and `|W| < 2^n`. -/
def isActiveAnc {r n : Nat} (a : SupAnc r n) : Bool :=
  !a.done && !hasTabColl a.tab && decide (a.y_save = zeroY n) &&
    decide (a.x_save = ⟨0, Nat.one_le_two_pow⟩) && decide (a.y_found = zeroY n) &&
    decide ((spanW a.tab).card < 2 ^ n)

lemma isActiveAnc_iff {r n : Nat} (a : SupAnc r n) :
    isActiveAnc a = true ↔
      a = activeAnc a.tab ∧ Function.Injective a.tab ∧ (spanW a.tab).card < 2 ^ n := by
  unfold isActiveAnc activeAnc
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, hasTabColl_eq_false_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨hd, hinj⟩, hys⟩, hxs⟩, hyf⟩, hlt⟩
    refine ⟨?_, hinj, hlt⟩
    cases a; simp_all
  · rintro ⟨heq, hinj, hlt⟩
    have h1 : a.done = false := by rw [heq]
    have h2 : a.y_save = zeroY n := by rw [heq]
    have h3 : a.x_save = ⟨0, Nat.one_le_two_pow⟩ := by rw [heq]
    have h4 : a.y_found = zeroY n := by rw [heq]
    exact ⟨⟨⟨⟨⟨h1, hinj⟩, h2⟩, h3⟩, h4⟩, hlt⟩

/-- Transposition of two indices in `Fin N`. -/
def swapFin {N : Nat} (i j x : Fin N) : Fin N :=
  if x = i then j else if x = j then i else x

lemma swapFin_invol {N : Nat} (i j x : Fin N) : swapFin i j (swapFin i j x) = x := by
  unfold swapFin
  by_cases h1 : x = i
  · subst h1; by_cases h2 : j = x <;> simp [h2]
  · by_cases h2 : x = j
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- Phase-1 deterministic table-loading involution at query `t < r`:
    swaps `y ↔ a.tab ⟨t, ht⟩` and `x` between `t` and `t + 1`. -/
def phase1LoadInv {r n : Nat} (hrN : r < 2 ^ n) (t : Nat) (ht : t < r) : SupIdx r n → SupIdx r n :=
  fun ⟨a, x, y⟩ =>
    ({ a with tab := Function.update a.tab ⟨t, ht⟩ y },
     swapFin ⟨t, by omega⟩ ⟨t + 1, by omega⟩ x,
     a.tab ⟨t, ht⟩)

lemma phase1LoadInv_invol {r n : Nat} (hrN : r < 2 ^ n) (t : Nat) (ht : t < r) (p : SupIdx r n) :
    phase1LoadInv hrN t ht (phase1LoadInv hrN t ht p) = p := by
  rcases p with ⟨a, x, y⟩
  unfold phase1LoadInv
  ext1
  · cases a; simp [Function.update_idem, Function.update_eq_self]
  · ext1
    · exact swapFin_invol _ _ x
    · simp

noncomputable def phase1LoadMat {r n : Nat} (hrN : r < 2 ^ n) (t : Nat) (ht : t < r) :
    Matrix (SupIdx r n) (SupIdx r n) ℂ :=
  permMat (phase1LoadInv hrN t ht)

lemma phase1LoadMat_unitary {r n : Nat} (hrN : r < 2 ^ n) (t : Nat) (ht : t < r) :
    (phase1LoadMat hrN t ht)ᴴ * phase1LoadMat hrN t ht = 1 :=
  permMat_unitary _ (phase1LoadInv_invol hrN t ht)

/-- Phase-1 collision-freeze involution: flips `a.done` iff `hasTabColl a.tab = true`. -/
def phase1FlagInv {r n : Nat} : SupIdx r n → SupIdx r n :=
  fun ⟨a, x, y⟩ => if hasTabColl a.tab then ({ a with done := !a.done }, x, y) else (a, x, y)

lemma phase1FlagInv_invol {r n : Nat} (p : SupIdx r n) : phase1FlagInv (phase1FlagInv p) = p := by
  rcases p with ⟨a, x, y⟩
  unfold phase1FlagInv
  by_cases h : hasTabColl a.tab = true
  · simp [h]
  · simp [h]

noncomputable def phase1FlagMat (r n : Nat) : Matrix (SupIdx r n) (SupIdx r n) ℂ :=
  permMat (@phase1FlagInv r n)

lemma phase1FlagMat_unitary (r n : Nat) : (phase1FlagMat r n)ᴴ * phase1FlagMat r n = 1 :=
  permMat_unitary _ phase1FlagInv_invol

/-- Unit vector `|W⟩` uniform over `spanW tab`. -/
noncomputable def vecW {r n : Nat} (tab : Fin r → (Fin n → Bool)) (y : Fin n → Bool) : ℝ :=
  if y ∈ spanW tab then 1 / Real.sqrt ((spanW tab).card : ℝ) else 0

/-- Unit vector `|+_W⟩` uniform over `(Fin n → Bool) \ spanW tab`. -/
noncomputable def vecWc {r n : Nat} (tab : Fin r → (Fin n → Bool)) (y : Fin n → Bool) : ℝ :=
  if y ∈ spanW tab then 0 else 1 / Real.sqrt (((2 ^ n - (spanW tab).card : Nat) : ℝ))

lemma vecW_norm_sq {r n : Nat} (tab : Fin r → (Fin n → Bool)) :
    ∑ y : Fin n → Bool, vecW tab y ^ 2 = 1 := by
  have hpos : (0 : ℝ) < ((spanW tab).card : ℝ) := Nat.cast_pos.mpr (card_spanW_pos tab)
  have hpt : ∀ y : Fin n → Bool, vecW tab y ^ 2 =
      if y ∈ spanW tab then 1 / ((spanW tab).card : ℝ) else 0 := fun y => by
    unfold vecW; split_ifs
    · rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos)]
    · simp
  simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (Finset.univ.filter (fun y : Fin n → Bool => y ∈ spanW tab)).card = (spanW tab).card := by
    have : Finset.univ.filter (fun y : Fin n → Bool => y ∈ spanW tab) = spanW tab := by ext y; simp
    rw [this]
  rw [hfilt]; field_simp [ne_of_gt hpos]

lemma vecWc_norm_sq {r n : Nat} {tab : Fin r → (Fin n → Bool)} (hlt : (spanW tab).card < 2 ^ n) :
    ∑ y : Fin n → Bool, vecWc tab y ^ 2 = 1 := by
  have hpos : (0 : ℝ) < ((2 ^ n - (spanW tab).card : Nat) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 ^ n - (spanW tab).card)
  have hpt : ∀ y : Fin n → Bool, vecWc tab y ^ 2 =
      if y ∉ spanW tab then 1 / ((2 ^ n - (spanW tab).card : Nat) : ℝ) else 0 := fun y => by
    unfold vecWc
    by_cases h1 : y ∈ spanW tab
    · simp [h1]
    · simp only [h1, not_false_eq_true, ↓reduceIte, div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos)]
  simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_compl_spanW]
  field_simp [ne_of_gt hpos]

lemma vecW_mul_vecWc {r n : Nat} (tab : Fin r → (Fin n → Bool)) (y : Fin n → Bool) :
    vecW tab y * vecWc tab y = 0 := by
  unfold vecW vecWc; split_ifs <;> ring

/-- Exact cardinality of the remaining domain `{x : Fin (2^n) | r ≤ x.val}`. -/
lemma card_xRem {r n : Nat} (hrN : r < 2 ^ n) :
    (Finset.univ.filter (fun x : Fin (2 ^ n) => r ≤ x.val)).card = 2 ^ n - r := by
  have hdisj : Disjoint (Finset.univ.filter (fun x : Fin (2 ^ n) => x.val < r))
      (Finset.univ.filter (fun x : Fin (2 ^ n) => r ≤ x.val)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hunion : Finset.univ.filter (fun x : Fin (2 ^ n) => x.val < r) ∪
      Finset.univ.filter (fun x : Fin (2 ^ n) => r ≤ x.val) = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hlt : (Finset.univ.filter (fun x : Fin (2 ^ n) => x.val < r)).card = r := by
    have heq : Finset.univ.filter (fun x : Fin (2 ^ n) => x.val < r) =
        (Finset.univ : Finset (Fin r)).image (fun i => ⟨i.val, by omega⟩) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact i.isLt
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro i j hij; dsimp only at hij; exact Fin.ext (congrArg (fun z : Fin (2 ^ n) => z.val) hij)
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, hlt, Finset.card_univ, Fintype.card_fin] at htot
  omega

/-- Phase-2 initial target state `|u_rem⟩ ⊗ (|W⟩ + |+_W⟩) / √2` on `X_rem × Y`. -/
noncomputable def prepTarget {r n : Nat} (tab : Fin r → (Fin n → Bool))
    (x : Fin (2 ^ n)) (y : Fin n → Bool) : ℝ :=
  if r ≤ x.val then
    (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) *
      ((1 / Real.sqrt 2) * vecW tab y + (1 / Real.sqrt 2) * vecWc tab y)
  else 0

lemma prepTarget_norm_sq {r n : Nat} (hrN : r < 2 ^ n) {tab : Fin r → (Fin n → Bool)}
    (hlt : (spanW tab).card < 2 ^ n) :
    ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool, prepTarget tab x y ^ 2 = 1 := by
  have hNrem_pos : (0 : ℝ) < ((2 ^ n - r : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ n - r)
  have hinner : ∀ x : Fin (2 ^ n), ∑ y : Fin n → Bool, prepTarget tab x y ^ 2 =
      if r ≤ x.val then 1 / ((2 ^ n - r : Nat) : ℝ) else 0 := by
    intro x; unfold prepTarget
    by_cases hx : r ≤ x.val
    · simp only [hx, ↓reduceIte]
      have hpt : ∀ y : Fin n → Bool,
          ((1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) *
            ((1 / Real.sqrt 2) * vecW tab y + (1 / Real.sqrt 2) * vecWc tab y)) ^ 2 =
          (1 / ((2 ^ n - r : Nat) : ℝ)) * ((1 / 2) * vecW tab y ^ 2 + (1 / 2) * vecWc tab y ^ 2) := by
        intro y
        have hs2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        have hsN : (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) ^ 2 = 1 / ((2 ^ n - r : Nat) : ℝ) := by
          rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hNrem_pos)]
        have hmul0 := vecW_mul_vecWc tab y
        rw [mul_pow, hsN, add_sq, mul_pow, mul_pow, hs2]
        have hcross : 2 * (1 / Real.sqrt 2 * vecW tab y) * (1 / Real.sqrt 2 * vecWc tab y) = 0 := by
          have : 2 * (1 / Real.sqrt 2 * vecW tab y) * (1 / Real.sqrt 2 * vecWc tab y) =
              2 * (1 / Real.sqrt 2) ^ 2 * (vecW tab y * vecWc tab y) := by ring
          rw [this, hmul0, mul_zero]
        rw [hcross]; ring
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        vecW_norm_sq, vecWc_norm_sq hlt]
      ring
    · simp [hx]
  simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_xRem hrN]
  field_simp [ne_of_gt hNrem_pos]

lemma prepTarget_at_r_zero_pos {r n : Nat} (hrN : r < 2 ^ n) (tab : Fin r → (Fin n → Bool)) :
    0 < prepTarget tab ⟨r, hrN⟩ (zeroY n) := by
  unfold prepTarget
  rw [if_pos (le_refl r)]
  have hmem : zeroY n ∈ spanW tab := zeroY_mem_spanW tab
  have hw : vecW tab (zeroY n) = 1 / Real.sqrt ((spanW tab).card : ℝ) := by unfold vecW; rw [if_pos hmem]
  have hwc : vecWc tab (zeroY n) = 0 := by unfold vecWc; rw [if_pos hmem]
  rw [hw, hwc, mul_zero, add_zero]
  have hNpos : (0 : ℝ) < ((2 ^ n - r : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ n - r)
  have hdpos : (0 : ℝ) < ((spanW tab).card : ℝ) := Nat.cast_pos.mpr (card_spanW_pos tab)
  positivity

/-- Householder vector for `phase1PrepMat`: maps `|(activeAnc tab, r, 0^n)⟩ ↦ |activeAnc tab⟩ ⊗ |prepTarget tab⟩`! -/
noncomputable def prepBlock {r n : Nat} : SupIdx r n → Option (Fin r → (Fin n → Bool)) :=
  fun ⟨a, x, _⟩ => if isActiveAnc a ∧ r ≤ x.val then some a.tab else none

noncomputable def prepHouseVec {r n : Nat} (hrN : r < 2 ^ n)
    (tab : Fin r → (Fin n → Bool)) (p : SupIdx r n) : ℝ :=
  if p.1 = activeAnc tab ∧ isActiveAnc p.1 ∧ r ≤ p.2.1.val then
    let e_val : ℝ := if p.2.1 = ⟨r, hrN⟩ ∧ p.2.2 = zeroY n then 1 else 0
    let c_val : ℝ := Real.sqrt (2 + 2 * prepTarget tab ⟨r, hrN⟩ (zeroY n))
    (e_val + prepTarget tab p.2.1 p.2.2) / c_val
  else 0

/-- Phase-1 state preparation unitary `phase1PrepMat hrN := blockDiffMat prepBlock (prepHouseVec hrN)`. -/
noncomputable def phase1PrepMat {r n : Nat} (hrN : r < 2 ^ n) : Matrix (SupIdx r n) (SupIdx r n) ℂ :=
  blockDiffMat prepBlock (prepHouseVec hrN)

lemma phase1PrepMat_unitary {r n : Nat} (hrN : r < 2 ^ n) :
    (phase1PrepMat hrN)ᴴ * phase1PrepMat hrN = 1 := by
  apply blockDiffMat_unitary
  · intro tab p hne
    unfold prepHouseVec
    rw [if_neg]
    intro h
    apply hne
    rcases p with ⟨a, x, y⟩
    unfold prepBlock; dsimp only at h ⊢
    rw [if_pos ⟨h.2.1, h.2.2⟩, h.1]; rfl
  · intro tab ⟨⟨a₀, x₀, y₀⟩, hp₀⟩
    unfold prepBlock at hp₀
    dsimp only at hp₀
    split_ifs at hp₀ with hact
    · have htab_eq : a₀.tab = tab := Option.some.inj hp₀
      have hact_tab : isActiveAnc (activeAnc tab) = true := by
        have h1 := (isActiveAnc_iff a₀).mp hact.1
        rw [← htab_eq, ← h1.1]; exact hact.1
      have hlt : (spanW tab).card < 2 ^ n := ((isActiveAnc_iff (activeAnc tab)).mp hact_tab).2.2
      set c_val := Real.sqrt (2 + 2 * prepTarget tab ⟨r, hrN⟩ (zeroY n))
      have hv_pos : 0 < prepTarget tab ⟨r, hrN⟩ (zeroY n) := prepTarget_at_r_zero_pos hrN tab
      have hc_sq : c_val ^ 2 = 2 + 2 * prepTarget tab ⟨r, hrN⟩ (zeroY n) := Real.sq_sqrt (by linarith)
      have hc_pos : 0 < c_val ^ 2 := by linarith
      rw [Fintype.sum_prod_type]
      have ha_term : ∀ a : SupAnc r n,
          ∑ q : Fin (2 ^ n) × (Fin n → Bool), prepHouseVec hrN tab (a, q.1, q.2) ^ 2 =
          if a = activeAnc tab then
            ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
              ((if x = ⟨r, hrN⟩ ∧ y = zeroY n then (1 : ℝ) else 0) + prepTarget tab x y) ^ 2 / c_val ^ 2
          else 0 := by
        intro a
        by_cases ha : a = activeAnc tab
        · subst ha; rw [if_pos rfl, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro y _
          unfold prepHouseVec
          by_cases hx : r ≤ x.val
          · simp only [hact_tab, hx, and_self, ↓reduceIte, div_pow, c_val]
          · have hx_ne : x ≠ ⟨r, hrN⟩ := by intro h; subst h; exact hx (le_refl r)
            have hpt0 : prepTarget tab x y = 0 := by unfold prepTarget; rw [if_neg hx]
            simp [hx, hx_ne, hpt0]
        · rw [if_neg ha]
          apply Finset.sum_eq_zero; intro q _
          unfold prepHouseVec; simp [ha]
      simp only [ha_term, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hexp : ∀ x : Fin (2 ^ n), ∀ y : Fin n → Bool,
          ((if x = ⟨r, hrN⟩ ∧ y = zeroY n then (1 : ℝ) else 0) + prepTarget tab x y) ^ 2 / c_val ^ 2 =
          ((if x = ⟨r, hrN⟩ ∧ y = zeroY n then (1 : ℝ) else 0) +
           2 * (if x = ⟨r, hrN⟩ ∧ y = zeroY n then prepTarget tab x y else 0) +
           prepTarget tab x y ^ 2) / c_val ^ 2 := fun x y => by
        by_cases h : x = ⟨r, hrN⟩ ∧ y = zeroY n
        · rw [if_pos h, if_pos h]; ring
        · rw [if_neg h, if_neg h]; ring
      simp_rw [hexp, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs1 : ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
          (if x = ⟨r, hrN⟩ ∧ y = zeroY n then (1 : ℝ) else 0) = 1 := by
        have h1 : ∀ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
            (if x = ⟨r, hrN⟩ ∧ y = zeroY n then (1 : ℝ) else 0) = if x = ⟨r, hrN⟩ then 1 else 0 := fun x => by
          by_cases hx : x = ⟨r, hrN⟩ <;> simp [hx]
        simp_rw [h1]; simp
      have hs2 : ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
          (if x = ⟨r, hrN⟩ ∧ y = zeroY n then prepTarget tab x y else 0) =
          prepTarget tab ⟨r, hrN⟩ (zeroY n) := by
        have h1 : ∀ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
            (if x = ⟨r, hrN⟩ ∧ y = zeroY n then prepTarget tab x y else 0) =
            if x = ⟨r, hrN⟩ then prepTarget tab x (zeroY n) else 0 := fun x => by
          by_cases hx : x = ⟨r, hrN⟩ <;> simp [hx]
        simp_rw [h1]; simp
      rw [hs1, hs2, prepTarget_norm_sq hrN hlt, hc_sq]
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < 2 + 2 * prepTarget tab ⟨r, hrN⟩ (zeroY n))]; ring

/-- Phase-2 Step 2a: `I_X ⊗ (2 P_{W, +_W} - I_Y)` on ALL of `X_rem` for active ancillas,
    built as `diagSignMat * reflWMat * reflWcMat`! -/
def step2aBlock {r n : Nat} : SupIdx r n → Option (SupAnc r n × Fin (2 ^ n)) :=
  fun ⟨a, x, _⟩ => if isActiveAnc a ∧ r ≤ x.val then some (a, x) else none

noncomputable def reflWMat (r n : Nat) : Matrix (SupIdx r n) (SupIdx r n) ℂ :=
  blockDiffMat step2aBlock
    (fun g p => if isActiveAnc p.1 ∧ r ≤ p.2.1.val ∧ p.1 = g.1 ∧ p.2.1 = g.2 then vecW g.1.tab p.2.2 else 0)

noncomputable def reflWcMat (r n : Nat) : Matrix (SupIdx r n) (SupIdx r n) ℂ :=
  blockDiffMat step2aBlock
    (fun g p => if isActiveAnc p.1 ∧ r ≤ p.2.1.val ∧ p.1 = g.1 ∧ p.2.1 = g.2 then vecWc g.1.tab p.2.2 else 0)

noncomputable def diagSignMat (r n : Nat) : Matrix (SupIdx r n) (SupIdx r n) ℂ :=
  fun p q => if p = q then (if isActiveAnc p.1 ∧ r ≤ p.2.1.val then -1 else 1) else 0

noncomputable def step2aMat (r n : Nat) : Matrix (SupIdx r n) (SupIdx r n) ℂ :=
  diagSignMat r n * reflWMat r n * reflWcMat r n

private lemma unitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {U V : Matrix ι ι ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) : (U * V)ᴴ * (U * V) = 1 := by
  calc (U * V)ᴴ * (U * V) = Vᴴ * ((Uᴴ * U) * V) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hU, Matrix.one_mul, hV]

lemma reflWMat_unitary (r n : Nat) : (reflWMat r n)ᴴ * reflWMat r n = 1 := by
  apply blockDiffMat_unitary
  · intro g p hne
    rw [if_neg]; intro h
    apply hne; rcases p with ⟨a, x, y⟩; unfold step2aBlock; dsimp only at h ⊢
    rw [if_pos ⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2]
  · intro g ⟨⟨a₀, x₀, y₀⟩, hp₀⟩
    unfold step2aBlock at hp₀
    dsimp only at hp₀
    split_ifs at hp₀ with hact
    have hg : (a₀, x₀) = g := Option.some.inj hp₀
    have hact_g : isActiveAnc g.1 = true ∧ r ≤ g.2.val := by rw [← hg]; exact hact
    rw [Fintype.sum_prod_type]
    have ha : ∀ a : SupAnc r n,
        ∑ q : Fin (2 ^ n) × (Fin n → Bool),
          (if isActiveAnc a ∧ r ≤ q.1.val ∧ a = g.1 ∧ q.1 = g.2 then vecW g.1.tab q.2 else 0) ^ 2 =
        if a = g.1 then ∑ y : Fin n → Bool, vecW g.1.tab y ^ 2 else 0 := by
      intro a; by_cases ha : a = g.1
      · subst ha; rw [if_pos rfl, Fintype.sum_prod_type]
        have hx : ∀ x : Fin (2 ^ n),
            ∑ y : Fin n → Bool,
              (if isActiveAnc g.1 ∧ r ≤ x.val ∧ g.1 = g.1 ∧ x = g.2 then vecW g.1.tab y else 0) ^ 2 =
            if x = g.2 then ∑ y : Fin n → Bool, vecW g.1.tab y ^ 2 else 0 := by
          intro x; by_cases hx : x = g.2
          · subst hx; simp [hact_g.1, hact_g.2]
          · simp [hx]
        rw [Finset.sum_congr rfl (fun x _ => hx x)]; simp
      · rw [if_neg ha]; apply Finset.sum_eq_zero; intro q _; simp [ha]
    rw [Finset.sum_congr rfl (fun a _ => ha a)]; simp
    exact vecW_norm_sq g.1.tab

lemma reflWcMat_unitary (r n : Nat) : (reflWcMat r n)ᴴ * reflWcMat r n = 1 := by
  apply blockDiffMat_unitary
  · intro g p hne
    rw [if_neg]; intro h
    apply hne; rcases p with ⟨a, x, y⟩; unfold step2aBlock; dsimp only at h ⊢
    rw [if_pos ⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2]
  · intro g ⟨⟨a₀, x₀, y₀⟩, hp₀⟩
    unfold step2aBlock at hp₀
    dsimp only at hp₀
    split_ifs at hp₀ with hact
    have hg : (a₀, x₀) = g := Option.some.inj hp₀
    have hact_g : isActiveAnc g.1 = true ∧ r ≤ g.2.val := by rw [← hg]; exact hact
    have hlt : (spanW g.1.tab).card < 2 ^ n := ((isActiveAnc_iff g.1).mp hact_g.1).2.2
    rw [Fintype.sum_prod_type]
    have ha : ∀ a : SupAnc r n,
        ∑ q : Fin (2 ^ n) × (Fin n → Bool),
          (if isActiveAnc a ∧ r ≤ q.1.val ∧ a = g.1 ∧ q.1 = g.2 then vecWc g.1.tab q.2 else 0) ^ 2 =
        if a = g.1 then ∑ y : Fin n → Bool, vecWc g.1.tab y ^ 2 else 0 := by
      intro a; by_cases ha : a = g.1
      · subst ha; rw [if_pos rfl, Fintype.sum_prod_type]
        have hx : ∀ x : Fin (2 ^ n),
            ∑ y : Fin n → Bool,
              (if isActiveAnc g.1 ∧ r ≤ x.val ∧ g.1 = g.1 ∧ x = g.2 then vecWc g.1.tab y else 0) ^ 2 =
            if x = g.2 then ∑ y : Fin n → Bool, vecWc g.1.tab y ^ 2 else 0 := by
          intro x; by_cases hx : x = g.2
          · subst hx; simp [hact_g.1, hact_g.2]
          · simp [hx]
        rw [Finset.sum_congr rfl (fun x _ => hx x)]; simp
      · rw [if_neg ha]; apply Finset.sum_eq_zero; intro q _; simp [ha]
    rw [Finset.sum_congr rfl (fun a _ => ha a)]; simp
    exact vecWc_norm_sq hlt

lemma diagSignMat_unitary (r n : Nat) : (diagSignMat r n)ᴴ * diagSignMat r n = 1 := by
  ext p q
  simp only [Matrix.mul_apply, conjTranspose_apply, diagSignMat, Matrix.one_apply]
  have hterm : ∀ m : SupIdx r n,
      star (if m = p then (if isActiveAnc m.1 ∧ r ≤ m.2.1.val then (-1 : ℂ) else 1) else 0) *
      (if m = q then (if isActiveAnc m.1 ∧ r ≤ m.2.1.val then (-1 : ℂ) else 1) else 0) =
      if m = p then (if p = q then (1 : ℂ) else 0) else 0 := by
    intro m
    by_cases h1 : m = p
    · subst h1
      by_cases h2 : m = q
      · subst h2; split_ifs <;> simp
      · simp [h2]
    · simp [h1]
  simp_rw [hterm]; simp

lemma step2aMat_unitary (r n : Nat) : (step2aMat r n)ᴴ * step2aMat r n = 1 :=
  unitary_mul (unitary_mul (diagSignMat_unitary r n) (reflWMat_unitary r n)) (reflWcMat_unitary r n)

/-- Phase-2 Step 2b: 2×2 orthogonal unitary `V_none(s)` on `span(|activeAnc tab, u_rem, W⟩, |activeAnc tab, u_rem, +_W⟩)`
    for every active table `tab`, acting as identity on the orthogonal complement! -/
abbrev ActiveTab (r n : Nat) := { tab : Fin r → (Fin n → Bool) // isActiveAnc (activeAnc tab) = true }

noncomputable def vecN0 {r n : Nat} (k : ActiveTab r n) (p : SupIdx r n) : ℝ :=
  if p.1 = activeAnc k.val ∧ r ≤ p.2.1.val then
    (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * vecW k.val p.2.2
  else 0

noncomputable def vecNp {r n : Nat} (k : ActiveTab r n) (p : SupIdx r n) : ℝ :=
  if p.1 = activeAnc k.val ∧ r ≤ p.2.1.val then
    (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * vecWc k.val p.2.2
  else 0

def step2bC11 (_k s : Nat) : ℝ := if s = 0 then 0 else -1
def step2bC12 (_k s : Nat) : ℝ := if s = 0 then 1 else 0
def step2bC21 (_k s : Nat) : ℝ := if s = 0 then 1 else 0
def step2bC22 (k s : Nat) : ℝ := if s = 0 then 0 else if s + 1 < k then -1 else 1

noncomputable def step2bMat (r n k s : Nat) : Matrix (SupIdx r n) (SupIdx r n) ℂ :=
  ortho2DMat (@vecN0 r n) (@vecNp r n)
    (fun _ => step2bC11 k s) (fun _ => step2bC12 k s)
    (fun _ => step2bC21 k s) (fun _ => step2bC22 k s)

lemma activeAnc_injective {r n : Nat} {t₁ t₂ : Fin r → (Fin n → Bool)}
    (h : activeAnc t₁ = activeAnc t₂) : t₁ = t₂ :=
  congrArg SupAnc.tab h

lemma step2bMat_unitary {r n : Nat} (hrN : r < 2 ^ n) (k s : Nat) :
    (step2bMat r n k s)ᴴ * step2bMat r n k s = 1 := by
  have hNrem_pos : (0 : ℝ) < ((2 ^ n - r : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ n - r)
  have hsN : (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) ^ 2 = 1 / ((2 ^ n - r : Nat) : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hNrem_pos)]
  apply ortho2DMat_unitary
  · intro k₁ k₂
    by_cases hk : k₁ = k₂
    · subst hk; rw [if_pos rfl, Fintype.sum_prod_type]
      have ha : ∀ a : SupAnc r n,
          ∑ q : Fin (2 ^ n) × (Fin n → Bool), vecN0 k₁ (a, q.1, q.2) * vecN0 k₁ (a, q.1, q.2) =
          if a = activeAnc k₁.val then
            ∑ x : Fin (2 ^ n), if r ≤ x.val then 1 / ((2 ^ n - r : Nat) : ℝ) else 0
          else 0 := by
        intro a; by_cases ha : a = activeAnc k₁.val
        · subst ha; rw [if_pos rfl, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro x _
          by_cases hx : r ≤ x.val
          · rw [if_pos hx]
            have hpt : ∀ y : Fin n → Bool,
                vecN0 k₁ (activeAnc k₁.val, x, y) * vecN0 k₁ (activeAnc k₁.val, x, y) =
                (1 / ((2 ^ n - r : Nat) : ℝ)) * vecW k₁.val y ^ 2 := fun y => by
              unfold vecN0; rw [if_pos ⟨rfl, hx⟩]; rw [← sq, mul_pow, hsN]
            simp_rw [hpt, ← Finset.mul_sum, vecW_norm_sq, mul_one]
          · rw [if_neg hx]; apply Finset.sum_eq_zero; intro y _; unfold vecN0; simp [hx]
        · rw [if_neg ha]; apply Finset.sum_eq_zero; intro q _; unfold vecN0; simp [ha]
      simp only [ha, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, card_xRem hrN]
      field_simp [ne_of_gt hNrem_pos]
    · rw [if_neg hk]; apply Finset.sum_eq_zero; intro p _
      unfold vecN0
      by_cases h1 : p.1 = activeAnc k₁.val ∧ r ≤ p.2.1.val
      · have h2 : ¬ (p.1 = activeAnc k₂.val ∧ r ≤ p.2.1.val) := by
          intro h2; apply hk; exact Subtype.ext (activeAnc_injective (h1.1.symm.trans h2.1))
        rw [if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  · intro k₁ k₂
    by_cases hk : k₁ = k₂
    · subst hk; rw [if_pos rfl, Fintype.sum_prod_type]
      have hlt : (spanW k₁.val).card < 2 ^ n := ((isActiveAnc_iff (activeAnc k₁.val)).mp k₁.property).2.2
      have ha : ∀ a : SupAnc r n,
          ∑ q : Fin (2 ^ n) × (Fin n → Bool), vecNp k₁ (a, q.1, q.2) * vecNp k₁ (a, q.1, q.2) =
          if a = activeAnc k₁.val then
            ∑ x : Fin (2 ^ n), if r ≤ x.val then 1 / ((2 ^ n - r : Nat) : ℝ) else 0
          else 0 := by
        intro a; by_cases ha : a = activeAnc k₁.val
        · subst ha; rw [if_pos rfl, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro x _
          by_cases hx : r ≤ x.val
          · rw [if_pos hx]
            have hpt : ∀ y : Fin n → Bool,
                vecNp k₁ (activeAnc k₁.val, x, y) * vecNp k₁ (activeAnc k₁.val, x, y) =
                (1 / ((2 ^ n - r : Nat) : ℝ)) * vecWc k₁.val y ^ 2 := fun y => by
              unfold vecNp; rw [if_pos ⟨rfl, hx⟩]; rw [← sq, mul_pow, hsN]
            simp_rw [hpt, ← Finset.mul_sum, vecWc_norm_sq hlt, mul_one]
          · rw [if_neg hx]; apply Finset.sum_eq_zero; intro y _; unfold vecNp; simp [hx]
        · rw [if_neg ha]; apply Finset.sum_eq_zero; intro q _; unfold vecNp; simp [ha]
      simp only [ha, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, card_xRem hrN]
      field_simp [ne_of_gt hNrem_pos]
    · rw [if_neg hk]; apply Finset.sum_eq_zero; intro p _
      unfold vecNp
      by_cases h1 : p.1 = activeAnc k₁.val ∧ r ≤ p.2.1.val
      · have h2 : ¬ (p.1 = activeAnc k₂.val ∧ r ≤ p.2.1.val) := by
          intro h2; apply hk; exact Subtype.ext (activeAnc_injective (h1.1.symm.trans h2.1))
        rw [if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  · intro k₁ k₂
    apply Finset.sum_eq_zero; intro p _
    unfold vecN0 vecNp
    split_ifs with h1 h2
    · have hk : k₁.val = k₂.val := activeAnc_injective (h1.1.symm.trans h2.1)
      rw [hk]
      have := vecW_mul_vecWc k₂.val p.2.2
      calc (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) * vecW k₂.val p.2.2) *
            (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) * vecWc k₂.val p.2.2)
          = (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) ^ 2 * (vecW k₂.val p.2.2 * vecWc k₂.val p.2.2) := by ring
        _ = 0 := by rw [this, mul_zero]
    · ring
    · ring
    · ring
  · intro _; unfold step2bC11 step2bC21; split_ifs <;> norm_num
  · intro _; unfold step2bC12 step2bC22; split_ifs <;> norm_num
  · intro _; unfold step2bC11 step2bC12 step2bC21 step2bC22; split_ifs <;> norm_num

/-- End of Phase 2 (`s = k - 1`): swaps `y ↔ a.y_save` when `a.done = false` so `y` becomes `0^n`
    ready for the Phase-3 literal XOR verification query! -/
def swapYSaveInv {r n : Nat} : SupIdx r n → SupIdx r n :=
  fun ⟨a, x, y⟩ => if !a.done then ({ a with y_save := y }, x, a.y_save) else (a, x, y)

lemma swapYSaveInv_invol {r n : Nat} (p : SupIdx r n) : swapYSaveInv (swapYSaveInv p) = p := by
  rcases p with ⟨a, x, y⟩
  unfold swapYSaveInv
  cases a; rename_i tab ys xs yf d; cases d <;> simp

noncomputable def swapYSaveMat (r n : Nat) : Matrix (SupIdx r n) (SupIdx r n) ℂ :=
  permMat (@swapYSaveInv r n)

lemma swapYSaveMat_unitary (r n : Nat) : (swapYSaveMat r n)ᴴ * swapYSaveMat r n = 1 :=
  permMat_unitary _ swapYSaveInv_invol

/-- Phase 3 readout involution: swaps `x ↔ a.x_save` and `y ↔ a.y_found` when `a.done = false`. -/
def phase3ReadoutInv {r n : Nat} : SupIdx r n → SupIdx r n :=
  fun ⟨a, x, y⟩ =>
    if !a.done then ({ a with x_save := x, y_found := y }, a.x_save, a.y_found) else (a, x, y)

lemma phase3ReadoutInv_invol {r n : Nat} (p : SupIdx r n) :
    phase3ReadoutInv (phase3ReadoutInv p) = p := by
  rcases p with ⟨a, x, y⟩
  unfold phase3ReadoutInv
  cases a; rename_i tab ys xs yf d; cases d <;> simp

noncomputable def phase3ReadoutMat (r n : Nat) : Matrix (SupIdx r n) (SupIdx r n) ℂ :=
  permMat (@phase3ReadoutInv r n)

lemma phase3ReadoutMat_unitary (r n : Nat) : (phase3ReadoutMat r n)ᴴ * phase3ReadoutMat r n = 1 :=
  permMat_unitary _ phase3ReadoutInv_invol

/-- **Complete `T = r + k + 1`-Query H-Independent Algorithm Unitary Sequence `supAlgUnitary`:**
    - `t < r - 1`: `phase1LoadMat hrN t`
    - `t = r - 1`: `phase1PrepMat hrN * phase1FlagMat * phase1LoadMat hrN (r - 1)`
    - `r ≤ t < r + k - 1`: `step2bMat r n k (t - r) * step2aMat r n`
    - `t = r + k - 1`: `swapYSaveMat r n * step2bMat r n k (k - 1)`
    - `t = r + k`: `phase3ReadoutMat r n`
    - `t > r + k`: `1` (identity) -/
noncomputable def supAlgUnitary {r k n : Nat} (_hr1 : 1 ≤ r) (_hk2 : 2 ≤ k) (hrN : r < 2 ^ n)
    (t : Nat) : Matrix (SupIdx r n) (SupIdx r n) ℂ :=
  if h1 : t < r - 1 then
    phase1LoadMat hrN t (by omega)
  else if h2 : t = r - 1 then
    phase1PrepMat hrN * phase1FlagMat r n * phase1LoadMat hrN (r - 1) (by omega)
  else if t < r + k - 1 then
    step2bMat r n k (t - r) * step2aMat r n
  else if t = r + k - 1 then
    swapYSaveMat r n * step2bMat r n k (k - 1)
  else if t = r + k then
    phase3ReadoutMat r n
  else
    1

theorem supAlgUnitary_unitary {r k n : Nat} (hr1 : 1 ≤ r) (hk2 : 2 ≤ k) (hrN : r < 2 ^ n) (t : Nat) :
    (supAlgUnitary hr1 hk2 hrN t)ᴴ * supAlgUnitary hr1 hk2 hrN t = 1 := by
  unfold supAlgUnitary
  split_ifs
  · exact phase1LoadMat_unitary hrN t _
  · exact unitary_mul (unitary_mul (phase1PrepMat_unitary hrN) (phase1FlagMat_unitary r n))
      (phase1LoadMat_unitary hrN (r - 1) _)
  · exact unitary_mul (step2bMat_unitary hrN k (t - r)) (step2aMat_unitary r n)
  · exact unitary_mul (swapYSaveMat_unitary r n) (step2bMat_unitary hrN k (k - 1))
  · exact phase3ReadoutMat_unitary r n
  · simp

/-- Deterministic collision-extraction map `supOut hrN : SupAnc r n → Fin (2^n) × Fin (2^n)`. -/
noncomputable def supOut {r n : Nat} (hrN : r < 2 ^ n) (a : SupAnc r n) : Fin (2 ^ n) × Fin (2 ^ n) :=
  if h : ∃ p : Fin r × Fin r, p.1 ≠ p.2 ∧ a.tab p.1 = a.tab p.2 then
    let p := Classical.choose h
    (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)
  else if h2 : ∃ i : Fin r, a.tab i = a.y_found then
    let i := Classical.choose h2
    (⟨i.val, by omega⟩, a.x_save)
  else
    (⟨0, Nat.one_le_two_pow⟩, ⟨0, Nat.one_le_two_pow⟩)

/-! ### Part 4: Exact `tab`-Conditioned Global 5-Vector Bridge & Master Lower Bound -/

/-- Pure algorithm-register execution on a SINGLE fixed oracle truth table `H : X → (Fin n → Bool)`. -/
noncomputable def execSingleH {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (n : Nat)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ)
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ)
    (H : X → (Fin n → Bool)) : Nat → (AlgIdx A X (Fin n → Bool) → ℂ)
  | 0 => v₀
  | t + 1 => fun p => ∑ q : AlgIdx A X (Fin n → Bool),
      U t p q * execSingleH n U v₀ H t (q.1, q.2.1, xorVec q.2.2 (H q.2.1))

/-- Collision-finding probability on a single fixed oracle `H`. -/
noncomputable def singleHCollProb {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    {n : Nat} (out : A → X × X) (H : X → (Fin n → Bool))
    (φ : AlgIdx A X (Fin n → Bool) → ℂ) : ℝ :=
  ∑ p : AlgIdx A X (Fin n → Bool),
    if (out p.1).1 ≠ (out p.1).2 ∧ H (out p.1).1 = H (out p.1).2 then ‖φ p‖ ^ 2 else 0

lemma execStdBitstringXorQROM_eq_execSingleH {A X : Type*} [Fintype A] [DecidableEq A]
    [Fintype X] [DecidableEq X] (n : Nat)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ)
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (T : Nat)
    (a : A) (x : X) (y : Fin n → Bool) (H : X → (Fin n → Bool)) :
    execStdBitstringXorQROM n U (applyAlgUnitary 1 (uniformInitState v₀)) T ⟨a, x, y, H⟩ =
      ((1 / Real.sqrt (Fintype.card (X → (Fin n → Bool))) : ℝ) : ℂ) *
        execSingleH n U v₀ H T (a, x, y) := by
  induction T generalizing a x y with
  | zero =>
    unfold execStdBitstringXorQROM applyAlgUnitary uniformInitState execSingleH
    dsimp only
    have hprod : (∏ _k : X, (1 / Real.sqrt (Fintype.card (Fin n → Bool)) : ℝ)) =
        1 / Real.sqrt (Fintype.card (X → (Fin n → Bool))) := by
      rw [Finset.prod_const, Finset.card_univ, div_pow, one_pow]
      congr 1
      have hnn : 0 ≤ Real.sqrt (Fintype.card (Fin n → Bool)) ^ Fintype.card X := by positivity
      have hsq : (Real.sqrt (Fintype.card (Fin n → Bool)) ^ Fintype.card X) ^ 2 =
          (Fintype.card (X → (Fin n → Bool)) : ℝ) := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _), ← Nat.cast_pow, ← Fintype.card_fun]
      rw [← hsq, Real.sqrt_sq hnn]
    simp_rw [hprod]
    have hpt : ∀ p : AlgIdx A X (Fin n → Bool),
        (1 : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (a, x, y) p *
          (v₀ p * ((1 / Real.sqrt (Fintype.card (X → (Fin n → Bool))) : ℝ) : ℂ)) =
        if p = (a, x, y) then
          ((1 / Real.sqrt (Fintype.card (X → (Fin n → Bool))) : ℝ) : ℂ) * v₀ p
        else 0 := fun p => by
      simp only [Matrix.one_apply]
      by_cases hp : p = (a, x, y)
      · subst hp; simp [mul_comm]
      · simp [hp, Ne.symm hp]
    rw [Finset.sum_congr rfl (fun p _ => hpt p)]; simp
  | succ t ih =>
    simp only [execStdBitstringXorQROM, applyAlgUnitary, stdBitstringXorOracle, execSingleH]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _
    change U t (a, x, y) q *
      execStdBitstringXorQROM n U (applyAlgUnitary 1 (uniformInitState v₀)) t
        ⟨q.1, q.2.1, xorVec q.2.2 (H q.2.1), H⟩ = _
    rw [ih q.1 q.2.1 (xorVec q.2.2 (H q.2.1))]
    ring

lemma stdCollisionFindProb_eq_avg_singleH {A X : Type*} [Fintype A] [DecidableEq A]
    [Fintype X] [DecidableEq X] (n : Nat)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ)
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (T : Nat) (out : A → X × X) :
    stdCollisionFindProb out
        (execStdBitstringXorQROM n U (applyAlgUnitary 1 (uniformInitState v₀)) T) =
      (1 / (Fintype.card (X → (Fin n → Bool)) : ℝ)) *
        ∑ H : X → (Fin n → Bool), singleHCollProb out H (execSingleH n U v₀ H T) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (X → (Fin n → Bool)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hnorm_c : ‖((1 / Real.sqrt (Fintype.card (X → (Fin n → Bool))) : ℝ) : ℂ)‖ ^ 2 =
      1 / (Fintype.card (X → (Fin n → Bool)) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, _root_.abs_of_nonneg (by positivity),
      div_pow, one_pow, Real.sq_sqrt (le_of_lt hcard_pos)]
  unfold stdCollisionFindProb singleHCollProb
  rw [Finset.mul_sum]
  have hrew_lhs :
      ∑ a : A, ∑ x : X, ∑ y : Fin n → Bool, ∑ H : X → (Fin n → Bool),
          (if (out a).1 ≠ (out a).2 ∧ H (out a).1 = H (out a).2 then
            ‖execStdBitstringXorQROM n U (applyAlgUnitary 1 (uniformInitState v₀)) T ⟨a, x, y, H⟩‖ ^ 2
          else 0) =
      ∑ p : AlgIdx A X (Fin n → Bool), ∑ H : X → (Fin n → Bool),
          (if (out p.1).1 ≠ (out p.1).2 ∧ H (out p.1).1 = H (out p.1).2 then
            (1 / (Fintype.card (X → (Fin n → Bool)) : ℝ)) * ‖execSingleH n U v₀ H T p‖ ^ 2
          else 0) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro H _
    rw [execStdBitstringXorQROM_eq_execSingleH, norm_mul, mul_pow, hnorm_c]
  rw [hrew_lhs, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro H _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro p _
  split_ifs <;> ring

lemma singleH_step_norm_sq {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    {n : Nat} (U : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ)
    (hU : Uᴴ * U = 1) (H : X → (Fin n → Bool)) (φ : AlgIdx A X (Fin n → Bool) → ℂ) :
    ∑ p : AlgIdx A X (Fin n → Bool),
        ‖∑ q : AlgIdx A X (Fin n → Bool), U p q * φ (q.1, q.2.1, xorVec q.2.2 (H q.2.1))‖ ^ 2 =
      ∑ p : AlgIdx A X (Fin n → Bool), ‖φ p‖ ^ 2 := by
  rw [unitary_mulVec_norm_sq U hU (fun q => φ (q.1, q.2.1, xorVec q.2.2 (H q.2.1)))]
  let e : AlgIdx A X (Fin n → Bool) ≃ AlgIdx A X (Fin n → Bool) :=
    { toFun := fun q => (q.1, q.2.1, xorVec q.2.2 (H q.2.1))
      invFun := fun q => (q.1, q.2.1, xorVec q.2.2 (H q.2.1))
      left_inv := fun ⟨a, x, y⟩ => by simp [xorVec_cancel_right]
      right_inv := fun ⟨a, x, y⟩ => by simp [xorVec_cancel_right] }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma matrix_mulVec_mul {ι : Type*} [Fintype ι]
    (U V : Matrix ι ι ℂ) (φ : ι → ℂ) (p : ι) :
    ∑ q : ι, (U * V) p q * φ q = ∑ r : ι, U p r * (∑ q : ι, V r q * φ q) := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro q _; ring

/-- Prefix table `tab = (H(0), …, H(r-1))` extracted from `H : Fin (2^n) → (Fin n → Bool)`. -/
def prefixTab {r n : Nat} (hrN : r < 2 ^ n) (H : Fin (2 ^ n) → (Fin n → Bool)) :
    Fin r → (Fin n → Bool) :=
  fun i => H ⟨i.val, by omega⟩

/-- Partial table loaded after `t ≤ r` Phase-1 queries. -/
def partialTab {r n : Nat} (hrN : r < 2 ^ n) (H : Fin (2 ^ n) → (Fin n → Bool)) (t : Nat) :
    Fin r → (Fin n → Bool) :=
  fun i => if i.val < t then H ⟨i.val, by omega⟩ else zeroY n

lemma partialTab_zero {r n : Nat} (hrN : r < 2 ^ n) (H : Fin (2 ^ n) → (Fin n → Bool)) :
    partialTab hrN H 0 = fun _ => zeroY n := by
  funext i; unfold partialTab; simp

lemma partialTab_succ {r n : Nat} (hrN : r < 2 ^ n) (H : Fin (2 ^ n) → (Fin n → Bool))
    {t : Nat} (ht : t < r) :
    Function.update (partialTab hrN H t) ⟨t, ht⟩ (H ⟨t, by omega⟩) = partialTab hrN H (t + 1) := by
  funext i; unfold partialTab
  by_cases hi : i = ⟨t, ht⟩
  · subst hi; simp
  · have hne : i.val ≠ t := fun h => hi (Fin.ext h)
    rw [Function.update_of_ne hi]
    by_cases hlt : i.val < t
    · have hlt' : i.val < t + 1 := by omega
      rw [if_pos hlt, if_pos hlt']
    · have hlt' : ¬ i.val < t + 1 := by omega
      rw [if_neg hlt, if_neg hlt']

lemma partialTab_r {r n : Nat} (hrN : r < 2 ^ n) (H : Fin (2 ^ n) → (Fin n → Bool)) :
    partialTab hrN H r = prefixTab hrN H := by
  funext i; unfold partialTab prefixTab; rw [if_pos i.isLt]

/-- Exact Phase-1 table-loading trajectory for every `t ≤ r - 1` (single basis ket, ZERO error!). -/
lemma execSingleH_phase1_load {r k n : Nat} (hr1 : 1 ≤ r) (hk2 : 2 ≤ k) (hrN : r < 2 ^ n)
    (H : Fin (2 ^ n) → (Fin n → Bool)) :
    ∀ (t : Nat) (ht : t ≤ r - 1),
      execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) H t =
        fun p => if p = (⟨partialTab hrN H t, zeroY n, ⟨0, Nat.one_le_two_pow⟩, zeroY n, false⟩,
                         ⟨t, by omega⟩, zeroY n) then 1 else 0 := by
  intro t
  induction t with
  | zero =>
    intro _; funext p; unfold execSingleH supInitVec supAnc0; rw [partialTab_zero]
  | succ t ih =>
    intro ht1
    have ht_lt : t < r - 1 := by omega
    have ht_lt2 : t < 2 ^ n := by omega
    have ht1_lt2 : t + 1 < 2 ^ n := by omega
    funext p
    unfold execSingleH
    have hU : supAlgUnitary hr1 hk2 hrN t = phase1LoadMat hrN t (by omega) := by
      unfold supAlgUnitary; rw [dif_pos ht_lt]
    rw [hU]
    unfold phase1LoadMat
    rw [permMat_mulVec _ (phase1LoadInv_invol hrN t (by omega))]
    rw [ih (by omega)]
    set q0 : SupIdx r n := (⟨partialTab hrN H t, zeroY n, ⟨0, Nat.one_le_two_pow⟩, zeroY n, false⟩,
                            ⟨t, ht_lt2⟩, zeroY n)
    set q1 : SupIdx r n := (⟨partialTab hrN H (t + 1), zeroY n, ⟨0, Nat.one_le_two_pow⟩, zeroY n, false⟩,
                            ⟨t + 1, ht1_lt2⟩, zeroY n)
    have hiff : ((phase1LoadInv hrN t (by omega) p).1, (phase1LoadInv hrN t (by omega) p).2.1,
        xorVec (phase1LoadInv hrN t (by omega) p).2.2 (H (phase1LoadInv hrN t (by omega) p).2.1)) = q0 ↔
        p = q1 := by
      constructor
      · intro heq
        have hstep : phase1LoadInv hrN t (by omega) p =
            (q0.1, q0.2.1, xorVec q0.2.2 (H q0.2.1)) := by
          rcases hpi : phase1LoadInv hrN t (by omega) p with ⟨a', x', y'⟩
          rw [hpi] at heq
          have ha' : a' = q0.1 := congrArg Prod.fst heq
          have hx' : x' = q0.2.1 := congrArg (fun z => z.2.1) heq
          have hy' : xorVec y' (H x') = q0.2.2 := congrArg (fun z => z.2.2) heq
          subst ha'; subst hx'
          have hy'' : y' = xorVec q0.2.2 (H q0.2.1) := by
            rw [← hy', xorVec_cancel_right]
          subst hy''; rfl
        have hp_eq := congrArg (phase1LoadInv hrN t (by omega)) hstep
        rw [phase1LoadInv_invol] at hp_eq
        rw [hp_eq]
        unfold phase1LoadInv q0 q1
        dsimp only
        rw [xorVec_zero_left, partialTab_succ hrN H (by omega)]
        have hpt0 : partialTab hrN H t ⟨t, by omega⟩ = zeroY n := by unfold partialTab; simp
        have hsw : swapFin (⟨t, ht_lt2⟩ : Fin (2 ^ n)) ⟨t + 1, ht1_lt2⟩ ⟨t, ht_lt2⟩ = ⟨t + 1, ht1_lt2⟩ := by
          unfold swapFin; simp
        rw [hpt0, hsw]
      · intro hp; subst hp
        unfold phase1LoadInv q0 q1; dsimp only
        have hsw : swapFin (⟨t, ht_lt2⟩ : Fin (2 ^ n)) ⟨t + 1, ht1_lt2⟩ ⟨t + 1, ht1_lt2⟩ = ⟨t, ht_lt2⟩ := by
          unfold swapFin
          have hne : (⟨t + 1, ht1_lt2⟩ : Fin (2 ^ n)) ≠ ⟨t, ht_lt2⟩ := by
            intro h; have hv := congrArg (fun z : Fin (2 ^ n) => z.val) h; dsimp only at hv; omega
          rw [if_neg hne, if_pos rfl]
        have hval : partialTab hrN H (t + 1) ⟨t, by omega⟩ = H ⟨t, ht_lt2⟩ := by
          unfold partialTab; simp
        have hupd : Function.update (partialTab hrN H (t + 1)) ⟨t, by omega⟩ (zeroY n) = partialTab hrN H t := by
          funext i; unfold partialTab
          by_cases hi : i = ⟨t, by omega⟩
          · subst hi; simp
          · have hne : i.val ≠ t := fun h => hi (Fin.ext h)
            rw [Function.update_of_ne hi]
            by_cases hlt : i.val < t
            · rw [if_pos (by omega : i.val < t + 1), if_pos hlt]
            · rw [if_neg (by omega : ¬ i.val < t + 1), if_neg hlt]
        rw [hsw, hval, hupd, xorVec_self]
    change (if ((phase1LoadInv hrN t (by omega) p).1, (phase1LoadInv hrN t (by omega) p).2.1,
        xorVec (phase1LoadInv hrN t (by omega) p).2.2 (H (phase1LoadInv hrN t (by omega) p).2.1)) = q0 then (1 : ℂ) else 0) =
      if p = q1 then 1 else 0
    by_cases h : p = q1
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]

/-- Exact state after Phase 1 (`r` queries) on ANY `H`:
    - if `hasTabColl (prefixTab hrN H) = true`: single ket with `done = true, tab = prefixTab hrN H`,
    - if `hasTabColl (prefixTab hrN H) = false` and `(spanW (prefixTab hrN H)).card < 2^n`:
      exact `|activeAnc tab⟩ ⊗ |prepTarget tab⟩`! -/
lemma execSingleH_after_phase1 {r k n : Nat} (hr1 : 1 ≤ r) (hk2 : 2 ≤ k) (hrN : r < 2 ^ n)
    (H : Fin (2 ^ n) → (Fin n → Bool)) :
    (hasTabColl (prefixTab hrN H) = true →
      execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) H r =
        fun p => if p = (⟨prefixTab hrN H, zeroY n, ⟨0, Nat.one_le_two_pow⟩, zeroY n, true⟩,
                         ⟨r, hrN⟩, zeroY n) then 1 else 0) ∧
    (hasTabColl (prefixTab hrN H) = false → (spanW (prefixTab hrN H)).card < 2 ^ n →
      execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) H r =
        fun p => if p.1 = activeAnc (prefixTab hrN H) then
          (prepTarget (prefixTab hrN H) p.2.1 p.2.2 : ℂ) else 0) := by
  have hr_eq : r = (r - 1) + 1 := by omega
  have hr1_lt : r - 1 < 2 ^ n := by omega
  have hU : supAlgUnitary hr1 hk2 hrN (r - 1) =
      phase1PrepMat hrN * phase1FlagMat r n * phase1LoadMat hrN (r - 1) (by omega) := by
    unfold supAlgUnitary
    rw [dif_neg (by omega), dif_pos rfl]
  set φ_pre := fun q : SupIdx r n =>
    execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) H (r - 1) (q.1, q.2.1, xorVec q.2.2 (H q.2.1))
  set φ_load := fun q : SupIdx r n => ∑ s : SupIdx r n, phase1LoadMat hrN (r - 1) (by omega) q s * φ_pre s
  set φ_flag := fun q : SupIdx r n => ∑ s : SupIdx r n, phase1FlagMat r n q s * φ_load s
  have hstep_eq : ∀ p : SupIdx r n,
      execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) H r p =
        ∑ q : SupIdx r n, phase1PrepMat hrN p q * φ_flag q := fun p => by
    have hrew : execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) H r p =
        execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) H ((r - 1) + 1) p :=
      congrFun (congrArg (execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) H) hr_eq) p
    rw [hrew]; unfold execSingleH
    rw [hU, matrix_mulVec_mul, matrix_mulVec_mul]
  -- Compute `φ_load` identically!
  have hφ_load : ∀ p : SupIdx r n,
      φ_load p = if p = (activeAnc (prefixTab hrN H), ⟨r, hrN⟩, zeroY n) then 1 else 0 := by
    intro p
    dsimp only [φ_load, φ_pre]
    unfold phase1LoadMat
    rw [permMat_mulVec _ (phase1LoadInv_invol hrN (r - 1) (by omega))]
    rw [execSingleH_phase1_load hr1 hk2 hrN H (r - 1) (le_refl _)]
    set q0 : SupIdx r n := (⟨partialTab hrN H (r - 1), zeroY n, ⟨0, Nat.one_le_two_pow⟩, zeroY n, false⟩,
                            ⟨r - 1, hr1_lt⟩, zeroY n)
    set q1 : SupIdx r n := (activeAnc (prefixTab hrN H), ⟨r, hrN⟩, zeroY n)
    have hiff : ((phase1LoadInv hrN (r - 1) (by omega) p).1, (phase1LoadInv hrN (r - 1) (by omega) p).2.1,
        xorVec (phase1LoadInv hrN (r - 1) (by omega) p).2.2 (H (phase1LoadInv hrN (r - 1) (by omega) p).2.1)) = q0 ↔
        p = q1 := by
      constructor
      · intro heq
        have hstep : phase1LoadInv hrN (r - 1) (by omega) p =
            (q0.1, q0.2.1, xorVec q0.2.2 (H q0.2.1)) := by
          rcases hpi : phase1LoadInv hrN (r - 1) (by omega) p with ⟨a', x', y'⟩
          rw [hpi] at heq
          have ha' : a' = q0.1 := congrArg Prod.fst heq
          have hx' : x' = q0.2.1 := congrArg (fun z => z.2.1) heq
          have hy' : xorVec y' (H x') = q0.2.2 := congrArg (fun z => z.2.2) heq
          subst ha'; subst hx'
          have hy'' : y' = xorVec q0.2.2 (H q0.2.1) := by rw [← hy', xorVec_cancel_right]
          subst hy''; rfl
        have hp_eq := congrArg (phase1LoadInv hrN (r - 1) (by omega)) hstep
        rw [phase1LoadInv_invol] at hp_eq
        rw [hp_eq]
        unfold phase1LoadInv q0 q1 activeAnc; dsimp only
        rw [xorVec_zero_left, partialTab_succ hrN H (by omega)]
        have hpt0 : partialTab hrN H (r - 1) ⟨r - 1, by omega⟩ = zeroY n := by unfold partialTab; simp
        have hsw : swapFin (⟨r - 1, hr1_lt⟩ : Fin (2 ^ n)) ⟨r - 1 + 1, by omega⟩ ⟨r - 1, hr1_lt⟩ = ⟨r, hrN⟩ := by
          unfold swapFin; rw [if_pos rfl]; exact Fin.ext (by dsimp only; omega)
        have hpr : partialTab hrN H (r - 1 + 1) = prefixTab hrN H := by
          have : r - 1 + 1 = r := by omega
          rw [this, partialTab_r]
        rw [hpt0, hsw, hpr]
      · intro hp; subst hp
        unfold phase1LoadInv q0 q1 activeAnc; dsimp only
        have hsw : swapFin (⟨r - 1, hr1_lt⟩ : Fin (2 ^ n)) ⟨r - 1 + 1, by omega⟩ ⟨r, hrN⟩ = ⟨r - 1, hr1_lt⟩ := by
          unfold swapFin
          have hne : (⟨r, hrN⟩ : Fin (2 ^ n)) ≠ ⟨r - 1, hr1_lt⟩ := by
            intro h; have hv := congrArg (fun z : Fin (2 ^ n) => z.val) h; dsimp only at hv; omega
          have heq' : (⟨r, hrN⟩ : Fin (2 ^ n)) = ⟨r - 1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [if_neg hne, if_pos heq']
        have hval : prefixTab hrN H ⟨r - 1, by omega⟩ = H ⟨r - 1, hr1_lt⟩ := rfl
        have hupd : Function.update (prefixTab hrN H) ⟨r - 1, by omega⟩ (zeroY n) = partialTab hrN H (r - 1) := by
          funext i; unfold prefixTab partialTab
          by_cases hi : i = ⟨r - 1, by omega⟩
          · subst hi; simp
          · have hlt : i.val < r - 1 := by
              have hne : i.val ≠ r - 1 := fun h => hi (Fin.ext h)
              have := i.isLt; omega
            rw [Function.update_of_ne hi, if_pos hlt]
        rw [hsw, hval, hupd, xorVec_self]
    change (if ((phase1LoadInv hrN (r - 1) (by omega) p).1, (phase1LoadInv hrN (r - 1) (by omega) p).2.1,
        xorVec (phase1LoadInv hrN (r - 1) (by omega) p).2.2 (H (phase1LoadInv hrN (r - 1) (by omega) p).2.1)) = q0 then (1 : ℂ) else 0) =
      if p = q1 then 1 else 0
    by_cases h : p = q1
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  constructor
  · intro hcoll
    funext p; rw [hstep_eq p]
    have hφ_flag : ∀ q : SupIdx r n,
        φ_flag q = if q = (⟨prefixTab hrN H, zeroY n, ⟨0, Nat.one_le_two_pow⟩, zeroY n, true⟩,
                           ⟨r, hrN⟩, zeroY n) then 1 else 0 := by
      intro q; dsimp only [φ_flag]; unfold phase1FlagMat
      rw [permMat_mulVec _ phase1FlagInv_invol, hφ_load]
      set q2 : SupIdx r n := (⟨prefixTab hrN H, zeroY n, ⟨0, Nat.one_le_two_pow⟩, zeroY n, true⟩, ⟨r, hrN⟩, zeroY n)
      have hiff : phase1FlagInv q = (activeAnc (prefixTab hrN H), ⟨r, hrN⟩, zeroY n) ↔ q = q2 := by
        constructor
        · intro heq
          have := congrArg phase1FlagInv heq
          rw [phase1FlagInv_invol] at this; rw [this]
          unfold phase1FlagInv activeAnc q2; dsimp only; rw [if_pos hcoll]; rfl
        · intro hq; subst hq; unfold phase1FlagInv activeAnc q2; dsimp only; rw [if_pos hcoll]; rfl
      by_cases h : q = q2
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (mt hiff.mp h), if_neg h]
    -- On `q2`, `done = true` so `prepBlock q2 = none`, hence `phase1PrepMat` fixes `q2` and leaves `p ≠ q2` unchanged!
    have hblock_q2 : prepBlock (⟨prefixTab hrN H, zeroY n, ⟨0, Nat.one_le_two_pow⟩, zeroY n, true⟩, ⟨r, hrN⟩, zeroY n) = none := by
      unfold prepBlock isActiveAnc; simp
    unfold phase1PrepMat
    cases hp : prepBlock p with
    | none =>
      rw [blockDiffMat_mulVec_none _ _ _ hp, hφ_flag]
    | some tab =>
      have hp_ne : p ≠ (⟨prefixTab hrN H, zeroY n, ⟨0, Nat.one_le_two_pow⟩, zeroY n, true⟩, ⟨r, hrN⟩, zeroY n) := by
        intro h; subst h; rw [hblock_q2] at hp; cases hp
      rw [if_neg hp_ne]
      rw [blockDiffMat_mulVec_some _ _ (fun tab' q hne => by
          unfold prepHouseVec; rw [if_neg]; intro h; apply hne
          rcases q with ⟨a, x, y⟩; unfold prepBlock; dsimp only at h ⊢; rw [if_pos ⟨h.2.1, h.2.2⟩, h.1]; rfl) _ hp]
      have hsum0 : ∑ q : SupIdx r n, ((prepHouseVec hrN tab q : ℝ) : ℂ) * φ_flag q = 0 := by
        apply Finset.sum_eq_zero; intro q _
        rw [hφ_flag q]
        by_cases hq : q = (⟨prefixTab hrN H, zeroY n, ⟨0, Nat.one_le_two_pow⟩, zeroY n, true⟩, ⟨r, hrN⟩, zeroY n)
        · subst hq; rw [if_pos rfl, mul_one]
          have h0 : prepHouseVec hrN tab (⟨prefixTab hrN H, zeroY n, ⟨0, Nat.one_le_two_pow⟩, zeroY n, true⟩, ⟨r, hrN⟩, zeroY n) = 0 := by
            unfold prepHouseVec isActiveAnc; simp
          rw [h0]; simp
        · rw [if_neg hq, mul_zero]
      rw [hsum0, mul_zero, zero_sub, hφ_flag p, if_neg hp_ne, neg_zero]
  · intro hnocoll hlt
    set tab := prefixTab hrN H
    have hinj : Function.Injective tab := (hasTabColl_eq_false_iff tab).mp hnocoll
    have hact_tab : isActiveAnc (activeAnc tab) = true :=
      (isActiveAnc_iff (activeAnc tab)).mpr ⟨rfl, hinj, hlt⟩
    have hφ_flag : ∀ q : SupIdx r n,
        φ_flag q = if q = (activeAnc tab, ⟨r, hrN⟩, zeroY n) then 1 else 0 := by
      intro q; dsimp only [φ_flag]; unfold phase1FlagMat
      rw [permMat_mulVec _ phase1FlagInv_invol, hφ_load]
      have hiff : phase1FlagInv q = (activeAnc tab, ⟨r, hrN⟩, zeroY n) ↔
          q = (activeAnc tab, ⟨r, hrN⟩, zeroY n) := by
        constructor
        · intro heq
          have := congrArg phase1FlagInv heq
          rw [phase1FlagInv_invol] at this; rw [this]
          unfold phase1FlagInv activeAnc; dsimp only; rw [if_neg (by simp [hnocoll])]
        · intro hq; subst hq; unfold phase1FlagInv activeAnc; dsimp only; rw [if_neg (by simp [hnocoll])]
      by_cases h : q = (activeAnc tab, ⟨r, hrN⟩, zeroY n)
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (mt hiff.mp h), if_neg h]
    funext p; rw [hstep_eq p]; unfold phase1PrepMat
    have hsupp : ∀ tab' q, prepBlock q ≠ some tab' → prepHouseVec hrN tab' q = 0 := by
      intro tab' q hne; unfold prepHouseVec; rw [if_neg]; intro h; apply hne
      rcases q with ⟨a, x, y⟩; unfold prepBlock; dsimp only at h ⊢; rw [if_pos ⟨h.2.1, h.2.2⟩, h.1]; rfl
    by_cases hp : p.1 = activeAnc tab ∧ r ≤ p.2.1.val
    · have hblk : prepBlock p = some tab := by
        rcases p with ⟨a, x, y⟩; dsimp only at hp; unfold prepBlock; dsimp only
        rw [if_pos ⟨hp.1 ▸ hact_tab, hp.2⟩, hp.1]; rfl
      rw [if_pos hp.1, blockDiffMat_mulVec_some _ _ hsupp _ hblk]
      have hsum : ∑ q : SupIdx r n, ((prepHouseVec hrN tab q : ℝ) : ℂ) * φ_flag q =
          (prepHouseVec hrN tab (activeAnc tab, ⟨r, hrN⟩, zeroY n) : ℂ) := by
        have hpt : ∀ q : SupIdx r n, ((prepHouseVec hrN tab q : ℝ) : ℂ) * φ_flag q =
            if q = (activeAnc tab, ⟨r, hrN⟩, zeroY n) then
              (prepHouseVec hrN tab (activeAnc tab, ⟨r, hrN⟩, zeroY n) : ℂ) else 0 := fun q => by
          rw [hφ_flag q]; split_ifs with hq
          · subst hq; simp
          · simp
        simp_rw [hpt]; simp
      rw [hsum, hφ_flag p]
      have hv_pos : 0 < prepTarget tab ⟨r, hrN⟩ (zeroY n) := prepTarget_at_r_zero_pos hrN tab
      set c_val := Real.sqrt (2 + 2 * prepTarget tab ⟨r, hrN⟩ (zeroY n))
      have hc_sq : c_val ^ 2 = 2 + 2 * prepTarget tab ⟨r, hrN⟩ (zeroY n) := Real.sq_sqrt (by linarith)
      have hc_ne : c_val ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
      have hu_p : prepHouseVec hrN tab p =
          ((if p.2.1 = ⟨r, hrN⟩ ∧ p.2.2 = zeroY n then (1 : ℝ) else 0) + prepTarget tab p.2.1 p.2.2) / c_val := by
        unfold prepHouseVec; rw [if_pos ⟨hp.1, hp.1 ▸ hact_tab, hp.2⟩]
      have hu_0 : prepHouseVec hrN tab (activeAnc tab, ⟨r, hrN⟩, zeroY n) =
          (1 + prepTarget tab ⟨r, hrN⟩ (zeroY n)) / c_val := by
        unfold prepHouseVec; rw [if_pos ⟨rfl, hact_tab, le_refl r⟩]; simp [c_val]
      rw [hu_p, hu_0]
      have he_eq : (if p = (activeAnc tab, ⟨r, hrN⟩, zeroY n) then (1 : ℂ) else 0) =
          (((if p.2.1 = ⟨r, hrN⟩ ∧ p.2.2 = zeroY n then (1 : ℝ) else 0) : ℝ) : ℂ) := by
        rcases p with ⟨a, x, y⟩; dsimp only at hp ⊢; rw [hp.1]
        by_cases hxy : x = ⟨r, hrN⟩ ∧ y = zeroY n
        · rw [if_pos (by simp [hxy.1, hxy.2]), if_pos hxy, Complex.ofReal_one]
        · rw [if_neg (by intro h; apply hxy; exact ⟨congrArg (fun z => z.2.1) h, congrArg (fun z => z.2.2) h⟩),
              if_neg hxy, Complex.ofReal_zero]
      rw [he_eq, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      congr 1
      set e_v : ℝ := if p.2.1 = ⟨r, hrN⟩ ∧ p.2.2 = zeroY n then 1 else 0
      calc 2 * ((e_v + prepTarget tab p.2.1 p.2.2) / c_val) * ((1 + prepTarget tab ⟨r, hrN⟩ (zeroY n)) / c_val) - e_v
          = (e_v + prepTarget tab p.2.1 p.2.2) * ((2 + 2 * prepTarget tab ⟨r, hrN⟩ (zeroY n)) / c_val ^ 2) - e_v := by ring
        _ = (e_v + prepTarget tab p.2.1 p.2.2) * 1 - e_v := by rw [← hc_sq, div_self (pow_ne_zero 2 hc_ne)]
        _ = prepTarget tab p.2.1 p.2.2 := by ring
    · -- Outside `(activeAnc tab, x ≥ r)`: target is `0`!
      have hrhs0 : (if p.1 = activeAnc tab then (prepTarget tab p.2.1 p.2.2 : ℂ) else 0) = 0 := by
        by_cases ha : p.1 = activeAnc tab
        · have hx : ¬ r ≤ p.2.1.val := fun hx => hp ⟨ha, hx⟩
          rw [if_pos ha]; unfold prepTarget; rw [if_neg hx]; simp
        · rw [if_neg ha]
      rw [hrhs0]
      have hp_ne0 : p ≠ (activeAnc tab, ⟨r, hrN⟩, zeroY n) := by
        intro h; apply hp; rw [h]; exact ⟨rfl, le_refl r⟩
      cases hblk : prepBlock p with
      | none =>
        rw [blockDiffMat_mulVec_none _ _ _ hblk, hφ_flag p, if_neg hp_ne0]
      | some tab' =>
        have htab'_ne : tab' ≠ tab := by
          intro heq; subst heq; apply hp
          rcases p with ⟨a, x, y⟩; unfold prepBlock at hblk; dsimp only at hblk
          split_ifs at hblk with hact
          have h1 := (isActiveAnc_iff a).mp hact.1
          have ht : a.tab = tab := Option.some.inj hblk
          exact ⟨by rw [h1.1, ht], hact.2⟩
        rw [blockDiffMat_mulVec_some _ _ hsupp _ hblk]
        have hsum0 : ∑ q : SupIdx r n, ((prepHouseVec hrN tab' q : ℝ) : ℂ) * φ_flag q = 0 := by
          apply Finset.sum_eq_zero; intro q _
          rw [hφ_flag q]
          by_cases hq : q = (activeAnc tab, ⟨r, hrN⟩, zeroY n)
          · subst hq; rw [if_pos rfl, mul_one]
            have h0 : prepHouseVec hrN tab' (activeAnc tab, ⟨r, hrN⟩, zeroY n) = 0 := by
              unfold prepHouseVec; rw [if_neg]; intro h
              exact htab'_ne (activeAnc_injective h.1).symm
            rw [h0]; simp
          · rw [if_neg hq, mul_zero]
        rw [hsum0, mul_zero, zero_sub, hφ_flag p, if_neg hp_ne0, neg_zero]

/-- On any `H` whose Phase-1 table ALREADY has a collision (`hasTabColl (prefixTab hrN H) = true`),
    all Phase-2 & Phase-3 unitaries act as identity on `done = true`, so the circuit finds a
    collision with probability **EXACTLY `1`**! -/
theorem singleHCollProb_colliding_tab {r k n : Nat} (hr1 : 1 ≤ r) (hk2 : 2 ≤ k) (hrN : r < 2 ^ n)
    (H : Fin (2 ^ n) → (Fin n → Bool)) (hcoll : hasTabColl (prefixTab hrN H) = true) :
    singleHCollProb (supOut hrN) H
      (execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) H (r + k + 1)) = 1 := by
  -- Every `supAlgUnitary t` for `t ≥ r` fixes every state supported on `a.done = true`!
  have hU_done : ∀ t, r ≤ t → ∀ (φ : SupIdx r n → ℂ),
      (∀ p : SupIdx r n, p.1.done = false → φ p = 0) →
      ∀ p : SupIdx r n, ∑ q : SupIdx r n, supAlgUnitary hr1 hk2 hrN t p q * φ q = φ p := by
    intro t ht φ hφ p
    have hstep2a : ∀ (ψ : SupIdx r n → ℂ), (∀ q, q.1.done = false → ψ q = 0) →
        ∀ q, ∑ m, step2aMat r n q m * ψ m = ψ q := by
      intro ψ hψ q
      unfold step2aMat
      rw [matrix_mulVec_mul, matrix_mulVec_mul]
      have hreflWc : ∀ u, ∑ m, reflWcMat r n u m * ψ m = ψ u := by
        intro u; unfold reflWcMat
        cases hu : step2aBlock u with
        | none => exact blockDiffMat_mulVec_none _ _ _ hu
        | some g =>
          have hud : u.1.done = false := by
            rcases u with ⟨a, x, y⟩; unfold step2aBlock at hu; dsimp only at hu
            split_ifs at hu with hact
            have := (isActiveAnc_iff a).mp hact.1
            rw [this.1]; rfl
          rw [blockDiffMat_mulVec_some _ _ (fun g' m hne => by
              rw [if_neg]; intro h; apply hne; rcases m with ⟨a, x, y⟩; unfold step2aBlock; dsimp only at h ⊢
              rw [if_pos ⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2]) _ hu]
          have hsum0 : ∑ m : SupIdx r n,
              ((if isActiveAnc m.1 ∧ r ≤ m.2.1.val ∧ m.1 = g.1 ∧ m.2.1 = g.2 then vecWc g.1.tab m.2.2 else 0 : ℝ) : ℂ) * ψ m = 0 := by
            apply Finset.sum_eq_zero; intro m _
            by_cases hm : m.1.done = false
            · rw [hψ m hm, mul_zero]
            · have hna : ¬ isActiveAnc m.1 = true := by
                intro ha; have := (isActiveAnc_iff m.1).mp ha; apply hm; rw [this.1]; rfl
              simp [hna]
          rw [hsum0, mul_zero, zero_sub, hψ u hud, neg_zero]
      have hreflW : ∀ u, ∑ m, reflWMat r n u m * ψ m = ψ u := by
        intro u; unfold reflWMat
        cases hu : step2aBlock u with
        | none => exact blockDiffMat_mulVec_none _ _ _ hu
        | some g =>
          have hud : u.1.done = false := by
            rcases u with ⟨a, x, y⟩; unfold step2aBlock at hu; dsimp only at hu
            split_ifs at hu with hact
            have := (isActiveAnc_iff a).mp hact.1
            rw [this.1]; rfl
          rw [blockDiffMat_mulVec_some _ _ (fun g' m hne => by
              rw [if_neg]; intro h; apply hne; rcases m with ⟨a, x, y⟩; unfold step2aBlock; dsimp only at h ⊢
              rw [if_pos ⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2]) _ hu]
          have hsum0 : ∑ m : SupIdx r n,
              ((if isActiveAnc m.1 ∧ r ≤ m.2.1.val ∧ m.1 = g.1 ∧ m.2.1 = g.2 then vecW g.1.tab m.2.2 else 0 : ℝ) : ℂ) * ψ m = 0 := by
            apply Finset.sum_eq_zero; intro m _
            by_cases hm : m.1.done = false
            · rw [hψ m hm, mul_zero]
            · have hna : ¬ isActiveAnc m.1 = true := by
                intro ha; have := (isActiveAnc_iff m.1).mp ha; apply hm; rw [this.1]; rfl
              simp [hna]
          rw [hsum0, mul_zero, zero_sub, hψ u hud, neg_zero]
      simp_rw [hreflWc, hreflW]
      unfold diagSignMat
      have hterm : ∀ m : SupIdx r n,
          (if q = m then (if isActiveAnc q.1 ∧ r ≤ q.2.1.val then (-1 : ℂ) else 1) else 0) * ψ m =
          if m = q then ψ q else 0 := fun m => by
        by_cases hm : m = q
        · subst hm; rw [if_pos rfl, if_pos rfl]
          by_cases hd : m.1.done = false
          · rw [hψ m hd, mul_zero]
          · have hna : ¬ isActiveAnc m.1 = true := by
              intro ha; have := (isActiveAnc_iff m.1).mp ha; apply hd; rw [this.1]; rfl
            simp [hna]
        · rw [if_neg (Ne.symm hm), if_neg hm, zero_mul]
      simp_rw [hterm]; simp
    have hstep2b : ∀ s (ψ : SupIdx r n → ℂ), (∀ q, q.1.done = false → ψ q = 0) →
        ∀ q, ∑ m, step2bMat r n k s q m * ψ m = ψ q := by
      intro s ψ hψ q
      unfold step2bMat
      rw [ortho2DMat_mulVec]
      have hsum0 : ∑ idx : ActiveTab r n,
          ((((step2bC11 k s - 1 : ℝ) : ℂ) * (∑ m : SupIdx r n, (vecN0 idx m : ℂ) * ψ m) +
            ((step2bC12 k s : ℝ) : ℂ) * (∑ m : SupIdx r n, (vecNp idx m : ℂ) * ψ m)) * (vecN0 idx q : ℂ) +
           (((step2bC21 k s : ℝ) : ℂ) * (∑ m : SupIdx r n, (vecN0 idx m : ℂ) * ψ m) +
            ((step2bC22 k s - 1 : ℝ) : ℂ) * (∑ m : SupIdx r n, (vecNp idx m : ℂ) * ψ m)) * (vecNp idx q : ℂ)) = 0 := by
        apply Finset.sum_eq_zero; intro idx _
        have h0 : ∑ m : SupIdx r n, (vecN0 idx m : ℂ) * ψ m = 0 := by
          apply Finset.sum_eq_zero; intro m _
          by_cases hm : m.1.done = false
          · rw [hψ m hm, mul_zero]
          · have hne : m.1 ≠ activeAnc idx.val := by intro h; apply hm; rw [h]; rfl
            unfold vecN0; simp [hne]
        have h1 : ∑ m : SupIdx r n, (vecNp idx m : ℂ) * ψ m = 0 := by
          apply Finset.sum_eq_zero; intro m _
          by_cases hm : m.1.done = false
          · rw [hψ m hm, mul_zero]
          · have hne : m.1 ≠ activeAnc idx.val := by intro h; apply hm; rw [h]; rfl
            unfold vecNp; simp [hne]
        rw [h0, h1]; ring
      rw [hsum0, add_zero]
    have hswapY : ∀ (ψ : SupIdx r n → ℂ), (∀ q, q.1.done = false → ψ q = 0) →
        ∀ q, ∑ m, swapYSaveMat r n q m * ψ m = ψ q := by
      intro ψ hψ q; unfold swapYSaveMat; rw [permMat_mulVec _ swapYSaveInv_invol]
      rcases q with ⟨⟨tb, ys, xs, yf, d⟩, x, y⟩; unfold swapYSaveInv
      cases d
      · simp only [Bool.not_false, ↓reduceIte]
        rw [hψ (⟨tb, ys, xs, yf, false⟩, x, y) rfl, hψ (⟨tb, y, xs, yf, false⟩, x, ys) rfl]
      · simp
    have hph3 : ∀ (ψ : SupIdx r n → ℂ), (∀ q, q.1.done = false → ψ q = 0) →
        ∀ q, ∑ m, phase3ReadoutMat r n q m * ψ m = ψ q := by
      intro ψ hψ q; unfold phase3ReadoutMat; rw [permMat_mulVec _ phase3ReadoutInv_invol]
      rcases q with ⟨⟨tb, ys, xs, yf, d⟩, x, y⟩; unfold phase3ReadoutInv
      cases d
      · simp only [Bool.not_false, ↓reduceIte]
        rw [hψ (⟨tb, ys, xs, yf, false⟩, x, y) rfl, hψ (⟨tb, ys, x, y, false⟩, xs, yf) rfl]
      · simp
    unfold supAlgUnitary
    rw [dif_neg (by omega), dif_neg (by omega)]
    split_ifs
    · rw [matrix_mulVec_mul]; simp_rw [hstep2a φ hφ]; exact hstep2b (t - r) φ hφ p
    · rw [matrix_mulVec_mul]; simp_rw [hstep2b (k - 1) φ hφ]; exact hswapY φ hφ p
    · exact hph3 φ hφ p
    · have hpt : ∀ q : SupIdx r n, (1 : Matrix (SupIdx r n) (SupIdx r n) ℂ) p q * φ q =
          if q = p then φ q else 0 := fun q => by
        simp only [Matrix.one_apply]; by_cases h : q = p
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [hpt]; simp
  -- Induction for `m ≥ 0` showing state at `r + m` stays supported on `a.done = true ∧ a.tab = prefixTab hrN H`
  -- with total squared norm `= 1`!
  have hind : ∀ m : Nat,
      (∀ p : SupIdx r n, ¬ (p.1.done = true ∧ p.1.tab = prefixTab hrN H) →
        execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) H (r + m) p = 0) ∧
      (∑ p : SupIdx r n, ‖execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) H (r + m) p‖ ^ 2 = 1) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero]
      rw [(execSingleH_after_phase1 hr1 hk2 hrN H).1 hcoll]
      constructor
      · intro p hp
        dsimp only; rw [if_neg]; intro h; apply hp; rw [h]; exact ⟨rfl, rfl⟩
      · have hpt : ∀ p : SupIdx r n,
            ‖(if p = (⟨prefixTab hrN H, zeroY n, ⟨0, Nat.one_le_two_pow⟩, zeroY n, true⟩, ⟨r, hrN⟩, zeroY n)
              then (1 : ℂ) else 0)‖ ^ 2 =
            if p = (⟨prefixTab hrN H, zeroY n, ⟨0, Nat.one_le_two_pow⟩, zeroY n, true⟩, ⟨r, hrN⟩, zeroY n)
            then (1 : ℝ) else 0 := fun p => by split_ifs <;> simp
        simp_rw [hpt]; simp
    | succ m ihm =>
      have hadd : r + (m + 1) = (r + m) + 1 := by omega
      rw [hadd]
      have hdone_zero : ∀ p : SupIdx r n, p.1.done = false →
          execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) H (r + m) (p.1, p.2.1, xorVec p.2.2 (H p.2.1)) = 0 := by
        intro p hp; apply ihm.1; dsimp only; intro h; rw [hp] at h; cases h.1
      constructor
      · intro p hp
        unfold execSingleH
        rw [hU_done (r + m) (by omega) _ hdone_zero p]
        exact ihm.1 _ hp
      · unfold execSingleH
        rw [singleH_step_norm_sq _ (supAlgUnitary_unitary hr1 hk2 hrN (r + m)) H, ihm.2]
  have hfin := hind (k + 1)
  have hadd : r + (k + 1) = r + k + 1 := by omega
  rw [hadd] at hfin
  unfold singleHCollProb
  have hwin : ∀ p : SupIdx r n,
      (if (supOut hrN p.1).1 ≠ (supOut hrN p.1).2 ∧ H (supOut hrN p.1).1 = H (supOut hrN p.1).2 then
        ‖execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) H (r + k + 1) p‖ ^ 2 else 0) =
      ‖execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) H (r + k + 1) p‖ ^ 2 := by
    intro p
    by_cases hgood : p.1.done = true ∧ p.1.tab = prefixTab hrN H
    · rw [if_pos]
      have hex : ∃ q : Fin r × Fin r, q.1 ≠ q.2 ∧ p.1.tab q.1 = p.1.tab q.2 := by
        rcases (hasTabColl_eq_true_iff (prefixTab hrN H)).mp hcoll with ⟨i, j, hij, heq⟩
        exact ⟨(i, j), hij, by rw [hgood.2]; exact heq⟩
      unfold supOut
      rw [dif_pos hex]
      set q0 := Classical.choose hex
      have hspec : q0.1 ≠ q0.2 ∧ p.1.tab q0.1 = p.1.tab q0.2 := Classical.choose_spec hex
      constructor
      · intro h; apply hspec.1
        have hv := congrArg (fun z : Fin (2 ^ n) => z.val) h; dsimp only at hv; exact Fin.ext hv
      · change prefixTab hrN H q0.1 = prefixTab hrN H q0.2
        rw [← hgood.2]; exact hspec.2
    · rw [hfin.1 p hgood]; simp
  simp_rw [hwin]
  exact hfin.2

/-! #### Exact 5-Vector Global Basis Bridge on Fixed Collision-Free `tab` -/

/-- Remaining domain `X_rem = {x : Fin (2^n) | r ≤ x.val}`. -/
abbrev XRem (r n : Nat) := { x : Fin (2 ^ n) // r ≤ x.val }

lemma card_XRem {r n : Nat} (hrN : r < 2 ^ n) : Fintype.card (XRem r n) = 2 ^ n - r := by
  rw [Fintype.card_subtype]; exact card_xRem hrN

/-- Join a prefix table `tab : Fin r → Y` and suffix oracle `H_rem : XRem r n → Y` into `H : Fin (2^n) → Y`. -/
def joinH {r n : Nat} (tab : Fin r → (Fin n → Bool)) (H_rem : XRem r n → (Fin n → Bool)) :
    Fin (2 ^ n) → (Fin n → Bool) :=
  fun x => if hx : x.val < r then tab ⟨x.val, hx⟩ else H_rem ⟨x, by omega⟩

lemma prefixTab_joinH {r n : Nat} (hrN : r < 2 ^ n) (tab : Fin r → (Fin n → Bool))
    (H_rem : XRem r n → (Fin n → Bool)) :
    prefixTab hrN (joinH tab H_rem) = tab := by
  funext i; unfold prefixTab joinH; simp [i.isLt]

lemma joinH_of_ge {r n : Nat} (tab : Fin r → (Fin n → Bool)) (H_rem : XRem r n → (Fin n → Bool))
    (x : Fin (2 ^ n)) (hx : r ≤ x.val) :
    joinH tab H_rem x = H_rem ⟨x, hx⟩ := by
  unfold joinH; rw [dif_neg (by omega)]

/-- Exact product equivalence `(Fin (2^n) → Y) ≃ (Fin r → Y) × (XRem r n → Y)`. -/
def splitHEquiv {r n : Nat} (hrN : r < 2 ^ n) :
    (Fin (2 ^ n) → (Fin n → Bool)) ≃ (Fin r → (Fin n → Bool)) × (XRem r n → (Fin n → Bool)) where
  toFun H := (prefixTab hrN H, fun x => H x.val)
  invFun p := joinH p.1 p.2
  left_inv H := by
    funext x; unfold joinH prefixTab
    by_cases hx : x.val < r
    · simp [hx]
    · simp [hx]
  right_inv p := by
    rcases p with ⟨tab, H_rem⟩
    ext1
    · exact prefixTab_joinH hrN tab H_rem
    · funext ⟨x, hx⟩; exact joinH_of_ge tab H_rem x hx

/-- Effective subspace fraction `p_tab = |spanW tab| / 2^n`. -/
noncomputable def pTab {r n : Nat} (tab : Fin r → (Fin n → Bool)) : ℝ :=
  ((spanW tab).card : ℝ) / ((2 ^ n : Nat) : ℝ)

lemma pTab_bounds {r n : Nat} (h16 : 16 * 2 ^ r ≤ 2 ^ n) (tab : Fin r → (Fin n → Bool)) :
    0 < pTab tab ∧ pTab tab ≤ 1 / 16 ∧ 2 * (spanW tab).card < 2 ^ n ∧ (spanW tab).card < 2 ^ n := by
  have hd_pos : 0 < (spanW tab).card := card_spanW_pos tab
  have hd_le : (spanW tab).card ≤ 2 ^ r := card_spanW_le tab
  have h16d : 16 * (spanW tab).card ≤ 2 ^ n := by omega
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  refine ⟨div_pos (Nat.cast_pos.mpr hd_pos) h2n_pos, ?_, by omega, by omega⟩
  unfold pTab; rw [div_le_iff₀ h2n_pos]
  have hcast : 16 * ((spanW tab).card : ℝ) ≤ ((2 ^ n : Nat) : ℝ) := by exact_mod_cast h16d
  linarith

/-- Mean-zero unit-variance indicator `f0 tab h` on `Fin n → Bool`. -/
noncomputable def f0 {r n : Nat} (tab : Fin r → (Fin n → Bool)) (h : Fin n → Bool) : ℝ :=
  if h ∈ spanW tab then
    Real.sqrt ((1 - pTab tab) / pTab tab)
  else
    -Real.sqrt (pTab tab / (1 - pTab tab))

lemma sum_f0_eq_zero {r n : Nat} (h16 : 16 * 2 ^ r ≤ 2 ^ n) (tab : Fin r → (Fin n → Bool)) :
    ∑ h : Fin n → Bool, f0 tab h = 0 := by
  rcases pTab_bounds h16 tab with ⟨hp0, hp16, _, hlt⟩
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < ((spanW tab).card : ℝ) := Nat.cast_pos.mpr (card_spanW_pos tab)
  have hMc_pos : (0 : ℝ) < ((2 ^ n - (spanW tab).card : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ n - (spanW tab).card)
  have h1mp : 1 - pTab tab = ((2 ^ n - (spanW tab).card : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) := by
    unfold pTab; rw [Nat.cast_sub (le_of_lt hlt)]; field_simp [ne_of_gt h2n_pos]
  have hqp : (1 - pTab tab) / pTab tab = ((2 ^ n - (spanW tab).card : Nat) : ℝ) / ((spanW tab).card : ℝ) := by
    rw [h1mp]; unfold pTab; field_simp [ne_of_gt h2n_pos, ne_of_gt hd_pos]
  have hpq : pTab tab / (1 - pTab tab) = ((spanW tab).card : ℝ) / ((2 ^ n - (spanW tab).card : Nat) : ℝ) := by
    rw [h1mp]; unfold pTab; field_simp [ne_of_gt h2n_pos, ne_of_gt hMc_pos]
  unfold f0
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hfilt1 : (Finset.univ.filter (fun h : Fin n → Bool => h ∈ spanW tab)).card = (spanW tab).card := by
    have : Finset.univ.filter (fun h : Fin n → Bool => h ∈ spanW tab) = spanW tab := by ext y; simp
    rw [this]
  rw [hfilt1, card_compl_spanW, hqp, hpq, Real.sqrt_div (le_of_lt hMc_pos), Real.sqrt_div (le_of_lt hd_pos)]
  have hsd : Real.sqrt ((spanW tab).card : ℝ) * Real.sqrt ((spanW tab).card : ℝ) = ((spanW tab).card : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hd_pos)
  have hsMc : Real.sqrt ((2 ^ n - (spanW tab).card : Nat) : ℝ) * Real.sqrt ((2 ^ n - (spanW tab).card : Nat) : ℝ) =
      ((2 ^ n - (spanW tab).card : Nat) : ℝ) := Real.mul_self_sqrt (le_of_lt hMc_pos)
  have hsd_ne : Real.sqrt ((spanW tab).card : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
  have hsMc_ne : Real.sqrt ((2 ^ n - (spanW tab).card : Nat) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMc_pos)
  field_simp [hsd_ne, hsMc_ne]
  have hmul1 : ((spanW tab).card : ℝ) * Real.sqrt ((2 ^ n - (spanW tab).card : Nat) : ℝ) *
      Real.sqrt ((2 ^ n - (spanW tab).card : Nat) : ℝ) =
      ((spanW tab).card : ℝ) * ((2 ^ n - (spanW tab).card : Nat) : ℝ) := by rw [mul_assoc, hsMc]
  have hmul2 : ((2 ^ n - (spanW tab).card : Nat) : ℝ) * Real.sqrt ((spanW tab).card : ℝ) *
      Real.sqrt ((spanW tab).card : ℝ) =
      ((2 ^ n - (spanW tab).card : Nat) : ℝ) * ((spanW tab).card : ℝ) := by rw [mul_assoc, hsd]
  linarith only [hmul1, hmul2]

lemma sum_f0_sq_eq_card {r n : Nat} (h16 : 16 * 2 ^ r ≤ 2 ^ n) (tab : Fin r → (Fin n → Bool)) :
    ∑ h : Fin n → Bool, f0 tab h ^ 2 = ((2 ^ n : Nat) : ℝ) := by
  rcases pTab_bounds h16 tab with ⟨hp0, hp16, _, hlt⟩
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < ((spanW tab).card : ℝ) := Nat.cast_pos.mpr (card_spanW_pos tab)
  have hMc_pos : (0 : ℝ) < ((2 ^ n - (spanW tab).card : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ n - (spanW tab).card)
  have h1mp : 1 - pTab tab = ((2 ^ n - (spanW tab).card : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) := by
    unfold pTab; rw [Nat.cast_sub (le_of_lt hlt)]; field_simp [ne_of_gt h2n_pos]
  have hqp : (1 - pTab tab) / pTab tab = ((2 ^ n - (spanW tab).card : Nat) : ℝ) / ((spanW tab).card : ℝ) := by
    rw [h1mp]; unfold pTab; field_simp [ne_of_gt h2n_pos, ne_of_gt hd_pos]
  have hpq : pTab tab / (1 - pTab tab) = ((spanW tab).card : ℝ) / ((2 ^ n - (spanW tab).card : Nat) : ℝ) := by
    rw [h1mp]; unfold pTab; field_simp [ne_of_gt h2n_pos, ne_of_gt hMc_pos]
  have hpt : ∀ h : Fin n → Bool, f0 tab h ^ 2 =
      if h ∈ spanW tab then ((2 ^ n - (spanW tab).card : Nat) : ℝ) / ((spanW tab).card : ℝ)
      else ((spanW tab).card : ℝ) / ((2 ^ n - (spanW tab).card : Nat) : ℝ) := fun h => by
    unfold f0; split_ifs
    · rw [Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hp0)), hqp]
    · rw [neg_sq, Real.sq_sqrt (div_nonneg (le_of_lt hp0) (by linarith)), hpq]
  simp_rw [hpt, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  have hfilt1 : (Finset.univ.filter (fun h : Fin n → Bool => h ∈ spanW tab)).card = (spanW tab).card := by
    have : Finset.univ.filter (fun h : Fin n → Bool => h ∈ spanW tab) = spanW tab := by ext y; simp
    rw [this]
  rw [hfilt1, card_compl_spanW]
  have hcast : ((spanW tab).card : ℝ) + ((2 ^ n - (spanW tab).card : Nat) : ℝ) = ((2 ^ n : Nat) : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le (le_of_lt hlt)
  rw [mul_div_cancel₀ _ (ne_of_gt hd_pos), mul_div_cancel₀ _ (ne_of_gt hMc_pos)]
  linarith only [hcast]

/-- The 5th basis vector's `Y`-profile `eSp2Y tab h y`, supported on `h ∉ W` and strictly orthogonal
    to BOTH `|W⟩` and `|+_W⟩` for EVERY single `h`! -/
noncomputable def eSp2Y {r n : Nat} (tab : Fin r → (Fin n → Bool)) (h y : Fin n → Bool) : ℝ :=
  if h ∈ spanW tab then 0
  else if xorVec y h ∈ spanW tab then
    Real.sqrt ((1 - 2 * pTab tab) / ((1 - pTab tab) * (1 - pTab tab))) / Real.sqrt ((spanW tab).card : ℝ)
  else if y ∉ spanW tab then
    -Real.sqrt (pTab tab / ((1 - pTab tab) * (1 - pTab tab))) / Real.sqrt (((2 ^ n - 2 * (spanW tab).card : Nat) : ℝ))
  else 0

lemma sum_vecW_mul_eSp2Y {r n : Nat} (tab : Fin r → (Fin n → Bool)) (h : Fin n → Bool) :
    ∑ y : Fin n → Bool, vecW tab y * eSp2Y tab h y = 0 := by
  apply Finset.sum_eq_zero; intro y _
  unfold vecW eSp2Y
  by_cases hyW : y ∈ spanW tab
  · by_cases hhW : h ∈ spanW tab
    · simp [hhW]
    · have hdisj : xorVec y h ∉ spanW tab := not_mem_spanW_disjoint_coset tab hhW hyW
      simp [hhW, hdisj, hyW]
  · simp [hyW]

lemma sum_vecWc_mul_eSp2Y {r n : Nat} (h16 : 16 * 2 ^ r ≤ 2 ^ n)
    (tab : Fin r → (Fin n → Bool)) (h : Fin n → Bool) :
    ∑ y : Fin n → Bool, vecWc tab y * eSp2Y tab h y = 0 := by
  by_cases hhW : h ∈ spanW tab
  · apply Finset.sum_eq_zero; intro y _; unfold eSp2Y; simp [hhW]
  · rcases pTab_bounds h16 tab with ⟨hp0, hp16, h2lt, hlt⟩
    set d := (spanW tab).card
    set M := 2 ^ n
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (card_spanW_pos tab)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hM2_pos : (0 : ℝ) < ((M - 2 * d : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < M - 2 * d)
    have hMc_pos : (0 : ℝ) < ((M - d : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < M - d)
    have h1mp_pos : 0 < 1 - pTab tab := by linarith
    have hp_eq : pTab tab = (d : ℝ) / (M : ℝ) := rfl
    have h1m2p_eq : 1 - 2 * pTab tab = ((M - 2 * d : Nat) : ℝ) / (M : ℝ) := by
      rw [hp_eq, Nat.cast_sub (le_of_lt h2lt)]; push_cast; field_simp [ne_of_gt hM_pos]
    have hpt : ∀ y : Fin n → Bool, vecWc tab y * eSp2Y tab h y =
        (if xorVec y h ∈ spanW tab then
          (1 / Real.sqrt ((M - d : Nat) : ℝ)) *
            (Real.sqrt ((1 - 2 * pTab tab) / ((1 - pTab tab) * (1 - pTab tab))) / Real.sqrt (d : ℝ))
         else 0) +
        (if y ∉ spanW tab ∧ xorVec y h ∉ spanW tab then
          (1 / Real.sqrt ((M - d : Nat) : ℝ)) *
            (-Real.sqrt (pTab tab / ((1 - pTab tab) * (1 - pTab tab))) / Real.sqrt ((M - 2 * d : Nat) : ℝ))
         else 0) := by
      intro y; unfold vecWc eSp2Y
      by_cases hyW : y ∈ spanW tab
      · have hdisj : xorVec y h ∉ spanW tab := not_mem_spanW_disjoint_coset tab hhW hyW
        simp [hyW, hdisj, d, M]
      · by_cases hyh : xorVec y h ∈ spanW tab
        · simp [hyW, hhW, hyh, d, M]
        · simp [hyW, hhW, hyh, d, M]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, card_coset_spanW, card_rest_spanW tab hhW]
    have hfac : ∀ a₁ b₁ a₂ b₂ c : ℝ, a₁ * (c * b₁) + a₂ * (c * b₂) = c * (a₁ * b₁ + a₂ * b₂) :=
      fun _ _ _ _ _ => by ring
    change (d : ℝ) * ((1 / Real.sqrt ((M - d : Nat) : ℝ)) *
        (Real.sqrt ((1 - 2 * pTab tab) / ((1 - pTab tab) * (1 - pTab tab))) / Real.sqrt (d : ℝ))) +
      ((M - 2 * d : Nat) : ℝ) * ((1 / Real.sqrt ((M - d : Nat) : ℝ)) *
        (-Real.sqrt (pTab tab / ((1 - pTab tab) * (1 - pTab tab))) / Real.sqrt ((M - 2 * d : Nat) : ℝ))) = 0
    rw [hfac]
    suffices hzero : (d : ℝ) * (Real.sqrt ((1 - 2 * pTab tab) / ((1 - pTab tab) * (1 - pTab tab))) / Real.sqrt (d : ℝ)) +
        ((M - 2 * d : Nat) : ℝ) * (-Real.sqrt (pTab tab / ((1 - pTab tab) * (1 - pTab tab))) / Real.sqrt ((M - 2 * d : Nat) : ℝ)) = 0 by
      rw [hzero, mul_zero]
    rw [h1m2p_eq, Real.sqrt_div (div_nonneg (le_of_lt hM2_pos) (le_of_lt hM_pos)),
      Real.sqrt_div (le_of_lt hM2_pos), Real.sqrt_mul_self (le_of_lt h1mp_pos)]
    rw [hp_eq]
    rw [Real.sqrt_div (div_nonneg (le_of_lt hd_pos) (le_of_lt hM_pos)),
      Real.sqrt_div (le_of_lt hd_pos),
      Real.sqrt_mul_self (by rw [← hp_eq]; exact le_of_lt h1mp_pos : 0 ≤ 1 - (d : ℝ) / (M : ℝ))]
    have hsd_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
    have hsM2_ne : Real.sqrt ((M - 2 * d : Nat) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hM2_pos)
    have hsM_ne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hM_pos)
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    have hMd_ne : (M : ℝ) - (d : ℝ) ≠ 0 := by
      have : (d : ℝ) < (M : ℝ) := by exact_mod_cast hlt
      linarith
    field_simp [hsd_ne, hsM2_ne, hsM_ne, hM_ne, hMd_ne]
    ring_nf
    have hM2_pos' : (0 : ℝ) < ((2 ^ n - d * 2 : Nat) : ℝ) := by simpa [M, Nat.mul_comm] using hM2_pos
    rw [Real.sq_sqrt (le_of_lt hM2_pos'), Real.sq_sqrt (le_of_lt hd_pos)]
    ring

/-- The `Y`-profiles of all 5 basis vectors for a given `(tab, h, y)`. -/
noncomputable def g5Y {r n : Nat} (tab : Fin r → (Fin n → Bool)) (h y : Fin n → Bool) : Fin 5 → ℝ
  | 0 => vecW tab y
  | 1 => vecWc tab y
  | 2 => f0 tab h * vecW tab y
  | 3 => f0 tab h * vecWc tab y
  | 4 => eSp2Y tab h y

/-- Exact 5-vector global embedding on `SupIdx r n` for fixed `(tab, H)` and 5-vector `v : Fin 5 → ℝ`. -/
noncomputable def embed5 {r n : Nat} (tab : Fin r → (Fin n → Bool))
    (H : Fin (2 ^ n) → (Fin n → Bool)) (v : Fin 5 → ℝ) (p : SupIdx r n) : ℂ :=
  if p.1 = activeAnc tab ∧ r ≤ p.2.1.val then
    (((1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * ∑ i : Fin 5, v i * g5Y tab (H p.2.1) p.2.2 i : ℝ) : ℂ)
  else 0

lemma embed5_init {r n : Nat} (tab : Fin r → (Fin n → Bool)) (H : Fin (2 ^ n) → (Fin n → Bool))
    (p : SupIdx r n) :
    embed5 tab H init5 p = if p.1 = activeAnc tab then (prepTarget tab p.2.1 p.2.2 : ℂ) else 0 := by
  unfold embed5 prepTarget
  by_cases ha : p.1 = activeAnc tab
  · by_cases hx : r ≤ p.2.1.val
    · rw [if_pos ⟨ha, hx⟩, if_pos ha, if_pos hx]
      congr 1; rw [Fin.sum_univ_five]; dsimp only [init5, g5Y]; ring
    · rw [if_neg (fun h => hx h.2), if_pos ha, if_neg hx]; simp
  · rw [if_neg (fun h => ha h.1), if_neg ha]

private lemma g5Y_oracle_caseAB {r n : Nat} (h16 : 16 * 2 ^ r ≤ 2 ^ n)
    (tab : Fin r → (Fin n → Bool)) (h y : Fin n → Bool) (hhW : h ∈ spanW tab) :
    ∀ i : Fin 5,
      g5Y tab h y i - (2 * ∑ j : Fin 5, u5Vec (pTab tab) j * g5Y tab h y j) * u5Vec (pTab tab) i =
        g5Y tab h (xorVec y h) i := by
  rcases pTab_bounds h16 tab with ⟨hp0, hp16, _, hlt⟩
  have hd_pos : (0 : ℝ) < ((spanW tab).card : ℝ) := Nat.cast_pos.mpr (card_spanW_pos tab)
  have hMc_pos : (0 : ℝ) < ((2 ^ n - (spanW tab).card : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ n - (spanW tab).card)
  have hq_pos : 0 < 1 - pTab tab := by linarith
  have hsd_ne : Real.sqrt ((spanW tab).card : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
  have hsMc_ne : Real.sqrt ((2 ^ n - (spanW tab).card : Nat) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMc_pos)
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsp_ne : Real.sqrt (pTab tab) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp0)
  have hsq_ne : Real.sqrt (1 - pTab tab) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
  have hsp2 : Real.sqrt (pTab tab) * Real.sqrt (pTab tab) = pTab tab := Real.mul_self_sqrt (le_of_lt hp0)
  have hdot0 : ∑ j : Fin 5, u5Vec (pTab tab) j * g5Y tab h y j = 0 := by
    rw [Fin.sum_univ_five]
    simp only [u5Vec, g5Y, f0, eSp2Y, hhW, ↓reduceIte, mul_zero, add_zero]
    rw [Real.sqrt_div (le_of_lt hq_pos)]
    by_cases hyW : y ∈ spanW tab
    · unfold vecW vecWc; simp only [hyW, ↓reduceIte, mul_zero, add_zero, zero_add]
      field_simp [hsp_ne, hs2_ne, hsd_ne]; ring
    · unfold vecW vecWc; simp only [hyW, ↓reduceIte, mul_zero, add_zero, zero_add]
      field_simp [hsp_ne, hsq_ne, hs2_ne, hsMc_ne]
      ring_nf; rw [Real.sq_sqrt (le_of_lt hp0)]; ring
  intro i; rw [hdot0, mul_zero, zero_mul, sub_zero]
  have hiff := xorVec_mem_spanW_iff tab hhW y
  fin_cases i <;> simp only [g5Y, vecW, vecWc, eSp2Y, hhW, hiff, ↓reduceIte]

private lemma g5Y_oracle_caseC {r n : Nat} (h16 : 16 * 2 ^ r ≤ 2 ^ n)
    (tab : Fin r → (Fin n → Bool)) (h y : Fin n → Bool) (hhW : h ∉ spanW tab) (hyW : y ∈ spanW tab) :
    ∀ i : Fin 5,
      g5Y tab h y i - (2 * ∑ j : Fin 5, u5Vec (pTab tab) j * g5Y tab h y j) * u5Vec (pTab tab) i =
        g5Y tab h (xorVec y h) i := by
  rcases pTab_bounds h16 tab with ⟨hp0, hp16, _, hlt⟩
  have hd_pos : (0 : ℝ) < ((spanW tab).card : ℝ) := Nat.cast_pos.mpr (card_spanW_pos tab)
  have hM_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  have hMc_pos : (0 : ℝ) < ((2 ^ n - (spanW tab).card : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ n - (spanW tab).card)
  have hq_pos : 0 < 1 - pTab tab := by linarith
  have hr2_pos : 0 < 1 - 2 * pTab tab := by linarith
  have hq_eq : 1 - pTab tab = ((2 ^ n - (spanW tab).card : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) := by
    unfold pTab; rw [Nat.cast_sub (le_of_lt hlt)]; field_simp [ne_of_gt hM_pos]
  have hsd_ne : Real.sqrt ((spanW tab).card : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
  have hsMc_ne : Real.sqrt ((2 ^ n - (spanW tab).card : Nat) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMc_pos)
  have hsM_ne : Real.sqrt ((2 ^ n : Nat) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hM_pos)
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsq_ne : Real.sqrt (1 - pTab tab) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
  have hrel : 1 / Real.sqrt ((2 ^ n - (spanW tab).card : Nat) : ℝ) =
      (Real.sqrt (pTab tab) / Real.sqrt (1 - pTab tab)) / Real.sqrt ((spanW tab).card : ℝ) := by
    rw [hq_eq]; unfold pTab
    rw [Real.sqrt_div (le_of_lt hd_pos), Real.sqrt_div (le_of_lt hMc_pos)]
    field_simp [hsM_ne, hsMc_ne, hsd_ne]
  have hyh_notW : xorVec y h ∉ spanW tab := not_mem_spanW_disjoint_coset tab hhW hyW
  have hyhh_W : xorVec (xorVec y h) h ∈ spanW tab := by rwa [xorVec_cancel_right]
  have hdotC : 2 * ∑ j : Fin 5, u5Vec (pTab tab) j * g5Y tab h y j =
      Real.sqrt 2 / (Real.sqrt (1 - pTab tab) * Real.sqrt ((spanW tab).card : ℝ)) := by
    rw [Fin.sum_univ_five]
    simp only [u5Vec, g5Y, vecW, vecWc, f0, eSp2Y, hhW, hyW, hyh_notW, ↓reduceIte, mul_zero, add_zero]
    rw [Real.sqrt_div (le_of_lt hp0)]
    field_simp [hs2_ne, hsq_ne, hsd_ne]
    ring_nf
    simp only [show ∀ x : ℝ, x ^ 3 = x ^ 2 * x from fun _ => by ring,
      Real.sq_sqrt (le_of_lt hp0), Real.sq_sqrt (le_of_lt hq_pos),
      Real.sq_sqrt (le_of_lt hd_pos), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  intro i; rw [hdotC]
  fin_cases i
  · simp only [g5Y, vecW, u5Vec, hyW, hyh_notW, ↓reduceIte]
    field_simp [hs2_ne, hsq_ne, hsd_ne]; ring
  · simp only [g5Y, vecWc, u5Vec, hyW, hyh_notW, ↓reduceIte]
    rw [hrel]; field_simp [hs2_ne, hsq_ne, hsd_ne]; ring
  · simp only [g5Y, vecW, f0, u5Vec, hhW, hyW, hyh_notW, ↓reduceIte]
    rw [Real.sqrt_div (le_of_lt hp0)]
    field_simp [hs2_ne, hsq_ne, hsd_ne]; ring
  · simp only [g5Y, vecWc, f0, u5Vec, hhW, hyW, hyh_notW, ↓reduceIte]
    rw [Real.sqrt_div (le_of_lt hp0), hrel]
    field_simp [hs2_ne, hsq_ne, hsd_ne]; ring
  · simp only [g5Y, eSp2Y, u5Vec, hhW, hyW, hyh_notW, hyhh_W, ↓reduceIte]
    rw [Real.sqrt_div (le_of_lt hr2_pos), Real.sqrt_div (le_of_lt hr2_pos), Real.sqrt_mul_self (le_of_lt hq_pos)]
    field_simp [hs2_ne, hsq_ne, hsd_ne, ne_of_gt hq_pos]
    ring_nf; rw [Real.sq_sqrt (le_of_lt hq_pos)]; ring

private lemma g5Y_oracle_caseD {r n : Nat} (h16 : 16 * 2 ^ r ≤ 2 ^ n)
    (tab : Fin r → (Fin n → Bool)) (h y : Fin n → Bool) (hhW : h ∉ spanW tab)
    (hyW : y ∉ spanW tab) (hyhW : xorVec y h ∈ spanW tab) :
    ∀ i : Fin 5,
      g5Y tab h y i - (2 * ∑ j : Fin 5, u5Vec (pTab tab) j * g5Y tab h y j) * u5Vec (pTab tab) i =
        g5Y tab h (xorVec y h) i := by
  rcases pTab_bounds h16 tab with ⟨hp0, hp16, _, hlt⟩
  have hd_pos : (0 : ℝ) < ((spanW tab).card : ℝ) := Nat.cast_pos.mpr (card_spanW_pos tab)
  have hM_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  have hMc_pos : (0 : ℝ) < ((2 ^ n - (spanW tab).card : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ n - (spanW tab).card)
  have hq_pos : 0 < 1 - pTab tab := by linarith
  have hr2_pos : 0 < 1 - 2 * pTab tab := by linarith
  have hq_eq : 1 - pTab tab = ((2 ^ n - (spanW tab).card : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) := by
    unfold pTab; rw [Nat.cast_sub (le_of_lt hlt)]; field_simp [ne_of_gt hM_pos]
  have hsd_ne : Real.sqrt ((spanW tab).card : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
  have hsMc_ne : Real.sqrt ((2 ^ n - (spanW tab).card : Nat) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMc_pos)
  have hsM_ne : Real.sqrt ((2 ^ n : Nat) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hM_pos)
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsq_ne : Real.sqrt (1 - pTab tab) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
  have hrel : 1 / Real.sqrt ((2 ^ n - (spanW tab).card : Nat) : ℝ) =
      (Real.sqrt (pTab tab) / Real.sqrt (1 - pTab tab)) / Real.sqrt ((spanW tab).card : ℝ) := by
    rw [hq_eq]; unfold pTab
    rw [Real.sqrt_div (le_of_lt hd_pos), Real.sqrt_div (le_of_lt hMc_pos)]
    field_simp [hsM_ne, hsMc_ne, hsd_ne]
  have hdotD : 2 * ∑ j : Fin 5, u5Vec (pTab tab) j * g5Y tab h y j =
      -(Real.sqrt 2 / (Real.sqrt (1 - pTab tab) * Real.sqrt ((spanW tab).card : ℝ))) := by
    rw [Fin.sum_univ_five]
    simp only [u5Vec, g5Y, vecW, vecWc, f0, eSp2Y, hhW, hyW, hyhW, ↓reduceIte, mul_zero, zero_add]
    rw [Real.sqrt_div (le_of_lt hp0), Real.sqrt_div (le_of_lt hr2_pos),
      Real.sqrt_div (le_of_lt hr2_pos), Real.sqrt_mul_self (le_of_lt hq_pos), hrel]
    field_simp [hs2_ne, hsq_ne, hsd_ne, ne_of_gt hq_pos]
    ring_nf
    simp only [show ∀ x : ℝ, x ^ 3 = x ^ 2 * x from fun _ => by ring,
      show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 from fun _ => by ring,
      show ∀ x : ℝ, x ^ 5 = (x ^ 2) ^ 2 * x from fun _ => by ring,
      show ∀ x : ℝ, x ^ 6 = (x ^ 2) ^ 3 from fun _ => by ring,
      Real.sq_sqrt (le_of_lt hp0), Real.sq_sqrt (le_of_lt hq_pos),
      Real.sq_sqrt (le_of_lt hr2_pos), Real.sq_sqrt (le_of_lt hd_pos),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  intro i; rw [hdotD]
  fin_cases i
  · simp only [g5Y, vecW, u5Vec, hyW, hyhW, ↓reduceIte]
    field_simp [hs2_ne, hsq_ne, hsd_ne]; ring
  · simp only [g5Y, vecWc, u5Vec, hyW, hyhW, ↓reduceIte]
    rw [hrel]; field_simp [hs2_ne, hsq_ne, hsd_ne]; ring
  · simp only [g5Y, vecW, f0, u5Vec, hhW, hyW, hyhW, ↓reduceIte]
    rw [Real.sqrt_div (le_of_lt hp0)]
    field_simp [hs2_ne, hsq_ne, hsd_ne]; ring
  · simp only [g5Y, vecWc, f0, u5Vec, hhW, hyW, hyhW, ↓reduceIte]
    rw [Real.sqrt_div (le_of_lt hp0), hrel]
    field_simp [hs2_ne, hsq_ne, hsd_ne]; ring
  · simp only [g5Y, eSp2Y, u5Vec, hhW, hyW, hyhW, ↓reduceIte]
    rw [Real.sqrt_div (le_of_lt hr2_pos), Real.sqrt_div (le_of_lt hr2_pos), Real.sqrt_mul_self (le_of_lt hq_pos)]
    have hyhh : xorVec (xorVec y h) h ∉ spanW tab := by rwa [xorVec_cancel_right]
    simp only [hyhh, ↓reduceIte]
    field_simp [hs2_ne, hsq_ne, hsd_ne, ne_of_gt hq_pos]
    ring_nf; rw [Real.sq_sqrt (le_of_lt hq_pos)]; ring

private lemma g5Y_oracle_caseE {r n : Nat} (h16 : 16 * 2 ^ r ≤ 2 ^ n)
    (tab : Fin r → (Fin n → Bool)) (h y : Fin n → Bool) (hhW : h ∉ spanW tab)
    (hyW : y ∉ spanW tab) (hyhW : xorVec y h ∉ spanW tab) :
    ∀ i : Fin 5,
      g5Y tab h y i - (2 * ∑ j : Fin 5, u5Vec (pTab tab) j * g5Y tab h y j) * u5Vec (pTab tab) i =
        g5Y tab h (xorVec y h) i := by
  rcases pTab_bounds h16 tab with ⟨hp0, hp16, h2lt, hlt⟩
  have hM_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  have hMc_pos : (0 : ℝ) < ((2 ^ n - (spanW tab).card : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ n - (spanW tab).card)
  have hM2_pos : (0 : ℝ) < ((2 ^ n - 2 * (spanW tab).card : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ n - 2 * (spanW tab).card)
  have hq_pos : 0 < 1 - pTab tab := by linarith
  have hr2_pos : 0 < 1 - 2 * pTab tab := by linarith
  have hq_eq : 1 - pTab tab = ((2 ^ n - (spanW tab).card : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) := by
    unfold pTab; rw [Nat.cast_sub (le_of_lt hlt)]; field_simp [ne_of_gt hM_pos]
  have hr2_eq : 1 - 2 * pTab tab = ((2 ^ n - 2 * (spanW tab).card : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) := by
    unfold pTab; rw [Nat.cast_sub (le_of_lt h2lt)]; push_cast; field_simp [ne_of_gt hM_pos]
  have hsMc_ne : Real.sqrt ((2 ^ n - (spanW tab).card : Nat) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMc_pos)
  have hsM2_ne : Real.sqrt ((2 ^ n - 2 * (spanW tab).card : Nat) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hM2_pos)
  have hsM_ne : Real.sqrt ((2 ^ n : Nat) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hM_pos)
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsq_ne : Real.sqrt (1 - pTab tab) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
  have hsr2_ne : Real.sqrt (1 - 2 * pTab tab) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr2_pos)
  have hrel2 : 1 / Real.sqrt ((2 ^ n - 2 * (spanW tab).card : Nat) : ℝ) =
      (Real.sqrt (1 - pTab tab) / Real.sqrt (1 - 2 * pTab tab)) / Real.sqrt ((2 ^ n - (spanW tab).card : Nat) : ℝ) := by
    rw [hq_eq, hr2_eq, Real.sqrt_div (le_of_lt hMc_pos), Real.sqrt_div (le_of_lt hM2_pos)]
    field_simp [hsM_ne, hsMc_ne, hsM2_ne]
  have hyhh_notW : xorVec (xorVec y h) h ∉ spanW tab := by rwa [xorVec_cancel_right]
  have hdotE : ∑ j : Fin 5, u5Vec (pTab tab) j * g5Y tab h y j = 0 := by
    rw [Fin.sum_univ_five]
    simp only [u5Vec, g5Y, vecW, vecWc, f0, eSp2Y, hhW, hyW, hyhW, not_false_eq_true, ↓reduceIte, mul_zero, zero_add]
    rw [Real.sqrt_div (le_of_lt hp0), Real.sqrt_div (le_of_lt hr2_pos),
      Real.sqrt_div (le_of_lt hp0), Real.sqrt_mul_self (le_of_lt hq_pos)]
    rw [div_eq_mul_one_div (-(Real.sqrt (pTab tab) / (1 - pTab tab))), hrel2]
    field_simp [hs2_ne, hsq_ne, hsMc_ne, hsr2_ne, ne_of_gt hq_pos]
    ring_nf
    simp only [show ∀ x : ℝ, x ^ 3 = x ^ 2 * x from fun _ => by ring,
      Real.sq_sqrt (le_of_lt hp0), Real.sq_sqrt (le_of_lt hq_pos),
      Real.sq_sqrt (le_of_lt hr2_pos), Real.sq_sqrt (le_of_lt hMc_pos),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  intro i; rw [hdotE, mul_zero, zero_mul, sub_zero]
  fin_cases i <;> simp only [g5Y, vecW, vecWc, eSp2Y, hhW, hyW, hyhW, hyhh_notW, ↓reduceIte]

/-- **EXACT `= 0` ERROR ORACLE ACTION ON `embed5` (`g5Y` Reflection Identity):**
    For EVERY `tab` (with `16 * 2^r ≤ 2^n`), EVERY `h, y : Fin n → Bool`, and EVERY `v : Fin 5 → ℝ`:
      `∑ i : Fin 5, v i * g5Y tab h (xorVec y h) i = ∑ i : Fin 5, Obas5 (pTab tab) v i * g5Y tab h y i`! -/
lemma g5Y_oracle_exact {r n : Nat} (h16 : 16 * 2 ^ r ≤ 2 ^ n)
    (tab : Fin r → (Fin n → Bool)) (h y : Fin n → Bool) (v : Fin 5 → ℝ) :
    ∑ i : Fin 5, v i * g5Y tab h (xorVec y h) i =
      ∑ i : Fin 5, Obas5 (pTab tab) v i * g5Y tab h y i := by
  have hvec : ∀ i : Fin 5,
      g5Y tab h y i - (2 * ∑ j : Fin 5, u5Vec (pTab tab) j * g5Y tab h y j) * u5Vec (pTab tab) i =
        g5Y tab h (xorVec y h) i := by
    by_cases hhW : h ∈ spanW tab
    · exact g5Y_oracle_caseAB h16 tab h y hhW
    · by_cases hyW : y ∈ spanW tab
      · exact g5Y_oracle_caseC h16 tab h y hhW hyW
      · by_cases hyhW : xorVec y h ∈ spanW tab
        · exact g5Y_oracle_caseD h16 tab h y hhW hyW hyhW
        · exact g5Y_oracle_caseE h16 tab h y hhW hyW hyhW
  set sg : ℝ := ∑ j : Fin 5, u5Vec (pTab tab) j * g5Y tab h y j
  set sv : ℝ := ∑ j : Fin 5, u5Vec (pTab tab) j * v j
  calc ∑ i : Fin 5, v i * g5Y tab h (xorVec y h) i
      = ∑ i : Fin 5, v i * (g5Y tab h y i - (2 * sg) * u5Vec (pTab tab) i) := by
        apply Finset.sum_congr rfl; intro i _; rw [hvec i]
    _ = (∑ i : Fin 5, v i * g5Y tab h y i) - (2 * sg) * sv := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        rw [show (2 * sg) * sv = ∑ i : Fin 5, (2 * sg) * (u5Vec (pTab tab) i * v i) from
          Finset.mul_sum Finset.univ (fun i => u5Vec (pTab tab) i * v i) (2 * sg)]
        apply Finset.sum_congr rfl; intro i _; ring
    _ = ∑ i : Fin 5, Obas5 (pTab tab) v i * g5Y tab h y i := by
        unfold Obas5
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        congr 1
        have hrew : (2 * sg) * sv = (2 * sv) * sg := by ring
        rw [hrew, show (2 * sv) * sg = ∑ i : Fin 5, (2 * sv) * (u5Vec (pTab tab) i * g5Y tab h y i) from
          Finset.mul_sum Finset.univ (fun i => u5Vec (pTab tab) i * g5Y tab h y i) (2 * sv)]
        apply Finset.sum_congr rfl; intro i _; ring

lemma embed5_oracle_exact {r n : Nat} (h16 : 16 * 2 ^ r ≤ 2 ^ n)
    (tab : Fin r → (Fin n → Bool)) (H : Fin (2 ^ n) → (Fin n → Bool))
    (v : Fin 5 → ℝ) (p : SupIdx r n) :
    embed5 tab H v (p.1, p.2.1, xorVec p.2.2 (H p.2.1)) =
      embed5 tab H (Obas5 (pTab tab) v) p := by
  unfold embed5; dsimp only
  split_ifs
  · congr 1; congr 1; exact g5Y_oracle_exact h16 tab (H p.2.1) p.2.2 v
  · rfl

/-- **EXACT `= 0` ERROR STEP 2a ACTION ON `embed5`:**
    `step2aMat r n` maps `embed5 tab H v` identically to `embed5 tab H (flip4 v)` for EVERY `H`! -/
lemma embed5_step2a_exact {r n : Nat} (h16 : 16 * 2 ^ r ≤ 2 ^ n)
    {tab : Fin r → (Fin n → Bool)} (hinj : Function.Injective tab)
    (H : Fin (2 ^ n) → (Fin n → Bool)) (v : Fin 5 → ℝ) (p : SupIdx r n) :
    ∑ q : SupIdx r n, step2aMat r n p q * embed5 tab H v q =
      embed5 tab H (fun i => if i = 4 then -v 4 else v i) p := by
  have hlt : (spanW tab).card < 2 ^ n := (pTab_bounds h16 tab).2.2.2
  have hact_tab : isActiveAnc (activeAnc tab) = true :=
    (isActiveAnc_iff (activeAnc tab)).mpr ⟨rfl, hinj, hlt⟩
  have hsupp_W : ∀ (g : SupAnc r n × Fin (2 ^ n)) (q : SupIdx r n), step2aBlock q ≠ some g →
      (if isActiveAnc q.1 ∧ r ≤ q.2.1.val ∧ q.1 = g.1 ∧ q.2.1 = g.2 then vecW g.1.tab q.2.2 else 0) = 0 := by
    intro g q hne; rw [if_neg]; intro h; apply hne
    rcases q with ⟨a, x, y⟩; unfold step2aBlock; dsimp only at h ⊢; rw [if_pos ⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2]
  have hsupp_Wc : ∀ (g : SupAnc r n × Fin (2 ^ n)) (q : SupIdx r n), step2aBlock q ≠ some g →
      (if isActiveAnc q.1 ∧ r ≤ q.2.1.val ∧ q.1 = g.1 ∧ q.2.1 = g.2 then vecWc g.1.tab q.2.2 else 0) = 0 := by
    intro g q hne; rw [if_neg]; intro h; apply hne
    rcases q with ⟨a, x, y⟩; unfold step2aBlock; dsimp only at h ⊢; rw [if_pos ⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2]
  -- Helper: action of `reflWcMat` on `embed5 tab H w` negates coords `0, 2, 4` and preserves `1, 3`!
  have hreflWc : ∀ (w : Fin 5 → ℝ) (q : SupIdx r n),
      ∑ m : SupIdx r n, reflWcMat r n q m * embed5 tab H w m =
        embed5 tab H (fun i => if i = 1 ∨ i = 3 then w i else -w i) q := by
    intro w q; unfold reflWcMat
    by_cases hq : q.1 = activeAnc tab ∧ r ≤ q.2.1.val
    · have hblk : step2aBlock q = some (q.1, q.2.1) := by
        rcases q with ⟨a, x, y⟩; dsimp only at hq; unfold step2aBlock; dsimp only; rw [if_pos ⟨hq.1 ▸ hact_tab, hq.2⟩]
      rw [blockDiffMat_mulVec_some _ _ hsupp_Wc _ hblk]
      have hdot : ∑ m : SupIdx r n,
          ((if isActiveAnc m.1 ∧ r ≤ m.2.1.val ∧ m.1 = q.1 ∧ m.2.1 = q.2.1 then vecWc q.1.tab m.2.2 else 0 : ℝ) : ℂ) *
            embed5 tab H w m =
          (((1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * (w 1 + w 3 * f0 tab (H q.2.1)) : ℝ) : ℂ) := by
        rw [Fintype.sum_prod_type]
        have ha : ∀ a : SupAnc r n,
            ∑ u : Fin (2 ^ n) × (Fin n → Bool),
              ((if isActiveAnc a ∧ r ≤ u.1.val ∧ a = q.1 ∧ u.1 = q.2.1 then vecWc q.1.tab u.2 else 0 : ℝ) : ℂ) *
                embed5 tab H w (a, u.1, u.2) =
            if a = q.1 then
              ∑ y : Fin n → Bool, (vecWc tab y : ℂ) *
                (((1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * ∑ i : Fin 5, w i * g5Y tab (H q.2.1) y i : ℝ) : ℂ)
            else 0 := by
          intro a; by_cases ha : a = q.1
          · subst ha; rw [if_pos rfl, Fintype.sum_prod_type]
            have hx : ∀ x : Fin (2 ^ n),
                ∑ y : Fin n → Bool,
                  ((if isActiveAnc q.1 ∧ r ≤ x.val ∧ q.1 = q.1 ∧ x = q.2.1 then vecWc q.1.tab y else 0 : ℝ) : ℂ) *
                    embed5 tab H w (q.1, x, y) =
                if x = q.2.1 then
                  ∑ y : Fin n → Bool, (vecWc tab y : ℂ) *
                    (((1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * ∑ i : Fin 5, w i * g5Y tab (H q.2.1) y i : ℝ) : ℂ)
                else 0 := by
              intro x; by_cases hx : x = q.2.1
              · subst hx; rw [if_pos rfl]
                apply Finset.sum_congr rfl; intro y _
                have ha1 : q.1 = activeAnc tab := hq.1
                have ha2 : isActiveAnc q.1 = true := ha1 ▸ hact_tab
                have htab_q : q.1.tab = tab := by rw [ha1]; rfl
                rw [if_pos ⟨ha2, hq.2, rfl, rfl⟩, htab_q]
                unfold embed5; rw [if_pos ⟨ha1, hq.2⟩]
              · rw [if_neg hx]; apply Finset.sum_eq_zero; intro y _; simp [hx]
            rw [Finset.sum_congr rfl (fun x _ => hx x)]; simp
          · rw [if_neg ha]; apply Finset.sum_eq_zero; intro u _; simp [ha]
        rw [Finset.sum_congr rfl (fun a _ => ha a)]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum]
        congr 1
        have hexp : ∀ y : Fin n → Bool,
            vecWc tab y * ((1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * ∑ i : Fin 5, w i * g5Y tab (H q.2.1) y i) =
            (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) *
              (w 0 * (vecW tab y * vecWc tab y) + w 1 * vecWc tab y ^ 2 +
               (w 2 * f0 tab (H q.2.1)) * (vecW tab y * vecWc tab y) +
               (w 3 * f0 tab (H q.2.1)) * vecWc tab y ^ 2 +
               w 4 * (vecWc tab y * eSp2Y tab (H q.2.1) y)) := fun y => by
          rw [Fin.sum_univ_five]; dsimp only [g5Y]; ring
        simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          vecW_mul_vecWc, Finset.sum_const_zero, vecWc_norm_sq hlt, sum_vecWc_mul_eSp2Y h16]
        ring
      rw [hdot]
      have ha1 : q.1 = activeAnc tab := hq.1
      have htab_q : q.1.tab = tab := by rw [ha1]; rfl
      rw [if_pos ⟨ha1 ▸ hact_tab, hq.2, rfl, rfl⟩, htab_q]
      unfold embed5; rw [if_pos hq, if_pos hq]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub]
      congr 1; rw [Fin.sum_univ_five, Fin.sum_univ_five]; dsimp only [g5Y]
      simp only [Fin.reduceEq, or_false, false_or, or_true, true_or, ↓reduceIte]; ring
    · -- Outside `(activeAnc tab, x ≥ r)`: `embed5` is `0`!
      have hemb0 : embed5 tab H (fun i => if i = 1 ∨ i = 3 then w i else -w i) q = 0 := by
        unfold embed5; rw [if_neg hq]
      have hemb0' : embed5 tab H w q = 0 := by unfold embed5; rw [if_neg hq]
      rw [hemb0]
      cases hblk : step2aBlock q with
      | none => rw [blockDiffMat_mulVec_none _ _ _ hblk, hemb0']
      | some g =>
        rw [blockDiffMat_mulVec_some _ _ hsupp_Wc _ hblk, hemb0', sub_zero]
        have hg_ne : ¬ (g.1 = activeAnc tab ∧ r ≤ g.2.val) := by
          rcases q with ⟨a, x, y⟩; unfold step2aBlock at hblk; dsimp only at hblk hq
          split_ifs at hblk with hact
          have hg : (a, x) = g := Option.some.inj hblk
          rw [← hg]; exact hq
        have hsum0 : ∑ m : SupIdx r n,
            ((if isActiveAnc m.1 ∧ r ≤ m.2.1.val ∧ m.1 = g.1 ∧ m.2.1 = g.2 then vecWc g.1.tab m.2.2 else 0 : ℝ) : ℂ) *
              embed5 tab H w m = 0 := by
          apply Finset.sum_eq_zero; intro m _
          by_cases hm : m.1 = activeAnc tab ∧ r ≤ m.2.1.val
          · have hne : ¬ (m.1 = g.1 ∧ m.2.1 = g.2) := by
              intro h; apply hg_ne; rw [← h.1, ← h.2]; exact hm
            rw [if_neg (fun hc => hne ⟨hc.2.2.1, hc.2.2.2⟩)]; simp
          · unfold embed5; rw [if_neg hm, mul_zero]
        rw [hsum0, mul_zero]
  -- Helper: action of `reflWMat` on `embed5 tab H w` preserves coords `0, 2` and negates `1, 3, 4`!
  have hreflW : ∀ (w : Fin 5 → ℝ) (q : SupIdx r n),
      ∑ m : SupIdx r n, reflWMat r n q m * embed5 tab H w m =
        embed5 tab H (fun i => if i = 0 ∨ i = 2 then w i else -w i) q := by
    intro w q; unfold reflWMat
    by_cases hq : q.1 = activeAnc tab ∧ r ≤ q.2.1.val
    · have hblk : step2aBlock q = some (q.1, q.2.1) := by
        rcases q with ⟨a, x, y⟩; dsimp only at hq; unfold step2aBlock; dsimp only; rw [if_pos ⟨hq.1 ▸ hact_tab, hq.2⟩]
      rw [blockDiffMat_mulVec_some _ _ hsupp_W _ hblk]
      have hdot : ∑ m : SupIdx r n,
          ((if isActiveAnc m.1 ∧ r ≤ m.2.1.val ∧ m.1 = q.1 ∧ m.2.1 = q.2.1 then vecW q.1.tab m.2.2 else 0 : ℝ) : ℂ) *
            embed5 tab H w m =
          (((1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * (w 0 + w 2 * f0 tab (H q.2.1)) : ℝ) : ℂ) := by
        rw [Fintype.sum_prod_type]
        have ha : ∀ a : SupAnc r n,
            ∑ u : Fin (2 ^ n) × (Fin n → Bool),
              ((if isActiveAnc a ∧ r ≤ u.1.val ∧ a = q.1 ∧ u.1 = q.2.1 then vecW q.1.tab u.2 else 0 : ℝ) : ℂ) *
                embed5 tab H w (a, u.1, u.2) =
            if a = q.1 then
              ∑ y : Fin n → Bool, (vecW tab y : ℂ) *
                (((1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * ∑ i : Fin 5, w i * g5Y tab (H q.2.1) y i : ℝ) : ℂ)
            else 0 := by
          intro a; by_cases ha : a = q.1
          · subst ha; rw [if_pos rfl, Fintype.sum_prod_type]
            have hx : ∀ x : Fin (2 ^ n),
                ∑ y : Fin n → Bool,
                  ((if isActiveAnc q.1 ∧ r ≤ x.val ∧ q.1 = q.1 ∧ x = q.2.1 then vecW q.1.tab y else 0 : ℝ) : ℂ) *
                    embed5 tab H w (q.1, x, y) =
                if x = q.2.1 then
                  ∑ y : Fin n → Bool, (vecW tab y : ℂ) *
                    (((1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * ∑ i : Fin 5, w i * g5Y tab (H q.2.1) y i : ℝ) : ℂ)
                else 0 := by
              intro x; by_cases hx : x = q.2.1
              · subst hx; rw [if_pos rfl]
                apply Finset.sum_congr rfl; intro y _
                have ha1 : q.1 = activeAnc tab := hq.1
                have ha2 : isActiveAnc q.1 = true := ha1 ▸ hact_tab
                have htab_q : q.1.tab = tab := by rw [ha1]; rfl
                rw [if_pos ⟨ha2, hq.2, rfl, rfl⟩, htab_q]
                unfold embed5; rw [if_pos ⟨ha1, hq.2⟩]
              · rw [if_neg hx]; apply Finset.sum_eq_zero; intro y _; simp [hx]
            rw [Finset.sum_congr rfl (fun x _ => hx x)]; simp
          · rw [if_neg ha]; apply Finset.sum_eq_zero; intro u _; simp [ha]
        rw [Finset.sum_congr rfl (fun a _ => ha a)]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum]
        congr 1
        have hexp : ∀ y : Fin n → Bool,
            vecW tab y * ((1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * ∑ i : Fin 5, w i * g5Y tab (H q.2.1) y i) =
            (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) *
              (w 0 * vecW tab y ^ 2 + w 1 * (vecW tab y * vecWc tab y) +
               (w 2 * f0 tab (H q.2.1)) * vecW tab y ^ 2 +
               (w 3 * f0 tab (H q.2.1)) * (vecW tab y * vecWc tab y) +
               w 4 * (vecW tab y * eSp2Y tab (H q.2.1) y)) := fun y => by
          rw [Fin.sum_univ_five]; dsimp only [g5Y]; ring
        simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          vecW_mul_vecWc, Finset.sum_const_zero, vecW_norm_sq, sum_vecW_mul_eSp2Y]
        ring
      rw [hdot]
      have ha1 : q.1 = activeAnc tab := hq.1
      have htab_q : q.1.tab = tab := by rw [ha1]; rfl
      rw [if_pos ⟨ha1 ▸ hact_tab, hq.2, rfl, rfl⟩, htab_q]
      unfold embed5; rw [if_pos hq, if_pos hq]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub]
      congr 1; rw [Fin.sum_univ_five, Fin.sum_univ_five]; dsimp only [g5Y]
      simp only [Fin.reduceEq, or_false, false_or, or_true, true_or, ↓reduceIte]; ring
    · have hemb0 : embed5 tab H (fun i => if i = 0 ∨ i = 2 then w i else -w i) q = 0 := by
        unfold embed5; rw [if_neg hq]
      have hemb0' : embed5 tab H w q = 0 := by unfold embed5; rw [if_neg hq]
      rw [hemb0]
      cases hblk : step2aBlock q with
      | none => rw [blockDiffMat_mulVec_none _ _ _ hblk, hemb0']
      | some g =>
        rw [blockDiffMat_mulVec_some _ _ hsupp_W _ hblk, hemb0', sub_zero]
        have hg_ne : ¬ (g.1 = activeAnc tab ∧ r ≤ g.2.val) := by
          rcases q with ⟨a, x, y⟩; unfold step2aBlock at hblk; dsimp only at hblk hq
          split_ifs at hblk with hact
          have hg : (a, x) = g := Option.some.inj hblk
          rw [← hg]; exact hq
        have hsum0 : ∑ m : SupIdx r n,
            ((if isActiveAnc m.1 ∧ r ≤ m.2.1.val ∧ m.1 = g.1 ∧ m.2.1 = g.2 then vecW g.1.tab m.2.2 else 0 : ℝ) : ℂ) *
              embed5 tab H w m = 0 := by
          apply Finset.sum_eq_zero; intro m _
          by_cases hm : m.1 = activeAnc tab ∧ r ≤ m.2.1.val
          · have hne : ¬ (m.1 = g.1 ∧ m.2.1 = g.2) := by
              intro h; apply hg_ne; rw [← h.1, ← h.2]; exact hm
            rw [if_neg (fun hc => hne ⟨hc.2.2.1, hc.2.2.2⟩)]; simp
          · unfold embed5; rw [if_neg hm, mul_zero]
        rw [hsum0, mul_zero]
  -- Compose `diagSignMat * reflWMat * reflWcMat`!
  unfold step2aMat
  rw [matrix_mulVec_mul, matrix_mulVec_mul]
  simp_rw [hreflWc, hreflW]
  unfold diagSignMat
  have hterm : ∀ q : SupIdx r n,
      (if p = q then (if isActiveAnc p.1 ∧ r ≤ p.2.1.val then (-1 : ℂ) else 1) else 0) *
        embed5 tab H (fun i => if i = 0 ∨ i = 2 then (if i = 1 ∨ i = 3 then v i else -v i)
                               else -(if i = 1 ∨ i = 3 then v i else -v i)) q =
      if q = p then
        (if isActiveAnc p.1 ∧ r ≤ p.2.1.val then (-1 : ℂ) else 1) *
        embed5 tab H (fun i => if i = 0 ∨ i = 2 then (if i = 1 ∨ i = 3 then v i else -v i)
                               else -(if i = 1 ∨ i = 3 then v i else -v i)) p
      else 0 := fun q => by
    by_cases hq : q = p
    · subst hq; simp
    · simp [hq, Ne.symm hq]
  simp_rw [hterm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold embed5
  by_cases hp : p.1 = activeAnc tab ∧ r ≤ p.2.1.val
  · rw [if_pos ⟨hp.1 ▸ hact_tab, hp.2⟩, if_pos hp, if_pos hp]
    rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
    congr 1; rw [Fin.sum_univ_five, Fin.sum_univ_five]; dsimp only
    simp only [Fin.reduceEq, or_false, false_or, or_true, true_or, ↓reduceIte]; ring
  · rw [if_neg hp, if_neg hp, mul_zero]

/-- Ideal 5-state action of Step 2b alone (`V_none(s)` on coords `0, 1`, identity on `2, 3, 4`). -/
def V2b5 (k s : Nat) (v : Fin 5 → ℝ) : Fin 5 → ℝ
  | 0 => step2bC11 k s * v 0 + step2bC12 k s * v 1
  | 1 => step2bC21 k s * v 0 + step2bC22 k s * v 1
  | 2 => v 2
  | 3 => v 3
  | 4 => v 4

lemma V2b5_comp_flip4 (k s : Nat) (hs : s + 1 < k) (v : Fin 5 → ℝ) :
    V2b5 k s (fun i => if i = 4 then -v 4 else v i) = U5step k s v := by
  funext i; unfold V2b5 U5step step2bC11 step2bC12 step2bC21 step2bC22
  by_cases hs0 : s = 0
  · subst hs0; fin_cases i <;> simp
  · fin_cases i <;> simp [hs0, hs]

lemma V2b5_last (k : Nat) (hk : 2 ≤ k) (v : Fin 5 → ℝ) :
    V2b5 k (k - 1) v = U5step k (k - 1) v := by
  funext i; unfold V2b5 U5step step2bC11 step2bC12 step2bC21 step2bC22
  have hne : k - 1 ≠ 0 := by omega
  have hnot : ¬ (k - 1 + 1 < k) := by omega
  fin_cases i <;> simp [hne, hnot]

/-- Empirical mean `α_H tab H := (1 / N_rem) * ∑ x ∈ X_rem, f0 tab (H x)`. -/
noncomputable def alphaH {r n : Nat} (tab : Fin r → (Fin n → Bool))
    (H : Fin (2 ^ n) → (Fin n → Bool)) : ℝ :=
  (1 / ((2 ^ n - r : Nat) : ℝ)) * ∑ x : XRem r n, f0 tab (H x.val)

/-- **EXACT STEP 2b RESIDUAL FORMULA ON `embed5` (ZERO APPROXIMATION!):**
    For fixed active `tab` (`idx_tab`), `step2bMat` differs from `embed5 tab H (V2b5 k s v)` by
    EXACTLY `α_H * (((c11 - 1) v₂ + c12 v₃) |N₀⟩ + (c21 v₂ + (c22 - 1) v₃) |N₊⟩)`! -/
lemma embed5_step2b_residual {r n : Nat} (hrN : r < 2 ^ n) (h16 : 16 * 2 ^ r ≤ 2 ^ n)
    {tab : Fin r → (Fin n → Bool)} (hinj : Function.Injective tab)
    (H : Fin (2 ^ n) → (Fin n → Bool)) (k s : Nat) (v : Fin 5 → ℝ) (p : SupIdx r n) :
    let hact : isActiveAnc (activeAnc tab) = true :=
      (isActiveAnc_iff (activeAnc tab)).mpr ⟨rfl, hinj, (pTab_bounds h16 tab).2.2.2⟩
    let idx : ActiveTab r n := ⟨tab, hact⟩
    (∑ q : SupIdx r n, step2bMat r n k s p q * embed5 tab H v q) - embed5 tab H (V2b5 k s v) p =
      ((alphaH tab H : ℝ) : ℂ) *
        ((((step2bC11 k s - 1) * v 2 + step2bC12 k s * v 3 : ℝ) : ℂ) * (vecN0 idx p : ℂ) +
         (((step2bC21 k s * v 2 + (step2bC22 k s - 1) * v 3 : ℝ) : ℂ) * (vecNp idx p : ℂ))) := by
  dsimp only
  have hlt : (spanW tab).card < 2 ^ n := (pTab_bounds h16 tab).2.2.2
  have hact : isActiveAnc (activeAnc tab) = true := (isActiveAnc_iff (activeAnc tab)).mpr ⟨rfl, hinj, hlt⟩
  let idx : ActiveTab r n := ⟨tab, hact⟩
  have hNrem_pos : (0 : ℝ) < ((2 ^ n - r : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ n - r)
  have hsN_sq : (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) =
      1 / ((2 ^ n - r : Nat) : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (le_of_lt hNrem_pos)]
  -- Compute inner products `⟨vecN0 idx', embed5 tab H v⟩` and `⟨vecNp idx', embed5 tab H v⟩` for ALL `idx'`!
  have hdotN0 : ∀ idx' : ActiveTab r n,
      ∑ q : SupIdx r n, (vecN0 idx' q : ℂ) * embed5 tab H v q =
        if idx' = idx then ((v 0 + alphaH tab H * v 2 : ℝ) : ℂ) else 0 := by
    intro idx'
    by_cases heq : idx' = idx
    · subst heq; rw [if_pos rfl, Fintype.sum_prod_type]
      have ha : ∀ a : SupAnc r n,
          ∑ u : Fin (2 ^ n) × (Fin n → Bool), (vecN0 idx (a, u.1, u.2) : ℂ) * embed5 tab H v (a, u.1, u.2) =
          if a = activeAnc tab then
            ∑ x : Fin (2 ^ n), if r ≤ x.val then
              (((1 / ((2 ^ n - r : Nat) : ℝ)) * (v 0 + f0 tab (H x) * v 2) : ℝ) : ℂ)
            else 0
          else 0 := by
        intro a; by_cases ha : a = activeAnc tab
        · subst ha; rw [if_pos rfl, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro x _
          by_cases hx : r ≤ x.val
          · rw [if_pos hx]
            have hpt : ∀ y : Fin n → Bool,
                (vecN0 idx (activeAnc tab, x, y) : ℂ) * embed5 tab H v (activeAnc tab, x, y) =
                (((1 / ((2 ^ n - r : Nat) : ℝ)) *
                  (v 0 * vecW tab y ^ 2 + v 1 * (vecW tab y * vecWc tab y) +
                   (v 2 * f0 tab (H x)) * vecW tab y ^ 2 +
                   (v 3 * f0 tab (H x)) * (vecW tab y * vecWc tab y) +
                   v 4 * (vecW tab y * eSp2Y tab (H x) y)) : ℝ) : ℂ) := fun y => by
              unfold vecN0 embed5; rw [if_pos ⟨rfl, hx⟩, if_pos ⟨rfl, hx⟩, ← Complex.ofReal_mul]
              congr 1; rw [Fin.sum_univ_five]; dsimp only [g5Y, idx]
              calc (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) * vecW tab y) *
                    (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) *
                      (v 0 * vecW tab y + v 1 * vecWc tab y + v 2 * (f0 tab (H x) * vecW tab y) +
                       v 3 * (f0 tab (H x) * vecWc tab y) + v 4 * eSp2Y tab (H x) y))
                  = ((1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ)))) *
                      (v 0 * vecW tab y ^ 2 + v 1 * (vecW tab y * vecWc tab y) +
                       (v 2 * f0 tab (H x)) * vecW tab y ^ 2 +
                       (v 3 * f0 tab (H x)) * (vecW tab y * vecWc tab y) +
                       v 4 * (vecW tab y * eSp2Y tab (H x) y)) := by ring
                _ = _ := by rw [hsN_sq]
            simp_rw [hpt, ← Complex.ofReal_sum]
            congr 1
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
              vecW_mul_vecWc, Finset.sum_const_zero, vecW_norm_sq, sum_vecW_mul_eSp2Y]
            ring
          · rw [if_neg hx]; apply Finset.sum_eq_zero; intro y _; unfold vecN0; simp [hx]
        · rw [if_neg ha]; apply Finset.sum_eq_zero; intro u _; unfold vecN0; simp [ha, idx]
      rw [Finset.sum_congr rfl (fun a _ => ha a)]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hrew : ∑ x : Fin (2 ^ n), (if r ≤ x.val then
            (((1 / ((2 ^ n - r : Nat) : ℝ)) * (v 0 + f0 tab (H x) * v 2) : ℝ) : ℂ) else 0) =
          (((∑ x : Fin (2 ^ n), if r ≤ x.val then
            (1 / ((2 ^ n - r : Nat) : ℝ)) * (v 0 + f0 tab (H x) * v 2) else 0) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp
      rw [hrew]; congr 1
      have hsub_eq : ∑ x : Fin (2 ^ n), (if r ≤ x.val then
            (1 / ((2 ^ n - r : Nat) : ℝ)) * (v 0 + f0 tab (H x) * v 2) else 0) =
          ∑ x : XRem r n, (1 / ((2 ^ n - r : Nat) : ℝ)) * (v 0 + f0 tab (H x.val) * v 2) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype (p := fun x : Fin (2 ^ n) => r ≤ x.val)
          (Finset.univ.filter (fun x : Fin (2 ^ n) => r ≤ x.val))
          (fun _ => by simp) (fun x => (1 / ((2 ^ n - r : Nat) : ℝ)) * (v 0 + f0 tab (H x) * v 2))
      rw [hsub_eq, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        card_XRem hrN, nsmul_eq_mul, ← Finset.sum_mul]
      unfold alphaH
      have h1 : (1 / ((2 ^ n - r : Nat) : ℝ)) * (((2 ^ n - r : Nat) : ℝ) * v 0) = v 0 := by
        field_simp [ne_of_gt hNrem_pos]
      rw [mul_add, h1]; ring
    · rw [if_neg heq]; apply Finset.sum_eq_zero; intro q _
      unfold vecN0 embed5
      by_cases h1 : q.1 = activeAnc idx'.val ∧ r ≤ q.2.1.val
      · have h2 : ¬ (q.1 = activeAnc tab ∧ r ≤ q.2.1.val) := by
          intro h2; apply heq; exact Subtype.ext (activeAnc_injective (h1.1.symm.trans h2.1))
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1]; simp
  have hdotNp : ∀ idx' : ActiveTab r n,
      ∑ q : SupIdx r n, (vecNp idx' q : ℂ) * embed5 tab H v q =
        if idx' = idx then ((v 1 + alphaH tab H * v 3 : ℝ) : ℂ) else 0 := by
    intro idx'
    by_cases heq : idx' = idx
    · subst heq; rw [if_pos rfl, Fintype.sum_prod_type]
      have ha : ∀ a : SupAnc r n,
          ∑ u : Fin (2 ^ n) × (Fin n → Bool), (vecNp idx (a, u.1, u.2) : ℂ) * embed5 tab H v (a, u.1, u.2) =
          if a = activeAnc tab then
            ∑ x : Fin (2 ^ n), if r ≤ x.val then
              (((1 / ((2 ^ n - r : Nat) : ℝ)) * (v 1 + f0 tab (H x) * v 3) : ℝ) : ℂ)
            else 0
          else 0 := by
        intro a; by_cases ha : a = activeAnc tab
        · subst ha; rw [if_pos rfl, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro x _
          by_cases hx : r ≤ x.val
          · rw [if_pos hx]
            have hpt : ∀ y : Fin n → Bool,
                (vecNp idx (activeAnc tab, x, y) : ℂ) * embed5 tab H v (activeAnc tab, x, y) =
                (((1 / ((2 ^ n - r : Nat) : ℝ)) *
                  (v 0 * (vecW tab y * vecWc tab y) + v 1 * vecWc tab y ^ 2 +
                   (v 2 * f0 tab (H x)) * (vecW tab y * vecWc tab y) +
                   (v 3 * f0 tab (H x)) * vecWc tab y ^ 2 +
                   v 4 * (vecWc tab y * eSp2Y tab (H x) y)) : ℝ) : ℂ) := fun y => by
              unfold vecNp embed5; rw [if_pos ⟨rfl, hx⟩, if_pos ⟨rfl, hx⟩, ← Complex.ofReal_mul]
              congr 1; rw [Fin.sum_univ_five]; dsimp only [g5Y, idx]
              calc (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) * vecWc tab y) *
                    (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) *
                      (v 0 * vecW tab y + v 1 * vecWc tab y + v 2 * (f0 tab (H x) * vecW tab y) +
                       v 3 * (f0 tab (H x) * vecWc tab y) + v 4 * eSp2Y tab (H x) y))
                  = ((1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ)))) *
                      (v 0 * (vecW tab y * vecWc tab y) + v 1 * vecWc tab y ^ 2 +
                       (v 2 * f0 tab (H x)) * (vecW tab y * vecWc tab y) +
                       (v 3 * f0 tab (H x)) * vecWc tab y ^ 2 +
                       v 4 * (vecWc tab y * eSp2Y tab (H x) y)) := by ring
                _ = _ := by rw [hsN_sq]
            simp_rw [hpt, ← Complex.ofReal_sum]
            congr 1
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
              vecW_mul_vecWc, Finset.sum_const_zero, vecWc_norm_sq hlt, sum_vecWc_mul_eSp2Y h16]
            ring
          · rw [if_neg hx]; apply Finset.sum_eq_zero; intro y _; unfold vecNp; simp [hx]
        · rw [if_neg ha]; apply Finset.sum_eq_zero; intro u _; unfold vecNp; simp [ha, idx]
      rw [Finset.sum_congr rfl (fun a _ => ha a)]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hrew : ∑ x : Fin (2 ^ n), (if r ≤ x.val then
            (((1 / ((2 ^ n - r : Nat) : ℝ)) * (v 1 + f0 tab (H x) * v 3) : ℝ) : ℂ) else 0) =
          (((∑ x : Fin (2 ^ n), if r ≤ x.val then
            (1 / ((2 ^ n - r : Nat) : ℝ)) * (v 1 + f0 tab (H x) * v 3) else 0) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp
      rw [hrew]; congr 1
      have hsub_eq : ∑ x : Fin (2 ^ n), (if r ≤ x.val then
            (1 / ((2 ^ n - r : Nat) : ℝ)) * (v 1 + f0 tab (H x) * v 3) else 0) =
          ∑ x : XRem r n, (1 / ((2 ^ n - r : Nat) : ℝ)) * (v 1 + f0 tab (H x.val) * v 3) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype (p := fun x : Fin (2 ^ n) => r ≤ x.val)
          (Finset.univ.filter (fun x : Fin (2 ^ n) => r ≤ x.val))
          (fun _ => by simp) (fun x => (1 / ((2 ^ n - r : Nat) : ℝ)) * (v 1 + f0 tab (H x) * v 3))
      rw [hsub_eq, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        card_XRem hrN, nsmul_eq_mul, ← Finset.sum_mul]
      unfold alphaH
      have h1 : (1 / ((2 ^ n - r : Nat) : ℝ)) * (((2 ^ n - r : Nat) : ℝ) * v 1) = v 1 := by
        field_simp [ne_of_gt hNrem_pos]
      rw [mul_add, h1]; ring
    · rw [if_neg heq]; apply Finset.sum_eq_zero; intro q _
      unfold vecNp embed5
      by_cases h1 : q.1 = activeAnc idx'.val ∧ r ≤ q.2.1.val
      · have h2 : ¬ (q.1 = activeAnc tab ∧ r ≤ q.2.1.val) := by
          intro h2; apply heq; exact Subtype.ext (activeAnc_injective (h1.1.symm.trans h2.1))
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1]; simp
  -- Plug into `ortho2DMat_mulVec`!
  unfold step2bMat
  rw [ortho2DMat_mulVec]
  have hterm : ∀ idx' : ActiveTab r n,
      ((((step2bC11 k s - 1 : ℝ) : ℂ) * (∑ q : SupIdx r n, (vecN0 idx' q : ℂ) * embed5 tab H v q) +
        ((step2bC12 k s : ℝ) : ℂ) * (∑ q : SupIdx r n, (vecNp idx' q : ℂ) * embed5 tab H v q)) * (vecN0 idx' p : ℂ) +
       (((step2bC21 k s : ℝ) : ℂ) * (∑ q : SupIdx r n, (vecN0 idx' q : ℂ) * embed5 tab H v q) +
        ((step2bC22 k s - 1 : ℝ) : ℂ) * (∑ q : SupIdx r n, (vecNp idx' q : ℂ) * embed5 tab H v q)) * (vecNp idx' p : ℂ)) =
      if idx' = idx then
        ((((step2bC11 k s - 1 : ℝ) : ℂ) * ((v 0 + alphaH tab H * v 2 : ℝ) : ℂ) +
          ((step2bC12 k s : ℝ) : ℂ) * ((v 1 + alphaH tab H * v 3 : ℝ) : ℂ)) * (vecN0 idx p : ℂ) +
         (((step2bC21 k s : ℝ) : ℂ) * ((v 0 + alphaH tab H * v 2 : ℝ) : ℂ) +
          ((step2bC22 k s - 1 : ℝ) : ℂ) * ((v 1 + alphaH tab H * v 3 : ℝ) : ℂ)) * (vecNp idx p : ℂ))
      else 0 := by
    intro idx'; rw [hdotN0 idx', hdotNp idx']
    by_cases h : idx' = idx
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl (fun idx' _ => hterm idx')]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Subtract `embed5 tab H (V2b5 k s v) p`!
  unfold embed5 vecN0 vecNp
  by_cases hp : p.1 = activeAnc tab ∧ r ≤ p.2.1.val
  · rw [if_pos hp, if_pos hp, if_pos hp, if_pos hp]
    dsimp only [idx]
    push_cast
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    dsimp only [V2b5, g5Y]
    push_cast; ring
  · rw [if_neg hp, if_neg hp, if_neg hp, if_neg hp]; simp

/-- **Exact Pairwise Independence Variance (`E_{H_rem}[α_H²] = 1 / N_rem`):** -/
lemma avg_alphaH_sq_eq {r n : Nat} (hrN : r < 2 ^ n) (h16 : 16 * 2 ^ r ≤ 2 ^ n)
    (tab : Fin r → (Fin n → Bool)) :
    (1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) *
      ∑ H_rem : XRem r n → (Fin n → Bool), alphaH tab (joinH tab H_rem) ^ 2 =
      1 / ((2 ^ n - r : Nat) : ℝ) := by
  have hNrem_pos : (0 : ℝ) < ((2 ^ n - r : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ n - r)
  have hcard_pos : (0 : ℝ) < (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcardY : (Fintype.card (Fin n → Bool) : ℝ) = ((2 ^ n : Nat) : ℝ) := by simp
  have hrew_a : ∀ H_rem : XRem r n → (Fin n → Bool),
      alphaH tab (joinH tab H_rem) ^ 2 =
        (1 / ((2 ^ n - r : Nat) : ℝ)) ^ 2 *
          ∑ x₁ : XRem r n, ∑ x₂ : XRem r n, f0 tab (H_rem x₁) * f0 tab (H_rem x₂) := by
    intro H_rem; unfold alphaH
    have hpt : ∀ x : XRem r n, f0 tab (joinH tab H_rem x.val) = f0 tab (H_rem x) := fun x => by
      rw [joinH_of_ge tab H_rem x.val x.property]
    simp_rw [hpt, mul_pow, sq, Finset.sum_mul, Finset.mul_sum]
  simp_rw [hrew_a]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ x₁ : XRem r n,
      ∑ H_rem : XRem r n → (Fin n → Bool), ∑ x₂ : XRem r n, f0 tab (H_rem x₁) * f0 tab (H_rem x₂) =
        (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ) := by
    intro x₁
    rw [Finset.sum_comm]
    have hx2 : ∀ x₂ : XRem r n,
        ∑ H_rem : XRem r n → (Fin n → Bool), f0 tab (H_rem x₁) * f0 tab (H_rem x₂) =
        if x₂ = x₁ then (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ) else 0 := by
      intro x₂
      by_cases h12 : x₂ = x₁
      · subst h12; rw [if_pos rfl]
        let e1 : (XRem r n → (Fin n → Bool)) ≃ (Fin n → Bool) × ({ x : XRem r n // x ≠ x₂ } → (Fin n → Bool)) :=
          { toFun := fun g => (g x₂, fun y => g y.val)
            invFun := fun p x => if hx : x = x₂ then p.1 else p.2 ⟨x, hx⟩
            left_inv := fun g => by funext x; by_cases hx : x = x₂ <;> simp [hx]
            right_inv := fun ⟨y0, rest⟩ => by
              ext1
              · simp
              · funext ⟨x, hx⟩; simp [hx] }
        rw [Fintype.sum_equiv e1 (fun g => f0 tab (g x₂) * f0 tab (g x₂))
          (fun p => f0 tab p.1 * f0 tab p.1) (fun _ => rfl)]
        rw [Fintype.sum_prod_type, Finset.sum_comm]; dsimp only
        simp_rw [← sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sum_f0_sq_eq_card h16 tab]
        have hcard_eq : (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ) =
            (Fintype.card ({ x : XRem r n // x ≠ x₂ } → (Fin n → Bool)) : ℝ) * ((2 ^ n : Nat) : ℝ) := by
          have hc := Fintype.card_congr e1
          rw [Fintype.card_prod] at hc
          have hcast : (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ) =
              (Fintype.card (Fin n → Bool) : ℝ) * (Fintype.card ({ x : XRem r n // x ≠ x₂ } → (Fin n → Bool)) : ℝ) := by
            exact_mod_cast hc
          rw [hcast, hcardY]; ring
        rw [hcard_eq]
      · rw [if_neg h12]
        let e2 : (XRem r n → (Fin n → Bool)) ≃
            (Fin n → Bool) × (Fin n → Bool) × ({ x : XRem r n // x ≠ x₁ ∧ x ≠ x₂ } → (Fin n → Bool)) :=
          { toFun := fun g => (g x₁, g x₂, fun y => g y.val)
            invFun := fun p x =>
              if h1 : x = x₁ then p.1 else if h2 : x = x₂ then p.2.1 else p.2.2 ⟨x, h1, h2⟩
            left_inv := fun g => by
              funext x; by_cases h1 : x = x₁
              · simp [h1]
              · by_cases h2 : x = x₂ <;> simp [h1, h2, h12]
            right_inv := fun ⟨y1, y2, rest⟩ => by
              ext1
              · simp
              · ext1
                · simp [h12]
                · funext ⟨x, h1, h2⟩; simp [h1, h2] }
        rw [Fintype.sum_equiv e2 (fun g => f0 tab (g x₁) * f0 tab (g x₂))
          (fun p => f0 tab p.1 * f0 tab p.2.1) (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        have h1 : ∀ y1 : Fin n → Bool,
            ∑ u : (Fin n → Bool) × ({ x : XRem r n // x ≠ x₁ ∧ x ≠ x₂ } → (Fin n → Bool)),
              f0 tab y1 * f0 tab u.1 = 0 := by
          intro y1; rw [Fintype.sum_prod_type, Finset.sum_comm]
          apply Finset.sum_eq_zero; intro _ _
          rw [← Finset.mul_sum, sum_f0_eq_zero h16 tab, mul_zero]
        simp_rw [h1, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl (fun x₂ _ => hx2 x₂)]; simp
  rw [Finset.sum_congr rfl (fun x₁ _ => hinner x₁)]
  rw [Finset.sum_const, Finset.card_univ, card_XRem hrN, nsmul_eq_mul]
  field_simp [ne_of_gt hcard_pos, ne_of_gt hNrem_pos]; ring

/-- Generic `L²` triangle inequality on `ι → ℂ`:
    `√(∑ i, ‖f i + g i‖²) ≤ √(∑ i, ‖f i‖²) + √(∑ i, ‖g i‖²)`. -/
private lemma sqrt_sum_norm_add_le {ι : Type*} [Fintype ι] (f g : ι → ℂ) :
    Real.sqrt (∑ i : ι, ‖f i + g i‖ ^ 2) ≤
      Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) + Real.sqrt (∑ i : ι, ‖g i‖ ^ 2) := by
  have hf : 0 ≤ ∑ i : ι, ‖f i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hg : 0 ≤ ∑ i : ι, ‖g i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have htri : ∑ i : ι, ‖f i + g i‖ ^ 2 ≤ ∑ i : ι, (‖f i‖ + ‖g i‖) ^ 2 :=
    Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun i => ‖f i‖) (fun i => ‖g i‖)
  have hcross : ∑ i : ι, ‖f i‖ * ‖g i‖ ≤
      Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) * Real.sqrt (∑ i : ι, ‖g i‖ ^ 2) := by
    have hnn : 0 ≤ ∑ i : ι, ‖f i‖ * ‖g i‖ := Finset.sum_nonneg (fun _ _ => by positivity)
    have hsq : (∑ i : ι, ‖f i‖ * ‖g i‖) ^ 2 ≤
        (Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) * Real.sqrt (∑ i : ι, ‖g i‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hf, Real.sq_sqrt hg]; exact hcs
    calc ∑ i : ι, ‖f i‖ * ‖g i‖
        = Real.sqrt ((∑ i : ι, ‖f i‖ * ‖g i‖) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt ((Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) * Real.sqrt (∑ i : ι, ‖g i‖ ^ 2)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) * Real.sqrt (∑ i : ι, ‖g i‖ ^ 2) :=
          Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hexp : ∑ i : ι, (‖f i‖ + ‖g i‖) ^ 2 =
      (∑ i : ι, ‖f i‖ ^ 2) + 2 * (∑ i : ι, ‖f i‖ * ‖g i‖) + (∑ i : ι, ‖g i‖ ^ 2) := by
    have hpt : ∀ i : ι, (‖f i‖ + ‖g i‖) ^ 2 = ‖f i‖ ^ 2 + 2 * (‖f i‖ * ‖g i‖) + ‖g i‖ ^ 2 := fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq_le : ∑ i : ι, ‖f i + g i‖ ^ 2 ≤
      (Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) + Real.sqrt (∑ i : ι, ‖g i‖ ^ 2)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hf, Real.sq_sqrt hg]; linarith only [htri, hexp, hcross]
  calc Real.sqrt (∑ i : ι, ‖f i + g i‖ ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) + Real.sqrt (∑ i : ι, ‖g i‖ ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) + Real.sqrt (∑ i : ι, ‖g i‖ ^ 2) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Exact `H_rem`-averaged `L²` Step 2b error: `≤ (2 / √N_rem) * √(v₂² + v₃²)`! -/
lemma avg_step2b_err_le {r n : Nat} (hrN : r < 2 ^ n) (h16 : 16 * 2 ^ r ≤ 2 ^ n)
    {tab : Fin r → (Fin n → Bool)} (hinj : Function.Injective tab) (k s : Nat) (v : Fin 5 → ℝ) :
    Real.sqrt ((1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) *
      ∑ H_rem : XRem r n → (Fin n → Bool), ∑ p : SupIdx r n,
        ‖(∑ q : SupIdx r n, step2bMat r n k s p q * embed5 tab (joinH tab H_rem) v q) -
          embed5 tab (joinH tab H_rem) (V2b5 k s v) p‖ ^ 2) ≤
      (2 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * Real.sqrt (v 2 ^ 2 + v 3 ^ 2) := by
  have hlt : (spanW tab).card < 2 ^ n := (pTab_bounds h16 tab).2.2.2
  have hact : isActiveAnc (activeAnc tab) = true := (isActiveAnc_iff (activeAnc tab)).mpr ⟨rfl, hinj, hlt⟩
  let idx : ActiveTab r n := ⟨tab, hact⟩
  have hNrem_pos : (0 : ℝ) < ((2 ^ n - r : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ n - r)
  set cA : ℝ := (step2bC11 k s - 1) * v 2 + step2bC12 k s * v 3
  set cB : ℝ := step2bC21 k s * v 2 + (step2bC22 k s - 1) * v 3
  have hcAB_le : cA ^ 2 + cB ^ 2 ≤ 4 * (v 2 ^ 2 + v 3 ^ 2) := by
    dsimp only [cA, cB]; unfold step2bC11 step2bC12 step2bC21 step2bC22
    split_ifs <;> nlinarith [sq_nonneg (v 2 + v 3), sq_nonneg (v 2 - v 3), sq_nonneg (v 2), sq_nonneg (v 3)]
  -- For fixed `H_rem`, compute `∑ p, ‖residual‖² = alphaH² * (cA² + cB²)`!
  have hnorm_H : ∀ H_rem : XRem r n → (Fin n → Bool),
      ∑ p : SupIdx r n,
          ‖(∑ q : SupIdx r n, step2bMat r n k s p q * embed5 tab (joinH tab H_rem) v q) -
            embed5 tab (joinH tab H_rem) (V2b5 k s v) p‖ ^ 2 =
        alphaH tab (joinH tab H_rem) ^ 2 * (cA ^ 2 + cB ^ 2) := by
    intro H_rem
    have hpt : ∀ p : SupIdx r n,
        ‖(∑ q : SupIdx r n, step2bMat r n k s p q * embed5 tab (joinH tab H_rem) v q) -
          embed5 tab (joinH tab H_rem) (V2b5 k s v) p‖ ^ 2 =
        alphaH tab (joinH tab H_rem) ^ 2 * (cA ^ 2 * vecN0 idx p ^ 2 + cB ^ 2 * vecNp idx p ^ 2) := by
      intro p
      rw [embed5_step2b_residual hrN h16 hinj (joinH tab H_rem) k s v p]
      change ‖((alphaH tab (joinH tab H_rem) : ℝ) : ℂ) * ((cA : ℂ) * (vecN0 idx p : ℂ) + (cB : ℂ) * (vecNp idx p : ℂ))‖ ^ 2 = _
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_eq_abs, _root_.sq_abs, mul_pow, add_sq]
      have hcross : vecN0 idx p * vecNp idx p = 0 := by
        unfold vecN0 vecNp; split_ifs with h
        · calc (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) * vecW idx.val p.2.2) *
                (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) * vecWc idx.val p.2.2)
              = (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) ^ 2 * (vecW idx.val p.2.2 * vecWc idx.val p.2.2) := by ring
            _ = 0 := by rw [vecW_mul_vecWc, mul_zero]
        · ring
      have hc0 : 2 * (cA * vecN0 idx p) * (cB * vecNp idx p) = 0 := by
        calc 2 * (cA * vecN0 idx p) * (cB * vecNp idx p) = 2 * cA * cB * (vecN0 idx p * vecNp idx p) := by ring
          _ = 0 := by rw [hcross, mul_zero]
      rw [hc0]; ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hN0 : ∑ p : SupIdx r n, vecN0 idx p ^ 2 = 1 := by
      rw [Fintype.sum_prod_type]
      have ha : ∀ a : SupAnc r n,
          ∑ u : Fin (2 ^ n) × (Fin n → Bool), vecN0 idx (a, u.1, u.2) ^ 2 =
          if a = activeAnc tab then ∑ x : Fin (2 ^ n), if r ≤ x.val then 1 / ((2 ^ n - r : Nat) : ℝ) else 0 else 0 := by
        intro a; by_cases ha : a = activeAnc tab
        · subst ha; rw [if_pos rfl, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro x _
          by_cases hx : r ≤ x.val
          · rw [if_pos hx]
            have hy : ∀ y : Fin n → Bool, vecN0 idx (activeAnc tab, x, y) ^ 2 =
                (1 / ((2 ^ n - r : Nat) : ℝ)) * vecW tab y ^ 2 := fun y => by
              unfold vecN0; rw [if_pos ⟨rfl, hx⟩, mul_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt hNrem_pos)]
            simp_rw [hy, ← Finset.mul_sum, vecW_norm_sq, mul_one]
          · rw [if_neg hx]; apply Finset.sum_eq_zero; intro y _; unfold vecN0; simp [hx]
        · rw [if_neg ha]; apply Finset.sum_eq_zero; intro u _; unfold vecN0; simp [ha, idx]
      rw [Finset.sum_congr rfl (fun a _ => ha a)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, card_xRem hrN]
      field_simp [ne_of_gt hNrem_pos]
    have hNp : ∑ p : SupIdx r n, vecNp idx p ^ 2 = 1 := by
      rw [Fintype.sum_prod_type]
      have ha : ∀ a : SupAnc r n,
          ∑ u : Fin (2 ^ n) × (Fin n → Bool), vecNp idx (a, u.1, u.2) ^ 2 =
          if a = activeAnc tab then ∑ x : Fin (2 ^ n), if r ≤ x.val then 1 / ((2 ^ n - r : Nat) : ℝ) else 0 else 0 := by
        intro a; by_cases ha : a = activeAnc tab
        · subst ha; rw [if_pos rfl, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro x _
          by_cases hx : r ≤ x.val
          · rw [if_pos hx]
            have hy : ∀ y : Fin n → Bool, vecNp idx (activeAnc tab, x, y) ^ 2 =
                (1 / ((2 ^ n - r : Nat) : ℝ)) * vecWc tab y ^ 2 := fun y => by
              unfold vecNp; rw [if_pos ⟨rfl, hx⟩, mul_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt hNrem_pos)]
            simp_rw [hy, ← Finset.mul_sum, vecWc_norm_sq hlt, mul_one]
          · rw [if_neg hx]; apply Finset.sum_eq_zero; intro y _; unfold vecNp; simp [hx]
        · rw [if_neg ha]; apply Finset.sum_eq_zero; intro u _; unfold vecNp; simp [ha, idx]
      rw [Finset.sum_congr rfl (fun a _ => ha a)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, card_xRem hrN]
      field_simp [ne_of_gt hNrem_pos]
    rw [hN0, hNp]; ring
  simp_rw [hnorm_H, ← Finset.sum_mul, ← mul_assoc, avg_alphaH_sq_eq hrN h16 tab]
  have hle : (1 / ((2 ^ n - r : Nat) : ℝ)) * (cA ^ 2 + cB ^ 2) ≤
      ((2 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * Real.sqrt (v 2 ^ 2 + v 3 ^ 2)) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt hNrem_pos), Real.sq_sqrt (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hcAB_le (show (0 : ℝ) ≤ 1 / ((2 ^ n - r : Nat) : ℝ) by positivity)
    linarith only [hmul, show (1 / ((2 ^ n - r : Nat) : ℝ)) * (4 * (v 2 ^ 2 + v 3 ^ 2)) =
        2 ^ 2 / ((2 ^ n - r : Nat) : ℝ) * (v 2 ^ 2 + v 3 ^ 2) by ring]
  calc Real.sqrt ((1 / ((2 ^ n - r : Nat) : ℝ)) * (cA ^ 2 + cB ^ 2))
      ≤ Real.sqrt (((2 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * Real.sqrt (v 2 ^ 2 + v 3 ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = (2 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * Real.sqrt (v 2 ^ 2 + v 3 ^ 2) :=
        Real.sqrt_sq (by positivity)

/-- **Phase-2 Global `L²` Tracking Theorem on Fixed Collision-Free `tab`:**
    After `r + k` queries, BEFORE `swapYSaveMat` (i.e. `φ_preSave := swapYSaveMat * execSingleH (r + k)`),
    its `H_rem`-averaged `L²` distance from `embed5 tab H (psi5 (pTab tab) k k)` is at most
    `2 * k * (k + 1) * √(pTab tab) / √(2^n - r)`! -/
theorem phase2_global_tracking {r k n : Nat} (hr1 : 1 ≤ r) (hk2 : 2 ≤ k)
    (hrN : r < 2 ^ n) (h16 : 16 * 2 ^ r ≤ 2 ^ n)
    {tab : Fin r → (Fin n → Bool)} (hinj : Function.Injective tab)
    (hkp : ((k : ℝ) + 1) * Real.sqrt (pTab tab) ≤ 1 / 6) :
    let φ_preSave : (XRem r n → (Fin n → Bool)) → SupIdx r n → ℂ := fun H_rem p =>
      ∑ q : SupIdx r n, swapYSaveMat r n p q *
        execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + k) q
    Real.sqrt ((1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) *
      ∑ H_rem : XRem r n → (Fin n → Bool), ∑ p : SupIdx r n,
        ‖φ_preSave H_rem p - embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k k) p‖ ^ 2) ≤
      (2 * (k : ℝ) * ((k : ℝ) + 1) * Real.sqrt (pTab tab)) / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) := by
  dsimp only
  rcases pTab_bounds h16 tab with ⟨hp0, hp16, _, hlt⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hNrem_pos : (0 : ℝ) < ((2 ^ n - r : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ n - r)
  have hnocoll : hasTabColl tab = false := (hasTabColl_eq_false_iff tab).mpr hinj
  -- First prove tracking for `s ≤ k - 1` (before the final step `s = k - 1`):
  have hind : ∀ s ≤ k - 1,
      Real.sqrt ((1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) *
        ∑ H_rem : XRem r n → (Fin n → Bool), ∑ p : SupIdx r n,
          ‖execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + s) p -
            embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k s) p‖ ^ 2) ≤
        (2 * (s : ℝ) * ((s : ℝ) + 1) * Real.sqrt (pTab tab)) / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) := by
    intro s
    induction s with
    | zero =>
      intro _
      have hzero : ∀ H_rem : XRem r n → (Fin n → Bool), ∀ p : SupIdx r n,
          execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + 0) p -
            embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k 0) p = 0 := by
        intro H_rem p
        rw [Nat.add_zero]
        have hph1 := (execSingleH_after_phase1 hr1 hk2 hrN (joinH tab H_rem)).2
          (by rw [prefixTab_joinH]; exact hnocoll) (by rw [prefixTab_joinH]; exact hlt)
        rw [hph1, prefixTab_joinH]
        change (if p.1 = activeAnc tab then (prepTarget tab p.2.1 p.2.2 : ℂ) else 0) -
          embed5 tab (joinH tab H_rem) init5 p = 0
        rw [embed5_init, sub_self]
      simp_rw [hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero, Real.sqrt_zero]
      positivity
    | succ s ih =>
      intro hs1
      have hs_lt : s + 1 < k := by omega
      have hih := ih (by omega)
      have hU : supAlgUnitary hr1 hk2 hrN (r + s) = step2bMat r n k s * step2aMat r n := by
        unfold supAlgUnitary
        rw [dif_neg (by omega), dif_neg (by omega), if_pos (by omega)]
        have : r + s - r = s := by omega
        rw [this]
      set w := Obas5 (pTab tab) (psi5 (pTab tab) k s)
      set w_flip : Fin 5 → ℝ := fun i => if i = 4 then -w 4 else w i
      have hV2b_eq : V2b5 k s w_flip = psi5 (pTab tab) k (s + 1) := V2b5_comp_flip4 k s hs_lt w
      -- Split difference into unitary-propagated previous error `F` + Step-2b residual `G`!
      let F : (XRem r n → (Fin n → Bool)) × SupIdx r n → ℂ := fun ⟨H_rem, p⟩ =>
        ∑ q : SupIdx r n, supAlgUnitary hr1 hk2 hrN (r + s) p q *
          (execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + s)
              (q.1, q.2.1, xorVec q.2.2 (joinH tab H_rem q.2.1)) -
           embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k s)
              (q.1, q.2.1, xorVec q.2.2 (joinH tab H_rem q.2.1)))
      let G : (XRem r n → (Fin n → Bool)) × SupIdx r n → ℂ := fun ⟨H_rem, p⟩ =>
        (∑ q : SupIdx r n, step2bMat r n k s p q * embed5 tab (joinH tab H_rem) w_flip q) -
          embed5 tab (joinH tab H_rem) (V2b5 k s w_flip) p
      have hdecomp : ∀ H_rem p,
          execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + (s + 1)) p -
            embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k (s + 1)) p =
          F (H_rem, p) + G (H_rem, p) := by
        intro H_rem p
        have hadd : r + (s + 1) = (r + s) + 1 := by omega
        rw [hadd, ← hV2b_eq]; unfold execSingleH
        dsimp only [F, G]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have h2nd : ∑ q : SupIdx r n, supAlgUnitary hr1 hk2 hrN (r + s) p q *
              embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k s) (q.1, q.2.1, xorVec q.2.2 (joinH tab H_rem q.2.1)) =
            ∑ q : SupIdx r n, step2bMat r n k s p q * embed5 tab (joinH tab H_rem) w_flip q := by
          rw [hU, matrix_mulVec_mul]
          apply Finset.sum_congr rfl; intro m _
          congr 1
          have hor : ∀ q : SupIdx r n,
              embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k s) (q.1, q.2.1, xorVec q.2.2 (joinH tab H_rem q.2.1)) =
              embed5 tab (joinH tab H_rem) w q := fun q => embed5_oracle_exact h16 tab (joinH tab H_rem) _ q
          simp_rw [hor]
          exact embed5_step2a_exact h16 hinj (joinH tab H_rem) w m
        rw [h2nd]; ring
      have htri := sqrt_sum_norm_add_le F G
      have hscale : ∀ (hfun : (XRem r n → (Fin n → Bool)) × SupIdx r n → ℂ),
          Real.sqrt ((1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) *
            ∑ H_rem : XRem r n → (Fin n → Bool), ∑ p : SupIdx r n, ‖hfun (H_rem, p)‖ ^ 2) =
          (1 / Real.sqrt (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) *
            Real.sqrt (∑ z : (XRem r n → (Fin n → Bool)) × SupIdx r n, ‖hfun z‖ ^ 2) := by
        intro hfun
        rw [Fintype.sum_prod_type, Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one]
      have hF_norm : ∑ z : (XRem r n → (Fin n → Bool)) × SupIdx r n, ‖F z‖ ^ 2 =
          ∑ H_rem : XRem r n → (Fin n → Bool), ∑ p : SupIdx r n,
            ‖execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + s) p -
              embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k s) p‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro H_rem _
        exact singleH_step_norm_sq _ (supAlgUnitary_unitary hr1 hk2 hrN (r + s)) (joinH tab H_rem)
          (fun q => execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + s) q -
            embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k s) q)
      have hG_bound : Real.sqrt ((1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) *
            ∑ H_rem : XRem r n → (Fin n → Bool), ∑ p : SupIdx r n, ‖G (H_rem, p)‖ ^ 2) ≤
          (4 * ((s : ℝ) + 1) * Real.sqrt (pTab tab)) / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) := by
        have h1 := avg_step2b_err_le hrN h16 hinj k s w_flip
        have hcd_eq : w_flip 2 ^ 2 + w_flip 3 ^ 2 = w 2 ^ 2 + w 3 ^ 2 := by dsimp only [w_flip]; simp
        rw [hcd_eq] at h1
        have h2 := obas5_cd_norm_le hp0 hp16 hk2 (by omega : s < k) hkp
        calc Real.sqrt ((1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) *
              ∑ H_rem : XRem r n → (Fin n → Bool), ∑ p : SupIdx r n, ‖G (H_rem, p)‖ ^ 2)
            ≤ (2 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * Real.sqrt (w 2 ^ 2 + w 3 ^ 2) := h1
          _ ≤ (2 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * (2 * ((s : ℝ) + 1) * Real.sqrt (pTab tab)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (4 * ((s : ℝ) + 1) * Real.sqrt (pTab tab)) / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) := by ring
      have hrew_sum : ∑ H_rem : XRem r n → (Fin n → Bool), ∑ p : SupIdx r n,
            ‖execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + (s + 1)) p -
              embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k (s + 1)) p‖ ^ 2 =
          ∑ H_rem : XRem r n → (Fin n → Bool), ∑ p : SupIdx r n, ‖F (H_rem, p) + G (H_rem, p)‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro H_rem _; apply Finset.sum_congr rfl; intro p _
        rw [hdecomp H_rem p]
      rw [hrew_sum, hscale (fun z => F z + G z)]
      have htri_sc := mul_le_mul_of_nonneg_left htri (show (0 : ℝ) ≤ 1 / Real.sqrt (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ) by positivity)
      rw [mul_add, ← hscale F, ← hscale G] at htri_sc
      have hF_sc : Real.sqrt ((1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) *
            ∑ H_rem : XRem r n → (Fin n → Bool), ∑ p : SupIdx r n, ‖F (H_rem, p)‖ ^ 2) ≤
          (2 * (s : ℝ) * ((s : ℝ) + 1) * Real.sqrt (pTab tab)) / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) := by
        have hF_eq : ∑ H_rem : XRem r n → (Fin n → Bool), ∑ p : SupIdx r n, ‖F (H_rem, p)‖ ^ 2 =
            ∑ H_rem : XRem r n → (Fin n → Bool), ∑ p : SupIdx r n,
              ‖execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + s) p -
                embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k s) p‖ ^ 2 :=
          (Fintype.sum_prod_type (fun z => ‖F z‖ ^ 2)).symm.trans hF_norm
        rw [hF_eq]; exact hih
      have halg : (2 * (s : ℝ) * ((s : ℝ) + 1) * Real.sqrt (pTab tab)) / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) +
          (4 * ((s : ℝ) + 1) * Real.sqrt (pTab tab)) / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) =
          (2 * ((s + 1 : Nat) : ℝ) * (((s + 1 : Nat) : ℝ) + 1) * Real.sqrt (pTab tab)) /
            Real.sqrt (((2 ^ n - r : Nat) : ℝ)) := by push_cast; ring
      linarith only [htri_sc, hF_sc, hG_bound, halg]
  -- Now do the FINAL step `s = k - 1`: `U (r + k - 1) = swapYSaveMat * step2bMat r n k (k - 1)`,
  -- and `swapYSaveMat * swapYSaveMat = 1`, so `φ_preSave` is literally `step2bMat (k - 1) * O_H * state(r + k - 1)`!
  have hprev := hind (k - 1) (le_refl _)
  have hUk1 : supAlgUnitary hr1 hk2 hrN (r + (k - 1)) = swapYSaveMat r n * step2bMat r n k (k - 1) := by
    unfold supAlgUnitary
    rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hswap_self : swapYSaveMat r n * swapYSaveMat r n = 1 := by
    ext p q; unfold swapYSaveMat
    have h1 := congrFun (congrFun (permMat_unitary (@swapYSaveInv r n) swapYSaveInv_invol) p) q
    have hsym : (permMat (@swapYSaveInv r n))ᴴ = permMat (@swapYSaveInv r n) := by
      ext u v; simp only [conjTranspose_apply, permMat]
      have hiff : swapYSaveInv u = v ↔ swapYSaveInv v = u := by
        constructor
        · intro h; rw [← h, swapYSaveInv_invol]
        · intro h; rw [← h, swapYSaveInv_invol]
      by_cases h : swapYSaveInv u = v
      · rw [if_pos h, if_pos (hiff.mp h), star_one]
      · rw [if_neg h, if_neg (mt hiff.mpr h), star_zero]
    rw [hsym] at h1; exact h1
  have hpreSave_eq : ∀ H_rem p,
      ∑ q : SupIdx r n, swapYSaveMat r n p q *
          execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + k) q =
        ∑ q : SupIdx r n, step2bMat r n k (k - 1) p q *
          execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + (k - 1))
            (q.1, q.2.1, xorVec q.2.2 (joinH tab H_rem q.2.1)) := by
    intro H_rem p
    have hrk : r + k = (r + (k - 1)) + 1 := by omega
    have hstep : ∀ q : SupIdx r n,
        execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + k) q =
          ∑ m : SupIdx r n, supAlgUnitary hr1 hk2 hrN (r + (k - 1)) q m *
            execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + (k - 1))
              (m.1, m.2.1, xorVec m.2.2 (joinH tab H_rem m.2.1)) := fun q => by
      rw [hrk]; rfl
    simp_rw [hstep]
    rw [← matrix_mulVec_mul, hUk1, ← Matrix.mul_assoc, hswap_self, Matrix.one_mul]
  set w := Obas5 (pTab tab) (psi5 (pTab tab) k (k - 1))
  have hV2b_last : V2b5 k (k - 1) w = psi5 (pTab tab) k k := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hpsi_eq : psi5 (pTab tab) k k = U5step k (k - 1) w := by
      conv_lhs => arg 3; rw [hk_eq]
      rfl
    rw [hpsi_eq]
    exact V2b5_last k hk2 w
  let F : (XRem r n → (Fin n → Bool)) × SupIdx r n → ℂ := fun ⟨H_rem, p⟩ =>
    ∑ q : SupIdx r n, step2bMat r n k (k - 1) p q *
      (execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + (k - 1))
          (q.1, q.2.1, xorVec q.2.2 (joinH tab H_rem q.2.1)) -
       embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k (k - 1))
          (q.1, q.2.1, xorVec q.2.2 (joinH tab H_rem q.2.1)))
  let G : (XRem r n → (Fin n → Bool)) × SupIdx r n → ℂ := fun ⟨H_rem, p⟩ =>
    (∑ q : SupIdx r n, step2bMat r n k (k - 1) p q * embed5 tab (joinH tab H_rem) w q) -
      embed5 tab (joinH tab H_rem) (V2b5 k (k - 1) w) p
  have hdecomp : ∀ H_rem p,
      (∑ q : SupIdx r n, swapYSaveMat r n p q *
          execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + k) q) -
        embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k k) p =
      F (H_rem, p) + G (H_rem, p) := by
    intro H_rem p; rw [hpreSave_eq, ← hV2b_last]; dsimp only [F, G]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hor : ∀ q : SupIdx r n,
        embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k (k - 1)) (q.1, q.2.1, xorVec q.2.2 (joinH tab H_rem q.2.1)) =
        embed5 tab (joinH tab H_rem) w q := fun q => embed5_oracle_exact h16 tab (joinH tab H_rem) _ q
    simp_rw [hor]; ring
  have htri := sqrt_sum_norm_add_le F G
  have hscale : ∀ (hfun : (XRem r n → (Fin n → Bool)) × SupIdx r n → ℂ),
      Real.sqrt ((1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) *
        ∑ H_rem : XRem r n → (Fin n → Bool), ∑ p : SupIdx r n, ‖hfun (H_rem, p)‖ ^ 2) =
      (1 / Real.sqrt (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) *
        Real.sqrt (∑ z : (XRem r n → (Fin n → Bool)) × SupIdx r n, ‖hfun z‖ ^ 2) := by
    intro hfun
    rw [Fintype.sum_prod_type, Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hF_eq : ∑ H_rem : XRem r n → (Fin n → Bool), ∑ p : SupIdx r n, ‖F (H_rem, p)‖ ^ 2 =
      ∑ H_rem : XRem r n → (Fin n → Bool), ∑ p : SupIdx r n,
        ‖execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + (k - 1)) p -
          embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k (k - 1)) p‖ ^ 2 := by
    apply Finset.sum_congr rfl; intro H_rem _
    exact singleH_step_norm_sq _ (step2bMat_unitary hrN k (k - 1)) (joinH tab H_rem)
      (fun q => execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + (k - 1)) q -
        embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k (k - 1)) q)
  have hG_bound : Real.sqrt ((1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) *
        ∑ H_rem : XRem r n → (Fin n → Bool), ∑ p : SupIdx r n, ‖G (H_rem, p)‖ ^ 2) ≤
      (4 * (k : ℝ) * Real.sqrt (pTab tab)) / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) := by
    have h1 := avg_step2b_err_le hrN h16 hinj k (k - 1) w
    have h2 := obas5_cd_norm_le hp0 hp16 hk2 (by omega : k - 1 < k) hkp
    have hk_cast : ((k - 1 : Nat) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
    rw [hk_cast] at h2
    calc Real.sqrt ((1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) *
          ∑ H_rem : XRem r n → (Fin n → Bool), ∑ p : SupIdx r n, ‖G (H_rem, p)‖ ^ 2)
        ≤ (2 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * Real.sqrt (w 2 ^ 2 + w 3 ^ 2) := h1
      _ ≤ (2 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) * (2 * (k : ℝ) * Real.sqrt (pTab tab)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (4 * (k : ℝ) * Real.sqrt (pTab tab)) / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) := by ring
  have hrew_sum : ∑ H_rem : XRem r n → (Fin n → Bool), ∑ p : SupIdx r n,
        ‖(∑ q : SupIdx r n, swapYSaveMat r n p q *
            execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + k) q) -
          embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k k) p‖ ^ 2 =
      ∑ H_rem : XRem r n → (Fin n → Bool), ∑ p : SupIdx r n, ‖F (H_rem, p) + G (H_rem, p)‖ ^ 2 := by
    apply Finset.sum_congr rfl; intro H_rem _; apply Finset.sum_congr rfl; intro p _
    rw [hdecomp H_rem p]
  rw [hrew_sum, hscale (fun z => F z + G z)]
  have htri_sc := mul_le_mul_of_nonneg_left htri (show (0 : ℝ) ≤ 1 / Real.sqrt (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ) by positivity)
  rw [mul_add, ← hscale F, ← hscale G, hF_eq] at htri_sc
  have hk_cast : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
  rw [hk_cast] at hprev
  have halg : (2 * ((k : ℝ) - 1) * (((k : ℝ) - 1) + 1) * Real.sqrt (pTab tab)) / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) +
      (4 * (k : ℝ) * Real.sqrt (pTab tab)) / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) =
      (2 * (k : ℝ) * ((k : ℝ) + 1) * Real.sqrt (pTab tab)) / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) := by ring
  linarith only [htri_sc, hprev, hG_bound, halg]

private lemma collision_free_hI_val {r k n : Nat}
    (hrN : r < 2 ^ n) (h16 : 16 * 2 ^ r ≤ 2 ^ n)
    {tab : Fin r → (Fin n → Bool)} (hinj : Function.Injective tab) :
    let A_tab : Finset (Fin n → Bool) := (Finset.univ : Finset (Fin r)).image tab
    (1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) *
      ∑ z : (XRem r n → (Fin n → Bool)) × XRem r n × (Fin n → Bool),
        ‖if z.1 z.2.1 ∈ A_tab ∧ z.2.2 ∈ spanW tab then
            embed5 tab (joinH tab z.1) (psi5 (pTab tab) k k) (activeAnc tab, z.2.1.val, z.2.2)
          else 0‖ ^ 2 =
      ((r : ℝ) / ((spanW tab).card : ℝ)) * orig0 (pTab tab) (psi5 (pTab tab) k k) ^ 2 := by
  dsimp only
  rcases pTab_bounds h16 tab with ⟨hp0, hp16, _, _⟩
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < ((spanW tab).card : ℝ) := Nat.cast_pos.mpr (card_spanW_pos tab)
  have hNrem_pos : (0 : ℝ) < ((2 ^ n - r : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ n - r)
  have hcard_pos : (0 : ℝ) < (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set A_tab : Finset (Fin n → Bool) := (Finset.univ : Finset (Fin r)).image tab
  let I_win : (XRem r n → (Fin n → Bool)) × XRem r n × (Fin n → Bool) → ℂ := fun ⟨H_rem, x, y⟩ =>
    if H_rem x ∈ A_tab ∧ y ∈ spanW tab then embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k k) (activeAnc tab, x.val, y) else 0
  change (1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) * ∑ z, ‖I_win z‖ ^ 2 = _
  have hpt_I : ∀ H_rem (x : XRem r n) (y : Fin n → Bool),
      ‖I_win (H_rem, x, y)‖ ^ 2 =
        if H_rem x ∈ A_tab ∧ y ∈ spanW tab then
          orig0 (pTab tab) (psi5 (pTab tab) k k) ^ 2 / (((2 ^ n - r : Nat) : ℝ) * pTab tab * ((spanW tab).card : ℝ))
        else 0 := by
    intro H_rem x y
    dsimp only [I_win]
    by_cases hwin : H_rem x ∈ A_tab ∧ y ∈ spanW tab
    · rw [if_pos hwin, if_pos hwin]
      have hhW : H_rem x ∈ spanW tab := image_tab_subset_spanW tab hwin.1
      unfold embed5
      rw [if_pos ⟨rfl, x.property⟩, joinH_of_ge tab H_rem x.val x.property,
        Complex.norm_real, Real.norm_eq_abs, _root_.sq_abs]
      have heval : (1 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) *
            ∑ i : Fin 5, psi5 (pTab tab) k k i * g5Y tab (H_rem x) y i =
          orig0 (pTab tab) (psi5 (pTab tab) k k) /
            (Real.sqrt (((2 ^ n - r : Nat) : ℝ)) * Real.sqrt (pTab tab) * Real.sqrt ((spanW tab).card : ℝ)) := by
        rw [Fin.sum_univ_five]
        simp only [g5Y, vecW, vecWc, f0, eSp2Y, hhW, hwin.2, ↓reduceIte, mul_zero, add_zero]
        unfold orig0
        rw [Real.sqrt_div (by linarith : 0 ≤ 1 - pTab tab)]
        have hsp_ne : Real.sqrt (pTab tab) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp0)
        have hsd_ne : Real.sqrt ((spanW tab).card : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
        have hsN_ne : Real.sqrt (((2 ^ n - r : Nat) : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNrem_pos)
        field_simp [hsp_ne, hsd_ne, hsN_ne]
        ring
      rw [heval, div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hNrem_pos),
        Real.sq_sqrt (le_of_lt hp0), Real.sq_sqrt (le_of_lt hd_pos)]
    · rw [if_neg hwin, if_neg hwin, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  rw [Fintype.sum_prod_type]
  have hsum_y : ∀ H_rem : XRem r n → (Fin n → Bool),
      ∑ u : XRem r n × (Fin n → Bool), ‖I_win (H_rem, u.1, u.2)‖ ^ 2 =
      ∑ x : XRem r n, if H_rem x ∈ A_tab then
        orig0 (pTab tab) (psi5 (pTab tab) k k) ^ 2 / (((2 ^ n - r : Nat) : ℝ) * pTab tab)
      else 0 := by
    intro H_rem; rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x _
    by_cases hxA : H_rem x ∈ A_tab
    · rw [if_pos hxA]
      have hy : ∀ y : Fin n → Bool, ‖I_win (H_rem, x, y)‖ ^ 2 =
          if y ∈ spanW tab then
            orig0 (pTab tab) (psi5 (pTab tab) k k) ^ 2 / (((2 ^ n - r : Nat) : ℝ) * pTab tab * ((spanW tab).card : ℝ))
          else 0 := fun y => by rw [hpt_I]; simp only [hxA, true_and]
      simp_rw [hy, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.univ.filter (fun y : Fin n → Bool => y ∈ spanW tab)).card = (spanW tab).card := by
        have : Finset.univ.filter (fun y : Fin n → Bool => y ∈ spanW tab) = spanW tab := by ext y; simp
        rw [this]
      rw [hfilt]; field_simp [ne_of_gt hd_pos, ne_of_gt hNrem_pos, ne_of_gt hp0]; ring
    · rw [if_neg hxA]; apply Finset.sum_eq_zero; intro y _; rw [hpt_I, if_neg (fun h => hxA h.1)]
  simp_rw [hsum_y]
  rw [Finset.sum_comm]
  have hx_cnt : ∀ x : XRem r n,
      ∑ H_rem : XRem r n → (Fin n → Bool),
          (if H_rem x ∈ A_tab then orig0 (pTab tab) (psi5 (pTab tab) k k) ^ 2 / (((2 ^ n - r : Nat) : ℝ) * pTab tab) else 0) =
        (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ) * ((r : ℝ) / ((2 ^ n : Nat) : ℝ)) *
          (orig0 (pTab tab) (psi5 (pTab tab) k k) ^ 2 / (((2 ^ n - r : Nat) : ℝ) * pTab tab)) := by
    intro x
    let e1 : (XRem r n → (Fin n → Bool)) ≃ (Fin n → Bool) × ({ z : XRem r n // z ≠ x } → (Fin n → Bool)) :=
      { toFun := fun g => (g x, fun z => g z.val)
        invFun := fun p z => if hz : z = x then p.1 else p.2 ⟨z, hz⟩
        left_inv := fun g => by funext z; by_cases hz : z = x <;> simp [hz]
        right_inv := fun ⟨y0, rest⟩ => by
          ext1
          · simp
          · funext ⟨z, hz⟩; simp [hz] }
    rw [Fintype.sum_equiv e1
        (fun g => if g x ∈ A_tab then
          orig0 (pTab tab) (psi5 (pTab tab) k k) ^ 2 / (((2 ^ n - r : Nat) : ℝ) * pTab tab) else 0)
        (fun p => if p.1 ∈ A_tab then
          orig0 (pTab tab) (psi5 (pTab tab) k k) ^ 2 / (((2 ^ n - r : Nat) : ℝ) * pTab tab) else 0) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]; dsimp only
    have hinner : ∑ y : Fin n → Bool, (if y ∈ A_tab then
            orig0 (pTab tab) (psi5 (pTab tab) k k) ^ 2 / (((2 ^ n - r : Nat) : ℝ) * pTab tab) else 0) =
          (r : ℝ) * (orig0 (pTab tab) (psi5 (pTab tab) k k) ^ 2 / (((2 ^ n - r : Nat) : ℝ) * pTab tab)) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.univ.filter (fun y : Fin n → Bool => y ∈ A_tab)).card = r := by
        have : Finset.univ.filter (fun y : Fin n → Bool => y ∈ A_tab) = A_tab := by ext y; simp
        rw [this]; exact card_image_tab_eq hinj
      rw [hfilt]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hinner]
    have hcard_eq : (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ) =
        (Fintype.card ({ z : XRem r n // z ≠ x } → (Fin n → Bool)) : ℝ) * ((2 ^ n : Nat) : ℝ) := by
      have hc := Fintype.card_congr e1
      rw [Fintype.card_prod] at hc
      have hcast : (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ) =
          (Fintype.card (Fin n → Bool) : ℝ) * (Fintype.card ({ z : XRem r n // z ≠ x } → (Fin n → Bool)) : ℝ) := by
        exact_mod_cast hc
      have hcardY : (Fintype.card (Fin n → Bool) : ℝ) = ((2 ^ n : Nat) : ℝ) := by simp
      rw [hcast, hcardY]; ring
    rw [hcard_eq]; field_simp [ne_of_gt h2n_pos]; ring
  simp_rw [hx_cnt, Finset.sum_const, Finset.card_univ, card_XRem hrN, nsmul_eq_mul]
  unfold pTab
  field_simp [ne_of_gt hcard_pos, ne_of_gt h2n_pos, ne_of_gt hNrem_pos, ne_of_gt hd_pos]; ring

private lemma collision_free_hcoll_ge_win {r k n : Nat} (hr1 : 1 ≤ r) (hk2 : 2 ≤ k)
    (hrN : r < 2 ^ n) {tab : Fin r → (Fin n → Bool)} (hinj : Function.Injective tab)
    (H_rem : XRem r n → (Fin n → Bool)) :
    let A_tab : Finset (Fin n → Bool) := (Finset.univ : Finset (Fin r)).image tab
    let φ_pre : SupIdx r n → ℂ := fun p =>
      ∑ q : SupIdx r n, swapYSaveMat r n p q *
        execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + k) q
    ∑ x : XRem r n, ∑ y : Fin n → Bool,
        (if H_rem x ∈ A_tab ∧ y ∈ spanW tab then ‖φ_pre (activeAnc tab, x.val, y)‖ ^ 2 else 0) ≤
      singleHCollProb (supOut hrN) (joinH tab H_rem)
        (execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + k + 1)) := by
  dsimp only
  set A_tab : Finset (Fin n → Bool) := (Finset.univ : Finset (Fin r)).image tab
  set φ_pre : SupIdx r n → ℂ := fun p =>
    ∑ q : SupIdx r n, swapYSaveMat r n p q *
      execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + k) q
  have hPhase3_pt : ∀ (x : XRem r n) (y : Fin n → Bool),
      execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + k + 1)
          (⟨tab, y, x.val, H_rem x, false⟩, ⟨0, Nat.one_le_two_pow⟩, zeroY n) =
        φ_pre (activeAnc tab, x.val, y) := by
    intro x y
    unfold execSingleH
    have hU : supAlgUnitary hr1 hk2 hrN (r + k) = phase3ReadoutMat r n := by
      unfold supAlgUnitary
      rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    rw [hU]; unfold phase3ReadoutMat
    rw [permMat_mulVec _ phase3ReadoutInv_invol]
    unfold phase3ReadoutInv; simp only [Bool.not_false, ↓reduceIte]
    rw [joinH_of_ge tab H_rem x.val x.property, xorVec_self]
    dsimp only [φ_pre]; unfold swapYSaveMat
    rw [permMat_mulVec _ swapYSaveInv_invol]
    unfold swapYSaveInv activeAnc; simp only [Bool.not_false, ↓reduceIte]
  let emb : XRem r n × (Fin n → Bool) → SupIdx r n :=
    fun u => (⟨tab, u.2, u.1.val, H_rem u.1, false⟩, ⟨0, Nat.one_le_two_pow⟩, zeroY n)
  have hemb_inj : Function.Injective emb := by
    intro ⟨x1, y1⟩ ⟨x2, y2⟩ h
    have h1 : (emb (x1, y1)).1.x_save = (emb (x2, y2)).1.x_save := congrArg (fun z => z.1.x_save) h
    have h2 : (emb (x1, y1)).1.y_save = (emb (x2, y2)).1.y_save := congrArg (fun z => z.1.y_save) h
    exact Prod.ext (Subtype.ext h1) h2
  unfold singleHCollProb
  let g : SupIdx r n → ℝ := fun p =>
    if (supOut hrN p.1).1 ≠ (supOut hrN p.1).2 ∧
        joinH tab H_rem (supOut hrN p.1).1 = joinH tab H_rem (supOut hrN p.1).2 then
      ‖execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + k + 1) p‖ ^ 2
    else 0
  change ∑ x : XRem r n, ∑ y : Fin n → Bool,
      (if H_rem x ∈ A_tab ∧ y ∈ spanW tab then ‖φ_pre (activeAnc tab, x.val, y)‖ ^ 2 else 0) ≤
    ∑ p : SupIdx r n, g p
  rw [← Fintype.sum_prod_type (f := fun u : XRem r n × (Fin n → Bool) =>
    if H_rem u.1 ∈ A_tab ∧ u.2 ∈ spanW tab then ‖φ_pre (activeAnc tab, u.1.val, u.2)‖ ^ 2 else 0)]
  calc ∑ u : XRem r n × (Fin n → Bool),
          (if H_rem u.1 ∈ A_tab ∧ u.2 ∈ spanW tab then ‖φ_pre (activeAnc tab, u.1.val, u.2)‖ ^ 2 else 0)
      ≤ ∑ u : XRem r n × (Fin n → Bool), g (emb u) := by
        apply Finset.sum_le_sum; intro ⟨x, y⟩ _
        dsimp only [g]
        by_cases hwin : H_rem x ∈ A_tab ∧ y ∈ spanW tab
        · rw [if_pos hwin, if_pos, hPhase3_pt x y]
          have hno1 : ¬ ∃ q : Fin r × Fin r, q.1 ≠ q.2 ∧ tab q.1 = tab q.2 := by
            rintro ⟨⟨i, j⟩, hij, heq⟩; exact hij (hinj heq)
          have hex2 : ∃ i : Fin r, tab i = H_rem x := by
            rcases Finset.mem_image.mp hwin.1 with ⟨i, _, hi⟩; exact ⟨i, hi⟩
          dsimp only [emb]; unfold supOut; dsimp only
          rw [dif_neg hno1, dif_pos hex2]
          set i0 := Classical.choose hex2
          have hi0 : tab i0 = H_rem x := Classical.choose_spec hex2
          constructor
          · intro heq; have hval := congrArg Fin.val heq; dsimp only at hval
            have := x.property; have := i0.isLt; omega
          · unfold joinH; dsimp only
            rw [dif_pos i0.isLt, dif_neg (by have := x.property; omega)]
            exact hi0
        · rw [if_neg hwin]; split_ifs <;> positivity
    _ = ∑ p ∈ Finset.univ.image emb, g p :=
        (Finset.sum_image (f := g) (fun _ _ _ _ h => hemb_inj h)).symm
    _ ≤ ∑ p : SupIdx r n, g p := Finset.sum_le_univ_sum_of_nonneg (fun p => by dsimp only [g]; split_ifs <;> positivity)

/-- **Phase-3 Exact Readout + `d_W` Cancellation on Every Collision-Free `tab`:** -/
theorem collision_free_tab_avg_lb {r k n : Nat} (hr1 : 1 ≤ r) (hk2 : 2 ≤ k)
    (hrN : r < 2 ^ n) (h16 : 16 * 2 ^ r ≤ 2 ^ n)
    {tab : Fin r → (Fin n → Bool)} (hinj : Function.Injective tab)
    (hkp : ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) ≤ 1 / 6) :
    (2 * (r : ℝ) * (k : ℝ) ^ 2 / ((2 ^ n : Nat) : ℝ)) *
      (1 - 5 * ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) ^ 2 ≤
    (1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) *
      ∑ H_rem : XRem r n → (Fin n → Bool),
        singleHCollProb (supOut hrN) (joinH tab H_rem)
          (execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + k + 1)) := by
  rcases pTab_bounds h16 tab with ⟨hp0, hp16, _, hlt⟩
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < ((spanW tab).card : ℝ) := Nat.cast_pos.mpr (card_spanW_pos tab)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hNrem_pos : (0 : ℝ) < ((2 ^ n - r : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ n - r)
  have hcard_pos : (0 : ℝ) < (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp_le_2r : pTab tab ≤ ((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_spanW_le tab) (le_of_lt h2n_pos)
  have hkp_tab : ((k : ℝ) + 1) * Real.sqrt (pTab tab) ≤ 1 / 6 :=
    le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp_le_2r) (by positivity)) hkp
  -- Phase 3 maps `(activeAnc tab, x, y)` (for `x ∈ X_rem`) bijectively to `({activeAnc tab with y_save := y, x_save := x, y_found := H x}, 0, 0^n)`!
  set φ_pre : (XRem r n → (Fin n → Bool)) → SupIdx r n → ℂ := fun H_rem p =>
    ∑ q : SupIdx r n, swapYSaveMat r n p q *
      execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + k) q
  set A_tab : Finset (Fin n → Bool) := (Finset.univ : Finset (Fin r)).image tab
  have hcoll_ge_win : ∀ H_rem : XRem r n → (Fin n → Bool),
      ∑ x : XRem r n, ∑ y : Fin n → Bool,
          (if H_rem x ∈ A_tab ∧ y ∈ spanW tab then ‖φ_pre H_rem (activeAnc tab, x.val, y)‖ ^ 2 else 0) ≤
        singleHCollProb (supOut hrN) (joinH tab H_rem)
          (execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + k + 1)) :=
    fun H_rem => collision_free_hcoll_ge_win hr1 hk2 hrN hinj H_rem
  -- Compute the EXACT ideal `S_win` squared norm `= (r / d_W) * orig0(psi5)^2`!
  set P_real : ℝ := (1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) *
      ∑ H_rem : XRem r n → (Fin n → Bool),
        singleHCollProb (supOut hrN) (joinH tab H_rem)
          (execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + k + 1))
  let F_win : (XRem r n → (Fin n → Bool)) × XRem r n × (Fin n → Bool) → ℂ := fun ⟨H_rem, x, y⟩ =>
    if H_rem x ∈ A_tab ∧ y ∈ spanW tab then φ_pre H_rem (activeAnc tab, x.val, y) else 0
  let I_win : (XRem r n → (Fin n → Bool)) × XRem r n × (Fin n → Bool) → ℂ := fun ⟨H_rem, x, y⟩ =>
    if H_rem x ∈ A_tab ∧ y ∈ spanW tab then embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k k) (activeAnc tab, x.val, y) else 0
  let D_win : (XRem r n → (Fin n → Bool)) × XRem r n × (Fin n → Bool) → ℂ := fun z => I_win z - F_win z
  have hF_le_P : (1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) * ∑ z, ‖F_win z‖ ^ 2 ≤ P_real := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum; intro H_rem _
    rw [Fintype.sum_prod_type]
    have hrew : ∀ x : XRem r n, ∀ y : Fin n → Bool, ‖F_win (H_rem, x, y)‖ ^ 2 =
        if H_rem x ∈ A_tab ∧ y ∈ spanW tab then ‖φ_pre H_rem (activeAnc tab, x.val, y)‖ ^ 2 else 0 := fun x y => by
      dsimp only [F_win]; split_ifs <;> simp
    simp_rw [hrew]; exact hcoll_ge_win H_rem
  have hD_le_full : (1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) * ∑ z, ‖D_win z‖ ^ 2 ≤
      (1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) *
        ∑ H_rem : XRem r n → (Fin n → Bool), ∑ p : SupIdx r n,
          ‖φ_pre H_rem p - embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k k) p‖ ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum; intro H_rem _
    let emb2 : XRem r n × (Fin n → Bool) → SupIdx r n := fun u => (activeAnc tab, u.1.val, u.2)
    have hemb2_inj : Function.Injective emb2 := by
      intro ⟨x1, y1⟩ ⟨x2, y2⟩ h
      exact Prod.ext (Subtype.ext (congrArg (fun z => z.2.1) h)) (congrArg (fun z => z.2.2) h)
    calc ∑ u : XRem r n × (Fin n → Bool), ‖D_win (H_rem, u.1, u.2)‖ ^ 2
        ≤ ∑ u : XRem r n × (Fin n → Bool),
            ‖φ_pre H_rem (emb2 u) - embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k k) (emb2 u)‖ ^ 2 := by
          apply Finset.sum_le_sum; intro ⟨x, y⟩ _
          dsimp only [D_win, I_win, F_win, emb2]
          by_cases hwin : H_rem x ∈ A_tab ∧ y ∈ spanW tab
          · rw [if_pos hwin, if_pos hwin, norm_sub_rev]
          · rw [if_neg hwin, if_neg hwin, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
            exact sq_nonneg _
      _ = ∑ p ∈ Finset.univ.image emb2,
            ‖φ_pre H_rem p - embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k k) p‖ ^ 2 :=
          (Finset.sum_image
            (f := fun p => ‖φ_pre H_rem p - embed5 tab (joinH tab H_rem) (psi5 (pTab tab) k k) p‖ ^ 2)
            (fun _ _ _ _ h => hemb2_inj h)).symm
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  -- Exact value of `I_win`: on `H_rem x ∈ A_tab ⊆ W` and `y ∈ W`, `embed5 = orig0(psi5) / √(N_rem * p_tab * d_W)`!
  have hI_val : (1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) * ∑ z, ‖I_win z‖ ^ 2 =
      ((r : ℝ) / ((spanW tab).card : ℝ)) * orig0 (pTab tab) (psi5 (pTab tab) k k) ^ 2 :=
    collision_free_hI_val hrN h16 hinj
  -- Apply reverse triangle inequality `‖I_win‖₂ ≤ ‖F_win‖₂ + ‖D_win‖₂`!
  have hrev_tri : Real.sqrt ((1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) * ∑ z, ‖I_win z‖ ^ 2) ≤
      Real.sqrt ((1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) * ∑ z, ‖F_win z‖ ^ 2) +
      Real.sqrt ((1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) * ∑ z, ‖D_win z‖ ^ 2) := by
    have hIeq : ∀ z, I_win z = F_win z + D_win z := fun z => by dsimp only [D_win]; ring
    simp_rw [hIeq]
    have htri := sqrt_sum_norm_add_le F_win D_win
    have hsc := mul_le_mul_of_nonneg_left htri (show (0 : ℝ) ≤ 1 / Real.sqrt (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ) by positivity)
    simp_rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)),
      Real.sqrt_div zero_le_one, Real.sqrt_one]
    linarith only [hsc]
  -- Combine with `orig0_psi5_ge` and `phase2_global_tracking`!
  have hP_nn : 0 ≤ P_real := by
    dsimp only [P_real]; apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun _ _ => by
      unfold singleHCollProb
      exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
  have hsqrt_F : Real.sqrt ((1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) * ∑ z, ‖F_win z‖ ^ 2) ≤
      Real.sqrt P_real := Real.sqrt_le_sqrt hF_le_P
  have hsqrt_D : Real.sqrt ((1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) * ∑ z, ‖D_win z‖ ^ 2) ≤
      3 * (k : ℝ) * ((k : ℝ) + 1) * Real.sqrt (((spanW tab).card : ℝ)) / ((2 ^ n : Nat) : ℝ) := by
    have h1 := le_trans (Real.sqrt_le_sqrt hD_le_full) (phase2_global_tracking hr1 hk2 hrN h16 hinj hkp_tab)
    -- Bound `2 / √(2^n - r) ≤ 3 / √(2^n)` using `2 * r ≤ 2^n` (so `2^n / 2 ≤ 2^n - r`)!
    have h2r : 2 * r ≤ 2 ^ n := by have := Nat.lt_two_pow_self (n := r); omega
    have hNrem_ge : ((2 ^ n : Nat) : ℝ) / 2 ≤ ((2 ^ n - r : Nat) : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hrN)]
      have hcast : 2 * (r : ℝ) ≤ ((2 ^ n : Nat) : ℝ) := by exact_mod_cast h2r
      linarith
    have hsqrt_Nrem : Real.sqrt ((2 ^ n : Nat) : ℝ) / Real.sqrt 2 ≤ Real.sqrt (((2 ^ n - r : Nat) : ℝ)) := by
      rw [← Real.sqrt_div (le_of_lt h2n_pos)]; exact Real.sqrt_le_sqrt hNrem_ge
    have h2s2 : 2 * Real.sqrt 2 ≤ 3 := by
      have hsq : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at h
    have hsp_eq : Real.sqrt (pTab tab) = Real.sqrt ((spanW tab).card : ℝ) / Real.sqrt ((2 ^ n : Nat) : ℝ) := by
      unfold pTab; exact Real.sqrt_div (le_of_lt hd_pos) _
    have hfrac_le : 2 * Real.sqrt (pTab tab) / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) ≤
        3 * Real.sqrt ((spanW tab).card : ℝ) / ((2 ^ n : Nat) : ℝ) := by
      have hdiv : 2 / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) ≤ 2 * Real.sqrt 2 / Real.sqrt ((2 ^ n : Nat) : ℝ) := by
        calc 2 / Real.sqrt (((2 ^ n - r : Nat) : ℝ))
            ≤ 2 / (Real.sqrt ((2 ^ n : Nat) : ℝ) / Real.sqrt 2) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_Nrem
          _ = 2 * Real.sqrt 2 / Real.sqrt ((2 ^ n : Nat) : ℝ) := div_div_eq_mul_div _ _ _
      have hdiv3 : 2 / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) ≤ 3 / Real.sqrt ((2 ^ n : Nat) : ℝ) :=
        le_trans hdiv (div_le_div_of_nonneg_right h2s2 (Real.sqrt_nonneg _))
      have hmul := mul_le_mul_of_nonneg_right hdiv3 (Real.sqrt_nonneg (pTab tab))
      rw [hsp_eq] at hmul
      have hsq2n : Real.sqrt ((2 ^ n : Nat) : ℝ) * Real.sqrt ((2 ^ n : Nat) : ℝ) = ((2 ^ n : Nat) : ℝ) :=
        Real.mul_self_sqrt (le_of_lt h2n_pos)
      have hrew1 : 2 / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) * (Real.sqrt ((spanW tab).card : ℝ) / Real.sqrt ((2 ^ n : Nat) : ℝ)) =
          2 * (Real.sqrt ((spanW tab).card : ℝ) / Real.sqrt ((2 ^ n : Nat) : ℝ)) / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) := by ring
      have hrew2 : 3 / Real.sqrt ((2 ^ n : Nat) : ℝ) * (Real.sqrt ((spanW tab).card : ℝ) / Real.sqrt ((2 ^ n : Nat) : ℝ)) =
          3 * Real.sqrt ((spanW tab).card : ℝ) / ((2 ^ n : Nat) : ℝ) := by
        rw [div_mul_div_comm, hsq2n]
      rw [hsp_eq, ← hrew1, ← hrew2]; exact hmul
    calc Real.sqrt ((1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) * ∑ z, ‖D_win z‖ ^ 2)
        ≤ (2 * (k : ℝ) * ((k : ℝ) + 1) * Real.sqrt (pTab tab)) / Real.sqrt (((2 ^ n - r : Nat) : ℝ)) := h1
      _ = ((k : ℝ) * ((k : ℝ) + 1)) * (2 * Real.sqrt (pTab tab) / Real.sqrt (((2 ^ n - r : Nat) : ℝ))) := by ring
      _ ≤ ((k : ℝ) * ((k : ℝ) + 1)) * (3 * Real.sqrt ((spanW tab).card : ℝ) / ((2 ^ n : Nat) : ℝ)) :=
          mul_le_mul_of_nonneg_left hfrac_le (by positivity)
      _ = 3 * (k : ℝ) * ((k : ℝ) + 1) * Real.sqrt ((spanW tab).card : ℝ) / ((2 ^ n : Nat) : ℝ) := by ring
  -- Lower bound `√(‖I_win‖²) = √(r / d_W) * |orig0(psi5)| ≥ √(r / d_W) * orig0(psi5)`!
  have hsqrt_I : Real.sqrt ((r : ℝ) / ((spanW tab).card : ℝ)) * orig0 (pTab tab) (psi5 (pTab tab) k k) ≤
      Real.sqrt ((1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) * ∑ z, ‖I_win z‖ ^ 2) := by
    rw [hI_val, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)
  -- Now cancel `d_W` identically in `√(r / d_W) * √(2 * d_W / 2^n) * k = √(2 * r / 2^n) * k`!
  have hcancel_sig : Real.sqrt ((r : ℝ) / ((spanW tab).card : ℝ)) * (Real.sqrt (2 * pTab tab) * (k : ℝ)) =
      Real.sqrt (2 * (r : ℝ) / ((2 ^ n : Nat) : ℝ)) * (k : ℝ) := by
    rw [← mul_assoc]; congr 1
    rw [← Real.sqrt_mul (by positivity)]; congr 1
    unfold pTab; field_simp [ne_of_gt hd_pos, ne_of_gt h2n_pos]; ring
  have hcancel_err5 : Real.sqrt ((r : ℝ) / ((spanW tab).card : ℝ)) * (4 * (k : ℝ) * ((k : ℝ) + 1) * pTab tab) =
      4 * (k : ℝ) * ((k : ℝ) + 1) * Real.sqrt ((r : ℝ) * ((spanW tab).card : ℝ)) / ((2 ^ n : Nat) : ℝ) := by
    unfold pTab
    rw [Real.sqrt_div (le_of_lt hr_pos), Real.sqrt_mul (le_of_lt hr_pos)]
    have hsd_ne : Real.sqrt ((spanW tab).card : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
    field_simp [hsd_ne, ne_of_gt h2n_pos]
    ring_nf; rw [Real.sq_sqrt (le_of_lt hd_pos)]
  have horig := mul_le_mul_of_nonneg_left (orig0_psi5_ge hp0 hp16 hk2) (Real.sqrt_nonneg ((r : ℝ) / ((spanW tab).card : ℝ)))
  rw [mul_sub, hcancel_sig, hcancel_err5] at horig
  have h3_le_r : 3 * (k : ℝ) * ((k : ℝ) + 1) * Real.sqrt ((spanW tab).card : ℝ) / ((2 ^ n : Nat) : ℝ) ≤
      3 * (k : ℝ) * ((k : ℝ) + 1) * Real.sqrt ((r : ℝ) * ((spanW tab).card : ℝ)) / ((2 ^ n : Nat) : ℝ) := by
    have h1_le_sr : 1 ≤ Real.sqrt (r : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (r : ℝ) := Real.sqrt_le_sqrt this
    rw [Real.sqrt_mul (le_of_lt hr_pos)]
    apply div_le_div_of_nonneg_right _ (le_of_lt h2n_pos)
    have hmul := mul_le_mul_of_nonneg_right h1_le_sr (Real.sqrt_nonneg ((spanW tab).card : ℝ))
    rw [one_mul] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 3 * (k : ℝ) * ((k : ℝ) + 1) by positivity)
    linarith only [hmul2]
  have hsqrt_P_ge : Real.sqrt (2 * (r : ℝ) / ((2 ^ n : Nat) : ℝ)) * (k : ℝ) -
      7 * (k : ℝ) * ((k : ℝ) + 1) * Real.sqrt ((r : ℝ) * ((spanW tab).card : ℝ)) / ((2 ^ n : Nat) : ℝ) ≤
      Real.sqrt P_real := by
    have h437 : 4 * (k : ℝ) * ((k : ℝ) + 1) * Real.sqrt ((r : ℝ) * ((spanW tab).card : ℝ)) / ((2 ^ n : Nat) : ℝ) +
        3 * (k : ℝ) * ((k : ℝ) + 1) * Real.sqrt ((r : ℝ) * ((spanW tab).card : ℝ)) / ((2 ^ n : Nat) : ℝ) =
        7 * (k : ℝ) * ((k : ℝ) + 1) * Real.sqrt ((r : ℝ) * ((spanW tab).card : ℝ)) / ((2 ^ n : Nat) : ℝ) := by ring
    linarith only [hrev_tri, hsqrt_F, hsqrt_D, hsqrt_I, horig, h3_le_r, h437]
  -- Convert the error into `≤ 5 * (k + 1) * √(2^r / 2^n)` relative to `√(2 * r / 2^n) * k`!
  have hrel_bound : 7 * (k : ℝ) * ((k : ℝ) + 1) * Real.sqrt ((r : ℝ) * ((spanW tab).card : ℝ)) / ((2 ^ n : Nat) : ℝ) ≤
      Real.sqrt (2 * (r : ℝ) / ((2 ^ n : Nat) : ℝ)) * (k : ℝ) *
        (5 * ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) := by
    have h7_le : (7 : ℝ) ≤ 5 * Real.sqrt 2 := by
      have hsq : (7 : ℝ) ^ 2 ≤ (5 * Real.sqrt 2) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by norm_num), Real.sqrt_sq (by positivity)] at h
    have hd_le_2r : Real.sqrt ((spanW tab).card : ℝ) ≤ Real.sqrt ((2 ^ r : Nat) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast card_spanW_le tab)
    have hrhs_eq : Real.sqrt (2 * (r : ℝ) / ((2 ^ n : Nat) : ℝ)) * (k : ℝ) *
        (5 * ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) =
        (5 * Real.sqrt 2) * (k : ℝ) * ((k : ℝ) + 1) * Real.sqrt (r : ℝ) * Real.sqrt ((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) := by
      have hsq2n : Real.sqrt ((2 ^ n : Nat) : ℝ) * Real.sqrt ((2 ^ n : Nat) : ℝ) = ((2 ^ n : Nat) : ℝ) :=
        Real.mul_self_sqrt (le_of_lt h2n_pos)
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_div (by positivity)]
      calc (Real.sqrt 2 * Real.sqrt (r : ℝ) / Real.sqrt ((2 ^ n : Nat) : ℝ)) * (k : ℝ) *
            (5 * ((k : ℝ) + 1) * (Real.sqrt ((2 ^ r : Nat) : ℝ) / Real.sqrt ((2 ^ n : Nat) : ℝ)))
          = (5 * Real.sqrt 2) * (k : ℝ) * ((k : ℝ) + 1) * Real.sqrt (r : ℝ) * Real.sqrt ((2 ^ r : Nat) : ℝ) /
              (Real.sqrt ((2 ^ n : Nat) : ℝ) * Real.sqrt ((2 ^ n : Nat) : ℝ)) := by ring
        _ = (5 * Real.sqrt 2) * (k : ℝ) * ((k : ℝ) + 1) * Real.sqrt (r : ℝ) * Real.sqrt ((2 ^ r : Nat) : ℝ) /
              ((2 ^ n : Nat) : ℝ) := by rw [hsq2n]
    rw [hrhs_eq, Real.sqrt_mul (le_of_lt hr_pos)]
    apply div_le_div_of_nonneg_right _ (le_of_lt h2n_pos)
    have h1 := mul_le_mul h7_le hd_le_2r (Real.sqrt_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) * Real.sqrt (r : ℝ) by positivity)
    have hl : 7 * (k : ℝ) * ((k : ℝ) + 1) * (Real.sqrt (r : ℝ) * Real.sqrt ((spanW tab).card : ℝ)) =
        7 * Real.sqrt ((spanW tab).card : ℝ) * ((k : ℝ) * ((k : ℝ) + 1) * Real.sqrt (r : ℝ)) := by ring
    have hr : (5 * Real.sqrt 2) * (k : ℝ) * ((k : ℝ) + 1) * Real.sqrt (r : ℝ) * Real.sqrt ((2 ^ r : Nat) : ℝ) =
        5 * Real.sqrt 2 * Real.sqrt ((2 ^ r : Nat) : ℝ) * ((k : ℝ) * ((k : ℝ) + 1) * Real.sqrt (r : ℝ)) := by ring
    rw [hl, hr]; exact h2
  have hsqrt_final : Real.sqrt (2 * (r : ℝ) / ((2 ^ n : Nat) : ℝ)) * (k : ℝ) *
      (1 - 5 * ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) ≤ Real.sqrt P_real := by
    have hexp : Real.sqrt (2 * (r : ℝ) / ((2 ^ n : Nat) : ℝ)) * (k : ℝ) *
        (1 - 5 * ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) =
        Real.sqrt (2 * (r : ℝ) / ((2 ^ n : Nat) : ℝ)) * (k : ℝ) -
          Real.sqrt (2 * (r : ℝ) / ((2 ^ n : Nat) : ℝ)) * (k : ℝ) *
            (5 * ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) := by ring
    linarith only [hsqrt_P_ge, hrel_bound, hexp]
  have h1m_nn : 0 ≤ 1 - 5 * ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) := by
    linarith only [hkp]
  have hsq_final := pow_le_pow_left₀ (by positivity) hsqrt_final 2
  rw [Real.sq_sqrt hP_nn, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq_final
  have hlhs_eq : (2 * (r : ℝ) / ((2 ^ n : Nat) : ℝ)) * (k : ℝ) ^ 2 *
      (1 - 5 * ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) ^ 2 =
      (2 * (r : ℝ) * (k : ℝ) ^ 2 / ((2 ^ n : Nat) : ℝ)) *
      (1 - 5 * ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) ^ 2 := by ring
  linarith only [hsq_final, hlhs_eq]

/-- **MASTER SUBSPACE-`|W⟩` SUPER-BHT LITERAL `X = Fin (2^n)` LOWER BOUND:**
    For EVERY `r ≥ 1`, `k ≥ 2`, and output bit length `n` satisfying `16 * 2^r ≤ 2^n` and
    `(k + 1) √(2^r / 2^n) ≤ 1/6`, our explicit H-independent `(r + k + 1)`-query circuit
    directly on `X = Fin (2^n)` achieves:
      `(2 r k² / 2^n) · (1 - 5 (k + 1) √(2^r / 2^n))² ≤ stdCollisionFindProb (supOut hrN) (...)`! -/
theorem subspace_super_bht_master_lb {r k n : Nat}
    (hr1 : 1 ≤ r) (hk2 : 2 ≤ k) (h16 : 16 * 2 ^ r ≤ 2 ^ n)
    (hkp : ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) ≤ 1 / 6) :
    let hrN : r < 2 ^ n := by have := Nat.lt_two_pow_self (n := r); omega
    (2 * (r : ℝ) * (k : ℝ) ^ 2 / ((2 ^ n : Nat) : ℝ)) *
      (1 - 5 * ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) ^ 2 ≤
    stdCollisionFindProb (supOut hrN)
      (execStdBitstringXorQROM n (supAlgUnitary hr1 hk2 hrN)
        (applyAlgUnitary 1 (uniformInitState (supInitVec r n))) (r + k + 1)) := by
  dsimp only
  have hrN : r < 2 ^ n := by have := Nat.lt_two_pow_self (n := r); omega
  set B : ℝ := (2 * (r : ℝ) * (k : ℝ) ^ 2 / ((2 ^ n : Nat) : ℝ)) *
      (1 - 5 * ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) ^ 2
  rw [stdCollisionFindProb_eq_avg_singleH]
  rw [Fintype.sum_equiv (splitHEquiv hrN)
      (fun H => singleHCollProb (supOut hrN) H
        (execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) H (r + k + 1)))
      (fun p => singleHCollProb (supOut hrN) (joinH p.1 p.2)
        (execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH p.1 p.2) (r + k + 1)))
      (fun H => by
        have h := (splitHEquiv hrN).left_inv H
        dsimp only [splitHEquiv, Equiv.coe_fn_mk] at h ⊢
        rw [h])]
  rw [Fintype.sum_prod_type]
  have hcard_split : (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ) =
      (Fintype.card (Fin r → (Fin n → Bool)) : ℝ) * (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ) := by
    have hc := Fintype.card_congr (splitHEquiv hrN)
    rw [Fintype.card_prod] at hc
    exact_mod_cast hc
  have hc1_pos : (0 : ℝ) < (Fintype.card (Fin r → (Fin n → Bool)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc2_pos : (0 : ℝ) < (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Show `B ≤ 1` (needed for colliding `tab` slices where conditional prob = `1`!).
  have hB_le1 : B ≤ 1 := by
    have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
    have h2r_pos : (0 : ℝ) < ((2 ^ r : Nat) : ℝ) := by positivity
    have h1m_le1 : (1 - 5 * ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) ^ 2 ≤ 1 := by
      have hnn : 0 ≤ 1 - 5 * ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) := by linarith only [hkp]
      have hle : 1 - 5 * ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) ≤ 1 := by
        have : 0 ≤ 5 * ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) := by positivity
        linarith only [this]
      nlinarith only [hnn, hle]
    have h2rk_le1 : 2 * (r : ℝ) * (k : ℝ) ^ 2 / ((2 ^ n : Nat) : ℝ) ≤ 1 := by
      have hkp_sq := pow_le_pow_left₀ (by positivity) hkp 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hkp_sq
      have hr_le_2r : (r : ℝ) ≤ ((2 ^ r : Nat) : ℝ) := by exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := r))
      have hk_le_k1 : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
      have h1 : (r : ℝ) * (k : ℝ) ^ 2 ≤ ((2 ^ r : Nat) : ℝ) * ((k : ℝ) + 1) ^ 2 :=
        mul_le_mul hr_le_2r hk_le_k1 (by positivity) (by positivity)
      have h2 : ((k : ℝ) + 1) ^ 2 * ((2 ^ r : Nat) : ℝ) ≤ ((2 ^ n : Nat) : ℝ) / 36 := by
        have h3 := (mul_le_mul_of_nonneg_right hkp_sq (le_of_lt h2n_pos))
        have hrew : ((k : ℝ) + 1) ^ 2 * (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) * ((2 ^ n : Nat) : ℝ) =
            ((k : ℝ) + 1) ^ 2 * ((2 ^ r : Nat) : ℝ) := by field_simp [ne_of_gt h2n_pos]
        rw [hrew] at h3; linarith only [h3]
      rw [div_le_one h2n_pos]; nlinarith only [h1, h2, h2n_pos]
    dsimp only [B]
    calc (2 * (r : ℝ) * (k : ℝ) ^ 2 / ((2 ^ n : Nat) : ℝ)) *
          (1 - 5 * ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) ^ 2
        ≤ 1 * 1 := mul_le_mul h2rk_le1 h1m_le1 (sq_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  -- Show EVERY `tab` slice averages to `≥ B`!
  have htab_ge : ∀ tab : Fin r → (Fin n → Bool),
      B * (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ) ≤
        ∑ H_rem : XRem r n → (Fin n → Bool),
          singleHCollProb (supOut hrN) (joinH tab H_rem)
            (execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + k + 1)) := by
    intro tab
    by_cases hcoll : hasTabColl tab = true
    · have h1 : ∀ H_rem : XRem r n → (Fin n → Bool),
          singleHCollProb (supOut hrN) (joinH tab H_rem)
            (execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + k + 1)) = 1 := fun H_rem =>
        singleHCollProb_colliding_tab hr1 hk2 hrN (joinH tab H_rem) (by rw [prefixTab_joinH]; exact hcoll)
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      nlinarith only [hB_le1, hc2_pos]
    · have hinj : Function.Injective tab :=
        (hasTabColl_eq_false_iff tab).mp (Bool.eq_false_iff.mpr hcoll)
      have hlb := collision_free_tab_avg_lb hr1 hk2 hrN h16 hinj hkp
      have hmul := mul_le_mul_of_nonneg_right hlb (le_of_lt hc2_pos)
      have hrew : (1 / (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) *
          (∑ H_rem : XRem r n → (Fin n → Bool),
            singleHCollProb (supOut hrN) (joinH tab H_rem)
              (execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + k + 1))) *
          (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ) =
          ∑ H_rem : XRem r n → (Fin n → Bool),
            singleHCollProb (supOut hrN) (joinH tab H_rem)
              (execSingleH n (supAlgUnitary hr1 hk2 hrN) (supInitVec r n) (joinH tab H_rem) (r + k + 1)) := by
        field_simp [ne_of_gt hc2_pos]
      rw [hrew] at hmul; exact hmul
  have hsum_ge := Finset.sum_le_sum (fun tab (_ : tab ∈ Finset.univ) => htab_ge tab)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_ge
  rw [hcard_split]
  have hmul := mul_le_mul_of_nonneg_left hsum_ge (show (0 : ℝ) ≤ 1 / ((Fintype.card (Fin r → (Fin n → Bool)) : ℝ) *
      (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ)) by positivity)
  have hlhs_eq : (1 / ((Fintype.card (Fin r → (Fin n → Bool)) : ℝ) *
        (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ))) *
      ((Fintype.card (Fin r → (Fin n → Bool)) : ℝ) * (B * (Fintype.card (XRem r n → (Fin n → Bool)) : ℝ))) = B := by
    field_simp [ne_of_gt hc1_pos, ne_of_gt hc2_pos]; ring
  rwa [hlhs_eq] at hmul

/-! ### Part 5: Headline Literal Cryptographic-Hash `8/27` Theorems & Collapsed `[8/27, 7/20]` Sandwich -/

/-- Explicit output-bit threshold `subspaceThreshold T := T / 3 + 4 * Nat.log 2 T + 16` ensuring
    `2^{⌊T/3⌋} ≪ 2^n` with polynomial headroom `3600 · T^4 · 2^{⌊T/3⌋} ≤ 2^n` for ALL `T ≥ 8`! -/
def subspaceThreshold (T : Nat) : Nat := T / 3 + 4 * Nat.log 2 T + 16

/-- Exact arithmetic gap for `r = T / 3, k = T - r - 1`:
    for EVERY `T ≥ 8` (both even and odd!), `2 r k² ≥ (8 / 27 - 1 / T) · T^3 + T^2 / 12`! -/
lemma two_r_k_sq_gap_all_T {T : Nat} (hT : 8 ≤ T) :
    let r := T / 3
    let k := T - r - 1
    (8 / 27 - 1 / (T : ℝ)) * (T : ℝ) ^ 3 + (T : ℝ) ^ 2 / 12 ≤ 2 * (r : ℝ) * (k : ℝ) ^ 2 := by
  dsimp only
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hrew : (8 / 27 - 1 / (T : ℝ)) * (T : ℝ) ^ 3 + (T : ℝ) ^ 2 / 12 =
      (8 / 27) * (T : ℝ) ^ 3 - (11 / 12) * (T : ℝ) ^ 2 := by field_simp [ne_of_gt hT_pos]; ring
  rw [hrew]
  set q := T / 3
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
  have hmod : T % 3 = 0 ∨ T % 3 = 1 ∨ T % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · have hTq : (T : ℝ) = 3 * (q : ℝ) := by exact_mod_cast (by omega : T = 3 * q)
    have hk : ((T - q - 1 : Nat) : ℝ) = 2 * (q : ℝ) - 1 := by
      have : T - q - 1 + 1 = 2 * q := by omega
      have hcast : ((T - q - 1 : Nat) : ℝ) + 1 = 2 * (q : ℝ) := by exact_mod_cast this
      linarith
    rw [hTq, hk]; nlinarith only [hq_ge2]
  · have hTq : (T : ℝ) = 3 * (q : ℝ) + 1 := by exact_mod_cast (by omega : T = 3 * q + 1)
    have hk : ((T - q - 1 : Nat) : ℝ) = 2 * (q : ℝ) := by exact_mod_cast (by omega : T - q - 1 = 2 * q)
    rw [hTq, hk]; nlinarith only [hq_ge2]
  · have hTq : (T : ℝ) = 3 * (q : ℝ) + 2 := by exact_mod_cast (by omega : T = 3 * q + 2)
    have hk : ((T - q - 1 : Nat) : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast (by omega : T - q - 1 = 2 * q + 1)
    rw [hTq, hk]; nlinarith only [hq_ge2]

/-- **HEADLINE ROUND 16 QUERY-COMPLEXITY THEOREM (Regime 1: `n ≥ subspaceThreshold T`):**
    For every query budget `T ≥ 8` (both even and odd) and every output bit length
    `n ≥ subspaceThreshold T := T / 3 + 4 * Nat.log 2 T + 16` (so `2^n ≥ 3600 · T^4 · 2^{⌊T/3⌋}`,
    Regime 1 where `2^{⌊T/3⌋} ≪ 2^n` and `P_succ ≪ 1`; does NOT cover `T ≫ n`), on the ideal
    random oracle domain `X = Fin (2^n)`, our H-independent `T`-query unitary sequence
    `supAlgUnitary` (counting queries only, not gate complexity) achieves:
      `(4 / 27) · T^3 / 2^n < (8 / 27 - 1 / T) · T^3 / 2^n ≤ stdCollisionFindProb (supOut hrN) (...)`.
    As `T → ∞` in Regime 1, the leading constant approaches `8 / 27 ≈ 0.2963`, which is `2×`
    standard 2-query-per-Grover-step BHT's asymptotic constant `4 / 27 ≈ 0.1481`. -/
theorem unconditional_crypto_hash_8_27_all_T (T : Nat) (hT : 8 ≤ T)
    (n : Nat) (hn : subspaceThreshold T ≤ n) :
    let r := T / 3
    let k := T - r - 1
    let hr1 : 1 ≤ r := by omega
    let hk2 : 2 ≤ k := by omega
    let hrN : r < 2 ^ n := by
      have h1 : r < 2 ^ r := Nat.lt_two_pow_self
      have h2 : 2 ^ r ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by unfold subspaceThreshold at hn; omega)
      omega
    let U := supAlgUnitary hr1 hk2 hrN
    let v₀ := supInitVec r n
    (∀ t, (U t)ᴴ * U t = 1) ∧
    (∑ p : SupIdx r n, ‖v₀ p‖ ^ 2 = 1) ∧
    (4 / 27 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) <
      stdCollisionFindProb (supOut hrN)
        (execStdBitstringXorQROM n U (applyAlgUnitary 1 (uniformInitState v₀)) T) ∧
    (8 / 27 - 1 / (T : ℝ)) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) ≤
      stdCollisionFindProb (supOut hrN)
        (execStdBitstringXorQROM n U (applyAlgUnitary 1 (uniformInitState v₀)) T) := by
  dsimp only
  set r := T / 3
  set k := T - r - 1
  have hr1 : 1 ≤ r := by omega
  have hk2 : 2 ≤ k := by omega
  have hT_eq : r + k + 1 = T := by omega
  -- Prove `3600 * T^4 * 2^r ≤ 2^n` from `n ≥ r + 4 * Nat.log 2 T + 16`!
  have hlog_lt : T < 2 ^ (Nat.log 2 T + 1) := Nat.lt_pow_succ_log_self (by norm_num) T
  have hT4_le : T ^ 4 ≤ 16 * 2 ^ (4 * Nat.log 2 T) := by
    have h1 : T ^ 4 ≤ (2 ^ (Nat.log 2 T + 1)) ^ 4 := Nat.pow_le_pow_left (le_of_lt hlog_lt) 4
    have h2 : (2 ^ (Nat.log 2 T + 1)) ^ 4 = 16 * 2 ^ (4 * Nat.log 2 T) := by
      rw [← Nat.pow_mul]; have : (Nat.log 2 T + 1) * 4 = 4 + 4 * Nat.log 2 T := by omega
      rw [this, Nat.pow_add]
    omega
  have h3600 : 3600 * T ^ 4 * 2 ^ r ≤ 2 ^ n := by
    have h1 : 3600 * T ^ 4 ≤ 2 ^ 16 * 2 ^ (4 * Nat.log 2 T) := by
      calc 3600 * T ^ 4 ≤ 3600 * (16 * 2 ^ (4 * Nat.log 2 T)) := Nat.mul_le_mul_left 3600 hT4_le
        _ = 57600 * 2 ^ (4 * Nat.log 2 T) := by ring
        _ ≤ 2 ^ 16 * 2 ^ (4 * Nat.log 2 T) := Nat.mul_le_mul_right _ (by norm_num)
    have h2 : 2 ^ 16 * 2 ^ (4 * Nat.log 2 T) * 2 ^ r = 2 ^ (subspaceThreshold T) := by
      unfold subspaceThreshold; rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have h3 : 2 ^ (subspaceThreshold T) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    calc 3600 * T ^ 4 * 2 ^ r ≤ (2 ^ 16 * 2 ^ (4 * Nat.log 2 T)) * 2 ^ r := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (subspaceThreshold T) := h2
      _ ≤ 2 ^ n := h3
  have h16 : 16 * 2 ^ r ≤ 2 ^ n := by
    have : 16 ≤ 3600 * T ^ 4 := by
      have h8 : 8 ^ 4 ≤ T ^ 4 := Nat.pow_le_pow_left hT 4
      omega
    exact le_trans (Nat.mul_le_mul_right (2 ^ r) this) h3600
  have hrN : r < 2 ^ n := by have := Nat.lt_two_pow_self (n := r); omega
  refine ⟨fun t => supAlgUnitary_unitary hr1 hk2 hrN t, supInitVec_norm_sq r n, ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  -- Bound `rel := 5 * (k + 1) * √(2^r / 2^n) ≤ 1 / (12 * T)` (and hence `(k + 1) * √(...) ≤ 1/6`)!
  set rel : ℝ := 5 * ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))
  have hrel_le : rel ≤ 1 / (12 * (T : ℝ)) := by
    have hk1_le : (k : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ T)
    have hsq_le : (5 * ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) ^ 2 ≤
        (1 / (12 * (T : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow, one_pow, mul_pow]
      have hcast : 3600 * (T : ℝ) ^ 4 * ((2 ^ r : Nat) : ℝ) ≤ ((2 ^ n : Nat) : ℝ) := by exact_mod_cast h3600
      have hk1_sq : ((k : ℝ) + 1) ^ 2 ≤ (T : ℝ) ^ 2 := by nlinarith only [hk1_le, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
      have hdiv : 25 * ((k : ℝ) + 1) ^ 2 * ((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) ≤ 1 / (144 * (T : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ h2n_pos (by positivity)]
        have hmul : 25 * ((k : ℝ) + 1) ^ 2 * ((2 ^ r : Nat) : ℝ) * (144 * (T : ℝ) ^ 2) ≤
            3600 * (T : ℝ) ^ 4 * ((2 ^ r : Nat) : ℝ) := by
          have : 3600 * ((k : ℝ) + 1) ^ 2 * (T : ℝ) ^ 2 ≤ 3600 * (T : ℝ) ^ 4 := by
            have hT2 : (0 : ℝ) ≤ 3600 * (T : ℝ) ^ 2 := by positivity
            have := mul_le_mul_of_nonneg_left hk1_sq hT2
            linarith only [this, show 3600 * (T : ℝ) ^ 2 * (T : ℝ) ^ 2 = 3600 * (T : ℝ) ^ 4 by ring]
          have h2r_nn : (0 : ℝ) ≤ ((2 ^ r : Nat) : ℝ) := by positivity
          have := mul_le_mul_of_nonneg_right this h2r_nn
          linarith only [this, show 25 * ((k : ℝ) + 1) ^ 2 * ((2 ^ r : Nat) : ℝ) * (144 * (T : ℝ) ^ 2) =
            3600 * ((k : ℝ) + 1) ^ 2 * (T : ℝ) ^ 2 * ((2 ^ r : Nat) : ℝ) by ring]
        linarith only [hmul, hcast]
      have hrew1 : 5 ^ 2 * ((k : ℝ) + 1) ^ 2 * (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) =
          25 * ((k : ℝ) + 1) ^ 2 * ((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) := by ring
      have hrew2 : 1 / (12 ^ 2 * (T : ℝ) ^ 2) = 1 / (144 * (T : ℝ) ^ 2) := by ring
      rw [hrew1, hrew2]; exact hdiv
    have h1 := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
  have hkp : ((k : ℝ) + 1) * Real.sqrt (((2 ^ r : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) ≤ 1 / 6 := by
    have hT8 : (8 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have h1 : 1 / (12 * (T : ℝ)) ≤ 5 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hT8]
    dsimp only [rel] at hrel_le; linarith only [hrel_le, h1]
  have hmaster := subspace_super_bht_master_lb hr1 hk2 h16 hkp
  dsimp only at hmaster
  rw [hT_eq] at hmaster
  -- Show `(8/27 - 1/T) * T^3 / 2^n ≤ (2 r k^2 / 2^n) * (1 - rel)^2`!
  have h2rk_le_T3 : 2 * (r : ℝ) * (k : ℝ) ^ 2 ≤ (T : ℝ) ^ 3 / 3 := by
    have hr_le : 3 * (r : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 3 * r ≤ T)
    have hk_23 : 3 * (k : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast (by omega : 3 * k ≤ 2 * T)
    have hk_sq : (k : ℝ) ^ 2 ≤ (4 / 9) * (T : ℝ) ^ 2 := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith only [hk_23, hk_nn, hT_pos]
    have hr_13 : 2 * (r : ℝ) ≤ (2 / 3) * (T : ℝ) := by linarith only [hr_le]
    have hprod := mul_le_mul hr_13 hk_sq (sq_nonneg _) (by positivity)
    nlinarith only [hprod, hT_pos]
  have h1m_ge : 1 - 2 * rel ≤ (1 - rel) ^ 2 := by nlinarith only [sq_nonneg rel]
  have hnum_ge : (8 / 27 - 1 / (T : ℝ)) * (T : ℝ) ^ 3 ≤ (2 * (r : ℝ) * (k : ℝ) ^ 2) * (1 - rel) ^ 2 := by
    have hgap := two_r_k_sq_gap_all_T hT
    dsimp only at hgap
    have hmul := mul_le_mul_of_nonneg_left h1m_ge (show (0 : ℝ) ≤ 2 * (r : ℝ) * (k : ℝ) ^ 2 by positivity)
    have herr : 2 * (2 * (r : ℝ) * (k : ℝ) ^ 2) * rel ≤ (T : ℝ) ^ 2 / 12 := by
      have h1 : 2 * (2 * (r : ℝ) * (k : ℝ) ^ 2) * rel ≤ (2 * ((T : ℝ) ^ 3 / 3)) * (1 / (12 * (T : ℝ))) :=
        mul_le_mul (by linarith only [h2rk_le_T3]) hrel_le (by positivity) (by positivity)
      have h2 : (2 * ((T : ℝ) ^ 3 / 3)) * (1 / (12 * (T : ℝ))) = (T : ℝ) ^ 2 / 18 := by
        field_simp [ne_of_gt hT_pos]; ring
      rw [h2] at h1
      nlinarith only [h1, hT_pos]
    linarith only [hgap, hmul, herr]
  have hge : (8 / 27 - 1 / (T : ℝ)) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) ≤
      stdCollisionFindProb (supOut hrN)
        (execStdBitstringXorQROM n (supAlgUnitary hr1 hk2 hrN)
          (applyAlgUnitary 1 (uniformInitState (supInitVec r n))) T) := by
    have hdiv := div_le_div_of_nonneg_right hnum_ge (le_of_lt h2n_pos)
    have hrew : (2 * (r : ℝ) * (k : ℝ) ^ 2) * (1 - rel) ^ 2 / ((2 ^ n : Nat) : ℝ) =
        (2 * (r : ℝ) * (k : ℝ) ^ 2 / ((2 ^ n : Nat) : ℝ)) * (1 - rel) ^ 2 := by ring
    rw [hrew] at hdiv
    exact le_trans hdiv hmaster
  have hstrict : (4 / 27 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) <
      (8 / 27 - 1 / (T : ℝ)) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) := by
    apply div_lt_div_of_pos_right _ h2n_pos
    apply mul_lt_mul_of_pos_right _ (by positivity)
    have hT8 : (8 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have h1T : 1 / (T : ℝ) ≤ 1 / 8 := by rw [div_le_div_iff₀ hT_pos (by norm_num)]; linarith only [hT8]
    linarith only [h1T]
  exact ⟨lt_of_lt_of_le hstrict hge, hge⟩

/-- **CONCRETE `T = 8` REGIME-1 WITNESS (`n ≥ 25`, query-model bound `≥ (19/100) · 8^3 / 2^n`):**
    Exceeds standard 2-query-per-step BHT's asymptotic constant `4/27 ≈ 0.1481` by `+28.3%`
    (and finite-`T = 8` BHT by even more). -/
theorem unconditional_crypto_hash_T8_super_bht (n : Nat) (hn : 25 ≤ n) :
    let hrN : 2 < 2 ^ n := by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hn; omega
    let U := supAlgUnitary (r := 2) (k := 5) (by norm_num) (by norm_num) hrN
    let v₀ := supInitVec 2 n
    (∀ t, (U t)ᴴ * U t = 1) ∧
    (∑ p : SupIdx 2 n, ‖v₀ p‖ ^ 2 = 1) ∧
    (19 / 100 : ℝ) * (8 : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) ≤
      stdCollisionFindProb (supOut hrN)
        (execStdBitstringXorQROM n U (applyAlgUnitary 1 (uniformInitState v₀)) 8) := by
  dsimp only
  have h2n_ge : 2 ^ 25 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h16 : 16 * 2 ^ 2 ≤ 2 ^ n := by omega
  have hrN : 2 < 2 ^ n := by omega
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  have hrel : 5 * ((5 : ℝ) + 1) * Real.sqrt (((2 ^ 2 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) ≤ 11 / 1000 := by
    have hsq : (5 * ((5 : ℝ) + 1) * Real.sqrt (((2 ^ 2 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) ^ 2 ≤ (11 / 1000 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hcast : ((2 ^ 25 : Nat) : ℝ) ≤ ((2 ^ n : Nat) : ℝ) := by exact_mod_cast h2n_ge
      have hdiv : ((2 ^ 2 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) ≤ 4 / (2 ^ 25 : ℝ) := by
        rw [div_le_div_iff₀ h2n_pos (by positivity)]; norm_num at hcast ⊢; linarith
      norm_num at hdiv ⊢; linarith
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at h
  have hkp : ((5 : ℝ) + 1) * Real.sqrt (((2 ^ 2 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) ≤ 1 / 6 := by linarith only [hrel]
  refine ⟨fun t => supAlgUnitary_unitary (by norm_num) (by norm_num) hrN t, supInitVec_norm_sq 2 n, ?_⟩
  have hmaster := subspace_super_bht_master_lb (r := 2) (k := 5) (n := n) (by norm_num) (by norm_num) h16 hkp
  dsimp only at hmaster
  have hT_eq : (2 + 5 + 1 : Nat) = 8 := by omega
  rw [hT_eq] at hmaster
  simp only [Nat.cast_ofNat] at hmaster
  refine le_trans ?_ hmaster
  have h1m : (989 / 1000 : ℝ) ^ 2 ≤ (1 - 5 * ((5 : ℝ) + 1) * Real.sqrt (((2 ^ 2 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hrel]) 2
  have hnum : (19 / 100 : ℝ) * (8 : ℝ) ^ 3 ≤ 2 * (2 : ℝ) * (5 : ℝ) ^ 2 * (989 / 1000 : ℝ) ^ 2 := by norm_num
  have hnum2 : (19 / 100 : ℝ) * (8 : ℝ) ^ 3 ≤
      2 * (2 : ℝ) * (5 : ℝ) ^ 2 * (1 - 5 * ((5 : ℝ) + 1) * Real.sqrt (((2 ^ 2 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) ^ 2 :=
    le_trans hnum (mul_le_mul_of_nonneg_left h1m (by norm_num))
  have hdiv := div_le_div_of_nonneg_right hnum2 (le_of_lt h2n_pos)
  rwa [mul_div_right_comm (2 * (2 : ℝ) * (5 : ℝ) ^ 2)] at hdiv

/-- **CONCRETE `T = 12` REGIME-1 WITNESS (`n ≥ 28`, query-model bound `≥ (22/100) · 12^3 / 2^n`):**
    Exceeds standard 2-query-per-step BHT's asymptotic constant `4/27 ≈ 0.1481` by `+48.5%`. -/
theorem unconditional_crypto_hash_T12_super_bht (n : Nat) (hn : 28 ≤ n) :
    let hrN : 4 < 2 ^ n := by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hn; omega
    let U := supAlgUnitary (r := 4) (k := 7) (by norm_num) (by norm_num) hrN
    let v₀ := supInitVec 4 n
    (∀ t, (U t)ᴴ * U t = 1) ∧
    (∑ p : SupIdx 4 n, ‖v₀ p‖ ^ 2 = 1) ∧
    (22 / 100 : ℝ) * (12 : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) ≤
      stdCollisionFindProb (supOut hrN)
        (execStdBitstringXorQROM n U (applyAlgUnitary 1 (uniformInitState v₀)) 12) := by
  dsimp only
  have h2n_ge : 2 ^ 28 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h16 : 16 * 2 ^ 4 ≤ 2 ^ n := by omega
  have hrN : 4 < 2 ^ n := by omega
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  have hrel : 5 * ((7 : ℝ) + 1) * Real.sqrt (((2 ^ 4 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) ≤ 1 / 100 := by
    have hsq : (5 * ((7 : ℝ) + 1) * Real.sqrt (((2 ^ 4 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hcast : ((2 ^ 28 : Nat) : ℝ) ≤ ((2 ^ n : Nat) : ℝ) := by exact_mod_cast h2n_ge
      have hdiv : ((2 ^ 4 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) ≤ 16 / (2 ^ 28 : ℝ) := by
        rw [div_le_div_iff₀ h2n_pos (by positivity)]; norm_num at hcast ⊢; linarith
      norm_num at hdiv ⊢; linarith
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at h
  have hkp : ((7 : ℝ) + 1) * Real.sqrt (((2 ^ 4 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) ≤ 1 / 6 := by linarith only [hrel]
  refine ⟨fun t => supAlgUnitary_unitary (by norm_num) (by norm_num) hrN t, supInitVec_norm_sq 4 n, ?_⟩
  have hmaster := subspace_super_bht_master_lb (r := 4) (k := 7) (n := n) (by norm_num) (by norm_num) h16 hkp
  dsimp only at hmaster
  have hT_eq : (4 + 7 + 1 : Nat) = 12 := by omega
  rw [hT_eq] at hmaster
  simp only [Nat.cast_ofNat] at hmaster
  refine le_trans ?_ hmaster
  have h1m : (99 / 100 : ℝ) ^ 2 ≤ (1 - 5 * ((7 : ℝ) + 1) * Real.sqrt (((2 ^ 4 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hrel]) 2
  have hnum : (22 / 100 : ℝ) * (12 : ℝ) ^ 3 ≤ 2 * (4 : ℝ) * (7 : ℝ) ^ 2 * (99 / 100 : ℝ) ^ 2 := by norm_num
  have hnum2 : (22 / 100 : ℝ) * (12 : ℝ) ^ 3 ≤
      2 * (4 : ℝ) * (7 : ℝ) ^ 2 * (1 - 5 * ((7 : ℝ) + 1) * Real.sqrt (((2 ^ 4 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) ^ 2 :=
    le_trans hnum (mul_le_mul_of_nonneg_left h1m (by norm_num))
  have hdiv := div_le_div_of_nonneg_right hnum2 (le_of_lt h2n_pos)
  rwa [mul_div_right_comm (2 * (4 : ℝ) * (7 : ℝ) ^ 2)] at hdiv

/-- **CONCRETE `T = 100` REGIME-1 WITNESS (`n ≥ 68`, valid at ideal 256-bit random oracle `n = 256`):**
    Achieves `≥ (285/1000) · 100^3 / 2^n` (`+92.4%` over BHT's asymptotic `4/27`). Note: this is a
    small-ε query-complexity witness on an ideal random oracle `Fin (2^n) → {0,1}^n` (at `n = 256`,
    `P_succ ≥ 2.85 × 10^5 / 2^256 ≈ 2^{-238}`), NOT specific to SHA-256 and NOT a cryptanalytic break. -/
theorem unconditional_crypto_hash_T100_sha256_super_bht (n : Nat) (hn : 68 ≤ n) :
    let hrN : 33 < 2 ^ n := by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hn; omega
    let U := supAlgUnitary (r := 33) (k := 66) (by norm_num) (by norm_num) hrN
    let v₀ := supInitVec 33 n
    (∀ t, (U t)ᴴ * U t = 1) ∧
    (∑ p : SupIdx 33 n, ‖v₀ p‖ ^ 2 = 1) ∧
    (285 / 1000 : ℝ) * (100 : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) ≤
      stdCollisionFindProb (supOut hrN)
        (execStdBitstringXorQROM n U (applyAlgUnitary 1 (uniformInitState v₀)) 100) := by
  dsimp only
  have h2n_ge : 2 ^ 68 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h16 : 16 * 2 ^ 33 ≤ 2 ^ n := by omega
  have hrN : 33 < 2 ^ n := by omega
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  have hrel : 5 * ((66 : ℝ) + 1) * Real.sqrt (((2 ^ 33 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) ≤ 2 / 1000 := by
    have hsq : (5 * ((66 : ℝ) + 1) * Real.sqrt (((2 ^ 33 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) ^ 2 ≤ (2 / 1000 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hcast : ((2 ^ 68 : Nat) : ℝ) ≤ ((2 ^ n : Nat) : ℝ) := by exact_mod_cast h2n_ge
      have hdiv : ((2 ^ 33 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) ≤ (2 ^ 33 : ℝ) / (2 ^ 68 : ℝ) := by
        rw [div_le_div_iff₀ h2n_pos (by positivity)]; norm_num at hcast ⊢; linarith
      norm_num at hdiv ⊢; linarith
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at h
  have hkp : ((66 : ℝ) + 1) * Real.sqrt (((2 ^ 33 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) ≤ 1 / 6 := by linarith only [hrel]
  refine ⟨fun t => supAlgUnitary_unitary (by norm_num) (by norm_num) hrN t, supInitVec_norm_sq 33 n, ?_⟩
  have hmaster := subspace_super_bht_master_lb (r := 33) (k := 66) (n := n) (by norm_num) (by norm_num) h16 hkp
  dsimp only at hmaster
  have hT_eq : (33 + 66 + 1 : Nat) = 100 := by omega
  rw [hT_eq] at hmaster
  simp only [Nat.cast_ofNat] at hmaster
  refine le_trans ?_ hmaster
  have h1m : (998 / 1000 : ℝ) ^ 2 ≤ (1 - 5 * ((66 : ℝ) + 1) * Real.sqrt (((2 ^ 33 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hrel]) 2
  have hnum : (285 / 1000 : ℝ) * (100 : ℝ) ^ 3 ≤ 2 * (33 : ℝ) * (66 : ℝ) ^ 2 * (998 / 1000 : ℝ) ^ 2 := by norm_num
  have hnum2 : (285 / 1000 : ℝ) * (100 : ℝ) ^ 3 ≤
      2 * (33 : ℝ) * (66 : ℝ) ^ 2 * (1 - 5 * ((66 : ℝ) + 1) * Real.sqrt (((2 ^ 33 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ))) ^ 2 :=
    le_trans hnum (mul_le_mul_of_nonneg_left h1m (by norm_num))
  have hdiv := div_le_div_of_nonneg_right hnum2 (le_of_lt h2n_pos)
  rwa [mul_div_right_comm (2 * (33 : ℝ) * (66 : ℝ) ^ 2)] at hdiv

/-- **HEADLINE REGIME-1 SANDWICH (Asymptotic Leading-Constant Bracket `[8/27, 7/20]` = 1.18×):**
    Pairs our Round 16 Regime-1 query-complexity lower bounds on ideal random oracles `X = Fin (2^n)`
    with Round 15's universal `7/20 = 0.350` upper bound:
    1. **Regime 1 (`T ≥ 8` even & odd, `n ≥ subspaceThreshold T` so `2^{⌊T/3⌋} ≪ 2^n`):**
       explicit H-independent unitary sequence achieves
       `≥ (8 / 27 - 1 / T) · T^3 / 2^n > (4 / 27) · T^3 / 2^n` (converging as `T → ∞` to `8/27`,
       `2×` standard 2-query-per-step BHT's `4/27`). Does NOT cover `T ≫ n`.
    2. **Explicit `n = 256`, `T = 100` ideal 256-bit random oracle witness:**
       achieves `≥ (285 / 1000) · 100^3 / 2^256` (small-ε probability `≈ 2^{-238}`).
    3. **Universal Upper Bound (ALL `T`, ALL finite `(A, X)`):** EVERY `T`-query unitary quantum
       algorithm satisfies `stdCollisionFindProb out (...) ≤ (√((7 / 20) · T^3 / 2^n) + √(12 / 2^n))²`.
       (As `T → ∞` the leading-constant ratio is `(7/20)/(8/27) = 1.18125`; at finite `T` the
       Zhandry readout term `+√(12/2^n)` makes exact ratios wider: ~3.2× at `T=8`, ~2.1× at `T=12`,
       ~1.24× at `T=100`.) -/
theorem unconditional_crypto_hash_collapsed_sandwich_8_27_to_7_20 :
    -- (1) All `T ≥ 8` (even & odd!), `n ≥ subspaceThreshold T`: achieves `≥ (8/27 - 1/T) · T^3 / 2^n > (4/27) · T^3 / 2^n`
    (∀ T : Nat, 8 ≤ T → ∀ n : Nat, subspaceThreshold T ≤ n →
      ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
        (U_init : Matrix (AlgIdx A (Fin (2 ^ n)) (Fin n → Bool)) (AlgIdx A (Fin (2 ^ n)) (Fin n → Bool)) ℂ)
        (U : Nat → Matrix (AlgIdx A (Fin (2 ^ n)) (Fin n → Bool)) (AlgIdx A (Fin (2 ^ n)) (Fin n → Bool)) ℂ)
        (v₀ : AlgIdx A (Fin (2 ^ n)) (Fin n → Bool) → ℂ)
        (out : A → Fin (2 ^ n) × Fin (2 ^ n)),
        U_initᴴ * U_init = 1 ∧ (∀ t, (U t)ᴴ * U t = 1) ∧
        (∑ p : AlgIdx A (Fin (2 ^ n)) (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1) ∧
        (4 / 27 : ℝ) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) <
          stdCollisionFindProb out
            (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T) ∧
        (8 / 27 - 1 / (T : ℝ)) * (T : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) ≤
          stdCollisionFindProb out
            (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T)) ∧
    -- (2) Explicit literal 256-bit cryptographic hash (`n = 256`, `T = 100`): achieves `≥ (285/1000) · 100^3 / 2^256`
    (let hrN : 33 < 2 ^ 256 := by norm_num
     let U := supAlgUnitary (r := 33) (k := 66) (by norm_num) (by norm_num) hrN
     let v₀ := supInitVec 33 256
     (∀ t, (U t)ᴴ * U t = 1) ∧
     (∑ p : SupIdx 33 256, ‖v₀ p‖ ^ 2 = 1) ∧
     (285 / 1000 : ℝ) * (100 : ℝ) ^ 3 / ((2 ^ 256 : Nat) : ℝ) ≤
       stdCollisionFindProb (supOut hrN)
         (execStdBitstringXorQROM 256 U (applyAlgUnitary 1 (uniformInitState v₀)) 100)) ∧
    -- (3) Universal `7/20 = 0.350` upper bound for EVERY unitary algorithm in the literal standard bitstring XOR-QROM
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
          Real.sqrt (12 / ((2 ^ n : Nat) : ℝ))) ^ 2) := by
  refine ⟨?_, unconditional_crypto_hash_T100_sha256_super_bht 256 (by norm_num),
    fun _ _ _ _ _ _ n U_init hU_init U hU v₀ hv₀ T out =>
      unconditional_std_bitstring_xor_qrom_7_20_curve n U_init hU_init U hU v₀ hv₀ T out⟩
  intro T hT n hn
  have h := unconditional_crypto_hash_8_27_all_T T hT n hn
  dsimp only at h
  set r := T / 3
  set k := T - r - 1
  have hr1 : 1 ≤ r := by omega
  have hk2 : 2 ≤ k := by omega
  have hrN : r < 2 ^ n := by
    have h1 : r < 2 ^ r := Nat.lt_two_pow_self
    have h2 : 2 ^ r ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by unfold subspaceThreshold at hn; omega)
    omega
  exact ⟨SupAnc r n, inferInstance, inferInstance, 1, supAlgUnitary hr1 hk2 hrN,
    supInitVec r n, supOut hrN, by simp, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

end QROMExactConstants.SubspaceSuperBHTEightTwentySevenths
