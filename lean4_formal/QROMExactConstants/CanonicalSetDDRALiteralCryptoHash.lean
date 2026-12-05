/-
CanonicalSetDDRALiteralCryptoHash.lean
Round 19 (Module 32b) — End-to-End Unconditional Literal Standard Bitstring XOR-QROM
(`execStdBitstringXorQROM`) Canonical-Set Co-Moving DDRA on Cryptographic Hashes `X = Fin (2^n)`
Strictly Beating `1/6`, `17/100`, and `20/117` at `T = 8` Queries!

Proved exclusively in pure standard axioms (`[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `Lean.ofReduceBool`, zero `native_decide`, zero `maxHeartbeats`).

Main Headlines:
  1. Explicit 8-query H-independent unitary circuit (`ddraU`, `ddraV0`, `ddraOut`) on the literal
     standard bitstring XOR-QROM (`execStdBitstringXorQROM`, ZERO idle port, ONLY two Pythagorean
     rotations `(3/5, -4/5)` and `(-21/29, -20/29)` plus signed swaps & involutive table routing!).
  2. Exact 1-pair domain-restriction equivalence on EVERY `H ∈ E_1(R)`: zero-error pointwise
     embedding into Module 32a's 3-sector rescaled state `exactState R t` (`0 ≤ t ≤ 8`).
  3. Exact combinatorial counting of `E_1(R)` via Mathlib's `Fintype.card_embedding_eq`.
  4. **HEADLINE THEOREMS (Literal `execStdBitstringXorQROM` on `X = Fin (2^n)`):**
     - `unconditional_literal_crypto_hash_T8_ddra_beats_17_100_and_one_sixth`:
       For EVERY `n ≥ 64` (including `n = 64, 128, 160, 256, 512`),
         `(1 / 6) · 8^3 / 2^n < (17 / 100) · 8^3 / 2^n < stdCollisionFindProb (ddraOut ...) (...)`!
     - `unconditional_literal_crypto_hash_T8_ddra_beats_20_117`:
       For EVERY `n ≥ 67` (including SHA-128, SHA-256 `n = 256`, SHA-512),
         `(20 / 117) · 8^3 / 2^n < stdCollisionFindProb (ddraOut ...) (...)`!
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import QROMExactConstants.StandardOracleCollisionFinding
import QROMExactConstants.CanonicalSetDDRA8StepTracking

namespace QROMExactConstants.CanonicalSetDDRALiteralCryptoHash

open Matrix BigOperators Real Complex
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.StandardOracleCollisionFinding
  QROMExactConstants.CanonicalSetDDRA8StepTracking

/-! ### Part 1: Literal Standard Bitstring XOR-QROM Ancilla, Readout, Involutions & Coins -/

/-- Canonical table `Fin R → Option (Fin n → Bool)` paired with a 1-bit port tag
    (`false` = fresh query slot, `true` = delete query slot). -/
abbrev DdraAnc (R n : Nat) := (Fin R → Option (Fin n → Bool)) × Bool

/-- Full algorithm index space for `X = Fin (2^n)`, `Y = Fin n → Bool`. -/
abbrev DdraIdx (R n : Nat) := AlgIdx (DdraAnc R n) (Fin (2 ^ n)) (Fin n → Bool)

/-- All-zero `n`-bit string `0^n`. -/
def zeroBits (n : Nat) : Fin n → Bool := fun _ => false

/-- Domain-restriction embedding `Fin R ↪ Fin (2^n)`. -/
def embedR {R n : Nat} (hRN : R ≤ 2 ^ n) (i : Fin R) : Fin (2 ^ n) :=
  ⟨i.val, lt_of_lt_of_le i.isLt hRN⟩

@[simp] lemma embedR_val {R n : Nat} (hRN : R ≤ 2 ^ n) (i : Fin R) : (embedR hRN i).val = i.val := rfl

@[simp] lemma fin_mk_embedR_val {R n : Nat} (hRN : R ≤ 2 ^ n) (i : Fin R) (h : (embedR hRN i).val < R) :
    (⟨(embedR hRN i).val, h⟩ : Fin R) = i := Fin.ext rfl

lemma embedR_injective {R n : Nat} (hRN : R ≤ 2 ^ n) : Function.Injective (embedR hRN) := by
  intro i j hij
  have hv : (embedR hRN i).val = (embedR hRN j).val := congrArg Fin.val hij
  exact Fin.ext hv

/-- Classical collision readout from the canonical table `tab` (ZERO queries!). -/
noncomputable def ddraOut {R n : Nat} (hRN : R ≤ 2 ^ n) (anc : DdraAnc R n) :
    Fin (2 ^ n) × Fin (2 ^ n) :=
  let tab := anc.1
  letI : Decidable (∃ i j : Fin R, i ≠ j ∧ ∃ v, tab i = some v ∧ tab j = some v) := Classical.dec _
  if h : ∃ i j : Fin R, i ≠ j ∧ ∃ v, tab i = some v ∧ tab j = some v then
    let i := Classical.choose h
    let j := Classical.choose (Classical.choose_spec h)
    (embedR hRN i, embedR hRN j)
  else (⟨0, Nat.two_pow_pos n⟩, ⟨0, Nat.two_pow_pos n⟩)

/-- Whenever `tab` is consistent with `H` and contains a colliding pair, `ddraOut` returns a valid collision! -/
lemma ddraOut_valid_of_consistent {R n : Nat} (hRN : R ≤ 2 ^ n)
    (H : Fin (2 ^ n) → (Fin n → Bool)) (tab : Fin R → Option (Fin n → Bool)) (tag : Bool)
    (hcons : ∀ i : Fin R, ∀ v, tab i = some v → H (embedR hRN i) = v)
    (hcoll : ∃ i j : Fin R, i ≠ j ∧ ∃ v, tab i = some v ∧ tab j = some v) :
    (ddraOut hRN (tab, tag)).1 ≠ (ddraOut hRN (tab, tag)).2 ∧
      H (ddraOut hRN (tab, tag)).1 = H (ddraOut hRN (tab, tag)).2 := by
  unfold ddraOut
  dsimp only
  rw [dif_pos hcoll]
  set i := Classical.choose hcoll
  set j := Classical.choose (Classical.choose_spec hcoll)
  have hspec := Classical.choose_spec (Classical.choose_spec hcoll)
  rcases hspec with ⟨hij, v, hi, hj⟩
  refine ⟨fun h => hij (embedR_injective hRN h), ?_⟩
  rw [hcons i v hi, hcons j v hj]

/-- General complex permutation matrix `permMat σ` of an involution `σ`. -/
def permMat {ι : Type*} [DecidableEq ι] (σ : ι → ι) : Matrix ι ι ℂ :=
  Matrix.of fun p q => if σ p = q then 1 else 0

lemma permMat_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → ι)
    (hσ : ∀ p, σ (σ p) = p) : (permMat σ)ᴴ * permMat σ = 1 := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, of_apply, one_apply]
  have hterm : ∀ r : ι, star (if σ r = p then (1 : ℂ) else 0) * (if σ r = q then 1 else 0) =
      if r = σ p ∧ p = q then 1 else 0 := by
    intro r
    have hiff : σ r = p ↔ r = σ p := ⟨fun h => by rw [← h, hσ], fun h => by rw [h, hσ]⟩
    by_cases h1 : σ r = p
    · have hr : r = σ p := hiff.mp h1
      by_cases hpq : p = q
      · subst hpq; rw [if_pos h1, if_pos ⟨hr, rfl⟩]; simp
      · have hq : σ r ≠ q := fun h => hpq (h1.symm.trans h)
        simp [h1, hq, hpq]
    · have hr : r ≠ σ p := fun h => h1 (hiff.mpr h)
      simp [h1, hr]
  simp_rw [hterm]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [hpq]

lemma permMat_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → ι)
    (ψ : ι → ℂ) (p : ι) : (permMat σ *ᵥ ψ) p = ψ (σ p) := by
  simp only [Matrix.mulVec, dotProduct, permMat, of_apply]
  have hterm : ∀ q : ι, (if σ p = q then (1 : ℂ) else 0) * ψ q = if q = σ p then ψ q else 0 := by
    intro q; by_cases h : q = σ p
    · subst h; simp
    · have h' : σ p ≠ q := Ne.symm h; simp [h, h']
  simp_rw [hterm]
  simp

/-- Exact routing involution `wRouteOn b` on `DdraIdx R n`:
    when `tag = b` and `x < R`, swaps `(tab i = none, y = v) ↔ (tab i = some v, y = 0^n)`! -/
def wRouteOn {R n : Nat} (b : Bool) (p : DdraIdx R n) : DdraIdx R n :=
  let tab := p.1.1
  let tag := p.1.2
  let x := p.2.1
  let y := p.2.2
  if h : tag = b ∧ x.val < R then
    let i : Fin R := ⟨x.val, h.2⟩
    match tab i with
    | none => ((Function.update tab i (some y), tag), x, zeroBits n)
    | some v => if y = zeroBits n then ((Function.update tab i none, tag), x, v) else p
  else p

lemma wRouteOn_invol {R n : Nat} (b : Bool) (p : DdraIdx R n) :
    wRouteOn b (wRouteOn b p) = p := by
  rcases p with ⟨⟨tab, tag⟩, x, y⟩
  unfold wRouteOn
  dsimp only
  by_cases h : tag = b ∧ x.val < R
  · rw [dif_pos h]
    cases hti : tab ⟨x.val, h.2⟩ with
    | none =>
      rw [dif_pos h]; dsimp only
      rw [Function.update_self]; dsimp only
      rw [if_pos rfl, Function.update_idem]
      have hupd : Function.update tab ⟨x.val, h.2⟩ none = tab := by
        funext j; by_cases hj : j = ⟨x.val, h.2⟩
        · subst hj; simp [hti]
        · simp [Function.update_of_ne hj]
      rw [hupd]
    | some v =>
      dsimp only
      by_cases hy : y = zeroBits n
      · rw [if_pos hy, dif_pos h]; dsimp only
        rw [Function.update_self]; dsimp only
        rw [Function.update_idem, hy]
        have hupd : Function.update tab ⟨x.val, h.2⟩ (some v) = tab := by
          funext j; by_cases hj : j = ⟨x.val, h.2⟩
          · subst hj; simp [hti]
          · simp [Function.update_of_ne hj]
        rw [hupd]
      · rw [if_neg hy, dif_pos h]; dsimp only
        rw [hti]; dsimp only
        rw [if_neg hy]
  · rw [dif_neg h, dif_neg h]

private lemma wRouteOn_x {R n : Nat} (b : Bool) (p : DdraIdx R n) :
    (wRouteOn b p).2.1 = p.2.1 := by
  rcases p with ⟨⟨tab, tag⟩, x, y⟩
  unfold wRouteOn; dsimp only
  by_cases h : tag = b ∧ x.val < R
  · rw [dif_pos h]
    cases tab ⟨x.val, h.2⟩ with
    | none => rfl
    | some v => dsimp only; split_ifs <;> rfl
  · rw [dif_neg h]

/-- Exact 1-bit port-tag flip involution `wFlipTag`. -/
def wFlipTag {R n : Nat} (p : DdraIdx R n) : DdraIdx R n :=
  ((p.1.1, !p.1.2), p.2.1, p.2.2)

lemma wFlipTag_invol {R n : Nat} (p : DdraIdx R n) : wFlipTag (wFlipTag p) = p := by
  rcases p with ⟨⟨tab, tag⟩, x, y⟩
  simp [wFlipTag]

/-- Reusable rank-2 real orthogonal block on `Fin R` for clean tables!
    Maps `uF ↦ cc uF + sc uR`, `uR ↦ -sc uF + cc uR`, `F ∩ uF^⊥ ↦ -I`, `S ∩ uR^⊥ ↦ +I`. -/
noncomputable def cleanCoinBlock {R : Nat} (isNone : Fin R → Bool) (cc sc : ℝ) :
    Fin R → Fin R → ℝ :=
  let F := Finset.univ.filter (fun i : Fin R => isNone i = true)
  let S := Finset.univ.filter (fun i : Fin R => isNone i = false)
  let uF : Fin R → ℝ := fun i => if isNone i = true then 1 / Real.sqrt (F.card : ℝ) else 0
  let uR : Fin R → ℝ := fun i => if isNone i = false then 1 / Real.sqrt (S.card : ℝ) else 0
  let sgn : Fin R → ℝ := fun i => if isNone i = true then -1 else 1
  if F.card = 0 then
    fun i j => if i = j then 1 else 0
  else if S.card = 0 then
    fun i j => (if i = j then sgn i else 0) + 2 * uF i * uF j
  else
    fun i j =>
      (if i = j then sgn i else 0) +
      ((cc + 1) * uF i + sc * uR i) * uF j +
      (-sc * uF i + (cc - 1) * uR i) * uR j

lemma cleanCoinBlock_orth {R : Nat} (isNone : Fin R → Bool) {cc sc : ℝ} (hcs : cc ^ 2 + sc ^ 2 = 1)
    (i j : Fin R) :
    ∑ k : Fin R, cleanCoinBlock isNone cc sc k i * cleanCoinBlock isNone cc sc k j =
      if i = j then 1 else 0 := by
  unfold cleanCoinBlock
  set F := Finset.univ.filter (fun x : Fin R => isNone x = true)
  set S := Finset.univ.filter (fun x : Fin R => isNone x = false)
  set uF : Fin R → ℝ := fun x => if isNone x = true then 1 / Real.sqrt (F.card : ℝ) else 0
  set uR : Fin R → ℝ := fun x => if isNone x = false then 1 / Real.sqrt (S.card : ℝ) else 0
  set sgn : Fin R → ℝ := fun x => if isNone x = true then -1 else 1
  have hsgn_sq : ∀ k, sgn k * sgn k = 1 := fun k => by simp only [sgn]; split_ifs <;> norm_num
  have hsgn_F : ∀ k, sgn k * uF k = -uF k := fun k => by simp only [sgn, uF]; split_ifs <;> ring
  have hsgn_R : ∀ k, sgn k * uR k = uR k := fun k => by
    simp only [sgn, uR]; cases h : isNone k <;> simp
  have hFR : ∀ k, uF k * uR k = 0 := fun k => by simp only [uF, uR]; cases h : isNone k <;> simp
  by_cases hF0 : F.card = 0
  · rw [if_pos hF0]
    have hterm : ∀ k : Fin R, (if k = i then (1 : ℝ) else 0) * (if k = j then 1 else 0) =
        if k = i ∧ i = j then 1 else 0 := by
      intro k
      by_cases hij : i = j
      · subst hij; by_cases hki : k = i <;> simp [hki]
      · by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [hki, hij]
    simp_rw [hterm]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · rw [if_neg hF0]
    have hF_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hF0)
    have huF_sq : ∑ k : Fin R, uF k * uF k = 1 := by
      have h1 : ∀ k : Fin R, uF k * uF k = if isNone k = true then 1 / (F.card : ℝ) else 0 := fun k => by
        simp only [uF]; split_ifs
        · rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (le_of_lt hF_pos)]
        · ring
      simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      change (F.card : ℝ) * (1 / (F.card : ℝ)) = 1
      field_simp [ne_of_gt hF_pos]
    by_cases hS0 : S.card = 0
    · rw [if_pos hS0]
      have hterm : ∀ k : Fin R,
          ((if k = i then sgn k else 0) + 2 * uF k * uF i) *
          ((if k = j then sgn k else 0) + 2 * uF k * uF j) =
          (if k = i ∧ k = j then 1 else 0) +
          (if k = i then 2 * (-uF i) * uF j else 0) +
          (if k = j then 2 * uF i * (-uF j) else 0) +
          4 * uF i * uF j * (uF k * uF k) := by
        intro k
        by_cases hki : k = i <;> by_cases hkj : k = j
        · subst hki; subst hkj; simp only [↓reduceIte, and_self]
          have h1 := hsgn_sq k; have h2 := hsgn_F k; linear_combination h1 + 2 * uF k * h2 + 2 * uF k * h2
        · subst hki; simp only [↓reduceIte, hkj, and_false, false_and]
          have h2 := hsgn_F k; linear_combination 2 * uF j * h2
        · subst hkj; simp only [↓reduceIte, hki, and_false, false_and]
          have h2 := hsgn_F k; linear_combination 2 * uF i * h2
        · simp only [hki, hkj, ↓reduceIte, and_self]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, huF_sq]
      have h1 : ∑ k : Fin R, (if k = i ∧ k = j then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
        by_cases hij : i = j
        · subst hij; simp
        · have : ∀ k : Fin R, ¬ (k = i ∧ k = j) := fun k ⟨h1, h2⟩ => hij (h1.symm.trans h2)
          simp [hij, this]
      rw [h1]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    · rw [if_neg hS0]
      have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hS0)
      have huR_sq : ∑ k : Fin R, uR k * uR k = 1 := by
        have h1 : ∀ k : Fin R, uR k * uR k = if isNone k = false then 1 / (S.card : ℝ) else 0 := fun k => by
          simp only [uR]; split_ifs
          · rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (le_of_lt hS_pos)]
          · ring
        simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        change (S.card : ℝ) * (1 / (S.card : ℝ)) = 1
        field_simp [ne_of_gt hS_pos]
      set aF : Fin R → ℝ := fun x => (cc + 1) * uF x - sc * uR x
      set aR : Fin R → ℝ := fun x => sc * uF x + (cc - 1) * uR x
      have hterm : ∀ k : Fin R,
          ((if k = i then sgn k else 0) + ((cc + 1) * uF k + sc * uR k) * uF i + (-sc * uF k + (cc - 1) * uR k) * uR i) *
          ((if k = j then sgn k else 0) + ((cc + 1) * uF k + sc * uR k) * uF j + (-sc * uF k + (cc - 1) * uR k) * uR j) =
          (if k = i ∧ k = j then 1 else 0) +
          (if k = i then (-uF i * aF j + uR i * aR j) else 0) +
          (if k = j then (-uF j * aF i + uR j * aR i) else 0) +
          (aF i * aF j) * (uF k * uF k) + (aR i * aR j) * (uR k * uR k) := by
        intro k
        have h1 := hsgn_sq k; have h2 := hsgn_F k; have h3 := hsgn_R k; have h4 := hFR k
        by_cases hki : k = i <;> by_cases hkj : k = j
        · subst hki; subst hkj; simp only [↓reduceIte, and_self, aF, aR]
          linear_combination h1 + ((cc + 1) * uF k - sc * uR k) * (2 * h2) +
            (sc * uF k + (cc - 1) * uR k) * (2 * h3) +
            (((cc + 1) * uF k - sc * uR k) * (sc * uF k + (cc - 1) * uR k) * 2) * h4
        · subst hki; simp only [↓reduceIte, hkj, and_false, false_and, aF, aR]
          linear_combination ((cc + 1) * uF j - sc * uR j) * h2 +
            (sc * uF j + (cc - 1) * uR j) * h3 +
            (((cc + 1) * uF k - sc * uR k) * (sc * uF j + (cc - 1) * uR j) +
             (sc * uF k + (cc - 1) * uR k) * ((cc + 1) * uF j - sc * uR j)) * h4
        · subst hkj; simp only [↓reduceIte, hki, and_false, false_and, aF, aR]
          linear_combination ((cc + 1) * uF i - sc * uR i) * h2 +
            (sc * uF i + (cc - 1) * uR i) * h3 +
            (((cc + 1) * uF i - sc * uR i) * (sc * uF k + (cc - 1) * uR k) +
             (sc * uF i + (cc - 1) * uR i) * ((cc + 1) * uF k - sc * uR k)) * h4
        · simp only [hki, hkj, ↓reduceIte, and_self, aF, aR]
          linear_combination (((cc + 1) * uF i - sc * uR i) * (sc * uF j + (cc - 1) * uR j) +
            (sc * uF i + (cc - 1) * uR i) * ((cc + 1) * uF j - sc * uR j)) * h4
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, huF_sq, huR_sq]
      have h1 : ∑ k : Fin R, (if k = i ∧ k = j then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
        by_cases hij : i = j
        · subst hij; simp
        · have : ∀ k : Fin R, ¬ (k = i ∧ k = j) := fun k ⟨h1, h2⟩ => hij (h1.symm.trans h2)
          simp [hij, this]
      rw [h1]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, aF, aR]
      linear_combination (uF i * uF j + uR i * uR j) * hcs

/-- Exact `3×3` orthogonal marked coin matrix `markedMat3 t r_ge3` in basis `(0: F_out, 1: R_out, 2: R_pair)`. -/
noncomputable def markedMat3 (t : Nat) (r_ge3 : Bool) : Fin 3 → Fin 3 → ℝ :=
  if t = 2 then
    fun a b => match a, b with
      | 0, 2 => 1 | 1, 1 => 1 | 2, 0 => -1 | _, _ => 0
  else if t = 3 ∧ r_ge3 = true then
    fun a b => match a, b with
      | 0, 1 => -(3 / 5) | 0, 2 => -(4 / 5)
      | 1, 0 => 1
      | 2, 1 => -(4 / 5) | 2, 2 => 3 / 5
      | _, _ => 0
  else if t = 4 ∧ r_ge3 = true then
    fun a b => match a, b with
      | 0, 0 => 1
      | 1, 1 => -(21 / 29) | 1, 2 => 20 / 29
      | 2, 1 => -(20 / 29) | 2, 2 => -(21 / 29)
      | _, _ => 0
  else if t = 6 then
    fun a b => match a, b with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => -1 | _, _ => 0
  else
    fun a b => if a = b then 1 else 0

lemma markedMat3_orth (t : Nat) (r_ge3 : Bool) (a b : Fin 3) :
    ∑ c : Fin 3, markedMat3 t r_ge3 c a * markedMat3 t r_ge3 c b = if a = b then 1 else 0 := by
  unfold markedMat3
  by_cases h2 : t = 2
  · rw [if_pos h2]; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three]
  · rw [if_neg h2]
    by_cases h3 : t = 3 ∧ r_ge3 = true
    · rw [if_pos h3]; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three] <;> norm_num
    · rw [if_neg h3]
      by_cases h4 : t = 4 ∧ r_ge3 = true
      · rw [if_pos h4]; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three] <;> norm_num
      · rw [if_neg h4]
        by_cases h6 : t = 6
        · rw [if_pos h6]; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three]
        · rw [if_neg h6]; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three]

lemma markedMat3_r2_fixes_1 (t : Nat) (a b : Fin 3) (h : a = 1 ∨ b = 1) :
    markedMat3 t false a b = if a = b then 1 else 0 := by
  unfold markedMat3
  simp only [Bool.false_eq_true, and_false, ↓reduceIte]
  by_cases h2 : t = 2
  · rw [if_pos h2]; rcases h with rfl | rfl <;> (try fin_cases a) <;> (try fin_cases b) <;> simp
  · rw [if_neg h2]
    by_cases h6 : t = 6
    · rw [if_pos h6]; rcases h with rfl | rfl <;> (try fin_cases a) <;> (try fin_cases b) <;> simp
    · rw [if_neg h6]

/-- Reusable rank-3 real orthogonal block on `Fin R` for 1-pair marked tables! -/
noncomputable def rank3OrthBlock {R : Nat} (e : Fin 3 → Fin R → ℝ) (A : Fin 3 → Fin 3 → ℝ) :
    Fin R → Fin R → ℝ :=
  fun i j => (if i = j then 1 else 0) +
    ∑ a : Fin 3, ∑ b : Fin 3, (A a b - if a = b then 1 else 0) * e a i * e b j

lemma rank3OrthBlock_orth {R : Nat} (e : Fin 3 → Fin R → ℝ) (A : Fin 3 → Fin 3 → ℝ)
    (hA : ∀ a b : Fin 3, ∑ c : Fin 3, A c a * A c b = if a = b then 1 else 0)
    (he_gram : ∀ a b : Fin 3, (∑ k : Fin R, e a k * e b k) =
      if a = b then (if ∃ k, e a k ≠ 0 then 1 else 0) else 0)
    (hA_zero : ∀ a b : Fin 3, (¬ ∃ k, e a k ≠ 0) ∨ (¬ ∃ k, e b k ≠ 0) →
      A a b = if a = b then 1 else 0)
    (i j : Fin R) :
    ∑ k : Fin R, rank3OrthBlock e A k i * rank3OrthBlock e A k j = if i = j then 1 else 0 := by
  -- Set `D a b := A a b - δ_{ab}`! Notice `D a b = 0` whenever `e a = 0` or `e b = 0`!
  set D : Fin 3 → Fin 3 → ℝ := fun a b => A a b - if a = b then 1 else 0
  have hD_zero : ∀ a b : Fin 3, (¬ ∃ k, e a k ≠ 0) ∨ (¬ ∃ k, e b k ≠ 0) → D a b = 0 := by
    intro a b h; simp only [D, hA_zero a b h, sub_self]
  have hD_id : ∀ a b : Fin 3,
      D a b + D b a + ∑ c : Fin 3, D c a * D c b * (if ∃ k, e c k ≠ 0 then 1 else 0) = 0 := by
    intro a b
    have hterm : ∀ c : Fin 3, D c a * D c b * (if ∃ k, e c k ≠ 0 then 1 else 0) = D c a * D c b := by
      intro c; split_ifs with hc
      · ring
      · rw [hD_zero c a (Or.inl hc)]; ring
    simp_rw [hterm]
    have hexp : ∑ c : Fin 3, D c a * D c b =
        (∑ c : Fin 3, A c a * A c b) - A b a - A a b + (if a = b then 1 else 0) := by
      simp only [D]
      have h1 : ∀ c : Fin 3, (A c a - if c = a then 1 else 0) * (A c b - if c = b then 1 else 0) =
          A c a * A c b - (if c = b then A c a else 0) - (if c = a then A c b else 0) +
          (if c = a ∧ c = b then 1 else 0) := by
        intro c
        by_cases hca : c = a
        · subst hca; by_cases hcb : c = b
          · subst hcb; simp; ring
          · simp [hcb]; ring
        · by_cases hcb : c = b
          · subst hcb; simp [hca]; ring
          · simp [hca, hcb]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h2 : ∑ c : Fin 3, (if c = a ∧ c = b then (1 : ℝ) else 0) = if a = b then 1 else 0 := by
        by_cases hab : a = b
        · subst hab; simp
        · have : ∀ c : Fin 3, ¬ (c = a ∧ c = b) := fun c ⟨h1, h2⟩ => hab (h1.symm.trans h2)
          simp [hab, this]
      rw [h2]
    rw [hexp, hA a b]
    simp only [D]; by_cases hab : a = b
    · subst hab; simp; ring
    · simp [hab, Ne.symm hab]; ring
  unfold rank3OrthBlock
  change ∑ k : Fin R, ((if k = i then 1 else 0) + ∑ a : Fin 3, ∑ b : Fin 3, D a b * e a k * e b i) *
      ((if k = j then 1 else 0) + ∑ a : Fin 3, ∑ b : Fin 3, D a b * e a k * e b j) = if i = j then 1 else 0
  have hprod : ∀ k : Fin R,
      ((if k = i then 1 else 0) + ∑ a : Fin 3, ∑ b : Fin 3, D a b * e a k * e b i) *
      ((if k = j then 1 else 0) + ∑ a : Fin 3, ∑ b : Fin 3, D a b * e a k * e b j) =
      (if k = i ∧ k = j then 1 else 0) +
      (if k = i then ∑ a : Fin 3, ∑ b : Fin 3, D a b * e a i * e b j else 0) +
      (if k = j then ∑ a : Fin 3, ∑ b : Fin 3, D a b * e a j * e b i else 0) +
      ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
        (D a₁ b₁ * D a₂ b₂ * e b₁ i * e b₂ j) * (e a₁ k * e a₂ k) := by
    intro k
    set S₁ := ∑ a : Fin 3, ∑ b : Fin 3, D a b * e a k * e b i
    set S₂ := ∑ a : Fin 3, ∑ b : Fin 3, D a b * e a k * e b j
    have hSS : S₁ * S₂ = ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
        (D a₁ b₁ * D a₂ b₂ * e b₁ i * e b₂ j) * (e a₁ k * e a₂ k) := by
      dsimp only [S₁, S₂]
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a₁ _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b₁ _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a₂ _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b₂ _; ring
    by_cases hki : k = i <;> by_cases hkj : k = j
    · subst hki; subst hkj; simp only [↓reduceIte, and_self]; rw [← hSS]; ring
    · subst hki; simp only [↓reduceIte, hkj, and_false, false_and]; rw [← hSS]; ring
    · subst hkj; simp only [↓reduceIte, hki, and_false, false_and]; rw [← hSS]; ring
    · simp only [hki, hkj, and_self, ↓reduceIte]; rw [← hSS]; ring
  simp_rw [hprod, Finset.sum_add_distrib]
  have h1 : ∑ k : Fin R, (if k = i ∧ k = j then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij; simp
    · have : ∀ k : Fin R, ¬ (k = i ∧ k = j) := fun k ⟨h1, h2⟩ => hij (h1.symm.trans h2)
      simp [hij, this]
  have h4 : ∑ k : Fin R, ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
      (D a₁ b₁ * D a₂ b₂ * e b₁ i * e b₂ j) * (e a₁ k * e a₂ k) =
      ∑ b₁ : Fin 3, ∑ b₂ : Fin 3,
        (∑ c : Fin 3, D c b₁ * D c b₂ * (if ∃ k, e c k ≠ 0 then 1 else 0)) * (e b₁ i * e b₂ j) := by
    rw [Finset.sum_comm]
    have hstep : ∀ a₁ : Fin 3, ∑ k : Fin R, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
        (D a₁ b₁ * D a₂ b₂ * e b₁ i * e b₂ j) * (e a₁ k * e a₂ k) =
        ∑ b₁ : Fin 3, ∑ b₂ : Fin 3,
          (D a₁ b₁ * D a₁ b₂ * (if ∃ k, e a₁ k ≠ 0 then 1 else 0)) * (e b₁ i * e b₂ j) := by
      intro a₁
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b₁ _
      rw [Finset.sum_comm]
      have hinner : ∀ a₂ : Fin 3, ∑ k : Fin R, ∑ b₂ : Fin 3,
          (D a₁ b₁ * D a₂ b₂ * e b₁ i * e b₂ j) * (e a₁ k * e a₂ k) =
          if a₁ = a₂ then ∑ b₂ : Fin 3, (D a₁ b₁ * D a₁ b₂ * (if ∃ k, e a₁ k ≠ 0 then 1 else 0)) * (e b₁ i * e b₂ j)
          else 0 := by
        intro a₂; rw [Finset.sum_comm]
        have hb2 : ∀ b₂ : Fin 3, ∑ k : Fin R, (D a₁ b₁ * D a₂ b₂ * e b₁ i * e b₂ j) * (e a₁ k * e a₂ k) =
            (D a₁ b₁ * D a₂ b₂ * e b₁ i * e b₂ j) * (if a₁ = a₂ then (if ∃ k, e a₁ k ≠ 0 then 1 else 0) else 0) := by
          intro b₂; rw [← Finset.mul_sum, he_gram a₁ a₂]
        simp_rw [hb2]
        by_cases ha : a₁ = a₂
        · subst ha; simp only [↓reduceIte]; apply Finset.sum_congr rfl; intro b₂ _; ring
        · simp [ha]
      simp_rw [hinner]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b₂ _
    rw [← Finset.sum_mul]
  rw [h1, h4]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcomb : (∑ a : Fin 3, ∑ b : Fin 3, D a b * e a i * e b j) +
      (∑ a : Fin 3, ∑ b : Fin 3, D a b * e a j * e b i) +
      (∑ b₁ : Fin 3, ∑ b₂ : Fin 3,
        (∑ c : Fin 3, D c b₁ * D c b₂ * (if ∃ k, e c k ≠ 0 then 1 else 0)) * (e b₁ i * e b₂ j)) = 0 := by
    have hswap : (∑ a : Fin 3, ∑ b : Fin 3, D a b * e a j * e b i) =
        ∑ b₁ : Fin 3, ∑ b₂ : Fin 3, D b₂ b₁ * (e b₁ i * e b₂ j) := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b₁ _
      apply Finset.sum_congr rfl; intro b₂ _; ring
    have hrew1 : (∑ a : Fin 3, ∑ b : Fin 3, D a b * e a i * e b j) =
        ∑ b₁ : Fin 3, ∑ b₂ : Fin 3, D b₁ b₂ * (e b₁ i * e b₂ j) := by
      apply Finset.sum_congr rfl; intro b₁ _; apply Finset.sum_congr rfl; intro b₂ _; ring
    rw [hrew1, hswap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro b₁ _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro b₂ _
    have hid := hD_id b₁ b₂
    linear_combination (e b₁ i * e b₂ j) * hid
  linarith only [hcomb]

/-- Predicate: `tab` has a UNIQUE colliding pair `{a, b}` (`a < b`). -/
def isOnePairTab {R n : Nat} (tab : Fin R → Option (Fin n → Bool)) (a b : Fin R) : Prop :=
  a < b ∧ (∃ v, tab a = some v ∧ tab b = some v) ∧
  ∀ i j : Fin R, ∀ v, tab i = some v → tab j = some v → i = j ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a)

/-- Predicate: `tab` is clean (injective on occupied entries). -/
def isCleanTab {R n : Nat} (tab : Fin R → Option (Fin n → Bool)) : Prop :=
  ∀ i j : Fin R, ∀ v, tab i = some v → tab j = some v → i = j

lemma isOnePairTab_unique {R n : Nat} {tab : Fin R → Option (Fin n → Bool)} {a₁ b₁ a₂ b₂ : Fin R}
    (h1 : isOnePairTab tab a₁ b₁) (h2 : isOnePairTab tab a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases h2.2.1 with ⟨v, ha2, hb2⟩
  rcases h1.2.2 a₂ b₂ v ha2 hb2 with heq | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd heq (ne_of_lt h2.1)
  · exact ⟨rfl, rfl⟩
  · exact absurd (lt_trans h1.1 h2.1) (lt_irrefl _)

/-- Exact `R × R` real orthogonal coin block for ANY table `tab : Fin R → Option (Fin n → Bool)`! -/
noncomputable def ddraCoinBlock {R n : Nat} (t : Nat) (tab : Fin R → Option (Fin n → Bool)) :
    Fin R → Fin R → ℝ :=
  letI : Decidable (isCleanTab tab) := Classical.dec _
  letI : Decidable (∃ a b : Fin R, isOnePairTab tab a b) := Classical.dec _
  if isCleanTab tab then
    cleanCoinBlock (fun i => (tab i).isNone) (cleanCos t) (cleanSin t)
  else if h : ∃ a b : Fin R, isOnePairTab tab a b then
    let a := Classical.choose h
    let b := Classical.choose (Classical.choose_spec h)
    let F := Finset.univ.filter (fun i : Fin R => (tab i).isNone)
    let O := Finset.univ.filter (fun i : Fin R => (tab i).isSome ∧ i ≠ a ∧ i ≠ b)
    if F.card = 0 then fun i j => if i = j then 1 else 0
    else
      let e : Fin 3 → Fin R → ℝ := fun idx i =>
        match idx with
        | 0 => if (tab i).isNone then 1 / Real.sqrt (F.card : ℝ) else 0
        | 1 => if (tab i).isSome ∧ i ≠ a ∧ i ≠ b ∧ 0 < O.card then 1 / Real.sqrt (O.card : ℝ) else 0
        | 2 => if i = a ∨ i = b then 1 / Real.sqrt 2 else 0
      rank3OrthBlock e (markedMat3 t (decide (0 < O.card)))
  else fun i j => if i = j then 1 else 0

lemma ddraCoinBlock_orth {R n : Nat} (t : Nat) (tab : Fin R → Option (Fin n → Bool)) (i j : Fin R) :
    ∑ k : Fin R, ddraCoinBlock t tab k i * ddraCoinBlock t tab k j = if i = j then 1 else 0 := by
  have hid : ∑ k : Fin R, (if k = i then (1 : ℝ) else 0) * (if k = j then 1 else 0) =
      if i = j then 1 else 0 := by
    have hterm : ∀ k : Fin R, (if k = i then (1 : ℝ) else 0) * (if k = j then 1 else 0) =
        if k = i ∧ i = j then 1 else 0 := by
      intro k
      by_cases hij : i = j
      · subst hij; by_cases hki : k = i <;> simp [hki]
      · by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [hki, hij]
    simp_rw [hterm]
    by_cases hij : i = j <;> simp [hij]
  unfold ddraCoinBlock
  by_cases hclean : isCleanTab tab
  · rw [if_pos hclean]
    apply cleanCoinBlock_orth
    rcases clean_cs_cases t with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num
  · rw [if_neg hclean]
    by_cases h1p : ∃ a b : Fin R, isOnePairTab tab a b
    · rw [dif_pos h1p]
      dsimp only
      set a := Classical.choose h1p
      set b := Classical.choose (Classical.choose_spec h1p)
      have hab : isOnePairTab tab a b := Classical.choose_spec (Classical.choose_spec h1p)
      have hab_ne : a ≠ b := ne_of_lt hab.1
      rcases hab.2.1 with ⟨v₀, hta, htb⟩
      set F := Finset.univ.filter (fun x : Fin R => (tab x).isNone)
      set O := Finset.univ.filter (fun x : Fin R => (tab x).isSome ∧ x ≠ a ∧ x ≠ b)
      by_cases hF0 : F.card = 0
      · rw [if_pos hF0]; exact hid
      · rw [if_neg hF0]
        have hF_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hF0)
        set e : Fin 3 → Fin R → ℝ := fun idx x =>
          match idx with
          | 0 => if (tab x).isNone then 1 / Real.sqrt (F.card : ℝ) else 0
          | 1 => if (tab x).isSome ∧ x ≠ a ∧ x ≠ b ∧ 0 < O.card then 1 / Real.sqrt (O.card : ℝ) else 0
          | 2 => if x = a ∨ x = b then 1 / Real.sqrt 2 else 0
        have he0_nz : ∃ k, e 0 k ≠ 0 := by
          rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hF0) with ⟨k, hk⟩
          have hk' : (tab k).isNone = true := (Finset.mem_filter.mp hk).2
          exact ⟨k, by simp only [e, hk', ↓reduceIte]; positivity⟩
        have he2_nz : ∃ k, e 2 k ≠ 0 := ⟨a, by simp only [e, true_or, ↓reduceIte]; positivity⟩
        have he1_iff : (∃ k, e 1 k ≠ 0) ↔ 0 < O.card := by
          constructor
          · rintro ⟨k, hk⟩; by_contra h0; simp only [e, h0, and_false, ↓reduceIte] at hk; exact hk rfl
          · intro hpos
            rcases Finset.card_pos.mp hpos with ⟨k, hk⟩
            have hk' := (Finset.mem_filter.mp hk).2
            have hO_pos : (0 : ℝ) < (O.card : ℝ) := by exact_mod_cast hpos
            have hc : (tab k).isSome = true ∧ k ≠ a ∧ k ≠ b ∧ 0 < O.card := ⟨hk'.1, hk'.2.1, hk'.2.2, hpos⟩
            exact ⟨k, by dsimp only [e]; rw [if_pos hc]; exact ne_of_gt (div_pos one_pos (Real.sqrt_pos.mpr hO_pos))⟩
        apply rank3OrthBlock_orth e (markedMat3 t (decide (0 < O.card)))
        · exact markedMat3_orth t (decide (0 < O.card))
        · intro p q
          fin_cases p <;> fin_cases q <;> simp only [Fin.mk_eq_mk, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
          · rw [if_pos he0_nz]
            have h1 : ∀ k : Fin R, e 0 k * e 0 k = if (tab k).isNone = true then 1 / (F.card : ℝ) else 0 := fun k => by
              simp only [e]; split_ifs
              · rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (le_of_lt hF_pos)]
              · ring
            simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            change (F.card : ℝ) * (1 / (F.card : ℝ)) = 1; field_simp [ne_of_gt hF_pos]
          · apply Finset.sum_eq_zero; intro k _; simp only [e]; cases tab k <;> simp
          · apply Finset.sum_eq_zero; intro k _; simp only [e]
            by_cases hk : k = a ∨ k = b
            · rcases hk with rfl | rfl <;> simp [hta, htb]
            · simp [hk]
          · apply Finset.sum_eq_zero; intro k _; simp only [e]; cases tab k <;> simp
          · by_cases hO : 0 < O.card
            · rw [if_pos (he1_iff.mpr hO)]
              have hO_pos : (0 : ℝ) < (O.card : ℝ) := by exact_mod_cast hO
              have h1 : ∀ k : Fin R, e 1 k * e 1 k = if (tab k).isSome ∧ k ≠ a ∧ k ≠ b then 1 / (O.card : ℝ) else 0 := fun k => by
                simp only [e, hO, and_true]; split_ifs
                · rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (le_of_lt hO_pos)]
                · ring
              simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
              change (O.card : ℝ) * (1 / (O.card : ℝ)) = 1; field_simp [ne_of_gt hO_pos]
            · rw [if_neg (fun h => hO (he1_iff.mp h))]
              apply Finset.sum_eq_zero; intro k _; simp [e, hO]
          · apply Finset.sum_eq_zero; intro k _; simp only [e]
            by_cases hk : k = a ∨ k = b
            · rcases hk with rfl | rfl <;> simp
            · simp [hk]
          · apply Finset.sum_eq_zero; intro k _; simp only [e]
            by_cases hk : k = a ∨ k = b
            · rcases hk with rfl | rfl <;> simp [hta, htb]
            · simp [hk]
          · apply Finset.sum_eq_zero; intro k _; simp only [e]
            by_cases hk : k = a ∨ k = b
            · rcases hk with rfl | rfl <;> simp
            · simp [hk]
          · rw [if_pos he2_nz]
            have h1 : ∀ k : Fin R, e 2 k * e 2 k = (if k = a then (1 / 2 : ℝ) else 0) + (if k = b then 1 / 2 else 0) := fun k => by
              simp only [e]
              by_cases hka : k = a
              · subst hka; simp only [true_or, ↓reduceIte, hab_ne]
                rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]; ring
              · by_cases hkb : k = b
                · subst hkb; simp only [or_true, ↓reduceIte, hka]
                  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]; ring
                · simp [hka, hkb]
            simp_rw [h1, Finset.sum_add_distrib]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
        · intro p q hpq
          have h1 : p = 1 ∨ q = 1 := by
            rcases hpq with hp | hq
            · fin_cases p
              · exact absurd he0_nz hp
              · left; rfl
              · exact absurd he2_nz hp
            · fin_cases q
              · exact absurd he0_nz hq
              · right; rfl
              · exact absurd he2_nz hq
          have hO0 : ¬ 0 < O.card := by
            rcases hpq with hp | hq
            · fin_cases p
              · exact absurd he0_nz hp
              · exact fun h => hp (he1_iff.mpr h)
              · exact absurd he2_nz hp
            · fin_cases q
              · exact absurd he0_nz hq
              · exact fun h => hq (he1_iff.mpr h)
              · exact absurd he2_nz hq
          have hdec : decide (0 < O.card) = false := by simp [hO0]
          rw [hdec]
          exact markedMat3_r2_fixes_1 t p q h1
    · rw [dif_neg h1p]; exact hid

/-- Legal manifold predicate: `y = 0^n`, `x < R`, and `tag = (tab x).isSome`. -/
def isLegalIdx {R n : Nat} (p : DdraIdx R n) : Prop :=
  p.2.2 = zeroBits n ∧ ∃ hx : p.2.1.val < R, p.1.2 = (p.1.1 ⟨p.2.1.val, hx⟩).isSome

instance {R n : Nat} : DecidablePred (isLegalIdx (R := R) (n := n)) := fun p => by
  unfold isLegalIdx; infer_instance

/-- Block-diagonal coin unitary `coinMat t` on `DdraIdx R n`. -/
noncomputable def coinMat {R n : Nat} (t : Nat) : Matrix (DdraIdx R n) (DdraIdx R n) ℂ :=
  Matrix.of fun p q =>
    if hp : isLegalIdx p then
      if hq : isLegalIdx q then
        if p.1.1 = q.1.1 then
          ((ddraCoinBlock t p.1.1 ⟨p.2.1.val, hp.2.1⟩ ⟨q.2.1.val, hq.2.1⟩ : ℝ) : ℂ)
        else 0
      else 0
    else if p = q then 1 else 0

lemma coinMat_unitary {R n : Nat} (hRN : R ≤ 2 ^ n) (t : Nat) :
    (coinMat (R := R) (n := n) t)ᴴ * coinMat t = 1 := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, coinMat, of_apply, one_apply]
  by_cases hp : isLegalIdx p <;> by_cases hq : isLegalIdx q
  · by_cases htab : p.1.1 = q.1.1
    · -- Both legal with the same table `tab := p.1.1`!
      set tab := p.1.1
      have hterm : ∀ r : DdraIdx R n,
          star (if hr : isLegalIdx r then if hp' : isLegalIdx p then if r.1.1 = p.1.1 then
            ((ddraCoinBlock t r.1.1 ⟨r.2.1.val, hr.2.1⟩ ⟨p.2.1.val, hp'.2.1⟩ : ℝ) : ℂ) else 0 else 0
            else if r = p then 1 else 0) *
          (if hr : isLegalIdx r then if hq' : isLegalIdx q then if r.1.1 = q.1.1 then
            ((ddraCoinBlock t r.1.1 ⟨r.2.1.val, hr.2.1⟩ ⟨q.2.1.val, hq'.2.1⟩ : ℝ) : ℂ) else 0 else 0
            else if r = q then 1 else 0) =
          if hr : isLegalIdx r ∧ r.1.1 = tab then
            (((ddraCoinBlock t tab ⟨r.2.1.val, hr.1.2.1⟩ ⟨p.2.1.val, hp.2.1⟩ *
               ddraCoinBlock t tab ⟨r.2.1.val, hr.1.2.1⟩ ⟨q.2.1.val, hq.2.1⟩) : ℝ) : ℂ)
          else 0 := by
        intro r
        by_cases hr : isLegalIdx r
        · by_cases hrt : r.1.1 = tab
          · have hrt' : r.1.1 = p.1.1 := hrt
            have hrq : r.1.1 = q.1.1 := hrt.trans htab
            simp only [dif_pos hr, dif_pos hp, dif_pos hq, if_pos hrt', if_pos hrq,
              dif_pos (And.intro hr hrt), Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
            rcases r with ⟨⟨rt, rtag⟩, rx, ry⟩
            dsimp only at hrt; subst hrt; rfl
          · have hrt' : r.1.1 ≠ p.1.1 := hrt
            simp only [dif_pos hr, dif_pos hp, dif_pos hq, if_neg hrt',
              dif_neg (fun h : isLegalIdx r ∧ r.1.1 = tab => hrt h.2), star_zero, zero_mul]
        · have hrp : r ≠ p := fun h => hr (h ▸ hp)
          simp only [dif_neg hr, if_neg hrp,
            dif_neg (fun h : isLegalIdx r ∧ r.1.1 = tab => hr h.1), star_zero, zero_mul]
      have hrew_sum : ∑ r : DdraIdx R n,
          star (if hr : isLegalIdx r then if hp' : isLegalIdx p then if r.1.1 = p.1.1 then
            ((ddraCoinBlock t r.1.1 ⟨r.2.1.val, hr.2.1⟩ ⟨p.2.1.val, hp'.2.1⟩ : ℝ) : ℂ) else 0 else 0
            else if r = p then 1 else 0) *
          (if hr : isLegalIdx r then if hq' : isLegalIdx q then if r.1.1 = q.1.1 then
            ((ddraCoinBlock t r.1.1 ⟨r.2.1.val, hr.2.1⟩ ⟨q.2.1.val, hq'.2.1⟩ : ℝ) : ℂ) else 0 else 0
            else if r = q then 1 else 0) =
          ∑ r : DdraIdx R n,
            if hr : isLegalIdx r ∧ r.1.1 = tab then
              (((ddraCoinBlock t tab ⟨r.2.1.val, hr.1.2.1⟩ ⟨p.2.1.val, hp.2.1⟩ *
                 ddraCoinBlock t tab ⟨r.2.1.val, hr.1.2.1⟩ ⟨q.2.1.val, hq.2.1⟩) : ℝ) : ℂ)
            else 0 := Finset.sum_congr rfl (fun r _ => hterm r)
      rw [hrew_sum]
      -- Collapse the sum over `r : DdraIdx R n` to `k : Fin R` via the unique legal state for `(tab, k)`!
      let mkLegal : Fin R → DdraIdx R n := fun k => ((tab, (tab k).isSome), embedR hRN k, zeroBits n)
      have hmk_inj : Function.Injective mkLegal := by
        intro k₁ k₂ hk
        have := congrArg (fun z => z.2.1.val) hk
        exact Fin.ext this
      have hmk_legal : ∀ k : Fin R, isLegalIdx (mkLegal k) ∧ (mkLegal k).1.1 = tab := fun k =>
        ⟨⟨rfl, k.isLt, rfl⟩, rfl⟩
      have hsupp : ∀ r : DdraIdx R n,
          (if hr : isLegalIdx r ∧ r.1.1 = tab then
            (((ddraCoinBlock t tab ⟨r.2.1.val, hr.1.2.1⟩ ⟨p.2.1.val, hp.2.1⟩ *
               ddraCoinBlock t tab ⟨r.2.1.val, hr.1.2.1⟩ ⟨q.2.1.val, hq.2.1⟩) : ℝ) : ℂ)
          else 0) ≠ 0 → ∃ k : Fin R, mkLegal k = r := by
        intro r hne
        by_cases hr : isLegalIdx r ∧ r.1.1 = tab
        · refine ⟨⟨r.2.1.val, hr.1.2.1⟩, ?_⟩
          rcases r with ⟨⟨rt, rtag⟩, rx, ry⟩
          rcases hr with ⟨⟨hry, hrx, hrtag⟩, hrt⟩
          dsimp only at hry hrx hrtag hrt
          subst hrt; subst hry
          exact Prod.ext (Prod.ext rfl hrtag.symm) (Prod.ext (Fin.ext rfl) rfl)
        · exact absurd (dif_neg hr) hne
      have hsum_eq : ∑ r : DdraIdx R n,
          (if hr : isLegalIdx r ∧ r.1.1 = tab then
            (((ddraCoinBlock t tab ⟨r.2.1.val, hr.1.2.1⟩ ⟨p.2.1.val, hp.2.1⟩ *
               ddraCoinBlock t tab ⟨r.2.1.val, hr.1.2.1⟩ ⟨q.2.1.val, hq.2.1⟩) : ℝ) : ℂ)
          else 0) =
          ∑ k : Fin R, (((ddraCoinBlock t tab k ⟨p.2.1.val, hp.2.1⟩ *
                         ddraCoinBlock t tab k ⟨q.2.1.val, hq.2.1⟩) : ℝ) : ℂ) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkLegal))]
        · rw [Finset.sum_image (fun k₁ _ k₂ _ h => hmk_inj h)]
          apply Finset.sum_congr rfl; intro k _
          rw [dif_pos (hmk_legal k)]; rfl
        · intro r _ hnot
          by_contra hne
          rcases hsupp r hne with ⟨k, rfl⟩
          exact hnot (Finset.mem_image_of_mem mkLegal (Finset.mem_univ k))
      rw [hsum_eq, ← Complex.ofReal_sum, ddraCoinBlock_orth t tab ⟨p.2.1.val, hp.2.1⟩ ⟨q.2.1.val, hq.2.1⟩]
      have hiff : (⟨p.2.1.val, hp.2.1⟩ : Fin R) = ⟨q.2.1.val, hq.2.1⟩ ↔ p = q := by
        constructor
        · intro hval
          have hx : p.2.1 = q.2.1 := Fin.ext (congrArg (Fin.val : Fin R → Nat) hval)
          rcases p with ⟨⟨pt, ptag⟩, px, py⟩; rcases q with ⟨⟨qt, qtag⟩, qx, qy⟩
          dsimp only at htab hx
          subst htab; subst hx
          have hy : py = qy := hp.1.trans hq.1.symm
          have htg : ptag = qtag := hp.2.2.trans hq.2.2.symm
          exact Prod.ext (Prod.ext rfl htg) (Prod.ext rfl hy)
        · intro h; subst h; rfl
      by_cases hpq : p = q
      · rw [if_pos (hiff.mpr hpq), if_pos hpq]; norm_num
      · rw [if_neg (fun h => hpq (hiff.mp h)), if_neg hpq]; norm_num
    · -- Both legal, different tables: every term is 0 and `p ≠ q`!
      have hpq : p ≠ q := fun h => htab (congrArg (fun z => z.1.1) h)
      rw [if_neg hpq]
      apply Finset.sum_eq_zero; intro r _
      by_cases hr : isLegalIdx r
      · by_cases hrt : r.1.1 = p.1.1
        · have hrq : r.1.1 ≠ q.1.1 := fun h => htab (hrt.symm.trans h)
          simp only [dif_pos hr, dif_pos hp, dif_pos hq, if_pos hrt, if_neg hrq, mul_zero]
        · simp only [dif_pos hr, dif_pos hp, if_neg hrt, star_zero, zero_mul]
      · have hrp : r ≠ p := fun h => hr (h ▸ hp)
        simp [hr, hrp]
  · -- `p` legal, `q` illegal: `p ≠ q` and every term is 0!
    have hpq : p ≠ q := fun h => hq (h ▸ hp)
    rw [if_neg hpq]
    apply Finset.sum_eq_zero; intro r _
    by_cases hr : isLegalIdx r
    · simp [hr, hq]
    · have hrp : r ≠ p := fun h => hr (h ▸ hp)
      simp [hr, hrp]
  · -- `p` illegal, `q` legal
    have hpq : p ≠ q := fun h => hp (h ▸ hq)
    rw [if_neg hpq]
    apply Finset.sum_eq_zero; intro r _
    by_cases hr : isLegalIdx r
    · simp [hr, hp]
    · have hrq : r ≠ q := fun h => hr (h ▸ hq)
      simp [hr, hrq]
  · -- Both `p` and `q` illegal: pure identity!
    have hterm : ∀ r : DdraIdx R n,
        star (if hr : isLegalIdx r then if hp' : isLegalIdx p then if r.1.1 = p.1.1 then
          ((ddraCoinBlock t r.1.1 ⟨r.2.1.val, hr.2.1⟩ ⟨p.2.1.val, hp'.2.1⟩ : ℝ) : ℂ) else 0 else 0
          else if r = p then 1 else 0) *
        (if hr : isLegalIdx r then if hq' : isLegalIdx q then if r.1.1 = q.1.1 then
          ((ddraCoinBlock t r.1.1 ⟨r.2.1.val, hr.2.1⟩ ⟨q.2.1.val, hq'.2.1⟩ : ℝ) : ℂ) else 0 else 0
          else if r = q then 1 else 0) =
        if r = p ∧ p = q then 1 else 0 := by
      intro r
      by_cases hr : isLegalIdx r
      · have hrp : r ≠ p := fun h => hp (h ▸ hr)
        simp [hr, hp, hq, hrp]
      · by_cases hrp : r = p
        · subst r; by_cases hpq : p = q
          · subst hpq; simp [hr]
          · simp [hr, hpq]
        · simp [hr, hrp]
    simp_rw [hterm]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq]

/-- Full `T = 8` algorithm unitary sequence `ddraU` (H-independent!). -/
noncomputable def ddraU {R n : Nat} (t : Nat) : Matrix (DdraIdx R n) (DdraIdx R n) ℂ :=
  if t < 7 then
    permMat (wRouteOn true) * coinMat (t + 1) * permMat wFlipTag * permMat (wRouteOn false)
  else
    permMat wFlipTag * permMat (wRouteOn false)

lemma unitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) : (A * B)ᴴ * (A * B) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A B, hA, Matrix.one_mul, hB]

theorem ddraU_unitary {R n : Nat} (hRN : R ≤ 2 ^ n) (t : Nat) :
    (ddraU (R := R) (n := n) t)ᴴ * ddraU t = 1 := by
  unfold ddraU
  have hRf := permMat_unitary (wRouteOn (R := R) (n := n) false) (wRouteOn_invol false)
  have hRt := permMat_unitary (wRouteOn (R := R) (n := n) true) (wRouteOn_invol true)
  have hFl := permMat_unitary (wFlipTag (R := R) (n := n)) wFlipTag_invol
  split_ifs
  · exact unitary_mul (unitary_mul (unitary_mul hRt (coinMat_unitary hRN (t + 1))) hFl) hRf
  · exact unitary_mul hFl hRf

/-- Empty canonical table `emptyTab`. -/
def emptyTab (R n : Nat) : Fin R → Option (Fin n → Bool) := fun _ => none

/-- Initial normalized algorithm state `ddraV0`: uniform superposition over `i : Fin R`
    at `(tab = emptyTab, tag = false, y = zeroBits n)`. -/
noncomputable def ddraV0 {R n : Nat} (_hRN : R ≤ 2 ^ n) : DdraIdx R n → ℂ :=
  fun p =>
    if p.1 = (emptyTab R n, false) ∧ p.2.1.val < R ∧ p.2.2 = zeroBits n then
      ((1 / Real.sqrt (R : ℝ) : ℝ) : ℂ)
    else 0

theorem ddraV0_norm_sq {R n : Nat} (hR : 0 < R) (hRN : R ≤ 2 ^ n) :
    ∑ p : DdraIdx R n, ‖ddraV0 hRN p‖ ^ 2 = 1 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  let mk0 : Fin R → DdraIdx R n := fun i => ((emptyTab R n, false), embedR hRN i, zeroBits n)
  have hmk_inj : Function.Injective mk0 := fun i j h => Fin.ext (congrArg (fun z => z.2.1.val) h)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mk0))]
  · rw [Finset.sum_image (fun i _ j _ h => hmk_inj h)]
    have hpt : ∀ i : Fin R, ‖ddraV0 hRN (mk0 i)‖ ^ 2 = 1 / (R : ℝ) := fun i => by
      have hcond : (mk0 i).1 = (emptyTab R n, false) ∧ (mk0 i).2.1.val < R ∧ (mk0 i).2.2 = zeroBits n :=
        ⟨rfl, i.isLt, rfl⟩
      unfold ddraV0; rw [if_pos hcond]
      rw [Complex.norm_real, Real.norm_eq_abs, _root_.sq_abs, div_pow, one_pow, Real.sq_sqrt (le_of_lt hR_pos)]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hR_pos]
  · intro p _ hnot
    have hzero : ddraV0 hRN p = 0 := by
      unfold ddraV0
      split_ifs with h
      · exfalso; apply hnot
        refine Finset.mem_image.mpr ⟨⟨p.2.1.val, h.2.1⟩, Finset.mem_univ _, ?_⟩
        rcases p with ⟨a, x, y⟩; dsimp only at h
        exact Prod.ext h.1.symm (Prod.ext (Fin.ext rfl) h.2.2.symm)
      · rfl
    rw [hzero, norm_zero, sq, mul_zero]

/-! ### Part 2: Exact Per-`H` Execution & Pointwise 3-Sector Symmetric Embedding on `H ∈ E_1(R)` -/

/-- Exact 1-pair hash predicate on `Fin R ↪ Fin (2^n)` with colliding pair `a < b : Fin R`. -/
def isExactOnePairAt {R n : Nat} (hRN : R ≤ 2 ^ n) (H : Fin (2 ^ n) → (Fin n → Bool)) (a b : Fin R) : Prop :=
  a < b ∧ H (embedR hRN a) = H (embedR hRN b) ∧
  ∀ i j : Fin R, H (embedR hRN i) = H (embedR hRN j) → i = j ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a)

instance {R n : Nat} (hRN : R ≤ 2 ^ n) (a b : Fin R) :
    DecidablePred (fun H : Fin (2 ^ n) → (Fin n → Bool) => isExactOnePairAt hRN H a b) := fun H => by
  unfold isExactOnePairAt; infer_instance

/-- Per-`H` XOR oracle acting on `DdraIdx R n → ℂ`. -/
def fixedHXor {R n : Nat} (H : Fin (2 ^ n) → (Fin n → Bool)) (φ : DdraIdx R n → ℂ) : DdraIdx R n → ℂ :=
  fun p => φ (p.1, p.2.1, fun k => Bool.xor (p.2.2 k) (H p.2.1 k))

/-- Per-`H` execution of `execStdBitstringXorQROM` for `t` queries. -/
noncomputable def execFixedH {R n : Nat} (U : Nat → Matrix (DdraIdx R n) (DdraIdx R n) ℂ)
    (H : Fin (2 ^ n) → (Fin n → Bool)) (v₀ : DdraIdx R n → ℂ) : Nat → (DdraIdx R n → ℂ)
  | 0 => v₀
  | t + 1 => (U t) *ᵥ (fixedHXor H (execFixedH U H v₀ t))

/-- Exact slice identity: global `execStdBitstringXorQROM` equals `(1 / √(M^N)) · execFixedH` on every `H`! -/
lemma execStdBitstringXorQROM_eq_fixedH {R n : Nat}
    (U : Nat → Matrix (DdraIdx R n) (DdraIdx R n) ℂ)
    (v₀ : DdraIdx R n → ℂ) (t : Nat) (p : DdraIdx R n) (H : Fin (2 ^ n) → (Fin n → Bool)) :
    execStdBitstringXorQROM n U (applyAlgUnitary 1 (uniformInitState v₀)) t ⟨p.1, p.2.1, p.2.2, H⟩ =
      ((1 / Real.sqrt (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ) : ℝ) : ℂ) *
        execFixedH U H v₀ t p := by
  induction t generalizing p with
  | zero =>
    simp only [execStdBitstringXorQROM, execFixedH, applyAlgUnitary, uniformInitState, Matrix.one_apply]
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte, one_mul, Complex.ofReal_div, Complex.ofReal_one, Prod.mk.eta]
      have hM_nn : (0 : ℝ) ≤ (Fintype.card (Fin n → Bool) : ℝ) := by positivity
      have hcard_fun : (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ) =
          (Fintype.card (Fin n → Bool) : ℝ) ^ (2 ^ n) := by
        rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      have hprod : (∏ _k : Fin (2 ^ n), (1 : ℝ) / Real.sqrt (Fintype.card (Fin n → Bool) : ℝ)) =
          1 / Real.sqrt (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, inv_pow, one_div]
        congr 1
        have hsq : (Real.sqrt (Fintype.card (Fin n → Bool) : ℝ) ^ (2 ^ n)) ^ 2 =
            (Real.sqrt (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ)) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hM_nn, Real.sq_sqrt (by positivity), hcard_fun]
        exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
      rw [hprod, Complex.ofReal_div, Complex.ofReal_one]; ring
    · intro q _ hqp; simp [Ne.symm hqp]
    · intro h; exact absurd (Finset.mem_univ p) h
  | succ t ih =>
    simp only [execStdBitstringXorQROM, execFixedH, applyAlgUnitary, stdBitstringXorOracle,
      Matrix.mulVec, dotProduct, fixedHXor, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _
    rw [ih (q.1, q.2.1, fun k => Bool.xor (q.2.2 k) (H q.2.1 k))]
    ring

/-- Table consistency with `H`: every occupied entry `tab i = some v` satisfies `v = H (embedR i)`. -/
def tabConsistent {R n : Nat} (hRN : R ≤ 2 ^ n) (H : Fin (2 ^ n) → (Fin n → Bool))
    (tab : Fin R → Option (Fin n → Bool)) : Prop :=
  ∀ i : Fin R, ∀ v, tab i = some v → v = H (embedR hRN i)

instance {R n : Nat} (hRN : R ≤ 2 ^ n) (H : Fin (2 ^ n) → (Fin n → Bool)) :
    DecidablePred (tabConsistent hRN H) := fun tab => by unfold tabConsistent; infer_instance

/-- Support size `tabCard tab = |{i : Fin R | (tab i).isSome}|`. -/
def tabCard {R n : Nat} (tab : Fin R → Option (Fin n → Bool)) : Nat :=
  (Finset.univ.filter (fun i : Fin R => (tab i).isSome)).card

/-- Number of `{a, b}` elements inside `tab` (`0, 1, or 2`). -/
def tabK {R n : Nat} (a b : Fin R) (tab : Fin R → Option (Fin n → Bool)) : Nat :=
  (if (tab a).isSome then 1 else 0) + (if (tab b).isSome then 1 else 0)

private lemma tabK_eq_0_iff {R n : Nat} {a b : Fin R} {tab : Fin R → Option (Fin n → Bool)} :
    tabK a b tab = 0 ↔ (tab a).isSome = false ∧ (tab b).isSome = false := by
  unfold tabK; cases (tab a).isSome <;> cases (tab b).isSome <;> simp

private lemma tabK_eq_1_iff {R n : Nat} {a b : Fin R} {tab : Fin R → Option (Fin n → Bool)} :
    tabK a b tab = 1 ↔ ((tab a).isSome = true ∧ (tab b).isSome = false) ∨
      ((tab a).isSome = false ∧ (tab b).isSome = true) := by
  unfold tabK; cases (tab a).isSome <;> cases (tab b).isSome <;> simp

private lemma tabK_eq_2_iff {R n : Nat} {a b : Fin R} {tab : Fin R → Option (Fin n → Bool)} :
    tabK a b tab = 2 ↔ (tab a).isSome = true ∧ (tab b).isSome = true := by
  unfold tabK; cases (tab a).isSome <;> cases (tab b).isSome <;> simp

/-- Exact pointwise symmetric embedding `symVec hRN H a b x : DdraIdx R n → ℂ`
    mapping a rescaled 3-sector state `x : SymState` into the literal bitstring XOR-QROM Hilbert space!
    Every single amplitude is explicitly normalized by the exact binomial orbit size! -/
noncomputable def symVec {R n : Nat} (hRN : R ≤ 2 ^ n)
    (H : Fin (2 ^ n) → (Fin n → Bool)) (a b : Fin R) (x : SymState) : DdraIdx R n → ℂ :=
  fun p =>
    if hleg : isLegalIdx p then
      let tab := p.1.1
      let i : Fin R := ⟨p.2.1.val, hleg.2.1⟩
      let r := tabCard tab
      if hr : tabConsistent hRN H tab ∧ r < 9 then
        let rf : Fin 9 := ⟨r, hr.2⟩
        let k := tabK a b tab
        let val : ℝ :=
          if k = 0 then
            if (tab i).isNone then
              if i = a ∨ i = b then
                (x.s0 rf 1 / Real.sqrt (R : ℝ)) / Real.sqrt (((R - 2).choose r * 2 : Nat) : ℝ)
              else
                x.s0 rf 0 / Real.sqrt (((R - 2).choose r * (R - 2 - r) : Nat) : ℝ)
            else
              x.s0 rf 2 / Real.sqrt (((R - 2).choose r * r : Nat) : ℝ)
          else if k = 1 then
            if (tab i).isNone then
              if i = a ∨ i = b then
                (x.s1 rf 1 / (R : ℝ)) / Real.sqrt ((2 * (R - 2).choose (r - 1) : Nat) : ℝ)
              else
                (x.s1 rf 0 / Real.sqrt (R : ℝ)) / Real.sqrt ((2 * (R - 2).choose (r - 1) * (R - 1 - r) : Nat) : ℝ)
            else
              if i = a ∨ i = b then
                (x.s1 rf 3 / Real.sqrt (R : ℝ)) / Real.sqrt ((2 * (R - 2).choose (r - 1) : Nat) : ℝ)
              else
                (x.s1 rf 2 / Real.sqrt (R : ℝ)) / Real.sqrt ((2 * (R - 2).choose (r - 1) * (r - 1) : Nat) : ℝ)
          else
            if (tab i).isNone then
              (x.s2 rf 0 / (R : ℝ)) / Real.sqrt (((R - 2).choose (r - 2) * (R - r) : Nat) : ℝ)
            else
              if i = a ∨ i = b then
                (x.s2 rf 2 / (R : ℝ)) / Real.sqrt (((R - 2).choose (r - 2) * 2 : Nat) : ℝ)
              else
                (x.s2 rf 1 / (R : ℝ)) / Real.sqrt (((R - 2).choose (r - 2) * (r - 2) : Nat) : ℝ)
        (val : ℂ)
      else 0
    else 0

/-- Exact `t = 0` initial state match: `symVec hRN H a b (initExact R) = ddraV0 hRN`! -/
lemma symVec_initExact_eq_ddraV0 {R n : Nat} (hR : 12 ≤ R) (hRN : R ≤ 2 ^ n)
    (H : Fin (2 ^ n) → (Fin n → Bool)) {a b : Fin R} (_hab : isExactOnePairAt hRN H a b) :
    symVec hRN H a b (initExact (R : ℝ)) = ddraV0 hRN := by
  funext p
  rcases p with ⟨⟨tab, tag⟩, x, y⟩
  unfold symVec ddraV0
  by_cases hleg : isLegalIdx ((tab, tag), x, y)
  · rw [dif_pos hleg]; dsimp only
    set i : Fin R := ⟨x.val, hleg.2.1⟩
    have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
    have hRm2_pos : (0 : ℝ) < ((R - 2 : Nat) : ℝ) := by
      have : 0 < R - 2 := by omega
      exact_mod_cast this
    by_cases htab0 : tab = emptyTab R n
    · subst htab0
      have hcons : tabConsistent hRN H (emptyTab R n) := fun _ _ h => by simp [emptyTab] at h
      have hcard0 : tabCard (emptyTab R n) = 0 := by simp [tabCard, emptyTab]
      have hk0 : tabK a b (emptyTab R n) = 0 := by simp [tabK, emptyTab]
      have htag : tag = false := by simpa [emptyTab] using hleg.2.2
      have hcond0 : (emptyTab R n, tag) = (emptyTab R n, false) ∧ x.val < R ∧ y = zeroBits n :=
        ⟨Prod.ext rfl htag, hleg.2.1, hleg.1⟩
      rw [dif_pos ⟨hcons, by omega⟩, if_pos hcond0]
      simp only [hcard0, hk0, ↓reduceIte, emptyTab, Option.isNone_none, Nat.choose_zero_right, one_mul,
        Nat.sub_zero, initExact, Fin.val_zero, Fin.val_one, Nat.one_ne_zero]
      congr 1
      by_cases hi : i = a ∨ i = b
      · rw [if_pos hi]
        have h2c : ((2 : Nat) : ℝ) = 2 := by norm_num
        rw [h2c]
        have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        field_simp [hs2]; ring
      · rw [if_neg hi]
        have hRm2_cast : ((R - 2 : Nat) : ℝ) = (R : ℝ) - 2 := Nat.cast_sub (by omega)
        rw [hRm2_cast, Real.sqrt_div (by linarith : (0 : ℝ) ≤ (R : ℝ) - 2)]
        have hsRm2 : Real.sqrt ((R : ℝ) - 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
        field_simp [hsRm2]; ring
    · have hcard_pos : 0 < tabCard tab := by
        have hex : ∃ j : Fin R, tab j ≠ none := by
          by_contra h; push_neg at h; exact htab0 (funext h)
        rcases hex with ⟨j, hj⟩
        have hsome : (tab j).isSome = true := Option.isSome_iff_ne_none.mpr hj
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsome⟩⟩
      rw [if_neg (fun h => htab0 (congrArg Prod.fst h.1))]
      by_cases hr : tabConsistent hRN H tab ∧ tabCard tab < 9
      · rw [dif_pos hr]
        have hr_ne : (⟨tabCard tab, hr.2⟩ : Fin 9).val ≠ 0 := by dsimp only; omega
        simp only [initExact, hr_ne, ↓reduceIte]
        split_ifs <;> simp
      · rw [dif_neg hr]
  · rw [dif_neg hleg]
    rw [if_neg]
    intro h
    apply hleg
    exact ⟨h.2.2, h.2.1, by rw [congrArg Prod.snd h.1, congrArg Prod.fst h.1]; simp [emptyTab]⟩

/-- Toggle helper: exact action of `wFlipTag ∘ wRouteOn false ∘ fixedHXor H ∘ wRouteOn true`
    on a legal consistent state flips `tab i` between `none` and `some (H (embedR i))`! -/
lemma toggle_fixedH_legal {R n : Nat} (hRN : R ≤ 2 ^ n)
    (H : Fin (2 ^ n) → (Fin n → Bool)) (φ : DdraIdx R n → ℂ)
    (hsupp : ∀ p, φ p ≠ 0 → isLegalIdx p ∧ tabConsistent hRN H p.1.1)
    (p : DdraIdx R n) :
    (permMat wFlipTag *ᵥ (permMat (wRouteOn false) *ᵥ (fixedHXor H (permMat (wRouteOn true) *ᵥ φ)))) p =
      if hp : isLegalIdx p ∧ tabConsistent hRN H p.1.1 then
        let i : Fin R := ⟨p.2.1.val, hp.1.2.1⟩
        let tab' := Function.update p.1.1 i (if (p.1.1 i).isNone then some (H (embedR hRN i)) else none)
        φ ((tab', !p.1.2), p.2.1, zeroBits n)
      else 0 := by
  rw [permMat_mulVec, permMat_mulVec]
  dsimp only [fixedHXor]
  rw [permMat_mulVec]
  rcases p with ⟨⟨tab, tag⟩, x, y⟩
  -- Compute the preimage point `q := wRouteOn true (xor_H (wRouteOn false (wFlipTag ((tab, tag), x, y))))`!
  by_cases hp : isLegalIdx ((tab, tag), x, y) ∧ tabConsistent hRN H tab
  · rw [dif_pos hp]
    rcases hp with ⟨⟨hy, hx, htag⟩, hcons⟩
    dsimp only at hy hx htag
    subst hy
    set i : Fin R := ⟨x.val, hx⟩
    have hx_eq : embedR hRN i = x := Fin.ext rfl
    cases hti : tab ⟨x.val, hx⟩ with
    | none =>
      have htagf : tag = false := by simpa [i, hti] using htag
      subst htagf
      have hxor0 : (fun k => Bool.xor (zeroBits n k) (H x k)) = H x := by
        funext k; simp [zeroBits]
      simp only [wFlipTag, wRouteOn, Bool.not_false, Bool.true_eq_false, false_and, ↓reduceDIte,
        hx, and_self, hti, hxor0, Option.isNone_none, ↓reduceIte, hx_eq, i]
    | some v =>
      have htagt : tag = true := by simpa [i, hti] using htag
      subst htagt
      have hv : v = H x := by rw [← hx_eq]; exact hcons i v hti
      subst hv
      have hxorv : (fun k => Bool.xor (H x k) (H x k)) = zeroBits n := by
        funext k; simp [zeroBits]
      simp only [wFlipTag, wRouteOn, Bool.not_true, Bool.false_eq_true, false_and, ↓reduceDIte,
        hx, and_self, hti, ↓reduceIte, hxorv, Option.isNone_some, i]
  · rw [dif_neg hp]
    by_contra hne
    have hq := hsupp _ hne
    apply hp
    rcases hq with ⟨⟨hqy, hqx, hqtag⟩, hqcons⟩
    set p1 := wFlipTag ((tab, tag), x, y)
    set p2 := wRouteOn false p1
    set p3 : DdraIdx R n := (p2.1, p2.2.1, fun k => Bool.xor (p2.2.2 k) (H p2.2.1 k))
    set q := wRouteOn true p3
    have hx_q : q.2.1 = x := by
      have h2 : p2.2.1 = x := wRouteOn_x false p1
      have h3 : p3.2.1 = x := h2
      exact (wRouteOn_x true p3).trans h3
    have hx_lt : x.val < R := hx_q ▸ hqx
    set i : Fin R := ⟨x.val, hx_lt⟩
    have hxi : embedR hRN i = x := Fin.ext rfl
    have hp3_eq : p3 = wRouteOn true q := (wRouteOn_invol true p3).symm
    have hp2_eq : p2 = (p3.1, p3.2.1, fun k => Bool.xor (p3.2.2 k) (H p3.2.1 k)) := by
      rcases p2 with ⟨a2, x2, y2⟩; simp only [p3]
      refine Prod.ext rfl (Prod.ext rfl ?_); funext k; simp
    have hp1_eq : p1 = wRouteOn false p2 := (wRouteOn_invol false p1).symm
    have hp_eq : ((tab, tag), x, y) = wFlipTag p1 := (wFlipTag_invol _).symm
    cases hqi : q.1.1 i with
    | none =>
      have hqtagf : q.1.2 = false := by
        have this := hqtag
        have hiq : (⟨q.2.1.val, hqx⟩ : Fin R) = i := Fin.ext (congrArg (Fin.val : Fin (2 ^ n) → Nat) hx_q)
        rw [hiq, hqi] at this; exact this
      have hp3_val : p3 = ((q.1.1, false), x, zeroBits n) := by
        rw [hp3_eq]; unfold wRouteOn; simp only [hqtagf, Bool.false_eq_true, false_and, ↓reduceDIte]
        exact Prod.ext (Prod.ext rfl hqtagf) (Prod.ext hx_q hqy)
      have hp2_val : p2 = ((q.1.1, false), x, H x) := by
        rw [hp2_eq, hp3_val]; refine Prod.ext rfl (Prod.ext rfl ?_); funext k; simp [zeroBits]
      have hp1_val : p1 = ((Function.update q.1.1 i (some (H x)), false), x, zeroBits n) := by
        rw [hp1_eq, hp2_val]; unfold wRouteOn; dsimp only
        rw [dif_pos ⟨rfl, hx_lt⟩]; dsimp only
        have hqi' : q.1.1 ⟨x.val, hx_lt⟩ = none := hqi
        rw [hqi']
      have hp_val : ((tab, tag), x, y) = ((Function.update q.1.1 i (some (H x)), true), x, zeroBits n) := by
        rw [hp_eq, hp1_val]; simp [wFlipTag]
      have htab_eq : tab = Function.update q.1.1 i (some (H x)) := congrArg (fun z => z.1.1) hp_val
      have htag_eq : tag = true := congrArg (fun z => z.1.2) hp_val
      have hy_eq : y = zeroBits n := congrArg (fun z => z.2.2) hp_val
      refine ⟨⟨hy_eq, hx_lt, ?_⟩, ?_⟩
      · rw [htab_eq, htag_eq]; simp [i]
      · intro j v hj; rw [htab_eq] at hj
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; rw [hxi, hj]
        · simp only [Function.update_of_ne hji] at hj; exact hqcons j v hj
    | some v =>
      have hqtagt : q.1.2 = true := by
        have this := hqtag
        have hiq : (⟨q.2.1.val, hqx⟩ : Fin R) = i := Fin.ext (congrArg (Fin.val : Fin (2 ^ n) → Nat) hx_q)
        rw [hiq, hqi] at this; exact this
      have hv_eq : v = H x := by rw [← hxi]; exact hqcons i v hqi
      subst hv_eq
      have hp3_val : p3 = ((Function.update q.1.1 i none, true), x, H x) := by
        rw [hp3_eq]; unfold wRouteOn
        have hcond : q.1.2 = true ∧ q.2.1.val < R := ⟨hqtagt, hqx⟩
        rw [dif_pos hcond]; dsimp only
        have hiq : (⟨q.2.1.val, hcond.2⟩ : Fin R) = i := Fin.ext (congrArg (Fin.val : Fin (2 ^ n) → Nat) hx_q)
        rw [hiq, hqi]; dsimp only; rw [if_pos hqy, hqtagt, hx_q]
      have hp2_val : p2 = ((Function.update q.1.1 i none, true), x, zeroBits n) := by
        rw [hp2_eq, hp3_val]; refine Prod.ext rfl (Prod.ext rfl ?_); funext k; simp [zeroBits]
      have hp1_val : p1 = ((Function.update q.1.1 i none, true), x, zeroBits n) := by
        rw [hp1_eq, hp2_val]; unfold wRouteOn; simp
      have hp_val : ((tab, tag), x, y) = ((Function.update q.1.1 i none, false), x, zeroBits n) := by
        rw [hp_eq, hp1_val]; simp [wFlipTag]
      have htab_eq : tab = Function.update q.1.1 i none := congrArg (fun z => z.1.1) hp_val
      have htag_eq : tag = false := congrArg (fun z => z.1.2) hp_val
      have hy_eq : y = zeroBits n := congrArg (fun z => z.2.2) hp_val
      refine ⟨⟨hy_eq, hx_lt, ?_⟩, ?_⟩
      · rw [htab_eq, htag_eq]; simp [i]
      · intro j v hj; rw [htab_eq] at hj
        by_cases hji : j = i
        · subst hji; simp at hj
        · simp only [Function.update_of_ne hji] at hj; exact hqcons j v hj

-- Binomial orbit-size equality: `n.choose k * (n - k) = n.choose (k + 1) * (k + 1)`!
private lemma choose_mul_sub_eq (m k : Nat) :
    m.choose k * (m - k) = m.choose (k + 1) * (k + 1) := by
  by_cases h : k < m
  · have h1 := Nat.choose_succ_right_eq m k
    -- `Nat.choose m (k + 1) * (k + 1) = Nat.choose m k * (m - k)`
    exact h1.symm
  · have h1 : m - k = 0 := by omega
    have h2 : m.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h1, h2]; ring

private lemma toggle_symVec_fresh {R n : Nat} (hR : 12 ≤ R) (hRN : R ≤ 2 ^ n)
    (H : Fin (2 ^ n) → (Fin n → Bool)) {a b : Fin R} (hab : isExactOnePairAt hRN H a b)
    (x : SymState) (p : DdraIdx R n) (hp : isLegalIdx p ∧ tabConsistent hRN H p.1.1)
    (hr9 : tabCard p.1.1 < 9)
    (hnone : (p.1.1 ⟨p.2.1.val, hp.1.2.1⟩).isNone = true)
    (hleg' : isLegalIdx ((Function.update p.1.1 ⟨p.2.1.val, hp.1.2.1⟩ (some (H (embedR hRN ⟨p.2.1.val, hp.1.2.1⟩))), !p.1.2), p.2.1, zeroBits n))
    (hcons' : tabConsistent hRN H (Function.update p.1.1 ⟨p.2.1.val, hp.1.2.1⟩ (some (H (embedR hRN ⟨p.2.1.val, hp.1.2.1⟩)))))
    (hcard' : tabCard (Function.update p.1.1 ⟨p.2.1.val, hp.1.2.1⟩ (some (H (embedR hRN ⟨p.2.1.val, hp.1.2.1⟩)))) = tabCard p.1.1 + 1)
    (hk_upd : tabK a b (Function.update p.1.1 ⟨p.2.1.val, hp.1.2.1⟩ (some (H (embedR hRN ⟨p.2.1.val, hp.1.2.1⟩)))) =
      if ⟨p.2.1.val, hp.1.2.1⟩ = a ∨ ⟨p.2.1.val, hp.1.2.1⟩ = b then tabK a b p.1.1 + 1 else tabK a b p.1.1)
    (hk_le_r : tabK a b p.1.1 ≤ tabCard p.1.1) :
    symVec hRN H a b x ((Function.update p.1.1 ⟨p.2.1.val, hp.1.2.1⟩ (some (H (embedR hRN ⟨p.2.1.val, hp.1.2.1⟩))), !p.1.2), p.2.1, zeroBits n) =
      symVec hRN H a b (toggleSym x) p := by
  set tab := p.1.1
  set i : Fin R := ⟨p.2.1.val, hp.1.2.1⟩
  set tab' := Function.update tab i (some (H (embedR hRN i)))
  set r := tabCard tab
  have hr_eq : tabCard tab = r := rfl
  have hp11 : p.1.1 = tab := rfl
  have hpi : (⟨p.2.1.val, hp.1.2.1⟩ : Fin R) = i := rfl
  have hnone_t : (tab i).isNone = true := hnone
  have hnone' : (tab' i).isNone = false := by simp [tab']
  have hk_le2 : tabK a b tab ≤ 2 := by unfold tabK; split_ifs <;> omega
  by_cases hr8 : r + 1 < 9
  · conv_lhs => unfold symVec; rw [dif_pos hleg', dif_pos ⟨hcons', by dsimp only; omega⟩]
    conv_rhs => unfold symVec; rw [dif_pos hp.1, dif_pos ⟨hp.2, hr9⟩]
    dsimp only; congr 1
    simp only [hp11, hpi]
    have hk_cases : tabK a b tab = 0 ∨ tabK a b tab = 1 ∨ tabK a b tab = 2 := by omega
    rcases hk_cases with hk0 | hk1 | hk2
    · by_cases hiab : i = a ∨ i = b
      · have hk' : tabK a b tab' = 1 := by rw [hk_upd, if_pos hiab, hk0]
        simp only [hk0, hk', hnone_t, hnone', hiab, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, toggleSym, hr8,
          hcard', hr_eq, Nat.add_sub_cancel, show (1 : Nat) ≠ 0 by norm_num, mul_comm 2]
      · have hk' : tabK a b tab' = 0 := by rw [hk_upd, if_neg hiab, hk0]
        simp only [hk0, hk', hnone_t, hnone', hiab, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, toggleSym, hr8, hcard', hr_eq]
        rw [choose_mul_sub_eq (R - 2) r]
    · have hr1 : 1 ≤ r := by omega
      by_cases hiab : i = a ∨ i = b
      · have hk' : tabK a b tab' = 2 := by rw [hk_upd, if_pos hiab, hk1]
        simp only [hk1, hk', hnone_t, hnone', hiab, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, toggleSym, hr8, hr1,
          and_self, hcard', hr_eq, show (1 : Nat) ≠ 0 by norm_num, show (2 : Nat) ≠ 0 by norm_num,
          show (2 : Nat) ≠ 1 by norm_num, show r + 1 - 2 = r - 1 by omega, mul_comm 2]
      · have hk' : tabK a b tab' = 1 := by rw [hk_upd, if_neg hiab, hk1]
        simp only [hk1, hk', hnone_t, hnone', hiab, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, toggleSym, hr8, hr1,
          and_self, hcard', hr_eq, show (1 : Nat) ≠ 0 by norm_num, Nat.add_sub_cancel]
        have hbin : 2 * (R - 2).choose (r - 1) * (R - 1 - r) = 2 * (R - 2).choose r * r := by
          have h1 := choose_mul_sub_eq (R - 2) (r - 1)
          have hs1 : r - 1 + 1 = r := by omega
          have hs2 : R - 2 - (r - 1) = R - 1 - r := by omega
          rw [hs1, hs2] at h1
          calc 2 * (R - 2).choose (r - 1) * (R - 1 - r)
              = 2 * ((R - 2).choose (r - 1) * (R - 1 - r)) := by ring
            _ = 2 * ((R - 2).choose r * r) := by rw [h1]
            _ = 2 * (R - 2).choose r * r := by ring
        rw [hbin]
    · have hr2 : 2 ≤ r := by omega
      have hnot_ab : ¬ (i = a ∨ i = b) := by
        intro h; have hab_s := tabK_eq_2_iff.mp hk2
        rcases h with rfl | rfl
        · cases h1 : tab i <;> simp_all
        · cases h1 : tab i <;> simp_all
      have hk' : tabK a b tab' = 2 := by rw [hk_upd, if_neg hnot_ab, hk2]
      simp only [hk2, hk', hnone_t, hnone', hnot_ab, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, toggleSym, hr8, hr2,
        and_self, hcard', hr_eq, show (2 : Nat) ≠ 0 by norm_num, show (2 : Nat) ≠ 1 by norm_num,
        show r + 1 - 2 = r - 1 by omega]
      have hbin : (R - 2).choose (r - 2) * (R - r) = (R - 2).choose (r - 1) * (r - 1) := by
        have h1 := choose_mul_sub_eq (R - 2) (r - 2)
        have hs1 : r - 2 + 1 = r - 1 := by omega
        have hs2 : R - 2 - (r - 2) = R - r := by omega
        rwa [hs1, hs2] at h1
      rw [hbin]
  · conv_lhs => unfold symVec; rw [dif_pos hleg', dif_neg (fun h => hr8 (by dsimp only at h; omega))]
    conv_rhs => unfold symVec; rw [dif_pos hp.1, dif_pos ⟨hp.2, hr9⟩]
    dsimp only
    simp only [hp11, hpi, hnone_t, ↓reduceIte, toggleSym, hr_eq, hr8, false_and, ↓reduceDIte]
    split_ifs <;> simp

private lemma toggle_symVec_occ {R n : Nat} (hR : 12 ≤ R) (hRN : R ≤ 2 ^ n)
    (H : Fin (2 ^ n) → (Fin n → Bool)) {a b : Fin R} (hab : isExactOnePairAt hRN H a b)
    (x : SymState) (p : DdraIdx R n) (hp : isLegalIdx p ∧ tabConsistent hRN H p.1.1)
    (hr9 : tabCard p.1.1 < 9)
    (hnone : (p.1.1 ⟨p.2.1.val, hp.1.2.1⟩).isNone = false)
    (hleg' : isLegalIdx ((Function.update p.1.1 ⟨p.2.1.val, hp.1.2.1⟩ none, !p.1.2), p.2.1, zeroBits n))
    (hcons' : tabConsistent hRN H (Function.update p.1.1 ⟨p.2.1.val, hp.1.2.1⟩ none))
    (hcard' : tabCard (Function.update p.1.1 ⟨p.2.1.val, hp.1.2.1⟩ none) = tabCard p.1.1 - 1)
    (hk_upd : tabK a b (Function.update p.1.1 ⟨p.2.1.val, hp.1.2.1⟩ none) =
      if ⟨p.2.1.val, hp.1.2.1⟩ = a ∨ ⟨p.2.1.val, hp.1.2.1⟩ = b then tabK a b p.1.1 - 1 else tabK a b p.1.1)
    (hk_le_r : tabK a b p.1.1 ≤ tabCard p.1.1) :
    symVec hRN H a b x ((Function.update p.1.1 ⟨p.2.1.val, hp.1.2.1⟩ none, !p.1.2), p.2.1, zeroBits n) =
      symVec hRN H a b (toggleSym x) p := by
  set tab := p.1.1
  set i : Fin R := ⟨p.2.1.val, hp.1.2.1⟩
  set tab' := Function.update tab i none
  set r := tabCard tab
  have hr_eq : tabCard tab = r := rfl
  have hp11 : p.1.1 = tab := rfl
  have hpi : (⟨p.2.1.val, hp.1.2.1⟩ : Fin R) = i := rfl
  have hnone_f : (tab i).isNone = false := hnone
  have hab_ne : a ≠ b := ne_of_lt hab.1
  have hsome : (tab i).isSome = true := by cases h : tab i <;> simp_all
  have hr1 : 1 ≤ r := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsome⟩⟩
  have hnone' : (tab' i).isNone = true := by simp [tab']
  have hk_le2 : tabK a b tab ≤ 2 := by unfold tabK; split_ifs <;> omega
  conv_lhs => unfold symVec; rw [dif_pos hleg', dif_pos ⟨hcons', by dsimp only; omega⟩]
  conv_rhs => unfold symVec; rw [dif_pos hp.1, dif_pos ⟨hp.2, hr9⟩]
  dsimp only; congr 1
  simp only [hp11, hpi]
  have hk_cases : tabK a b tab = 0 ∨ tabK a b tab = 1 ∨ tabK a b tab = 2 := by omega
  rcases hk_cases with hk0 | hk1 | hk2
  · have hnot_ab : ¬ (i = a ∨ i = b) := by
      intro h; have hab_s := tabK_eq_0_iff.mp hk0
      rcases h with rfl | rfl <;> simp_all
    have hk' : tabK a b tab' = 0 := by rw [hk_upd, if_neg hnot_ab, hk0]
    simp only [hk0, hk', hnone_f, hnone', hnot_ab, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, toggleSym,
      show 0 < r by omega, hcard', hr_eq]
    have hbin : (R - 2).choose (r - 1) * (R - 2 - (r - 1)) = (R - 2).choose r * r := by
      have h1 := choose_mul_sub_eq (R - 2) (r - 1)
      have hs1 : r - 1 + 1 = r := by omega
      rwa [hs1] at h1
    rw [hbin]
  · by_cases hiab : i = a ∨ i = b
    · have hk' : tabK a b tab' = 0 := by rw [hk_upd, if_pos hiab, hk1]
      simp only [hk1, hk', hnone_f, hnone', hiab, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, toggleSym, hr1,
        hcard', hr_eq, show (1 : Nat) ≠ 0 by norm_num, mul_comm 2]
    · have hr2 : 2 ≤ r := by
        have hmem_ab : ∃ j, (j = a ∨ j = b) ∧ (tab j).isSome = true := by
          rcases tabK_eq_1_iff.mp hk1 with ⟨ha', _⟩ | ⟨_, hb'⟩
          · exact ⟨a, Or.inl rfl, ha'⟩
          · exact ⟨b, Or.inr rfl, hb'⟩
        rcases hmem_ab with ⟨j, hjab, hjs⟩
        have hji : i ≠ j := fun h => hiab (h ▸ hjab)
        have hsub : ({i, j} : Finset (Fin R)) ⊆ Finset.univ.filter (fun z : Fin R => (tab z).isSome) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [hsome, hjs]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_not_mem (by simp [hji]), Finset.card_singleton] at hle
        exact hle
      have hk' : tabK a b tab' = 1 := by rw [hk_upd, if_neg hiab, hk1]
      simp only [hk1, hk', hnone_f, hnone', hiab, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, toggleSym, hr2,
        hcard', hr_eq, show (1 : Nat) ≠ 0 by norm_num, show r - 1 - 1 = r - 2 by omega]
      have hbin : 2 * (R - 2).choose (r - 2) * (R - 1 - (r - 1)) = 2 * (R - 2).choose (r - 1) * (r - 1) := by
        have h1 := choose_mul_sub_eq (R - 2) (r - 2)
        have hs1 : r - 2 + 1 = r - 1 := by omega
        have hs2 : R - 2 - (r - 2) = R - 1 - (r - 1) := by omega
        rw [hs1, hs2] at h1
        calc 2 * (R - 2).choose (r - 2) * (R - 1 - (r - 1))
            = 2 * ((R - 2).choose (r - 2) * (R - 1 - (r - 1))) := by ring
          _ = 2 * ((R - 2).choose (r - 1) * (r - 1)) := by rw [h1]
          _ = 2 * (R - 2).choose (r - 1) * (r - 1) := by ring
      rw [hbin]
  · have hr2 : 2 ≤ r := by omega
    by_cases hiab : i = a ∨ i = b
    · have hk' : tabK a b tab' = 1 := by rw [hk_upd, if_pos hiab, hk2]
      simp only [hk2, hk', hnone_f, hnone', hiab, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, toggleSym, hr2,
        hcard', hr_eq, show (1 : Nat) ≠ 0 by norm_num, show (2 : Nat) ≠ 0 by norm_num,
        show (2 : Nat) ≠ 1 by norm_num, show r - 1 - 1 = r - 2 by omega, mul_comm 2]
    · have hr3 : 3 ≤ r := by
        have hab_s := tabK_eq_2_iff.mp hk2
        have hsub : ({i, a, b} : Finset (Fin R)) ⊆ Finset.univ.filter (fun z : Fin R => (tab z).isSome) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> simp [hsome, hab_s.1, hab_s.2]
        have hle := Finset.card_le_card hsub
        have hia : i ≠ a := fun h => hiab (Or.inl h)
        have hib : i ≠ b := fun h => hiab (Or.inr h)
        rw [Finset.card_insert_of_not_mem (by simp [hia, hib]),
            Finset.card_insert_of_not_mem (by simp [hab_ne]), Finset.card_singleton] at hle
        exact hle
      have hk' : tabK a b tab' = 2 := by rw [hk_upd, if_neg hiab, hk2]
      simp only [hk2, hk', hnone_f, hnone', hiab, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, toggleSym, hr3,
        hcard', hr_eq, show (2 : Nat) ≠ 0 by norm_num, show (2 : Nat) ≠ 1 by norm_num,
        show r - 1 - 2 = r - 3 by omega]
      have hbin : (R - 2).choose (r - 3) * (R - (r - 1)) = (R - 2).choose (r - 2) * (r - 2) := by
        have h1 := choose_mul_sub_eq (R - 2) (r - 3)
        have hs1 : r - 3 + 1 = r - 2 := by omega
        have hs2 : R - 2 - (r - 3) = R - (r - 1) := by omega
        rwa [hs1, hs2] at h1
      rw [hbin]

/-- **Exact Toggle Equivalence:**
    For EVERY `H` satisfying `isExactOnePairAt hRN H a b` and EVERY `x : SymState` with support on `r ≤ 7`
    (so `tabCard < 8`), the literal XOR toggle maps `symVec x` IDENTICALLY to `symVec (toggleSym x)`! -/
lemma toggle_symVec_eq {R n : Nat} (hR : 12 ≤ R) (hRN : R ≤ 2 ^ n)
    (H : Fin (2 ^ n) → (Fin n → Bool)) {a b : Fin R} (hab : isExactOnePairAt hRN H a b)
    (x : SymState) (hx8 : (∀ p : Fin 3, x.s0 8 p = 0 ∧ x.s2 8 p = 0) ∧ ∀ p : Fin 4, x.s1 8 p = 0) :
    permMat wFlipTag *ᵥ (permMat (wRouteOn false) *ᵥ (fixedHXor H (permMat (wRouteOn true) *ᵥ symVec hRN H a b x))) =
      symVec hRN H a b (toggleSym x) := by
  funext p
  rw [toggle_fixedH_legal hRN H (symVec hRN H a b x)]
  · by_cases hp : isLegalIdx p ∧ tabConsistent hRN H p.1.1
    · rw [dif_pos hp]; dsimp only
      set tab := p.1.1
      set i : Fin R := ⟨p.2.1.val, hp.1.2.1⟩
      set tab' := Function.update tab i (if (tab i).isNone then some (H (embedR hRN i)) else none)
      have hleg' : isLegalIdx ((tab', !p.1.2), p.2.1, zeroBits n) := by
        refine ⟨rfl, hp.1.2.1, ?_⟩
        change (!p.1.2) = (tab' i).isSome
        have htag := hp.1.2.2
        change p.1.2 = (tab i).isSome at htag
        simp only [tab', Function.update_self]
        cases h : tab i <;> simp [htag, h]
      have hcons' : tabConsistent hRN H tab' := by
        intro j v hj; simp only [tab'] at hj
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self] at hj
          by_cases hnone : (tab i).isNone = true
          · rw [if_pos hnone] at hj; exact (Option.some.inj hj).symm
          · rw [if_neg hnone] at hj; cases hj
        · simp only [Function.update_of_ne hji] at hj; exact hp.2 j v hj
      have hab_ne : a ≠ b := ne_of_lt hab.1
      set r := tabCard tab
      have hcard_upd : tabCard tab' = if (tab i).isNone then r + 1 else r - 1 := by
        unfold tabCard r
        by_cases hn : (tab i).isNone = true
        · rw [if_pos hn]
          have hf_eq : Finset.univ.filter (fun j : Fin R => (tab' j).isSome) =
              insert i (Finset.univ.filter (fun j : Fin R => (tab j).isSome)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, tab']
            by_cases hji : j = i
            · subst hji; simp [hn]
            · simp [Function.update_of_ne hji, hji]
          have hnot : i ∉ Finset.univ.filter (fun j : Fin R => (tab j).isSome) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases h : tab i <;> simp_all
          rw [hf_eq, Finset.card_insert_of_not_mem hnot]; rfl
        · rw [if_neg hn]
          have hsome : (tab i).isSome = true := by cases h : tab i <;> simp_all
          have hf_eq : Finset.univ.filter (fun j : Fin R => (tab' j).isSome) =
              (Finset.univ.filter (fun j : Fin R => (tab j).isSome)).erase i := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, tab']
            by_cases hji : j = i
            · subst hji; simp [hn]
            · simp [Function.update_of_ne hji, hji]
          have hmem : i ∈ Finset.univ.filter (fun j : Fin R => (tab j).isSome) := by simp [hsome]
          rw [hf_eq, Finset.card_erase_of_mem hmem]; rfl
      have hk_upd : tabK a b tab' =
          if i = a ∨ i = b then (if (tab i).isNone then tabK a b tab + 1 else tabK a b tab - 1)
          else tabK a b tab := by
        unfold tabK
        by_cases hia : i = a
        · subst hia; simp only [true_or, ↓reduceIte, tab', Function.update_self, Function.update_of_ne hab_ne.symm]
          cases tab i <;> simp [add_comm]
        · by_cases hib : i = b
          · subst hib; simp only [or_true, ↓reduceIte, tab', Function.update_self, Function.update_of_ne hab_ne]
            cases tab i <;> simp [add_comm]
          · simp only [hia, hib, or_self, ↓reduceIte, tab',
              Function.update_of_ne (Ne.symm hia), Function.update_of_ne (Ne.symm hib)]
      have hk_le_r : tabK a b tab ≤ r := by
        unfold tabK r tabCard
        have hsub : ({a, b} : Finset (Fin R)).filter (fun j => (tab j).isSome) ⊆
            Finset.univ.filter (fun j : Fin R => (tab j).isSome) :=
          Finset.filter_subset_filter _ (Finset.subset_univ _)
        have hle := Finset.card_le_card hsub
        have hcard_ab : (({a, b} : Finset (Fin R)).filter (fun j => (tab j).isSome)).card =
            (if (tab a).isSome then 1 else 0) + (if (tab b).isSome then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          by_cases ha' : (tab a).isSome = true <;> by_cases hb' : (tab b).isSome = true
          · rw [if_pos ha', if_pos hb', Finset.card_insert_of_not_mem (by simp [hab_ne]), Finset.card_singleton]; simp [ha', hb']
          · rw [if_pos ha', if_neg hb', Finset.card_insert_of_not_mem (by simp), Finset.card_empty]; simp [ha', hb']
          · rw [if_neg ha', if_pos hb', Finset.card_singleton]; simp [ha', hb']
          · rw [if_neg ha', if_neg hb', Finset.card_empty]; simp [ha', hb']
        linarith
      by_cases hr9 : r < 9
      · by_cases hnone : (tab i).isNone = true
        · have htab'_eq : tab' = Function.update tab i (some (H (embedR hRN i))) := by simp only [tab', if_pos hnone]
          rw [htab'_eq] at hleg' hcons' hcard_upd hk_upd ⊢
          rw [if_pos hnone] at hcard_upd hk_upd
          exact toggle_symVec_fresh hR hRN H hab x p hp hr9 hnone hleg' hcons' hcard_upd hk_upd hk_le_r
        · have hnonef : (tab i).isNone = false := by cases h : tab i <;> simp_all
          have htab'_eq : tab' = Function.update tab i none := by simp only [tab', if_neg hnone]
          rw [htab'_eq] at hleg' hcons' hcard_upd hk_upd ⊢
          rw [if_neg hnone] at hcard_upd hk_upd
          exact toggle_symVec_occ hR hRN H hab x p hp hr9 hnonef hleg' hcons' hcard_upd hk_upd hk_le_r
      · conv_rhs => unfold symVec; rw [dif_pos hp.1, dif_neg (fun h => hr9 h.2)]
        by_cases hr'9 : tabCard tab' < 9
        · conv_lhs => unfold symVec; rw [dif_pos hleg', dif_pos ⟨hcons', hr'9⟩]
          dsimp only
          have hr'8 : tabCard tab' = 8 := by rw [hcard_upd] at hr'9 ⊢; split_ifs at hr'9 ⊢ <;> omega
          have hfin8 : (⟨tabCard tab', hr'9⟩ : Fin 9) = 8 := Fin.ext hr'8
          simp only [hfin8]
          have h00 := hx8.1 0; have h01 := hx8.1 1; have h02 := hx8.1 2
          have h10 := hx8.2 0; have h11 := hx8.2 1; have h12 := hx8.2 2; have h13 := hx8.2 3
          split_ifs <;> simp [h00.1, h00.2, h01.1, h01.2, h02.1, h02.2, h10, h11, h12, h13]
        · conv_lhs => unfold symVec; rw [dif_pos hleg', dif_neg (fun h => hr'9 h.2)]
    · rw [dif_neg hp]; unfold symVec
      by_cases hleg : isLegalIdx p
      · rw [dif_pos hleg, dif_neg (fun h => hp ⟨hleg, h.1⟩)]
      · rw [dif_neg hleg]
  · intro q hne; unfold symVec at hne
    by_cases hleg : isLegalIdx q
    · rw [dif_pos hleg] at hne
      by_cases hr : tabConsistent hRN H q.1.1 ∧ tabCard q.1.1 < 9
      · exact ⟨hleg, hr.1⟩
      · rw [dif_neg hr] at hne; exact absurd rfl hne
    · rw [dif_neg hleg] at hne; exact absurd rfl hne

/-! ### Part 3: Exact Coin Action `coinMat t *ᵥ symVec x = symVec (applyCoinExact R t x)` -/

-- Exact cardinality helpers for a table `tab : Fin R → Option (Fin n → Bool)` with fixed `a < b : Fin R`!
private lemma filter_cards_of_tab {R n : Nat} (_hR : 12 ≤ R) {a b : Fin R} (hab : a < b)
    (tab : Fin R → Option (Fin n → Bool)) (hr : tabCard tab < 9) :
    let F := Finset.univ.filter (fun j : Fin R => (tab j).isNone = true)
    let S := Finset.univ.filter (fun j : Fin R => (tab j).isSome = true)
    F.card = R - tabCard tab ∧ S.card = tabCard tab ∧
    (tabK a b tab = 0 →
      (Finset.univ.filter (fun j : Fin R => (tab j).isNone = true ∧ ¬ (j = a ∨ j = b))).card = R - 2 - tabCard tab ∧
      (Finset.univ.filter (fun j : Fin R => (tab j).isNone = true ∧ (j = a ∨ j = b))).card = 2) ∧
    (tabK a b tab = 1 →
      (Finset.univ.filter (fun j : Fin R => (tab j).isNone = true ∧ ¬ (j = a ∨ j = b))).card = R - 1 - tabCard tab ∧
      (Finset.univ.filter (fun j : Fin R => (tab j).isNone = true ∧ (j = a ∨ j = b))).card = 1 ∧
      (Finset.univ.filter (fun j : Fin R => (tab j).isSome = true ∧ ¬ (j = a ∨ j = b))).card = tabCard tab - 1 ∧
      (Finset.univ.filter (fun j : Fin R => (tab j).isSome = true ∧ (j = a ∨ j = b))).card = 1) ∧
    (tabK a b tab = 2 →
      (Finset.univ.filter (fun j : Fin R => (tab j).isSome = true ∧ j ≠ a ∧ j ≠ b)).card = tabCard tab - 2 ∧
      (Finset.univ.filter (fun j : Fin R => (tab j).isSome = true ∧ (j = a ∨ j = b))).card = 2) := by
  dsimp only
  have hab_ne : a ≠ b := ne_of_lt hab
  have hS : (Finset.univ.filter (fun j : Fin R => (tab j).isSome = true)).card = tabCard tab := rfl
  have hFS_disj : Disjoint (Finset.univ.filter (fun j : Fin R => (tab j).isNone = true))
      (Finset.univ.filter (fun j : Fin R => (tab j).isSome = true)) := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; cases tab j <;> simp_all
  have hFS_union : (Finset.univ.filter (fun j : Fin R => (tab j).isNone = true)) ∪
      (Finset.univ.filter (fun j : Fin R => (tab j).isSome = true)) = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases tab j <;> simp
  have hFS_sum : (Finset.univ.filter (fun j : Fin R => (tab j).isNone = true)).card + tabCard tab = R := by
    have h1 := Finset.card_union_of_disjoint hFS_disj
    rw [hFS_union, Finset.card_univ, Fintype.card_fin] at h1; exact h1.symm
  have hF : (Finset.univ.filter (fun j : Fin R => (tab j).isNone = true)).card = R - tabCard tab := by omega
  have hsplit : ∀ P : Fin R → Prop, [DecidablePred P] →
      (Finset.univ.filter (fun j : Fin R => P j ∧ ¬ (j = a ∨ j = b))).card +
      (Finset.univ.filter (fun j : Fin R => P j ∧ (j = a ∨ j = b))).card =
      (Finset.univ.filter (fun j : Fin R => P j)).card := by
    intro P _; rw [← Finset.card_union_of_disjoint]
    · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h1.2 h2.2
  have hpair_card : ∀ P : Fin R → Prop, [DecidablePred P] →
      (Finset.univ.filter (fun j : Fin R => P j ∧ (j = a ∨ j = b))).card =
      (if P a then 1 else 0) + (if P b then 1 else 0) := by
    intro P _
    have heq : Finset.univ.filter (fun j : Fin R => P j ∧ (j = a ∨ j = b)) =
        ({a, b} : Finset (Fin R)).filter P := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [heq, Finset.filter_insert, Finset.filter_singleton]
    by_cases ha : P a <;> by_cases hb : P b
    · rw [if_pos ha, if_pos hb, Finset.card_insert_of_not_mem (by simp [hab_ne]), Finset.card_singleton]; simp [ha, hb]
    · rw [if_pos ha, if_neg hb, Finset.card_insert_of_not_mem (by simp), Finset.card_empty]; simp [ha, hb]
    · rw [if_neg ha, if_pos hb, Finset.card_singleton]; simp [ha, hb]
    · rw [if_neg ha, if_neg hb, Finset.card_empty]; simp [ha, hb]
  refine ⟨hF, hS, ?_, ?_, ?_⟩
  · intro hk0
    have hab_s := tabK_eq_0_iff.mp hk0
    have hab_n : (tab a).isNone = true ∧ (tab b).isNone = true := by
      refine ⟨?_, ?_⟩
      · cases h : tab a <;> simp [h] at hab_s ⊢
      · cases h : tab b <;> simp [h] at hab_s ⊢
    have h2 : (Finset.univ.filter (fun j : Fin R => (tab j).isNone = true ∧ (j = a ∨ j = b))).card = 2 := by
      rw [hpair_card]; simp [hab_n]
    have htot := hsplit (fun j => (tab j).isNone = true)
    omega
  · intro hk1
    have hcases := tabK_eq_1_iff.mp hk1
    have h1n : (Finset.univ.filter (fun j : Fin R => (tab j).isNone = true ∧ (j = a ∨ j = b))).card = 1 := by
      rw [hpair_card]
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have han : (tab a).isNone = false := by cases h : tab a <;> simp [h] at ha ⊢
        have hbn : (tab b).isNone = true := by cases h : tab b <;> simp [h] at hb ⊢
        simp [han, hbn]
      · have han : (tab a).isNone = true := by cases h : tab a <;> simp [h] at ha ⊢
        have hbn : (tab b).isNone = false := by cases h : tab b <;> simp [h] at hb ⊢
        simp [han, hbn]
    have h1s : (Finset.univ.filter (fun j : Fin R => (tab j).isSome = true ∧ (j = a ∨ j = b))).card = 1 := by
      rw [hpair_card]; rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
    have ht1 := hsplit (fun j => (tab j).isNone = true)
    have ht2 := hsplit (fun j => (tab j).isSome = true)
    omega
  · intro hk2
    have hab_s := tabK_eq_2_iff.mp hk2
    have h2s : (Finset.univ.filter (fun j : Fin R => (tab j).isSome = true ∧ (j = a ∨ j = b))).card = 2 := by
      rw [hpair_card]; simp [hab_s]
    have ht2 := hsplit (fun j => (tab j).isSome = true)
    have hrew : Finset.univ.filter (fun j : Fin R => (tab j).isSome = true ∧ j ≠ a ∧ j ≠ b) =
        Finset.univ.filter (fun j : Fin R => (tab j).isSome = true ∧ ¬ (j = a ∨ j = b)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    rw [hrew]; omega

-- Helper: for consistent `tab` on a 1-pair hash `H`, `isCleanTab tab ↔ tabK a b tab < 2` and
-- `(∃ a' b', isOnePairTab tab a' b') ↔ tabK a b tab = 2`!
private lemma tab_type_of_exactOnePair {R n : Nat} (hRN : R ≤ 2 ^ n)
    (H : Fin (2 ^ n) → (Fin n → Bool)) {a b : Fin R} (hab : isExactOnePairAt hRN H a b)
    {tab : Fin R → Option (Fin n → Bool)} (hcons : tabConsistent hRN H tab) :
    (tabK a b tab < 2 → isCleanTab tab) ∧
    (tabK a b tab = 2 → ¬ isCleanTab tab ∧ isOnePairTab tab a b) := by
  constructor
  · intro hklt i j v hi hj
    have hHi : v = H (embedR hRN i) := hcons i v hi
    have hHj : v = H (embedR hRN j) := hcons j v hj
    rcases hab.2.2 i j (hHi.symm.trans hHj) with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exfalso; unfold tabK at hklt; simp [hi, hj] at hklt
    · exfalso; unfold tabK at hklt; simp [hi, hj] at hklt
  · intro hk2
    have hab_s := tabK_eq_2_iff.mp hk2
    rcases Option.isSome_iff_exists.mp hab_s.1 with ⟨va, hva⟩
    rcases Option.isSome_iff_exists.mp hab_s.2 with ⟨vb, hvb⟩
    have hv_eq : va = vb := by
      rw [hcons a va hva, hcons b vb hvb, hab.2.1]
    subst hv_eq
    refine ⟨fun hcl => ne_of_lt hab.1 (hcl a b va hva hvb), hab.1, ⟨va, hva, hvb⟩, ?_⟩
    intro i j v hi hj
    exact hab.2.2 i j ((hcons i v hi).symm.trans (hcons j v hj))

private lemma coinK0_pos_alg (R r : Nat) (hR : 12 ≤ R) (hr0 : r ≠ 0) (hr9 : r < 9) (t : Nat)
    (a0 b0 d0 : ℝ) (isNone isAB : Bool) :
    let u0 := Real.sqrt (((R : ℝ) - 2 - (r : ℝ)) / ((R : ℝ) - (r : ℝ)))
    let u1s := Real.sqrt (2 * (R : ℝ) / ((R : ℝ) - (r : ℝ)))
    let cc := cleanCos t
    let sc := cleanSin t
    let v_i := if isNone = true then
        if isAB = true then b0 / Real.sqrt (R : ℝ) / Real.sqrt 2 else a0 / Real.sqrt ((R - 2 - r : Nat) : ℝ)
      else d0 / Real.sqrt (r : ℝ)
    let uF_i := if isNone = true then 1 / Real.sqrt ((R - r : Nat) : ℝ) else 0
    let uR_i := if isNone = false then 1 / Real.sqrt (r : ℝ) else 0
    let res := coinK0Exact (R : ℝ) t r a0 b0 d0
    1 / Real.sqrt (((R - 2).choose r : Nat) : ℝ) *
      ((if isNone = true then -v_i else v_i) +
       ((cc + 1) * uF_i + sc * uR_i) * (u0 * a0 + u1s / (R : ℝ) * b0) +
       (-sc * uF_i + (cc - 1) * uR_i) * d0) =
    if isNone = true then
      if isAB = true then res.2.1 / Real.sqrt (R : ℝ) / Real.sqrt (((R - 2).choose r * 2 : Nat) : ℝ)
      else res.1 / Real.sqrt (((R - 2).choose r * (R - 2 - r) : Nat) : ℝ)
    else res.2.2 / Real.sqrt (((R - 2).choose r * r : Nat) : ℝ) := by
  intro u0 u1s cc sc v_i uF_i uR_i res
  have hR_ge12 : (12 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hr_le8 : (r : ℝ) ≤ 8 := by exact_mod_cast (show r ≤ 8 by omega)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have hpos2 : (0 : ℝ) < (R : ℝ) - (r : ℝ) := by linarith
  have hRmr_cast : ((R - r : Nat) : ℝ) = (R : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
  have hRm2r_cast : ((R - 2 - r : Nat) : ℝ) = (R : ℝ) - 2 - (r : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
  have hu01 : u1s ^ 2 / (R : ℝ) = 1 - u0 ^ 2 := by
    have hsq0 : u0 ^ 2 = ((R : ℝ) - 2 - (r : ℝ)) / ((R : ℝ) - (r : ℝ)) :=
      Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hpos2))
    have hsq1 : u1s ^ 2 = 2 * (R : ℝ) / ((R : ℝ) - (r : ℝ)) :=
      Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hpos2))
    rw [hsq0, hsq1, div_div, mul_comm ((R : ℝ) - (r : ℝ)), ← div_div,
      mul_div_cancel_right₀ _ (ne_of_gt hR_pos), eq_sub_iff_add_eq, ← add_div]
    have hnum : (2 : ℝ) + ((R : ℝ) - 2 - (r : ℝ)) = (R : ℝ) - (r : ℝ) := by ring
    rw [hnum, div_self (ne_of_gt hpos2)]
  have hres : res =
      (u0 * (cc * (u0 * a0 + u1s / (R : ℝ) * b0) - sc * d0) - u1s / (R : ℝ) * -(-u1s * a0 + u0 * b0),
       u1s * (cc * (u0 * a0 + u1s / (R : ℝ) * b0) - sc * d0) + u0 * -(-u1s * a0 + u0 * b0),
       sc * (u0 * a0 + u1s / (R : ℝ) * b0) + cc * d0) := by
    dsimp only [res, coinK0Exact]; simp only [hr0, ↓reduceIte]; rfl
  rw [hres]
  cases isNone
  · dsimp only [v_i, uF_i, uR_i]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, zero_add]
    conv_rhs => rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
    ring
  · cases isAB
    · dsimp only [v_i, uF_i, uR_i]
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero, zero_add]
      conv_rhs => rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
      have h1 : 1 / Real.sqrt ((R - r : Nat) : ℝ) = u0 / Real.sqrt ((R - 2 - r : Nat) : ℝ) := by
        rw [hRmr_cast, hRm2r_cast]; dsimp only [u0]
        have hpos1 : (0 : ℝ) < (R : ℝ) - 2 - (r : ℝ) := by linarith
        rw [Real.sqrt_div (le_of_lt hpos1), div_div, mul_comm (Real.sqrt ((R : ℝ) - (r : ℝ))), ← div_div,
          div_self (ne_of_gt (Real.sqrt_pos.mpr hpos1))]
      rw [h1]
      have hnum : -a0 + (cc + 1) * u0 * (u0 * a0 + u1s / (R : ℝ) * b0) + -sc * u0 * d0 =
          u0 * (cc * (u0 * a0 + u1s / (R : ℝ) * b0) - sc * d0) - u1s / (R : ℝ) * -(-u1s * a0 + u0 * b0) := by
        linear_combination a0 * hu01
      calc 1 / Real.sqrt (((R - 2).choose r : Nat) : ℝ) *
            (-(a0 / Real.sqrt ((R - 2 - r : Nat) : ℝ)) +
              (cc + 1) * (u0 / Real.sqrt ((R - 2 - r : Nat) : ℝ)) * (u0 * a0 + u1s / (R : ℝ) * b0) +
              -sc * (u0 / Real.sqrt ((R - 2 - r : Nat) : ℝ)) * d0)
          = (-a0 + (cc + 1) * u0 * (u0 * a0 + u1s / (R : ℝ) * b0) + -sc * u0 * d0) /
              (Real.sqrt (((R - 2).choose r : Nat) : ℝ) * Real.sqrt ((R - 2 - r : Nat) : ℝ)) := by ring
        _ = (u0 * (cc * (u0 * a0 + u1s / (R : ℝ) * b0) - sc * d0) - u1s / (R : ℝ) * -(-u1s * a0 + u0 * b0)) /
              (Real.sqrt (((R - 2).choose r : Nat) : ℝ) * Real.sqrt ((R - 2 - r : Nat) : ℝ)) := by rw [hnum]
    · dsimp only [v_i, uF_i, uR_i]
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero, zero_add]
      conv_rhs => rw [Nat.cast_mul, Real.sqrt_mul (by positivity), Nat.cast_ofNat]
      have h1 : 1 / Real.sqrt ((R - r : Nat) : ℝ) = u1s / (Real.sqrt 2 * Real.sqrt (R : ℝ)) := by
        rw [hRmr_cast]; dsimp only [u1s]
        rw [Real.sqrt_div (by linarith), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
          div_div, mul_comm (Real.sqrt ((R : ℝ) - (r : ℝ))), ← div_div,
          div_self (mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))) (ne_of_gt (Real.sqrt_pos.mpr hR_pos)))]
      rw [h1]
      have hnum : -b0 + (cc + 1) * u1s * (u0 * a0 + u1s / (R : ℝ) * b0) + -sc * u1s * d0 =
          u1s * (cc * (u0 * a0 + u1s / (R : ℝ) * b0) - sc * d0) + u0 * -(-u1s * a0 + u0 * b0) := by
        linear_combination b0 * hu01
      calc 1 / Real.sqrt (((R - 2).choose r : Nat) : ℝ) *
            (-(b0 / Real.sqrt (R : ℝ) / Real.sqrt 2) +
              (cc + 1) * (u1s / (Real.sqrt 2 * Real.sqrt (R : ℝ))) * (u0 * a0 + u1s / (R : ℝ) * b0) +
              -sc * (u1s / (Real.sqrt 2 * Real.sqrt (R : ℝ))) * d0)
          = (-b0 + (cc + 1) * u1s * (u0 * a0 + u1s / (R : ℝ) * b0) + -sc * u1s * d0) /
              (Real.sqrt (((R - 2).choose r : Nat) : ℝ) * Real.sqrt 2 * Real.sqrt (R : ℝ)) := by ring
        _ = (u1s * (cc * (u0 * a0 + u1s / (R : ℝ) * b0) - sc * d0) + u0 * -(-u1s * a0 + u0 * b0)) /
              (Real.sqrt (((R - 2).choose r : Nat) : ℝ) * Real.sqrt 2 * Real.sqrt (R : ℝ)) := by rw [hnum]
        _ = (u1s * (cc * (u0 * a0 + u1s / (R : ℝ) * b0) - sc * d0) + u0 * -(-u1s * a0 + u0 * b0)) /
              Real.sqrt (R : ℝ) / (Real.sqrt (((R - 2).choose r : Nat) : ℝ) * Real.sqrt 2) := by ring

private lemma coinMat_symVec_k0 {R n : Nat} (hR : 12 ≤ R) (hRN : R ≤ 2 ^ n)
    (H : Fin (2 ^ n) → (Fin n → Bool)) {a b : Fin R} (hab : isExactOnePairAt hRN H a b)
    (t : Nat) (x : SymState) (tab : Fin R → Option (Fin n → Bool)) (i : Fin R)
    (hcr : tabConsistent hRN H tab ∧ tabCard tab < 9) (hk0 : tabK a b tab = 0) :
    ∑ j : Fin R, ((ddraCoinBlock t tab i j : ℝ) : ℂ) *
        symVec hRN H a b x ((tab, (tab j).isSome), embedR hRN j, zeroBits n) =
      symVec hRN H a b (applyCoinExact (R : ℝ) t x) ((tab, (tab i).isSome), embedR hRN i, zeroBits n) := by
  set r := tabCard tab
  have hr_eq : tabCard tab = r := rfl
  have hr9 : r < 9 := hcr.2
  have hcards := filter_cards_of_tab hR hab.1 tab hr9
  have htype := tab_type_of_exactOnePair hRN H hab hcr.1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hRmr_cast : ((R - r : Nat) : ℝ) = (R : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
  have hF_ne0 : (Finset.univ.filter (fun j : Fin R => (tab j).isNone = true)).card ≠ 0 := by
    rw [hcards.1]; omega
  have hch_pos : ∀ m : Nat, m ≤ 8 → (0 : ℝ) < (((R - 2).choose m : Nat) : ℝ) := fun m hm => by
    have : 0 < (R - 2).choose m := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hclean : isCleanTab tab := htype.1 (by omega)
  have hcb_eq : ddraCoinBlock t tab = cleanCoinBlock (fun j => (tab j).isNone) (cleanCos t) (cleanSin t) := by
    unfold ddraCoinBlock; rw [if_pos hclean]
  rw [hcb_eq]
  have hc0 := hcards.2.2.1 hk0
  set C0 : ℝ := 1 / Real.sqrt (((R - 2).choose r : Nat) : ℝ)
  have hRm2r_pos : (0 : ℝ) < ((R - 2 - r : Nat) : ℝ) := by
    have : 0 < R - 2 - r := by omega
    exact_mod_cast this
  have hRm2r_cast : ((R - 2 - r : Nat) : ℝ) = (R : ℝ) - 2 - (r : ℝ) := by
    have : ((R - 2 - r : Nat) : ℝ) = ((R - 2 : Nat) : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
    rw [this, Nat.cast_sub (by omega)]; ring
  set a0 := x.s0 ⟨r, hr9⟩ 0; set b0 := x.s0 ⟨r, hr9⟩ 1; set d0 := x.s0 ⟨r, hr9⟩ 2
  set v : Fin R → ℝ := fun j =>
    if (tab j).isNone then
      if j = a ∨ j = b then (b0 / Real.sqrt (R : ℝ)) / Real.sqrt 2
      else a0 / Real.sqrt ((R - 2 - r : Nat) : ℝ)
    else d0 / Real.sqrt (r : ℝ)
  have hsym_j : ∀ j : Fin R, symVec hRN H a b x ((tab, (tab j).isSome), embedR hRN j, zeroBits n) =
      ((C0 * v j : ℝ) : ℂ) := by
    intro j; unfold symVec
    have hlegj : isLegalIdx ((tab, (tab j).isSome), embedR hRN j, zeroBits n) := ⟨rfl, j.isLt, rfl⟩
    rw [dif_pos hlegj, dif_pos hcr]; dsimp only; congr 1
    simp only [fin_mk_embedR_val, hk0, ↓reduceIte, C0, v, hr_eq]
    split_ifs with hn habj
    · rw [Nat.cast_mul, Real.sqrt_mul (by positivity), Nat.cast_ofNat]; ring
    · rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]; ring
    · rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]; ring
  simp_rw [hsym_j, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  have hpull : ∑ j : Fin R, cleanCoinBlock (fun k => (tab k).isNone) (cleanCos t) (cleanSin t) i j * (C0 * v j) =
      C0 * ∑ j : Fin R, cleanCoinBlock (fun k => (tab k).isNone) (cleanCos t) (cleanSin t) i j * v j := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  rw [hpull]
  set F := Finset.univ.filter (fun j : Fin R => (tab j).isNone = true)
  set S := Finset.univ.filter (fun j : Fin R => (tab j).isNone = false)
  have hS_eq : S.card = r := by
    have : S = Finset.univ.filter (fun j : Fin R => (tab j).isSome = true) := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; cases tab j <;> simp
    rw [this]; exact hcards.2.1
  have hF_eq : F.card = R - r := hcards.1
  have hc0_1 : (Finset.univ.filter (fun j : Fin R => (tab j).isNone = true ∧ ¬ (j = a ∨ j = b))).card = R - 2 - r := hc0.1
  have hc0_2 : (Finset.univ.filter (fun j : Fin R => (tab j).isNone = true ∧ (j = a ∨ j = b))).card = 2 := hc0.2
  set uF : Fin R → ℝ := fun j => if (tab j).isNone = true then 1 / Real.sqrt (F.card : ℝ) else 0
  set uR : Fin R → ℝ := fun j => if (tab j).isNone = false then 1 / Real.sqrt (S.card : ℝ) else 0
  set u0 := Real.sqrt (((R : ℝ) - 2 - (r : ℝ)) / ((R : ℝ) - (r : ℝ)))
  set u1s := Real.sqrt (2 * (R : ℝ) / ((R : ℝ) - (r : ℝ)))
  have hr_le8 : (r : ℝ) ≤ 8 := by exact_mod_cast (by omega : r ≤ 8)
  have hR_ge12 : (12 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hpos2 : 0 < (R : ℝ) - (r : ℝ) := by linarith
  have hdotF : ∑ j : Fin R, uF j * v j = u0 * a0 + (u1s / (R : ℝ)) * b0 := by
    have hterm : ∀ j : Fin R, uF j * v j =
        (if (tab j).isNone = true ∧ (j = a ∨ j = b) then
          (1 / Real.sqrt (F.card : ℝ)) * ((b0 / Real.sqrt (R : ℝ)) / Real.sqrt 2) else 0) +
        (if (tab j).isNone = true ∧ ¬ (j = a ∨ j = b) then
          (1 / Real.sqrt (F.card : ℝ)) * (a0 / Real.sqrt ((R - 2 - r : Nat) : ℝ)) else 0) := by
      intro j; simp only [uF, v]; by_cases hn : (tab j).isNone = true <;> by_cases hj : j = a ∨ j = b <;> simp [hn, hj]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, hc0_1, hc0_2, hF_eq, hRmr_cast, hRm2r_cast]
    have h1 : (((R : ℝ) - 2 - (r : ℝ)) * ((1 / Real.sqrt ((R : ℝ) - (r : ℝ))) * (a0 / Real.sqrt ((R : ℝ) - 2 - (r : ℝ))))) =
        u0 * a0 := by
      have hnn1 : 0 ≤ (R : ℝ) - 2 - (r : ℝ) := by linarith
      have hsq1 : Real.sqrt ((R : ℝ) - 2 - (r : ℝ)) * Real.sqrt ((R : ℝ) - 2 - (r : ℝ)) = (R : ℝ) - 2 - (r : ℝ) :=
        Real.mul_self_sqrt hnn1
      simp only [u0]; rw [Real.sqrt_div hnn1]
      have hne1 : Real.sqrt ((R : ℝ) - 2 - (r : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
      have hne2 : Real.sqrt ((R : ℝ) - (r : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos2)
      field_simp [hne1, hne2]
      linear_combination -a0 * Real.sqrt ((R : ℝ) - (r : ℝ)) * hsq1
    have h2 : ((2 : Nat) : ℝ) * ((1 / Real.sqrt ((R : ℝ) - (r : ℝ))) * ((b0 / Real.sqrt (R : ℝ)) / Real.sqrt 2)) =
        (u1s / (R : ℝ)) * b0 := by
      have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hsR_sq : Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) = (R : ℝ) := Real.mul_self_sqrt (le_of_lt hR_pos)
      simp only [u1s]; rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hneR : Real.sqrt (R : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hR_pos)
      have hneRr : Real.sqrt ((R : ℝ) - (r : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos2)
      rw [Nat.cast_ofNat]
      field_simp [hne2, hneR, hneRr, ne_of_gt hR_pos]
      calc 2 * b0 * (Real.sqrt ((R : ℝ) - (r : ℝ)) * (R : ℝ))
          = (Real.sqrt 2 * Real.sqrt 2) * b0 * (Real.sqrt ((R : ℝ) - (r : ℝ)) * (Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ))) := by
            rw [hs2_sq, hsR_sq]
        _ = Real.sqrt 2 * Real.sqrt (R : ℝ) * b0 * (Real.sqrt ((R : ℝ) - (r : ℝ)) * (Real.sqrt (R : ℝ) * Real.sqrt 2)) := by ring
    rw [h1, h2]; ring
  have hdotR : 0 < r → ∑ j : Fin R, uR j * v j = d0 := by
    intro hr_pos_nat
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos_nat
    have hterm : ∀ j : Fin R, uR j * v j =
        if (tab j).isNone = false then (1 / Real.sqrt (r : ℝ)) * (d0 / Real.sqrt (r : ℝ)) else 0 := by
      intro j; simp only [uR, v, hS_eq]
      cases hn : (tab j).isNone <;> simp
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    change (S.card : ℝ) * ((1 / Real.sqrt (r : ℝ)) * (d0 / Real.sqrt (r : ℝ))) = d0
    rw [hS_eq]
    have hne : Real.sqrt (r : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr_pos)
    field_simp [hne]
  conv_rhs => unfold symVec; rw [dif_pos ⟨rfl, i.isLt, rfl⟩, dif_pos hcr]
  dsimp only; congr 1
  simp only [fin_mk_embedR_val]
  unfold cleanCoinBlock
  rw [if_neg hF_ne0]
  have hu0_def : Real.sqrt (((R : ℝ) - 2 - (r : ℝ)) / ((R : ℝ) - (r : ℝ))) = u0 := rfl
  have hu1s_def : Real.sqrt (2 * (R : ℝ) / ((R : ℝ) - (r : ℝ))) = u1s := rfl
  have ha0_def : x.s0 ⟨r, hr9⟩ 0 = a0 := rfl
  have hb0_def : x.s0 ⟨r, hr9⟩ 1 = b0 := rfl
  have hd0_def : x.s0 ⟨r, hr9⟩ 2 = d0 := rfl
  by_cases hr0 : r = 0
  · have hS0 : S.card = 0 := hS_eq.trans hr0
    rw [if_pos hS0]
    have hi_none : (tab i).isNone = true := by
      by_contra h
      have hfalse : (tab i).isNone = false := by cases h1 : (tab i).isNone <;> simp_all
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfalse⟩⟩
      omega
    have hsum_eval : ∑ j : Fin R, ((if i = j then if (tab i).isNone = true then (-1 : ℝ) else 1 else 0) +
        2 * uF i * uF j) * v j = -v i + 2 * uF i * (u0 * a0 + (u1s / (R : ℝ)) * b0) := by
      have h1 : ∀ j : Fin R, ((if i = j then if (tab i).isNone = true then (-1 : ℝ) else 1 else 0) +
          2 * uF i * uF j) * v j = (if j = i then -v i else 0) + (2 * uF i) * (uF j * v j) := by
        intro j; by_cases hji : j = i
        · subst hji; simp [hi_none]; ring
        · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hdotF]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum_eval]
    simp only [hk0, hi_none, ↓reduceIte, applyCoinExact, coinK0Exact, hr_eq, C0, v, uF, hF_eq,
      hu0_def, hu1s_def, ha0_def, hb0_def, hd0_def]
    simp only [hr0, ↓reduceIte]
    have h2_id : u0 ^ 2 * (R : ℝ) + u1s ^ 2 = (R : ℝ) := by
      have : u0 ^ 2 + u1s ^ 2 / (R : ℝ) = 1 := by
        simp only [u0, u1s, hr0, Nat.cast_zero, sub_zero]
        rw [Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hR_pos)),
            Real.sq_sqrt (div_nonneg (by positivity) (le_of_lt hR_pos))]
        field_simp [ne_of_gt hR_pos]
      have := congrArg (· * (R : ℝ)) this; field_simp [ne_of_gt hR_pos] at this; linarith
    by_cases hiab : i = a ∨ i = b
    · rw [if_pos hiab, if_pos hiab, Nat.cast_mul, Real.sqrt_mul (by positivity), show ((2 : Nat) : ℝ) = 2 by norm_num]
      have h1 : (1 / Real.sqrt ((R - 0 : Nat) : ℝ)) = u1s / (Real.sqrt 2 * Real.sqrt (R : ℝ)) := by
        simp only [u1s, hr0, Nat.sub_zero, Nat.cast_zero, sub_zero]
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        have hneR : Real.sqrt (R : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hR_pos)
        field_simp [hne2, hneR]
      rw [h1]
      have hnum : -b0 + 2 * u1s * (u0 * a0 + u1s / (R : ℝ) * b0) =
          u1s * (1 * (u0 * a0 + u1s / (R : ℝ) * b0) - 0 * d0) +
          u0 * -(-u1s * a0 + u0 * b0) := by
        field_simp [ne_of_gt hR_pos]
        linear_combination b0 * h2_id
      calc 1 / Real.sqrt (((R - 2).choose 0 : Nat) : ℝ) *
              (-(b0 / Real.sqrt (R : ℝ) / Real.sqrt 2) +
                2 * (u1s / (Real.sqrt 2 * Real.sqrt (R : ℝ))) * (u0 * a0 + u1s / (R : ℝ) * b0))
          = (-b0 + 2 * u1s * (u0 * a0 + u1s / (R : ℝ) * b0)) /
              (Real.sqrt (((R - 2).choose 0 : Nat) : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt 2) := by ring
        _ = (u1s * (1 * (u0 * a0 + u1s / (R : ℝ) * b0) - 0 * d0) +
              u0 * -(-u1s * a0 + u0 * b0)) /
              (Real.sqrt (((R - 2).choose 0 : Nat) : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt 2) := by rw [hnum]
        _ = _ := by ring
    · rw [if_neg hiab, if_neg hiab, Nat.cast_mul, Real.sqrt_mul (by positivity)]
      have h1 : 1 / Real.sqrt ((R - 0 : Nat) : ℝ) = u0 / Real.sqrt ((R - 2 - 0 : Nat) : ℝ) := by
        simp only [u0, hr0, Nat.sub_zero, Nat.cast_zero, sub_zero, Nat.cast_sub (show 2 ≤ R by omega),
          show ((2 : Nat) : ℝ) = 2 by norm_num]
        rw [Real.sqrt_div (by linarith)]
        have hne1 : Real.sqrt ((R : ℝ) - 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
        have hne2 : Real.sqrt (R : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hR_pos)
        field_simp [hne1, hne2]
      rw [h1]
      have hnum : -a0 + 2 * u0 * (u0 * a0 + u1s / (R : ℝ) * b0) =
          u0 * (1 * (u0 * a0 + u1s / (R : ℝ) * b0) - 0 * d0) -
          u1s / (R : ℝ) * -(-u1s * a0 + u0 * b0) := by
        field_simp [ne_of_gt hR_pos]
        linear_combination a0 * h2_id
      calc 1 / Real.sqrt (((R - 2).choose 0 : Nat) : ℝ) *
              (-(a0 / Real.sqrt ((R - 2 - 0 : Nat) : ℝ)) +
                2 * (u0 / Real.sqrt ((R - 2 - 0 : Nat) : ℝ)) * (u0 * a0 + u1s / (R : ℝ) * b0))
          = (-a0 + 2 * u0 * (u0 * a0 + u1s / (R : ℝ) * b0)) /
              (Real.sqrt (((R - 2).choose 0 : Nat) : ℝ) * Real.sqrt ((R - 2 - 0 : Nat) : ℝ)) := by ring
        _ = (u0 * (1 * (u0 * a0 + u1s / (R : ℝ) * b0) - 0 * d0) -
              u1s / (R : ℝ) * -(-u1s * a0 + u0 * b0)) /
              (Real.sqrt (((R - 2).choose 0 : Nat) : ℝ) * Real.sqrt ((R - 2 - 0 : Nat) : ℝ)) := by rw [hnum]
        _ = _ := by ring
  · have hS_ne0 : S.card ≠ 0 := by omega
    have hr_pos_nat : 0 < r := Nat.pos_of_ne_zero hr0
    rw [if_neg hS_ne0]
    set cc := cleanCos t; set sc := cleanSin t
    have hsum_eval : ∑ j : Fin R, ((if i = j then if (tab i).isNone = true then (-1 : ℝ) else 1 else 0) +
        ((cc + 1) * uF i + sc * uR i) * uF j + (-sc * uF i + (cc - 1) * uR i) * uR j) * v j =
        (if (tab i).isNone = true then -v i else v i) +
        ((cc + 1) * uF i + sc * uR i) * (u0 * a0 + (u1s / (R : ℝ)) * b0) +
        (-sc * uF i + (cc - 1) * uR i) * d0 := by
      have h1 : ∀ j : Fin R, ((if i = j then if (tab i).isNone = true then (-1 : ℝ) else 1 else 0) +
          ((cc + 1) * uF i + sc * uR i) * uF j + (-sc * uF i + (cc - 1) * uR i) * uR j) * v j =
          (if j = i then (if (tab i).isNone = true then -v i else v i) else 0) +
          (((cc + 1) * uF i + sc * uR i) * (uF j * v j)) +
          (((-sc * uF i + (cc - 1) * uR i) * (uR j * v j))) := by
        intro j; by_cases hji : j = i
        · subst hji; split_ifs <;> ring
        · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hdotF, hdotR hr_pos_nat]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum_eval]
    simp only [hk0, ↓reduceIte, applyCoinExact, hr_eq, C0, v, uF, uR, hF_eq, hS_eq, ha0_def, hb0_def, hd0_def]
    simpa only [decide_eq_true_eq] using
      coinK0_pos_alg R r hR hr0 hr9 t a0 b0 d0 (tab i).isNone (decide (i = a ∨ i = b))

private lemma coinMat_symVec_k1 {R n : Nat} (hR : 12 ≤ R) (hRN : R ≤ 2 ^ n)
    (H : Fin (2 ^ n) → (Fin n → Bool)) {a b : Fin R} (hab : isExactOnePairAt hRN H a b)
    (t : Nat) (x : SymState) (tab : Fin R → Option (Fin n → Bool)) (i : Fin R)
    (hcr : tabConsistent hRN H tab ∧ tabCard tab < 9) (hk1 : tabK a b tab = 1) :
    ∑ j : Fin R, ((ddraCoinBlock t tab i j : ℝ) : ℂ) *
        symVec hRN H a b x ((tab, (tab j).isSome), embedR hRN j, zeroBits n) =
      symVec hRN H a b (applyCoinExact (R : ℝ) t x) ((tab, (tab i).isSome), embedR hRN i, zeroBits n) := by
  set r := tabCard tab
  have hr_eq : tabCard tab = r := rfl
  have hr9 : r < 9 := hcr.2
  have hcards := filter_cards_of_tab hR hab.1 tab hr9
  have htype := tab_type_of_exactOnePair hRN H hab hcr.1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hRmr_cast : ((R - r : Nat) : ℝ) = (R : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
  have hF_ne0 : (Finset.univ.filter (fun j : Fin R => (tab j).isNone = true)).card ≠ 0 := by
    rw [hcards.1]; omega
  have hclean : isCleanTab tab := htype.1 (by omega)
  have hcb_eq : ddraCoinBlock t tab = cleanCoinBlock (fun j => (tab j).isNone) (cleanCos t) (cleanSin t) := by
    unfold ddraCoinBlock; rw [if_pos hclean]
  rw [hcb_eq]
  have hc1 := hcards.2.2.2.1 hk1
  have hc1_1 : (Finset.univ.filter (fun j : Fin R => (tab j).isNone = true ∧ ¬ (j = a ∨ j = b))).card = R - 1 - r := hc1.1
  have hc1_2 : (Finset.univ.filter (fun j : Fin R => (tab j).isNone = true ∧ (j = a ∨ j = b))).card = 1 := hc1.2.1
  have hc1_3 : (Finset.univ.filter (fun j : Fin R => (tab j).isSome = true ∧ ¬ (j = a ∨ j = b))).card = r - 1 := hc1.2.2.1
  have hc1_4 : (Finset.univ.filter (fun j : Fin R => (tab j).isSome = true ∧ (j = a ∨ j = b))).card = 1 := hc1.2.2.2
  have hr1 : 1 ≤ r := by
    have : 0 < (Finset.univ.filter (fun j : Fin R => (tab j).isSome = true ∧ (j = a ∨ j = b))).card := by omega
    rcases Finset.card_pos.mp this with ⟨j, hj⟩
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hr_le8 : (r : ℝ) ≤ 8 := by exact_mod_cast (by omega : r ≤ 8)
  have hR_ge12 : (12 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hpos2 : 0 < (R : ℝ) - (r : ℝ) := by linarith
  set C1 : ℝ := 1 / (Real.sqrt (R : ℝ) * Real.sqrt ((2 * (R - 2).choose (r - 1) : Nat) : ℝ))
  set a1 := x.s1 ⟨r, hr9⟩ 0; set b1 := x.s1 ⟨r, hr9⟩ 1
  set d0 := x.s1 ⟨r, hr9⟩ 2; set d1 := x.s1 ⟨r, hr9⟩ 3
  have hRm1r_pos : (0 : ℝ) < ((R - 1 - r : Nat) : ℝ) := by
    have : 0 < R - 1 - r := by omega
    exact_mod_cast this
  have hRm1r_cast : ((R - 1 - r : Nat) : ℝ) = (R : ℝ) - 1 - (r : ℝ) := by
    have : ((R - 1 - r : Nat) : ℝ) = ((R - 1 : Nat) : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
    rw [this, Nat.cast_sub (by omega)]; ring
  set v : Fin R → ℝ := fun j =>
    if (tab j).isNone then
      if j = a ∨ j = b then b1 / Real.sqrt (R : ℝ)
      else a1 / Real.sqrt ((R - 1 - r : Nat) : ℝ)
    else
      if j = a ∨ j = b then d1
      else d0 / Real.sqrt ((r - 1 : Nat) : ℝ)
  have hsym_j : ∀ j : Fin R, symVec hRN H a b x ((tab, (tab j).isSome), embedR hRN j, zeroBits n) =
      ((C1 * v j : ℝ) : ℂ) := by
    intro j; unfold symVec
    have hlegj : isLegalIdx ((tab, (tab j).isSome), embedR hRN j, zeroBits n) := ⟨rfl, j.isLt, rfl⟩
    rw [dif_pos hlegj, dif_pos hcr]; dsimp only; congr 1
    have ha1_d : x.s1 ⟨r, hr9⟩ 0 = a1 := rfl
    have hb1_d : x.s1 ⟨r, hr9⟩ 1 = b1 := rfl
    have hd0_d : x.s1 ⟨r, hr9⟩ 2 = d0 := rfl
    have hd1_d : x.s1 ⟨r, hr9⟩ 3 = d1 := rfl
    simp only [fin_mk_embedR_val, hk1, show (1 : Nat) ≠ 0 by norm_num, ↓reduceIte, C1, v, hr_eq,
      ha1_d, hb1_d, hd0_d, hd1_d]
    have hsqR : Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) = (R : ℝ) := Real.mul_self_sqrt (le_of_lt hR_pos)
    split_ifs with hn habj
    · have hdiv : b1 / (R : ℝ) = (1 / Real.sqrt (R : ℝ)) * (b1 / Real.sqrt (R : ℝ)) := by
        rw [div_mul_div_comm, one_mul, hsqR]
      rw [hdiv]; ring
    · rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]; ring
    · ring
    · rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]; ring
  simp_rw [hsym_j, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  have hpull : ∑ j : Fin R, cleanCoinBlock (fun k => (tab k).isNone) (cleanCos t) (cleanSin t) i j * (C1 * v j) =
      C1 * ∑ j : Fin R, cleanCoinBlock (fun k => (tab k).isNone) (cleanCos t) (cleanSin t) i j * v j := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  rw [hpull]
  set F := Finset.univ.filter (fun j : Fin R => (tab j).isNone = true)
  set S := Finset.univ.filter (fun j : Fin R => (tab j).isNone = false)
  have hS_eq : S.card = r := by
    have : S = Finset.univ.filter (fun j : Fin R => (tab j).isSome = true) := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; cases tab j <;> simp
    rw [this]; exact hcards.2.1
  have hF_eq : F.card = R - r := hcards.1
  set uF : Fin R → ℝ := fun j => if (tab j).isNone = true then 1 / Real.sqrt (F.card : ℝ) else 0
  set uR : Fin R → ℝ := fun j => if (tab j).isNone = false then 1 / Real.sqrt (S.card : ℝ) else 0
  set u0 := Real.sqrt (((R : ℝ) - 1 - (r : ℝ)) / ((R : ℝ) - (r : ℝ)))
  set u1s := Real.sqrt ((R : ℝ) / ((R : ℝ) - (r : ℝ)))
  set w0 := Real.sqrt (((r : ℝ) - 1) / (r : ℝ))
  set w1 := Real.sqrt (1 / (r : ℝ))
  have hdotF : ∑ j : Fin R, uF j * v j = u0 * a1 + (u1s / (R : ℝ)) * b1 := by
    have hterm : ∀ j : Fin R, uF j * v j =
        (if (tab j).isNone = true ∧ (j = a ∨ j = b) then (1 / Real.sqrt (F.card : ℝ)) * (b1 / Real.sqrt (R : ℝ)) else 0) +
        (if (tab j).isNone = true ∧ ¬ (j = a ∨ j = b) then (1 / Real.sqrt (F.card : ℝ)) * (a1 / Real.sqrt ((R - 1 - r : Nat) : ℝ)) else 0) := by
      intro j; simp only [uF, v]; by_cases hn : (tab j).isNone = true <;> by_cases hj : j = a ∨ j = b <;> simp [hn, hj]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, hc1_1, hc1_2, hF_eq, hRmr_cast, hRm1r_cast]
    have h1 : (((R : ℝ) - 1 - (r : ℝ)) * ((1 / Real.sqrt ((R : ℝ) - (r : ℝ))) * (a1 / Real.sqrt ((R : ℝ) - 1 - (r : ℝ))))) =
        u0 * a1 := by
      have hnn1 : 0 ≤ (R : ℝ) - 1 - (r : ℝ) := by linarith
      have hsq1 : Real.sqrt ((R : ℝ) - 1 - (r : ℝ)) * Real.sqrt ((R : ℝ) - 1 - (r : ℝ)) = (R : ℝ) - 1 - (r : ℝ) := Real.mul_self_sqrt hnn1
      simp only [u0]; rw [Real.sqrt_div hnn1]
      have hne1 : Real.sqrt ((R : ℝ) - 1 - (r : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
      have hne2 : Real.sqrt ((R : ℝ) - (r : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos2)
      field_simp [hne1, hne2]
      linear_combination -a1 * Real.sqrt ((R : ℝ) - (r : ℝ)) * hsq1
    have h2 : ((1 : Nat) : ℝ) * ((1 / Real.sqrt ((R : ℝ) - (r : ℝ))) * (b1 / Real.sqrt (R : ℝ))) = (u1s / (R : ℝ)) * b1 := by
      have hsR : Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) = (R : ℝ) := Real.mul_self_sqrt (le_of_lt hR_pos)
      simp only [u1s]; rw [Real.sqrt_div (le_of_lt hR_pos)]
      have hneR : Real.sqrt (R : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hR_pos)
      have hneRr : Real.sqrt ((R : ℝ) - (r : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos2)
      rw [Nat.cast_one]; field_simp [hneR, hneRr, ne_of_gt hR_pos]
      linear_combination -b1 * Real.sqrt ((R : ℝ) - (r : ℝ)) * hsR
    rw [h1, h2]; ring
  have hdotR : ∑ j : Fin R, uR j * v j = w0 * d0 + w1 * d1 := by
    have hterm : ∀ j : Fin R, uR j * v j =
        (if (tab j).isSome = true ∧ (j = a ∨ j = b) then (1 / Real.sqrt (r : ℝ)) * d1 else 0) +
        (if (tab j).isSome = true ∧ ¬ (j = a ∨ j = b) then (1 / Real.sqrt (r : ℝ)) * (d0 / Real.sqrt ((r - 1 : Nat) : ℝ)) else 0) := by
      intro j; simp only [uR, v, hS_eq]
      cases htj : tab j <;> by_cases hj : j = a ∨ j = b <;> simp [htj, hj]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, hc1_3, hc1_4]
    have hrm1_cast : ((r - 1 : Nat) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
    rw [hrm1_cast]
    have h2 : ((1 : Nat) : ℝ) * ((1 / Real.sqrt (r : ℝ)) * d1) = w1 * d1 := by
      simp only [w1]; rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Nat.cast_one]; ring
    have h1 : ((r : ℝ) - 1) * ((1 / Real.sqrt (r : ℝ)) * (d0 / Real.sqrt ((r : ℝ) - 1))) = w0 * d0 := by
      by_cases hr_eq1 : r = 1
      · simp only [w0, hr_eq1, Nat.cast_one, sub_self, zero_div, Real.sqrt_zero, zero_mul]
      · have hpos1 : (0 : ℝ) < (r : ℝ) - 1 := by
          have : 1 < r := by omega
          have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast this
          linarith
        have hsq1 : Real.sqrt ((r : ℝ) - 1) * Real.sqrt ((r : ℝ) - 1) = (r : ℝ) - 1 := Real.mul_self_sqrt (le_of_lt hpos1)
        simp only [w0]; rw [Real.sqrt_div (le_of_lt hpos1)]
        have hne1 : Real.sqrt ((r : ℝ) - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos1)
        have hner : Real.sqrt (r : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr_pos)
        field_simp [hne1, hner]
        linear_combination -d0 * Real.sqrt (r : ℝ) * hsq1
    rw [h1, h2]; ring
  have hS_ne0 : S.card ≠ 0 := by omega
  conv_rhs => unfold symVec; rw [dif_pos ⟨rfl, i.isLt, rfl⟩, dif_pos hcr]
  dsimp only; congr 1
  simp only [fin_mk_embedR_val]
  unfold cleanCoinBlock
  rw [if_neg hF_ne0, if_neg hS_ne0]
  set cc := cleanCos t; set sc := cleanSin t
  have hu0_def : Real.sqrt (((R : ℝ) - 1 - (r : ℝ)) / ((R : ℝ) - (r : ℝ))) = u0 := rfl
  have hu1s_def : Real.sqrt ((R : ℝ) / ((R : ℝ) - (r : ℝ))) = u1s := rfl
  have hw0_def : Real.sqrt (((r : ℝ) - 1) / (r : ℝ)) = w0 := rfl
  have hw1_def : Real.sqrt (1 / (r : ℝ)) = w1 := rfl
  have ha1_def : x.s1 ⟨r, hr9⟩ 0 = a1 := rfl
  have hb1_def : x.s1 ⟨r, hr9⟩ 1 = b1 := rfl
  have hd0_def : x.s1 ⟨r, hr9⟩ 2 = d0 := rfl
  have hd1_def : x.s1 ⟨r, hr9⟩ 3 = d1 := rfl
  have hsum_eval : ∑ j : Fin R, ((if i = j then if (tab i).isNone = true then (-1 : ℝ) else 1 else 0) +
      ((cc + 1) * uF i + sc * uR i) * uF j + (-sc * uF i + (cc - 1) * uR i) * uR j) * v j =
      (if (tab i).isNone = true then -v i else v i) +
      ((cc + 1) * uF i + sc * uR i) * (u0 * a1 + (u1s / (R : ℝ)) * b1) +
      (-sc * uF i + (cc - 1) * uR i) * (w0 * d0 + w1 * d1) := by
    have h1 : ∀ j : Fin R, ((if i = j then if (tab i).isNone = true then (-1 : ℝ) else 1 else 0) +
        ((cc + 1) * uF i + sc * uR i) * uF j + (-sc * uF i + (cc - 1) * uR i) * uR j) * v j =
        (if j = i then (if (tab i).isNone = true then -v i else v i) else 0) +
        (((cc + 1) * uF i + sc * uR i) * (uF j * v j)) +
        (((-sc * uF i + (cc - 1) * uR i) * (uR j * v j))) := by
      intro j; by_cases hji : j = i
      · subst hji; split_ifs <;> ring
      · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hdotF, hdotR]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum_eval]
  have hu01 : u1s ^ 2 / (R : ℝ) = 1 - u0 ^ 2 := by
    have hnn1 : 0 ≤ (R : ℝ) - 1 - (r : ℝ) := by linarith only [hR_ge12, hr_le8]
    have hsq0 : u0 ^ 2 = ((R : ℝ) - 1 - (r : ℝ)) / ((R : ℝ) - (r : ℝ)) :=
      Real.sq_sqrt (div_nonneg hnn1 (le_of_lt hpos2))
    have hsq1 : u1s ^ 2 = (R : ℝ) / ((R : ℝ) - (r : ℝ)) :=
      Real.sq_sqrt (div_nonneg (le_of_lt hR_pos) (le_of_lt hpos2))
    rw [hsq0, hsq1, div_div, mul_comm ((R : ℝ) - (r : ℝ)), ← div_div, div_self (ne_of_gt hR_pos),
      eq_sub_iff_add_eq, ← add_div]
    have hnum : (1 : ℝ) + ((R : ℝ) - 1 - (r : ℝ)) = (R : ℝ) - (r : ℝ) := by ring
    rw [hnum, div_self (ne_of_gt hpos2)]
  have hw_id : w0 ^ 2 + w1 ^ 2 = 1 := by
    have hr1_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hsq0 : w0 ^ 2 = ((r : ℝ) - 1) / (r : ℝ) :=
      Real.sq_sqrt (div_nonneg (by linarith only [hr1_r]) (le_of_lt hr_pos))
    have hsq1 : w1 ^ 2 = 1 / (r : ℝ) :=
      Real.sq_sqrt (div_nonneg zero_le_one (le_of_lt hr_pos))
    rw [hsq0, hsq1, ← add_div]
    have hnum : ((r : ℝ) - 1) + 1 = (r : ℝ) := by ring
    rw [hnum, div_self (ne_of_gt hr_pos)]
  have hr_ne0 : r ≠ 0 := by omega
  have hcc_def : cleanCos t = cc := rfl
  have hsc_def : cleanSin t = sc := rfl
  simp only [hk1, show (1 : Nat) ≠ 0 by norm_num, ↓reduceIte, applyCoinExact, coinK1Exact, hr_eq, hr_ne0,
    C1, v, uF, uR, hF_eq, hS_eq, hu0_def, hu1s_def, hw0_def, hw1_def, ha1_def, hb1_def, hd0_def, hd1_def,
    hcc_def, hsc_def]
  have hneR : Real.sqrt (R : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hR_pos)
  by_cases hin : (tab i).isNone = true
  · simp only [hin, Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero, zero_add]
    by_cases hiab : i = a ∨ i = b
    · rw [if_pos hiab, if_pos hiab]
      have h1 : 1 / Real.sqrt ((R - r : Nat) : ℝ) = u1s / Real.sqrt (R : ℝ) := by
        rw [hRmr_cast]; simp only [u1s]
        rw [Real.sqrt_div (le_of_lt hR_pos), div_div, mul_comm (Real.sqrt ((R : ℝ) - (r : ℝ))), ← div_div,
          div_self hneR]
      rw [h1]
      have hsqR : Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) = (R : ℝ) := Real.mul_self_sqrt (le_of_lt hR_pos)
      have hnum : -b1 + (cc + 1) * u1s * (u0 * a1 + u1s / (R : ℝ) * b1) + -sc * u1s * (w0 * d0 + w1 * d1) =
          u1s * (cc * (u0 * a1 + u1s / (R : ℝ) * b1) - sc * (w0 * d0 + w1 * d1)) + u0 * -(-u1s * a1 + u0 * b1) := by
        linear_combination b1 * hu01
      calc 1 / (Real.sqrt (R : ℝ) * Real.sqrt ((2 * (R - 2).choose (r - 1) : Nat) : ℝ)) *
            (-(b1 / Real.sqrt (R : ℝ)) +
              (cc + 1) * (u1s / Real.sqrt (R : ℝ)) * (u0 * a1 + u1s / (R : ℝ) * b1) +
              -sc * (u1s / Real.sqrt (R : ℝ)) * (w0 * d0 + w1 * d1))
          = (-b1 + (cc + 1) * u1s * (u0 * a1 + u1s / (R : ℝ) * b1) + -sc * u1s * (w0 * d0 + w1 * d1)) /
              ((Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ)) * Real.sqrt ((2 * (R - 2).choose (r - 1) : Nat) : ℝ)) := by ring
        _ = (u1s * (cc * (u0 * a1 + u1s / (R : ℝ) * b1) - sc * (w0 * d0 + w1 * d1)) + u0 * -(-u1s * a1 + u0 * b1)) /
              ((R : ℝ) * Real.sqrt ((2 * (R - 2).choose (r - 1) : Nat) : ℝ)) := by rw [hnum, hsqR]
        _ = (u1s * (cc * (u0 * a1 + u1s / (R : ℝ) * b1) - sc * (w0 * d0 + w1 * d1)) + u0 * -(-u1s * a1 + u0 * b1)) /
              (R : ℝ) / Real.sqrt ((2 * (R - 2).choose (r - 1) : Nat) : ℝ) := by ring
    · rw [if_neg hiab, if_neg hiab]
      conv_rhs => rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
      have h1 : 1 / Real.sqrt ((R - r : Nat) : ℝ) = u0 / Real.sqrt ((R - 1 - r : Nat) : ℝ) := by
        rw [hRmr_cast, hRm1r_cast]; simp only [u0]
        have hpos1 : (0 : ℝ) < (R : ℝ) - 1 - (r : ℝ) := by linarith only [hR_ge12, hr_le8]
        rw [Real.sqrt_div (le_of_lt hpos1), div_div, mul_comm (Real.sqrt ((R : ℝ) - (r : ℝ))), ← div_div,
          div_self (ne_of_gt (Real.sqrt_pos.mpr hpos1))]
      rw [h1]
      have hnum : -a1 + (cc + 1) * u0 * (u0 * a1 + u1s / (R : ℝ) * b1) + -sc * u0 * (w0 * d0 + w1 * d1) =
          u0 * (cc * (u0 * a1 + u1s / (R : ℝ) * b1) - sc * (w0 * d0 + w1 * d1)) -
            u1s / (R : ℝ) * -(-u1s * a1 + u0 * b1) := by
        linear_combination a1 * hu01
      calc 1 / (Real.sqrt (R : ℝ) * Real.sqrt ((2 * (R - 2).choose (r - 1) : Nat) : ℝ)) *
            (-(a1 / Real.sqrt ((R - 1 - r : Nat) : ℝ)) +
              (cc + 1) * (u0 / Real.sqrt ((R - 1 - r : Nat) : ℝ)) * (u0 * a1 + u1s / (R : ℝ) * b1) +
              -sc * (u0 / Real.sqrt ((R - 1 - r : Nat) : ℝ)) * (w0 * d0 + w1 * d1))
          = (-a1 + (cc + 1) * u0 * (u0 * a1 + u1s / (R : ℝ) * b1) + -sc * u0 * (w0 * d0 + w1 * d1)) /
              (Real.sqrt (R : ℝ) * Real.sqrt ((2 * (R - 2).choose (r - 1) : Nat) : ℝ) * Real.sqrt ((R - 1 - r : Nat) : ℝ)) := by ring
        _ = (u0 * (cc * (u0 * a1 + u1s / (R : ℝ) * b1) - sc * (w0 * d0 + w1 * d1)) -
              u1s / (R : ℝ) * -(-u1s * a1 + u0 * b1)) /
              (Real.sqrt (R : ℝ) * Real.sqrt ((2 * (R - 2).choose (r - 1) : Nat) : ℝ) * Real.sqrt ((R - 1 - r : Nat) : ℝ)) := by rw [hnum]
        _ = (u0 * (cc * (u0 * a1 + u1s / (R : ℝ) * b1) - sc * (w0 * d0 + w1 * d1)) -
              u1s / (R : ℝ) * -(-u1s * a1 + u0 * b1)) / Real.sqrt (R : ℝ) /
              (Real.sqrt ((2 * (R - 2).choose (r - 1) : Nat) : ℝ) * Real.sqrt ((R - 1 - r : Nat) : ℝ)) := by ring
  · have hinf : (tab i).isNone = false := by cases h1 : tab i <;> simp [h1] at hin ⊢
    simp only [hinf, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, zero_add]
    by_cases hiab : i = a ∨ i = b
    · rw [if_pos hiab, if_pos hiab]
      have h1 : 1 / Real.sqrt (r : ℝ) = w1 := by
        simp only [w1]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      rw [h1]
      have hnum : d1 + sc * w1 * (u0 * a1 + u1s / (R : ℝ) * b1) + (cc - 1) * w1 * (w0 * d0 + w1 * d1) =
          w1 * (sc * (u0 * a1 + u1s / (R : ℝ) * b1) + cc * (w0 * d0 + w1 * d1)) + w0 * (-w1 * d0 + w0 * d1) := by
        linear_combination -d1 * hw_id
      calc 1 / (Real.sqrt (R : ℝ) * Real.sqrt ((2 * (R - 2).choose (r - 1) : Nat) : ℝ)) *
            (d1 + sc * w1 * (u0 * a1 + u1s / (R : ℝ) * b1) + (cc - 1) * w1 * (w0 * d0 + w1 * d1))
          = (d1 + sc * w1 * (u0 * a1 + u1s / (R : ℝ) * b1) + (cc - 1) * w1 * (w0 * d0 + w1 * d1)) /
              (Real.sqrt (R : ℝ) * Real.sqrt ((2 * (R - 2).choose (r - 1) : Nat) : ℝ)) := by ring
        _ = (w1 * (sc * (u0 * a1 + u1s / (R : ℝ) * b1) + cc * (w0 * d0 + w1 * d1)) + w0 * (-w1 * d0 + w0 * d1)) /
              (Real.sqrt (R : ℝ) * Real.sqrt ((2 * (R - 2).choose (r - 1) : Nat) : ℝ)) := by rw [hnum]
        _ = (w1 * (sc * (u0 * a1 + u1s / (R : ℝ) * b1) + cc * (w0 * d0 + w1 * d1)) + w0 * (-w1 * d0 + w0 * d1)) /
              Real.sqrt (R : ℝ) / Real.sqrt ((2 * (R - 2).choose (r - 1) : Nat) : ℝ) := by ring
    · rw [if_neg hiab, if_neg hiab]
      conv_rhs => rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
      have hjs_i : (tab i).isSome = true := by cases h1 : tab i <;> simp [h1] at hinf ⊢
      have hr2 : 2 ≤ r := by
        have : 0 < (Finset.univ.filter (fun j : Fin R => (tab j).isSome = true ∧ ¬ (j = a ∨ j = b))).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hjs_i, hiab⟩⟩
        omega
      have h1 : 1 / Real.sqrt (r : ℝ) = w0 / Real.sqrt ((r - 1 : Nat) : ℝ) := by
        rw [Nat.cast_sub hr1, Nat.cast_one]; simp only [w0]
        have hr2_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        have hpos1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hr2_r]
        rw [Real.sqrt_div (le_of_lt hpos1), div_div, mul_comm (Real.sqrt (r : ℝ)), ← div_div,
          div_self (ne_of_gt (Real.sqrt_pos.mpr hpos1))]
      rw [h1]
      have hnum : d0 + sc * w0 * (u0 * a1 + u1s / (R : ℝ) * b1) + (cc - 1) * w0 * (w0 * d0 + w1 * d1) =
          w0 * (sc * (u0 * a1 + u1s / (R : ℝ) * b1) + cc * (w0 * d0 + w1 * d1)) - w1 * (-w1 * d0 + w0 * d1) := by
        linear_combination -d0 * hw_id
      calc 1 / (Real.sqrt (R : ℝ) * Real.sqrt ((2 * (R - 2).choose (r - 1) : Nat) : ℝ)) *
            (d0 / Real.sqrt ((r - 1 : Nat) : ℝ) +
              sc * (w0 / Real.sqrt ((r - 1 : Nat) : ℝ)) * (u0 * a1 + u1s / (R : ℝ) * b1) +
              (cc - 1) * (w0 / Real.sqrt ((r - 1 : Nat) : ℝ)) * (w0 * d0 + w1 * d1))
          = (d0 + sc * w0 * (u0 * a1 + u1s / (R : ℝ) * b1) + (cc - 1) * w0 * (w0 * d0 + w1 * d1)) /
              (Real.sqrt (R : ℝ) * Real.sqrt ((2 * (R - 2).choose (r - 1) : Nat) : ℝ) * Real.sqrt ((r - 1 : Nat) : ℝ)) := by ring
        _ = (w0 * (sc * (u0 * a1 + u1s / (R : ℝ) * b1) + cc * (w0 * d0 + w1 * d1)) - w1 * (-w1 * d0 + w0 * d1)) /
              (Real.sqrt (R : ℝ) * Real.sqrt ((2 * (R - 2).choose (r - 1) : Nat) : ℝ) * Real.sqrt ((r - 1 : Nat) : ℝ)) := by rw [hnum]
        _ = (w0 * (sc * (u0 * a1 + u1s / (R : ℝ) * b1) + cc * (w0 * d0 + w1 * d1)) - w1 * (-w1 * d0 + w0 * d1)) /
              Real.sqrt (R : ℝ) / (Real.sqrt ((2 * (R - 2).choose (r - 1) : Nat) : ℝ) * Real.sqrt ((r - 1 : Nat) : ℝ)) := by ring

private lemma coinMat_symVec_k2 {R n : Nat} (hR : 12 ≤ R) (hRN : R ≤ 2 ^ n)
    (H : Fin (2 ^ n) → (Fin n → Bool)) {a b : Fin R} (hab : isExactOnePairAt hRN H a b)
    (t : Nat) (x : SymState) (tab : Fin R → Option (Fin n → Bool)) (i : Fin R)
    (hcr : tabConsistent hRN H tab ∧ tabCard tab < 9) (hk2 : tabK a b tab = 2) :
    ∑ j : Fin R, ((ddraCoinBlock t tab i j : ℝ) : ℂ) *
        symVec hRN H a b x ((tab, (tab j).isSome), embedR hRN j, zeroBits n) =
      symVec hRN H a b (applyCoinExact (R : ℝ) t x) ((tab, (tab i).isSome), embedR hRN i, zeroBits n) := by
  set r := tabCard tab
  have hr_eq : tabCard tab = r := rfl
  have hr9 : r < 9 := hcr.2
  have hcards := filter_cards_of_tab hR hab.1 tab hr9
  have htype := tab_type_of_exactOnePair hRN H hab hcr.1
  have hF_ne0 : (Finset.univ.filter (fun j : Fin R => (tab j).isNone = true)).card ≠ 0 := by
    rw [hcards.1]; omega
  have h1p := htype.2 hk2
  have hex1p : ∃ a' b' : Fin R, isOnePairTab tab a' b' := ⟨a, b, h1p.2⟩
  have ha_eq : Classical.choose hex1p = a :=
    (isOnePairTab_unique (Classical.choose_spec (Classical.choose_spec hex1p)) h1p.2).1
  have hb_eq : Classical.choose (Classical.choose_spec hex1p) = b :=
    (isOnePairTab_unique (Classical.choose_spec (Classical.choose_spec hex1p)) h1p.2).2
  have hc2 := hcards.2.2.2.2 hk2
  have hr2 : 2 ≤ r := by
    have : 2 ≤ (Finset.univ.filter (fun j : Fin R => (tab j).isSome = true ∧ (j = a ∨ j = b))).card := by omega
    have hsub : Finset.univ.filter (fun j : Fin R => (tab j).isSome = true ∧ (j = a ∨ j = b)) ⊆
        Finset.univ.filter (fun j : Fin R => (tab j).isSome = true) :=
      fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
    exact le_trans this (Finset.card_le_card hsub)
  set F := Finset.univ.filter (fun j : Fin R => (tab j).isNone = true)
  set O := Finset.univ.filter (fun j : Fin R => (tab j).isSome = true ∧ j ≠ a ∧ j ≠ b)
  have hF_eq : F.card = R - r := hcards.1
  have hO_eq : O.card = r - 2 := hc2.1
  have hcb_eq : ddraCoinBlock t tab =
      rank3OrthBlock (fun idx j =>
        match idx with
        | 0 => if (tab j).isNone then 1 / Real.sqrt (F.card : ℝ) else 0
        | 1 => if (tab j).isSome ∧ j ≠ a ∧ j ≠ b ∧ 0 < O.card then 1 / Real.sqrt (O.card : ℝ) else 0
        | 2 => if j = a ∨ j = b then 1 / Real.sqrt 2 else 0)
        (markedMat3 t (decide (0 < O.card))) := by
    unfold ddraCoinBlock
    rw [if_neg h1p.1, dif_pos hex1p]; dsimp only
    have hpair : ∀ (a' b' : Fin R), a' = a → b' = b →
        (let F' := Finset.univ.filter (fun j : Fin R => (tab j).isNone = true)
         let O' := Finset.univ.filter (fun j : Fin R => (tab j).isSome = true ∧ j ≠ a' ∧ j ≠ b')
         if F'.card = 0 then fun i j : Fin R => if i = j then (1 : ℝ) else 0
         else rank3OrthBlock (fun idx j =>
           match idx with
           | 0 => if (tab j).isNone then 1 / Real.sqrt (F'.card : ℝ) else 0
           | 1 => if (tab j).isSome ∧ j ≠ a' ∧ j ≠ b' ∧ 0 < O'.card then 1 / Real.sqrt (O'.card : ℝ) else 0
           | 2 => if j = a' ∨ j = b' then 1 / Real.sqrt 2 else 0)
           (markedMat3 t (decide (0 < O'.card)))) =
        rank3OrthBlock (fun idx j =>
          match idx with
          | 0 => if (tab j).isNone then 1 / Real.sqrt (F.card : ℝ) else 0
          | 1 => if (tab j).isSome ∧ j ≠ a ∧ j ≠ b ∧ 0 < O.card then 1 / Real.sqrt (O.card : ℝ) else 0
          | 2 => if j = a ∨ j = b then 1 / Real.sqrt 2 else 0)
          (markedMat3 t (decide (0 < O.card))) := by
      rintro a' b' rfl rfl; dsimp only; rw [if_neg hF_ne0]
    exact hpair _ _ ha_eq hb_eq
  rw [hcb_eq]
  set e : Fin 3 → Fin R → ℝ := fun idx j =>
    match idx with
    | 0 => if (tab j).isNone then 1 / Real.sqrt (F.card : ℝ) else 0
    | 1 => if (tab j).isSome ∧ j ≠ a ∧ j ≠ b ∧ 0 < O.card then 1 / Real.sqrt (O.card : ℝ) else 0
    | 2 => if j = a ∨ j = b then 1 / Real.sqrt 2 else 0
  set C2 : ℝ := 1 / ((R : ℝ) * Real.sqrt (((R - 2).choose (r - 2) : Nat) : ℝ))
  set ff := x.s2 ⟨r, hr9⟩ 0; set r1 := x.s2 ⟨r, hr9⟩ 1; set r2 := x.s2 ⟨r, hr9⟩ 2
  have hff_d : x.s2 ⟨r, hr9⟩ 0 = ff := rfl
  have hr1_d : x.s2 ⟨r, hr9⟩ 1 = r1 := rfl
  have hr2_d : x.s2 ⟨r, hr9⟩ 2 = r2 := rfl
  have hab_s := tabK_eq_2_iff.mp hk2
  have hsym_j : ∀ j : Fin R, symVec hRN H a b x ((tab, (tab j).isSome), embedR hRN j, zeroBits n) =
      ((C2 * (ff * e 0 j + r1 * e 1 j + r2 * e 2 j) : ℝ) : ℂ) := by
    intro j; unfold symVec
    have hlegj : isLegalIdx ((tab, (tab j).isSome), embedR hRN j, zeroBits n) := ⟨rfl, j.isLt, rfl⟩
    rw [dif_pos hlegj, dif_pos hcr]; dsimp only; congr 1
    simp only [fin_mk_embedR_val, hk2, show (2 : Nat) ≠ 0 by norm_num, show (2 : Nat) ≠ 1 by norm_num, ↓reduceIte,
      C2, e, hF_eq, hO_eq, hr_eq, hff_d, hr1_d, hr2_d]
    by_cases hn : (tab j).isNone = true
    · have hjs : (tab j).isSome = false := by cases h : tab j <;> simp [h] at hn ⊢
      have hjab : ¬ (j = a ∨ j = b) := by rintro (rfl | rfl) <;> simp [hab_s] at hjs
      simp only [hn, hjs, hjab, Bool.false_eq_true, false_and, ↓reduceIte, mul_zero, add_zero]
      rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]; ring
    · have hjs : (tab j).isSome = true := by cases h : tab j <;> simp [h] at hn ⊢
      have hnf : (tab j).isNone = false := by cases h : tab j <;> simp [h] at hn ⊢
      by_cases hjab : j = a ∨ j = b
      · have hnot1 : ¬ ((tab j).isSome = true ∧ j ≠ a ∧ j ≠ b ∧ 0 < r - 2) := by
          rintro ⟨_, h1, h2, _⟩; rcases hjab with rfl | rfl <;> contradiction
        simp only [hnf, Bool.false_eq_true, hjab, hnot1, ↓reduceIte, mul_zero, zero_add, add_zero]
        rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]; ring
      · have hne : j ≠ a ∧ j ≠ b := not_or.mp hjab
        have hO_pos : 0 < r - 2 := by
          rw [← hO_eq]; exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjs, hne.1, hne.2⟩⟩
        simp only [hnf, Bool.false_eq_true, ne_eq, hjs, hne.1, hne.2, hO_pos, not_false_eq_true,
          or_self, and_self, true_and, and_true, ↓reduceIte, mul_zero, zero_add, add_zero]
        rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]; ring
  simp_rw [hsym_j, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  set A := markedMat3 t (decide (0 < O.card))
  have he_gram : ∀ p1 p2 : Fin 3, ∑ j : Fin R, e p1 j * e p2 j =
      if p1 = p2 then (if p1 = 1 ∧ O.card = 0 then 0 else 1) else 0 := by
    have hab_ne : a ≠ b := ne_of_lt hab.1
    intro p1 p2; fin_cases p1 <;> fin_cases p2 <;> simp only [Fin.mk_eq_mk, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have h1 : ∀ j : Fin R, e 0 j * e 0 j = if (tab j).isNone = true then 1 / (F.card : ℝ) else 0 := fun j => by
        simp only [e]; split_ifs
        · rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
        · ring
      simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hF_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hF_ne0)
      change (F.card : ℝ) * (1 / (F.card : ℝ)) = 1; field_simp [ne_of_gt hF_pos]
    · apply Finset.sum_eq_zero; intro j _; simp only [e]; cases tab j <;> simp
    · apply Finset.sum_eq_zero; intro j _; simp only [e]
      by_cases hj : j = a ∨ j = b
      · rcases hj with rfl | rfl <;> (cases h : tab _ <;> simp_all)
      · simp [hj]
    · apply Finset.sum_eq_zero; intro j _; simp only [e]; cases tab j <;> simp
    · by_cases hO0 : O.card = 0
      · simp [e, hO0]
      · simp only [hO0, and_false, ↓reduceIte]
        have hO_pos : (0 : ℝ) < (O.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hO0)
        have h1 : ∀ j : Fin R, e 1 j * e 1 j = if (tab j).isSome ∧ j ≠ a ∧ j ≠ b then 1 / (O.card : ℝ) else 0 := fun j => by
          simp only [e, Nat.pos_of_ne_zero hO0, and_true]; split_ifs
          · rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (le_of_lt hO_pos)]
          · ring
        simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        change (O.card : ℝ) * (1 / (O.card : ℝ)) = 1; field_simp [ne_of_gt hO_pos]
    · apply Finset.sum_eq_zero; intro j _; simp only [e]
      by_cases hj : j = a ∨ j = b
      · rcases hj with rfl | rfl <;> simp
      · simp [hj]
    · apply Finset.sum_eq_zero; intro j _; simp only [e]
      by_cases hj : j = a ∨ j = b
      · rcases hj with rfl | rfl <;> (cases h : tab _ <;> simp_all)
      · simp [hj]
    · apply Finset.sum_eq_zero; intro j _; simp only [e]
      by_cases hj : j = a ∨ j = b
      · rcases hj with rfl | rfl <;> simp
      · simp [hj]
    · have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [h21, false_and, ↓reduceIte]
      have h1 : ∀ j : Fin R, e 2 j * e 2 j = (if j = a then (1 / 2 : ℝ) else 0) + (if j = b then 1 / 2 else 0) := fun j => by
        simp only [e]; by_cases hja : j = a
        · subst hja; simp only [true_or, ↓reduceIte, hab_ne]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]; ring
        · by_cases hjb : j = b
          · subst hjb; simp only [or_true, ↓reduceIte, hja]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]; ring
          · simp [hja, hjb]
      simp_rw [h1, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
  set w : Fin 3 → ℝ := fun idx => match idx with | 0 => ff | 1 => r1 | 2 => r2
  have hrank3_apply : ∑ j : Fin R, rank3OrthBlock e A i j * (C2 * (ff * e 0 j + r1 * e 1 j + r2 * e 2 j)) =
      C2 * ∑ p1 : Fin 3, (∑ p2 : Fin 3, A p1 p2 * w p2) * e p1 i := by
    have hpull : ∀ j, rank3OrthBlock e A i j * (C2 * (ff * e 0 j + r1 * e 1 j + r2 * e 2 j)) =
        C2 * (rank3OrthBlock e A i j * (∑ c : Fin 3, w c * e c j)) := fun j => by
      simp only [Fin.sum_univ_three, w]; ring
    simp_rw [hpull, ← Finset.mul_sum]; congr 1
    unfold rank3OrthBlock
    have h1 : ∀ j : Fin R,
        ((if i = j then 1 else 0) + ∑ p1 : Fin 3, ∑ p2 : Fin 3, (A p1 p2 - if p1 = p2 then 1 else 0) * e p1 i * e p2 j) *
          (∑ c : Fin 3, w c * e c j) =
        (if j = i then ∑ c : Fin 3, w c * e c i else 0) +
        ∑ p1 : Fin 3, ∑ p2 : Fin 3, ∑ c : Fin 3,
          ((A p1 p2 - if p1 = p2 then 1 else 0) * e p1 i * w c) * (e p2 j * e c j) := by
      intro j
      have hdist : (∑ p1 : Fin 3, ∑ p2 : Fin 3, (A p1 p2 - if p1 = p2 then 1 else 0) * e p1 i * e p2 j) *
          (∑ c : Fin 3, w c * e c j) =
          ∑ p1 : Fin 3, ∑ p2 : Fin 3, ∑ c : Fin 3,
            ((A p1 p2 - if p1 = p2 then 1 else 0) * e p1 i * w c) * (e p2 j * e c j) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro p1 _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro p2 _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]; rw [← hdist]; ring
      · have hij : i ≠ j := Ne.symm hji; simp only [hji, hij, ↓reduceIte, zero_add, zero_mul]; exact hdist
    simp_rw [h1, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsw : ∑ j : Fin R, ∑ p1 : Fin 3, ∑ p2 : Fin 3, ∑ c : Fin 3,
        ((A p1 p2 - if p1 = p2 then 1 else 0) * e p1 i * w c) * (e p2 j * e c j) =
        ∑ p1 : Fin 3, ∑ p2 : Fin 3, (A p1 p2 - if p1 = p2 then 1 else 0) * w p2 * e p1 i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p2 _
      rw [Finset.sum_comm]
      have hc_sum : ∀ c : Fin 3, ∑ j : Fin R,
          ((A p1 p2 - if p1 = p2 then 1 else 0) * e p1 i * w c) * (e p2 j * e c j) =
          if p2 = c then (A p1 p2 - if p1 = p2 then 1 else 0) * w p2 * e p1 i else 0 := by
        intro c; rw [← Finset.mul_sum, he_gram p2 c]
        by_cases hpc : p2 = c
        · subst hpc; simp only [↓reduceIte]
          by_cases h10 : p2 = 1 ∧ O.card = 0
          · rw [if_pos h10]
            have hA0 : A p1 p2 = if p1 = p2 then 1 else 0 := by
              simp only [A, show decide (0 < O.card) = false by simp [h10.2]]
              exact markedMat3_r2_fixes_1 t p1 p2 (Or.inr h10.1)
            rw [hA0]; ring
          · rw [if_neg h10]; ring
        · simp [hpc]
      simp_rw [hc_sum]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsw]
    have hrew : (∑ c : Fin 3, w c * e c i) = ∑ p1 : Fin 3, (∑ p2 : Fin 3, (if p1 = p2 then 1 else 0) * w p2) * e p1 i := by
      apply Finset.sum_congr rfl; intro p1 _
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hrew, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p1 _
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p2 _; ring
  rw [hrank3_apply]
  conv_rhs => unfold symVec; rw [dif_pos ⟨rfl, i.isLt, rfl⟩, dif_pos hcr]
  dsimp only; congr 1
  simp only [fin_mk_embedR_val]
  have hA_eq_coinK2 :
      (∑ p2 : Fin 3, A 0 p2 * w p2) = (coinK2 t r ff r1 r2).1 ∧
      (∑ p2 : Fin 3, A 1 p2 * w p2) = (coinK2 t r ff r1 r2).2.1 ∧
      (∑ p2 : Fin 3, A 2 p2 * w p2) = (coinK2 t r ff r1 r2).2.2 := by
    have hdec : decide (0 < O.card) = decide (3 ≤ r) := by
      congr 1; simp only [eq_iff_iff]; omega
    simp only [A, hdec, markedMat3, coinK2, show ¬ r < 2 by omega, ↓reduceIte,
      Fin.sum_univ_three, w, decide_eq_true_eq]
    by_cases h2 : t = 2
    · rw [if_pos h2, if_pos h2]; refine ⟨by ring, by ring, by ring⟩
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : t = 3 ∧ 3 ≤ r
      · rw [if_pos h3, if_pos h3]; refine ⟨by ring, by ring, by ring⟩
      · rw [if_neg h3, if_neg h3]
        by_cases h4 : t = 4 ∧ 3 ≤ r
        · rw [if_pos h4, if_pos h4]; refine ⟨by ring, by ring, by ring⟩
        · rw [if_neg h4, if_neg h4]
          by_cases h6 : t = 6
          · rw [if_pos h6, if_pos h6]; refine ⟨by ring, by ring, by ring⟩
          · rw [if_neg h6, if_neg h6]; refine ⟨by simp, by simp, by simp⟩
  rw [Fin.sum_univ_three, hA_eq_coinK2.1, hA_eq_coinK2.2.1, hA_eq_coinK2.2.2]
  simp only [hk2, show (2 : Nat) ≠ 0 by norm_num, show (2 : Nat) ≠ 1 by norm_num, ↓reduceIte,
    applyCoinExact, C2, e, hF_eq, hO_eq, hr_eq, hff_d, hr1_d, hr2_d]
  by_cases hn : (tab i).isNone = true
  · have hjs : (tab i).isSome = false := by cases h : tab i <;> simp [h] at hn ⊢
    have hjab : ¬ (i = a ∨ i = b) := by rintro (rfl | rfl) <;> simp [hab_s] at hjs
    simp only [hn, hjs, hjab, Bool.false_eq_true, false_and, ↓reduceIte, mul_zero, add_zero]
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]; ring
  · have hjs : (tab i).isSome = true := by cases h : tab i <;> simp [h] at hn ⊢
    have hnf : (tab i).isNone = false := by cases h : tab i <;> simp [h] at hn ⊢
    by_cases hjab : i = a ∨ i = b
    · have hnot1 : ¬ ((tab i).isSome = true ∧ i ≠ a ∧ i ≠ b ∧ 0 < r - 2) := by
        rintro ⟨_, h1, h2, _⟩; rcases hjab with rfl | rfl <;> contradiction
      simp only [hnf, Bool.false_eq_true, hjab, hnot1, ↓reduceIte, mul_zero, zero_add, add_zero]
      rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]; ring
    · have hne : i ≠ a ∧ i ≠ b := not_or.mp hjab
      have hO_pos : 0 < r - 2 := by
        rw [← hO_eq]; exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hjs, hne.1, hne.2⟩⟩
      simp only [hnf, Bool.false_eq_true, ne_eq, hjs, hne.1, hne.2, hO_pos, not_false_eq_true,
        or_self, and_self, true_and, and_true, ↓reduceIte, mul_zero, zero_add, add_zero]
      rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]; ring

/-- **Exact Coin Matrix Equivalence:**
    For EVERY `H` with `isExactOnePairAt hRN H a b`, EVERY `t`, and EVERY `x : SymState`,
    `coinMat t *ᵥ symVec hRN H a b x = symVec hRN H a b (applyCoinExact R t x)`! -/
lemma coinMat_symVec_eq {R n : Nat} (hR : 12 ≤ R) (hRN : R ≤ 2 ^ n)
    (H : Fin (2 ^ n) → (Fin n → Bool)) {a b : Fin R} (hab : isExactOnePairAt hRN H a b)
    (t : Nat) (x : SymState) :
    coinMat t *ᵥ symVec hRN H a b x = symVec hRN H a b (applyCoinExact (R : ℝ) t x) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, coinMat, of_apply]
  by_cases hp : isLegalIdx p
  · set tab := p.1.1
    set i : Fin R := ⟨p.2.1.val, hp.2.1⟩
    let mkLegal : Fin R → DdraIdx R n := fun j => ((tab, (tab j).isSome), embedR hRN j, zeroBits n)
    have hmk_inj : Function.Injective mkLegal := fun j₁ j₂ h => Fin.ext (congrArg (fun z => z.2.1.val) h)
    have hp_eq : p = mkLegal i := by
      rcases p with ⟨⟨pt, ptag⟩, px, py⟩
      exact Prod.ext (Prod.ext rfl hp.2.2) (Prod.ext (Fin.ext rfl) hp.1)
    have hsum_collapse : ∑ q : DdraIdx R n,
        (if hp' : isLegalIdx p then if hq : isLegalIdx q then if p.1.1 = q.1.1 then
          ((ddraCoinBlock t p.1.1 ⟨p.2.1.val, hp'.2.1⟩ ⟨q.2.1.val, hq.2.1⟩ : ℝ) : ℂ) else 0 else 0
          else if p = q then 1 else 0) * symVec hRN H a b x q =
        ∑ j : Fin R, ((ddraCoinBlock t tab i j : ℝ) : ℂ) * symVec hRN H a b x (mkLegal j) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkLegal))]
      · rw [Finset.sum_image (fun j₁ _ j₂ _ h => hmk_inj h)]
        apply Finset.sum_congr rfl; intro j _
        have hq : isLegalIdx (mkLegal j) := ⟨rfl, j.isLt, rfl⟩
        rw [dif_pos hp, dif_pos hq]
        have hteq : p.1.1 = (mkLegal j).1.1 := rfl
        rw [if_pos hteq]; rfl
      · intro q _ hnot
        by_cases hq : isLegalIdx q
        · by_cases hqt : tab = q.1.1
          · exfalso; apply hnot
            refine Finset.mem_image.mpr ⟨⟨q.2.1.val, hq.2.1⟩, Finset.mem_univ _, ?_⟩
            rcases q with ⟨⟨qt, qtag⟩, qx, qy⟩
            dsimp only [mkLegal] at *
            subst hqt
            exact Prod.ext (Prod.ext rfl hq.2.2.symm) (Prod.ext (Fin.ext rfl) hq.1.symm)
          · have hqt' : p.1.1 ≠ q.1.1 := hqt
            rw [dif_pos hp, dif_pos hq, if_neg hqt', zero_mul]
        · rw [dif_pos hp, dif_neg hq, zero_mul]
    rw [hsum_collapse]
    by_cases hcr : tabConsistent hRN H tab ∧ tabCard tab < 9
    · have hk_le2 : tabK a b tab ≤ 2 := by unfold tabK; split_ifs <;> omega
      have hk_cases : tabK a b tab = 0 ∨ tabK a b tab = 1 ∨ tabK a b tab = 2 := by omega
      rw [hp_eq]
      rcases hk_cases with hk0 | hk1 | hk2
      · exact coinMat_symVec_k0 hR hRN H hab t x tab i hcr hk0
      · exact coinMat_symVec_k1 hR hRN H hab t x tab i hcr hk1
      · exact coinMat_symVec_k2 hR hRN H hab t x tab i hcr hk2
    · conv_rhs => unfold symVec; rw [dif_pos hp, dif_neg hcr]
      apply Finset.sum_eq_zero; intro j _
      unfold symVec
      have hlegj : isLegalIdx (mkLegal j) := ⟨rfl, j.isLt, rfl⟩
      rw [dif_pos hlegj, dif_neg hcr, mul_zero]
  · conv_rhs => unfold symVec; rw [dif_neg hp]
    have hterm : ∀ q : DdraIdx R n,
        (if hp' : isLegalIdx p then if hq : isLegalIdx q then if p.1.1 = q.1.1 then
          ((ddraCoinBlock t p.1.1 ⟨p.2.1.val, hp'.2.1⟩ ⟨q.2.1.val, hq.2.1⟩ : ℝ) : ℂ) else 0 else 0
          else if p = q then 1 else 0) * symVec hRN H a b x q = 0 := by
      intro q; rw [dif_neg hp]
      by_cases hpq : p = q
      · subst hpq; unfold symVec; rw [dif_neg hp, mul_zero]
      · simp [hpq]
    simp_rw [hterm, Finset.sum_const_zero]

/-! ### Part 4: 8-Step Exact Evolution Induction & Per-`H` Readout Lower Bound -/

/-- Support invariant: `exactState R t` is identically `0` on all `r > t`. -/
lemma exactState_support_gt (R : ℝ) : ∀ t : Nat, ∀ r : Fin 9, t < r.val →
    (∀ p : Fin 3, (exactState R t).s0 r p = 0 ∧ (exactState R t).s2 r p = 0) ∧
    (∀ p : Fin 4, (exactState R t).s1 r p = 0) := by
  intro t
  induction t with
  | zero =>
    intro r hr
    refine ⟨fun p => ⟨?_, rfl⟩, fun p => rfl⟩
    unfold exactState initExact; dsimp only
    rw [if_neg (by omega)]
  | succ t ih =>
    intro r hr
    have hk0z : ∀ r' : Fin 9, t < r'.val → coinK0Exact R t r'.val
        ((exactState R t).s0 r' 0) ((exactState R t).s0 r' 1) ((exactState R t).s0 r' 2) = (0, 0, 0) := by
      intro r' hr'; have h := ih r' hr'
      rw [(h.1 0).1, (h.1 1).1, (h.1 2).1]; unfold coinK0Exact; simp
    have hk1z : ∀ r' : Fin 9, t < r'.val → coinK1Exact R t r'.val
        ((exactState R t).s1 r' 0) ((exactState R t).s1 r' 1) ((exactState R t).s1 r' 2) ((exactState R t).s1 r' 3) = (0, 0, 0, 0) := by
      intro r' hr'; have h := ih r' hr'
      rw [h.2 0, h.2 1, h.2 2, h.2 3]; unfold coinK1Exact; split_ifs <;> simp
    have hk2z : ∀ r' : Fin 9, t < r'.val → coinK2 t r'.val
        ((exactState R t).s2 r' 0) ((exactState R t).s2 r' 1) ((exactState R t).s2 r' 2) = (0, 0, 0) := by
      intro r' hr'; have h := ih r' hr'
      rw [(h.1 0).2, (h.1 1).2, (h.1 2).2]; unfold coinK2; split_ifs <;> simp
    refine ⟨fun p => ⟨?_, ?_⟩, fun p => ?_⟩
    · fin_cases p <;> simp only [exactState, stepExact, toggleSym, applyCoinExact]
      · split_ifs with h
        · rw [hk0z ⟨r.val + 1, h⟩ (by dsimp only; omega)]
        · rfl
      · split_ifs with h
        · rw [hk1z ⟨r.val + 1, h⟩ (by dsimp only; omega)]
        · rfl
      · split_ifs with h
        · rw [hk0z ⟨r.val - 1, by omega⟩ (by dsimp only; omega)]
        · rfl
    · fin_cases p <;> simp only [exactState, stepExact, toggleSym, applyCoinExact]
      · split_ifs with h
        · rw [hk2z ⟨r.val + 1, h.1⟩ (by dsimp only; omega)]
        · rfl
      · split_ifs with h
        · rw [hk2z ⟨r.val - 1, by omega⟩ (by dsimp only; omega)]
        · rfl
      · split_ifs with h
        · rw [hk1z ⟨r.val - 1, by omega⟩ (by dsimp only; omega)]
        · rfl
    · fin_cases p <;> simp only [exactState, stepExact, toggleSym, applyCoinExact]
      · split_ifs with h
        · rw [hk1z ⟨r.val + 1, h.1⟩ (by dsimp only; omega)]
        · rfl
      · split_ifs with h
        · rw [hk2z ⟨r.val + 1, h.1⟩ (by dsimp only; omega)]
        · rfl
      · split_ifs with h
        · rw [hk1z ⟨r.val - 1, by omega⟩ (by dsimp only; omega)]
        · rfl
      · split_ifs with h
        · rw [hk0z ⟨r.val - 1, by omega⟩ (by dsimp only; omega)]
        · rfl

private lemma applyCoinExact_0_initExact (R : ℝ) (hR : 12 ≤ R) :
    applyCoinExact R 0 (initExact R) = initExact R := by
  have hR_pos : (0 : ℝ) < R := by linarith
  have hu1 : Real.sqrt (2 * R / (R - ((0 : Nat) : ℝ))) = Real.sqrt 2 := by
    simp only [Nat.cast_zero, sub_zero]; rw [mul_div_cancel_right₀ _ (ne_of_gt hR_pos)]
  have hu0_eq : Real.sqrt ((R - 2 - ((0 : Nat) : ℝ)) / (R - ((0 : Nat) : ℝ))) = Real.sqrt ((R - 2) / R) := by simp
  ext r p
  · by_cases hr0 : r.val = 0
    · fin_cases p
      · simp only [applyCoinExact, coinK0Exact, initExact, cleanCos, cleanSin, hr0, ↓reduceIte,
          Fin.val_zero, Fin.val_one, Nat.one_ne_zero]
        rw [hu1, hu0_eq]
        field_simp [ne_of_gt hR_pos]
        have hsq : Real.sqrt (R - 2) * Real.sqrt (R - 2) = R - 2 := Real.mul_self_sqrt (by linarith)
        rw [hsq]; ring
      · simp only [applyCoinExact, coinK0Exact, initExact, cleanCos, cleanSin, hr0, ↓reduceIte,
          Fin.val_zero, Fin.val_one, Nat.one_ne_zero]
        rw [hu1, hu0_eq]
        field_simp [ne_of_gt hR_pos]
        have hsq : Real.sqrt (R - 2) * Real.sqrt (R - 2) = R - 2 := Real.mul_self_sqrt (by linarith)
        rw [hsq]; ring
      · simp only [applyCoinExact, coinK0Exact, initExact, hr0, ↓reduceIte,
          Fin.val_zero, Fin.val_one, Fin.val_two, Nat.one_ne_zero, Nat.reduceEqDiff]; ring
    · fin_cases p <;> simp only [applyCoinExact, coinK0Exact, initExact, hr0, ↓reduceIte] <;> ring
  · fin_cases p <;> simp only [applyCoinExact, coinK1Exact, initExact] <;> split_ifs <;> ring
  · fin_cases p <;> simp only [applyCoinExact, coinK2, initExact] <;> split_ifs <;> ring

/-- Exact 8-step literal execution equivalence on EVERY 1-pair hash `H ∈ E_1(R)`! -/
theorem execFixedH_ddra_8_eq_symVec {R n : Nat} (hR : 12 ≤ R) (hRN : R ≤ 2 ^ n)
    (H : Fin (2 ^ n) → (Fin n → Bool)) {a b : Fin R} (hab : isExactOnePairAt hRN H a b) :
    execFixedH ddraU H (ddraV0 hRN) 8 = symVec hRN H a b (exactState (R : ℝ) 8) := by
  have hinv : ∀ t ≤ 7, execFixedH ddraU H (ddraV0 hRN) t =
      permMat (wRouteOn true) *ᵥ (coinMat t *ᵥ symVec hRN H a b (exactState (R : ℝ) t)) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [execFixedH, ← symVec_initExact_eq_ddraV0 hR hRN H hab]
      have hc0 := applyCoinExact_0_initExact (R : ℝ) (by exact_mod_cast hR)
      rw [coinMat_symVec_eq hR hRN H hab 0 (exactState (R : ℝ) 0), exactState, hc0]
      funext p
      rw [permMat_mulVec, symVec_initExact_eq_ddraV0 hR hRN H hab]
      rcases p with ⟨⟨tab, tag⟩, x, y⟩
      unfold wRouteOn ddraV0; dsimp only
      by_cases htag : tag = true
      · subst htag
        have hfalse_rhs : ¬ ((tab, true) = (emptyTab R n, false) ∧ x.val < R ∧ y = zeroBits n) :=
          fun h => by cases congrArg Prod.snd h.1
        rw [if_neg hfalse_rhs]
        by_cases h1 : (true : Bool) = true ∧ x.val < R
        · rw [dif_pos h1]
          cases tab ⟨x.val, h1.2⟩ with
          | none =>
            dsimp only; rw [if_neg (fun h => by cases congrArg Prod.snd h.1)]
          | some v =>
            dsimp only; by_cases hy : y = zeroBits n
            · rw [if_pos hy]; dsimp only; rw [if_neg (fun h => by cases congrArg Prod.snd h.1)]
            · rw [if_neg hy]; rw [if_neg hfalse_rhs]
        · rw [dif_neg h1, if_neg hfalse_rhs]
      · simp [htag]
    | succ t ih =>
      intro ht
      rw [execFixedH, ih (by omega)]
      unfold ddraU
      rw [if_pos (by omega : t < 7)]
      simp only [← Matrix.mulVec_mulVec]
      rw [coinMat_symVec_eq hR hRN H hab t (exactState (R : ℝ) t)]
      rw [toggle_symVec_eq hR hRN H hab (applyCoinExact (R : ℝ) t (exactState (R : ℝ) t))]
      · rfl
      · have h8 := exactState_support_gt (R : ℝ) t 8 (by omega)
        refine ⟨fun p => ⟨?_, ?_⟩, fun p => ?_⟩
        · fin_cases p <;> simp only [applyCoinExact, coinK0Exact, (h8.1 0).1, (h8.1 1).1, (h8.1 2).1] <;> ring
        · fin_cases p <;> simp only [applyCoinExact, coinK2, (h8.1 0).2, (h8.1 1).2, (h8.1 2).2] <;> split_ifs <;> ring
        · fin_cases p <;> simp only [applyCoinExact, coinK1Exact, h8.2 0, h8.2 1, h8.2 2, h8.2 3] <;> split_ifs <;> ring
  rw [show (8 : Nat) = 7 + 1 from rfl, execFixedH, hinv 7 (le_refl 7)]
  unfold ddraU
  rw [if_neg (by omega : ¬ 7 < 7)]
  simp only [← Matrix.mulVec_mulVec]
  rw [coinMat_symVec_eq hR hRN H hab 7 (exactState (R : ℝ) 7)]
  rw [toggle_symVec_eq hR hRN H hab (applyCoinExact (R : ℝ) 7 (exactState (R : ℝ) 7))]
  · rfl
  · have h8 := exactState_support_gt (R : ℝ) 7 8 (by omega)
    refine ⟨fun p => ⟨?_, ?_⟩, fun p => ?_⟩
    · fin_cases p <;> simp only [applyCoinExact, coinK0Exact, (h8.1 0).1, (h8.1 1).1, (h8.1 2).1] <;> ring
    · fin_cases p <;> simp only [applyCoinExact, coinK2, (h8.1 0).2, (h8.1 1).2, (h8.1 2).2] <;> split_ifs <;> ring
    · fin_cases p <;> simp only [applyCoinExact, coinK1Exact, h8.2 0, h8.2 1, h8.2 2, h8.2 3] <;> split_ifs <;> ring

/-- **Exact Per-`H` Readout Lower Bound on EVERY `H ∈ E_1(R)`:**
    Summing over all `(R - 2).choose 2 * 2` colliding `(r = 4, k = 2, R_pair)` states gives
      `((exactState R 8).s2 4 2 / R) ^ 2 ≤ fixedHCollProb H`! -/
theorem fixedH_ddra_collProb_ge {R n : Nat} (hR : 12 ≤ R) (hRN : R ≤ 2 ^ n)
    (H : Fin (2 ^ n) → (Fin n → Bool)) {a b : Fin R} (hab : isExactOnePairAt hRN H a b) :
    ((exactState (R : ℝ) 8).s2 4 2 / (R : ℝ)) ^ 2 ≤
      ∑ p : DdraIdx R n,
        if (ddraOut hRN p.1).1 ≠ (ddraOut hRN p.1).2 ∧ H (ddraOut hRN p.1).1 = H (ddraOut hRN p.1).2 then
          ‖execFixedH ddraU H (ddraV0 hRN) 8 p‖ ^ 2 else 0 := by
  rw [execFixedH_ddra_8_eq_symVec hR hRN H hab]
  have hab_ne : a ≠ b := ne_of_lt hab.1
  -- Build the exact injection from `(2-subsets of Fin R \ {a, b}) × Bool` (cardinality `(R-2).choose 2 * 2`)!
  set others : Finset (Fin R) := (Finset.univ.erase a).erase b
  have hcard_others : others.card = R - 2 := by
    simp only [others, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]; omega
  set P2 := others.powersetCard 2
  have hcard_P2 : P2.card = (R - 2).choose 2 := by rw [Finset.card_powersetCard, hcard_others]
  let mkState : Finset (Fin R) × Bool → DdraIdx R n := fun ⟨T, bit⟩ =>
    let S := insert a (insert b T)
    let tab : Fin R → Option (Fin n → Bool) := fun j => if j ∈ S then some (H (embedR hRN j)) else none
    let i : Fin R := if bit then a else b
    ((tab, true), embedR hRN i, zeroBits n)
  have hmk_inj : ∀ x ∈ P2 ×ˢ (Finset.univ : Finset Bool), ∀ y ∈ P2 ×ˢ (Finset.univ : Finset Bool),
      mkState x = mkState y → x = y := by
    rintro ⟨T₁, b₁⟩ h1 ⟨T₂, b₂⟩ h2 heq
    have hT1 := Finset.mem_powersetCard.mp (Finset.mem_product.mp h1).1
    have hT2 := Finset.mem_powersetCard.mp (Finset.mem_product.mp h2).1
    have hx := congrArg (fun z => z.2.1) heq
    have hbit : b₁ = b₂ := by
      dsimp only [mkState] at hx
      cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hx ⊢
      · exfalso; exact hab_ne.symm (embedR_injective hRN hx)
      · exfalso; exact hab_ne (embedR_injective hRN hx)
    have htab := congrArg (fun z => z.1.1) heq
    have hTeq : T₁ = T₂ := by
      ext j
      have hj := congrFun htab j
      dsimp only [mkState] at hj
      have hja : j ∈ T₁ → j ≠ a ∧ j ≠ b := fun h => by
        have ho := hT1.1 h; simp only [others, Finset.mem_erase] at ho; exact ⟨ho.2.1, ho.1⟩
      have hjb : j ∈ T₂ → j ≠ a ∧ j ≠ b := fun h => by
        have ho := hT2.1 h; simp only [others, Finset.mem_erase] at ho; exact ⟨ho.2.1, ho.1⟩
      constructor
      · intro h1j
        have hne := hja h1j
        have hmem1 : j ∈ insert a (insert b T₁) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1j)
        rw [if_pos hmem1] at hj
        by_cases hmem2 : j ∈ insert a (insert b T₂)
        · simp only [Finset.mem_insert, hne.1, hne.2, false_or] at hmem2; exact hmem2
        · rw [if_neg hmem2] at hj; cases hj
      · intro h2j
        have hne := hjb h2j
        have hmem2 : j ∈ insert a (insert b T₂) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h2j)
        rw [if_pos hmem2] at hj
        by_cases hmem1 : j ∈ insert a (insert b T₁)
        · simp only [Finset.mem_insert, hne.1, hne.2, false_or] at hmem1; exact hmem1
        · rw [if_neg hmem1] at hj; cases hj
    exact Prod.ext hTeq hbit
  -- Restrict the sum on RHS to the image of `P2 ×ˢ univ`!
  have hle_sum : ∑ z ∈ (P2 ×ˢ (Finset.univ : Finset Bool)).image mkState,
      (if (ddraOut hRN z.1).1 ≠ (ddraOut hRN z.1).2 ∧ H (ddraOut hRN z.1).1 = H (ddraOut hRN z.1).2 then
        ‖symVec hRN H a b (exactState (R : ℝ) 8) z‖ ^ 2 else 0) ≤
      ∑ p : DdraIdx R n,
        if (ddraOut hRN p.1).1 ≠ (ddraOut hRN p.1).2 ∧ H (ddraOut hRN p.1).1 = H (ddraOut hRN p.1).2 then
          ‖symVec hRN H a b (exactState (R : ℝ) 8) p‖ ^ 2 else 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by split_ifs <;> positivity)
  refine le_trans ?_ hle_sum
  rw [Finset.sum_image hmk_inj]
  have hN_pos : (0 : ℝ) < (((R - 2).choose 2 * 2 : Nat) : ℝ) := by
    have : 0 < (R - 2).choose 2 * 2 := by have := Nat.choose_pos (show 2 ≤ R - 2 by omega); omega
    exact_mod_cast this
  have hpt : ∀ w ∈ P2 ×ˢ (Finset.univ : Finset Bool),
      (if (ddraOut hRN (mkState w).1).1 ≠ (ddraOut hRN (mkState w).1).2 ∧
          H (ddraOut hRN (mkState w).1).1 = H (ddraOut hRN (mkState w).1).2 then
        ‖symVec hRN H a b (exactState (R : ℝ) 8) (mkState w)‖ ^ 2 else 0) =
      ((exactState (R : ℝ) 8).s2 4 2 / (R : ℝ)) ^ 2 / (((R - 2).choose 2 * 2 : Nat) : ℝ) := by
    rintro ⟨T, bit⟩ hw
    have hT := Finset.mem_powersetCard.mp (Finset.mem_product.mp hw).1
    have ha_not : a ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h)).2).1 rfl
    have hb_not : b ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
    set S := insert a (insert b T)
    set tab : Fin R → Option (Fin n → Bool) := fun j => if j ∈ S then some (H (embedR hRN j)) else none
    set i : Fin R := if bit then a else b
    have hi_mem : i ∈ S := by cases bit <;> simp [i, S]
    have hcons : tabConsistent hRN H tab := by
      intro j v hj; simp only [tab] at hj
      by_cases hm : j ∈ S
      · rw [if_pos hm] at hj; exact (Option.some.inj hj).symm
      · rw [if_neg hm] at hj; cases hj
    have hcoll : ∃ i' j' : Fin R, i' ≠ j' ∧ ∃ v, tab i' = some v ∧ tab j' = some v := by
      refine ⟨a, b, hab_ne, H (embedR hRN a), ?_, ?_⟩
      · simp [tab, S]
      · simp [tab, S, hab.2.1]
    have hvalid := ddraOut_valid_of_consistent hRN H tab true (fun j v h => (hcons j v h).symm) hcoll
    rw [if_pos hvalid]
    have hleg : isLegalIdx (mkState (T, bit)) := by
      refine ⟨rfl, i.isLt, ?_⟩
      dsimp only [mkState]; rw [fin_mk_embedR_val]
      cases bit <;> simp [tab, S]
    have hcard_S : tabCard tab = 4 := by
      have hf : Finset.univ.filter (fun j : Fin R => (tab j).isSome = true) = S := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, tab]; by_cases hj : j ∈ S <;> simp [hj]
      unfold tabCard; rw [hf]
      have ha_not2 : a ∉ insert b T := by simp [hab_ne, ha_not]
      rw [Finset.card_insert_of_not_mem ha_not2, Finset.card_insert_of_not_mem hb_not, hT.2]
    have hk2 : tabK a b tab = 2 := by unfold tabK; simp [tab, S]
    have hmk_eq : mkState (T, bit) = ((tab, true), embedR hRN i, zeroBits n) := rfl
    rw [hmk_eq] at hleg ⊢
    unfold symVec
    rw [dif_pos hleg, dif_pos ⟨hcons, by dsimp only; omega⟩]
    have hi_ab : i = a ∨ i = b := by cases bit <;> simp [i]
    have hi_nnone : (tab i).isNone = false := by simp [tab, hi_mem]
    dsimp only
    simp only [fin_mk_embedR_val, hcard_S, hk2, show (2 : Nat) ≠ 0 by norm_num, show (2 : Nat) ≠ 1 by norm_num,
      hi_nnone, Bool.false_eq_true, hi_ab, ↓reduceIte,
      show (⟨4, by omega⟩ : Fin 9) = 4 from rfl, show (4 : Nat) - 2 = 2 from rfl]
    rw [Complex.norm_real, Real.norm_eq_abs, _root_.sq_abs, div_pow, Real.sq_sqrt (le_of_lt hN_pos)]
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_product, hcard_P2, Finset.card_univ,
    Fintype.card_bool, nsmul_eq_mul]
  have hR_ne : (R : ℝ) ≠ 0 := by positivity
  have hch_ne : (((R - 2).choose 2 : Nat) : ℝ) ≠ 0 := by
    have : 0 < (R - 2).choose 2 := Nat.choose_pos (by omega)
    exact ne_of_gt (by exact_mod_cast this)
  exact le_of_eq (by push_cast; field_simp [hR_ne, hch_ne]; ring)

/-! ### Part 5: Exact Combinatorial Counting of `E_1(R)` & Headline Literal `Fin (2^n)` Theorems -/

/-- Exact Bernoulli product lower bound: `∏_{j ∈ range k} (1 - j/M) ≥ 1 - k^2 / (2 M)`. -/
private lemma prod_one_sub_ge {M : ℝ} (hM : 0 < M) : ∀ k : Nat, (k : ℝ) ≤ M →
    1 - (k : ℝ) ^ 2 / (2 * M) ≤ ∏ j ∈ Finset.range k, (1 - (j : ℝ) / M) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk_le : (k : ℝ) ≤ M := by push_cast at hk; linarith
    have hprev := ih hk_le
    rw [Finset.prod_range_succ]
    have h1mk : 0 ≤ 1 - (k : ℝ) / M := by rw [sub_nonneg, div_le_one hM]; exact hk_le
    have hstep : (1 - (k : ℝ) ^ 2 / (2 * M)) * (1 - (k : ℝ) / M) ≤
        (∏ j ∈ Finset.range k, (1 - (j : ℝ) / M)) * (1 - (k : ℝ) / M) :=
      mul_le_mul_of_nonneg_right hprev h1mk
    refine le_trans ?_ hstep
    have hdiff : (1 - (k : ℝ) ^ 2 / (2 * M)) * (1 - (k : ℝ) / M) - (1 - ((k + 1 : Nat) : ℝ) ^ 2 / (2 * M)) =
        (1 + (k : ℝ) ^ 3 / M) / (2 * M) := by
      push_cast; field_simp [ne_of_gt hM]; ring
    have hnn : 0 ≤ (1 + (k : ℝ) ^ 3 / M) / (2 * M) := by positivity
    linarith only [hdiff, hnn]

/-- Exact count of hashes `H : Fin (2^n) → (Fin n → Bool)` satisfying `isExactOnePairAt hRN H a b`
    for any fixed pair `a < b : Fin R`: literally `(2^n).descFactorial (R - 1) * (2^n)^(2^n - R)`! -/
lemma card_exactOnePairAt {R n : Nat} (_hR : 2 ≤ R) (hRN : R ≤ 2 ^ n) {a b : Fin R} (hab : a < b) :
    (Finset.univ.filter (fun H : Fin (2 ^ n) → (Fin n → Bool) => isExactOnePairAt hRN H a b)).card =
      (2 ^ n).descFactorial (R - 1) * (2 ^ n) ^ (2 ^ n - R) := by
  set Y := Fin n → Bool
  set Dom := {i : Fin R // i ≠ b}
  have hcardDom : Fintype.card Dom = R - 1 := by
    have h1 : Fintype.card {i : Fin R // i ≠ b} = (Finset.univ.erase b).card := by
      rw [Fintype.card_subtype]
      congr 1; ext i; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
  let fwd : {H : Fin (2 ^ n) → Y // isExactOnePairAt hRN H a b} → (Dom ↪ Y) × (Fin (2 ^ n - R) → Y) :=
    fun ⟨H, hH⟩ =>
      (⟨fun i => H (embedR hRN i.1), by
          intro i j hij
          rcases hH.2.2 i.1 j.1 hij with heq | ⟨_, hb⟩ | ⟨hb, _⟩
          · exact Subtype.ext heq
          · exact absurd hb j.2
          · exact absurd hb i.2⟩,
       fun k => H ⟨R + k.val, by omega⟩)
  let bwd : (Dom ↪ Y) × (Fin (2 ^ n - R) → Y) → {H : Fin (2 ^ n) → Y // isExactOnePairAt hRN H a b} :=
    fun ⟨g, rest⟩ =>
      ⟨fun x =>
          if hx : x.val < R then
            if hb : (⟨x.val, hx⟩ : Fin R) = b then g ⟨a, ne_of_lt hab⟩ else g ⟨⟨x.val, hx⟩, hb⟩
          else rest ⟨x.val - R, by omega⟩,
       by
         refine ⟨hab, ?_, ?_⟩
         · simp only [embedR, a.isLt, b.isLt, ↓reduceDIte, ne_of_lt hab]
         · intro i j hij
           simp only [embedR, i.isLt, j.isLt, ↓reduceDIte, Fin.eta] at hij
           by_cases hi : i = b <;> by_cases hj : j = b
           · left; exact hi.trans hj.symm
           · rw [dif_pos hi, dif_neg hj] at hij
             have ha_eq : (⟨a, ne_of_lt hab⟩ : Dom) = ⟨j, hj⟩ := g.injective hij
             right; right; exact ⟨hi, (congrArg Subtype.val ha_eq).symm⟩
           · rw [dif_neg hi, dif_pos hj] at hij
             have ha_eq : (⟨i, hi⟩ : Dom) = ⟨a, ne_of_lt hab⟩ := g.injective hij
             right; left; exact ⟨congrArg Subtype.val ha_eq, hj⟩
           · rw [dif_neg hi, dif_neg hj] at hij
             left; exact congrArg Subtype.val (g.injective hij)⟩
  let e : {H : Fin (2 ^ n) → Y // isExactOnePairAt hRN H a b} ≃ (Dom ↪ Y) × (Fin (2 ^ n - R) → Y) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun ⟨H, hH⟩ => by
        apply Subtype.ext; funext x
        dsimp only [fwd, bwd]
        by_cases hx : x.val < R
        · rw [dif_pos hx]
          by_cases hb : (⟨x.val, hx⟩ : Fin R) = b
          · rw [dif_pos hb]
            have hx_eq : x = embedR hRN b := Fin.ext (congrArg (Fin.val : Fin R → Nat) hb)
            change H (embedR hRN a) = H x
            rw [hx_eq, hH.2.1]
          · rw [dif_neg hb]
            exact congrArg H (Fin.ext rfl)
        · rw [dif_neg hx]
          exact congrArg H (Fin.ext (by dsimp only; omega))
      right_inv := fun ⟨g, rest⟩ => by
        apply Prod.ext
        · ext ⟨i, hi⟩; simp [fwd, bwd, embedR, i.isLt, hi]
        · funext k; dsimp only [fwd, bwd]
          rw [dif_neg (by omega)]
          exact congrArg rest (Fin.ext (by dsimp only; omega)) }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_embedding_eq,
    Fintype.card_fun, hcardDom]
  simp [Y]

/-- Exact count of ordered pairs `a < b : Fin R`: `2 * card = R * (R - 1)`. -/
private lemma card_lt_pairs (R : Nat) :
    2 * (Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)).card = R * (R - 1) := by
  set S_lt := Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)
  set S_gt := Finset.univ.filter (fun p : Fin R × Fin R => p.2 < p.1)
  set S_eq := Finset.univ.filter (fun p : Fin R × Fin R => p.1 = p.2)
  have hgt_eq : S_gt.card = S_lt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; exact ⟨(q.2, q.1), by simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq, rfl⟩
  have heq_card : S_eq.card = R := by
    refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
    · intro p1 h1 p2 h2 h
      have e1 : p1.1 = p1.2 := (Finset.mem_filter.mp h1).2
      have e2 : p2.1 = p2.2 := (Finset.mem_filter.mp h2).2
      exact Prod.ext h (e1.symm.trans (h.trans e2))
    · intro i _; exact ⟨(i, i), by simp [S_eq], rfl⟩
  have hd1 : Disjoint S_lt S_gt := by rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
  have hd2 : Disjoint (S_lt ∪ S_gt) S_eq := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h | h <;> rw [h2] at h <;> exact lt_irrefl _ h
  have hunion : (S_lt ∪ S_gt) ∪ S_eq = Finset.univ := by
    ext p; simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have htot := Finset.card_union_of_disjoint hd2
  rw [hunion, Finset.card_union_of_disjoint hd1, hgt_eq, heq_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  cases R with
  | zero => simp at htot; omega
  | succ k =>
    have hsub : k + 1 - 1 = k := rfl
    have hmul : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    rw [hsub]; omega

private lemma descFactorial_eq_prod_range (m k : Nat) :
    m.descFactorial k = ∏ j ∈ Finset.range k, (m - j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, mul_comm]

/-- **MASTER LITERAL-ORACLE 1-PAIR DOMAIN-RESTRICTION LOWER BOUND (ALL `R ≥ 12`, `R ≤ 2^n`):**
    Directly bounds `stdCollisionFindProb (ddraOut hRN) (execStdBitstringXorQROM n ddraU ... 8)` from below by:
      `((R - 1) / (2 * R)) * (1 - R^2 / (2 * 2^n)) * ((exactState R 8).s2 4 2)^2 / 2^n`! -/
theorem literal_crypto_hash_T8_ddra_master_lb {R n : Nat} (hR : 12 ≤ R) (hRN : R ≤ 2 ^ n) :
    (((R : ℝ) - 1) / (2 * (R : ℝ))) * (1 - (R : ℝ) ^ 2 / (2 * ((2 ^ n : Nat) : ℝ))) *
      ((exactState (R : ℝ) 8).s2 4 2) ^ 2 / ((2 ^ n : Nat) : ℝ) ≤
      stdCollisionFindProb (ddraOut hRN)
        (execStdBitstringXorQROM n (ddraU (R := R) (n := n)) (applyAlgUnitary 1 (uniformInitState (ddraV0 hRN))) 8) := by
  classical
  set M : Nat := 2 ^ n
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  set totH : Nat := Fintype.card (Fin M → (Fin n → Bool))
  have htotH_eq : totH = M ^ M := by simp [totH, M]
  have htotH_pos : (0 : ℝ) < (totH : ℝ) := by rw [htotH_eq]; positivity
  have hprob_eq : stdCollisionFindProb (ddraOut hRN)
        (execStdBitstringXorQROM n (ddraU (R := R) (n := n)) (applyAlgUnitary 1 (uniformInitState (ddraV0 hRN))) 8) =
      (1 / (totH : ℝ)) * ∑ H : Fin M → (Fin n → Bool),
        ∑ p : DdraIdx R n,
          if (ddraOut hRN p.1).1 ≠ (ddraOut hRN p.1).2 ∧ H (ddraOut hRN p.1).1 = H (ddraOut hRN p.1).2 then
            ‖execFixedH ddraU H (ddraV0 hRN) 8 p‖ ^ 2 else 0 := by
    unfold stdCollisionFindProb
    rw [Finset.mul_sum]
    have hpull : (∑ a : DdraAnc R n, ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool, ∑ H : Fin (2 ^ n) → (Fin n → Bool),
        if (ddraOut hRN a).1 ≠ (ddraOut hRN a).2 ∧ H (ddraOut hRN a).1 = H (ddraOut hRN a).2 then
          ‖execStdBitstringXorQROM n ddraU (applyAlgUnitary 1 (uniformInitState (ddraV0 hRN))) 8 ⟨a, x, y, H⟩‖ ^ 2
        else 0) =
        ∑ H : Fin (2 ^ n) → (Fin n → Bool), ∑ p : DdraIdx R n,
          if (ddraOut hRN p.1).1 ≠ (ddraOut hRN p.1).2 ∧ H (ddraOut hRN p.1).1 = H (ddraOut hRN p.1).2 then
            ‖execStdBitstringXorQROM n ddraU (applyAlgUnitary 1 (uniformInitState (ddraV0 hRN))) 8 ⟨p.1, p.2.1, p.2.2, H⟩‖ ^ 2
          else 0 := by
      have h1 : ∀ a x, (∑ y : Fin n → Bool, ∑ H : Fin (2 ^ n) → (Fin n → Bool),
          if (ddraOut hRN a).1 ≠ (ddraOut hRN a).2 ∧ H (ddraOut hRN a).1 = H (ddraOut hRN a).2 then
            ‖execStdBitstringXorQROM n ddraU (applyAlgUnitary 1 (uniformInitState (ddraV0 hRN))) 8 ⟨a, x, y, H⟩‖ ^ 2 else 0) =
          ∑ H : Fin (2 ^ n) → (Fin n → Bool), ∑ y : Fin n → Bool,
            if (ddraOut hRN a).1 ≠ (ddraOut hRN a).2 ∧ H (ddraOut hRN a).1 = H (ddraOut hRN a).2 then
              ‖execStdBitstringXorQROM n ddraU (applyAlgUnitary 1 (uniformInitState (ddraV0 hRN))) 8 ⟨a, x, y, H⟩‖ ^ 2 else 0 :=
        fun _ _ => Finset.sum_comm
      simp_rw [h1]
      have h2 : ∀ a, (∑ x : Fin (2 ^ n), ∑ H : Fin (2 ^ n) → (Fin n → Bool), ∑ y : Fin n → Bool,
          if (ddraOut hRN a).1 ≠ (ddraOut hRN a).2 ∧ H (ddraOut hRN a).1 = H (ddraOut hRN a).2 then
            ‖execStdBitstringXorQROM n ddraU (applyAlgUnitary 1 (uniformInitState (ddraV0 hRN))) 8 ⟨a, x, y, H⟩‖ ^ 2 else 0) =
          ∑ H : Fin (2 ^ n) → (Fin n → Bool), ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
            if (ddraOut hRN a).1 ≠ (ddraOut hRN a).2 ∧ H (ddraOut hRN a).1 = H (ddraOut hRN a).2 then
              ‖execStdBitstringXorQROM n ddraU (applyAlgUnitary 1 (uniformInitState (ddraV0 hRN))) 8 ⟨a, x, y, H⟩‖ ^ 2 else 0 :=
        fun _ => Finset.sum_comm
      simp_rw [h2]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro H _
      simp only [Fintype.sum_prod_type]
    rw [hpull]
    apply Finset.sum_congr rfl; intro H _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _
    split_ifs
    · rw [execStdBitstringXorQROM_eq_fixedH, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        _root_.sq_abs, div_pow, one_pow, Real.sq_sqrt (le_of_lt htotH_pos)]
    · ring
  rw [hprob_eq]
  set pairs := Finset.univ.filter (fun q : Fin R × Fin R => q.1 < q.2)
  set S_ab : Fin R × Fin R → Finset (Fin M → (Fin n → Bool)) :=
    fun q => Finset.univ.filter (fun H => isExactOnePairAt hRN H q.1 q.2)
  have hdisj : Set.PairwiseDisjoint (pairs : Set (Fin R × Fin R)) S_ab := by
    intro q₁ _ q₂ _ hne
    change Disjoint (S_ab q₁) (S_ab q₂)
    rw [Finset.disjoint_left]; intro H h1 h2
    have hH1 := (Finset.mem_filter.mp h1).2
    have hH2 := (Finset.mem_filter.mp h2).2
    rcases hH1.2.2 q₂.1 q₂.2 hH2.2.1 with heq | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact absurd heq (ne_of_lt hH2.1)
    · exact hne (Prod.ext ha.symm hb.symm)
    · exact absurd (lt_trans (hb ▸ hH2.1) (ha ▸ hH1.1)) (lt_irrefl _)
  set c_val : ℝ := ((exactState (R : ℝ) 8).s2 4 2 / (R : ℝ)) ^ 2
  have hsum_ge : (pairs.biUnion S_ab).card * c_val ≤
      ∑ H : Fin M → (Fin n → Bool),
        ∑ p : DdraIdx R n,
          if (ddraOut hRN p.1).1 ≠ (ddraOut hRN p.1).2 ∧ H (ddraOut hRN p.1).1 = H (ddraOut hRN p.1).2 then
            ‖execFixedH ddraU H (ddraV0 hRN) 8 p‖ ^ 2 else 0 := by
    have hsub : (∑ H ∈ pairs.biUnion S_ab,
          ∑ p : DdraIdx R n,
            if (ddraOut hRN p.1).1 ≠ (ddraOut hRN p.1).2 ∧ H (ddraOut hRN p.1).1 = H (ddraOut hRN p.1).2 then
              ‖execFixedH ddraU H (ddraV0 hRN) 8 p‖ ^ 2 else 0) ≤
        (∑ H : Fin M → (Fin n → Bool),
          ∑ p : DdraIdx R n,
            if (ddraOut hRN p.1).1 ≠ (ddraOut hRN p.1).2 ∧ H (ddraOut hRN p.1).1 = H (ddraOut hRN p.1).2 then
              ‖execFixedH ddraU H (ddraV0 hRN) 8 p‖ ^ 2 else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
    refine le_trans ?_ hsub
    have hpt : ∀ H ∈ pairs.biUnion S_ab, c_val ≤
        ∑ p : DdraIdx R n,
          if (ddraOut hRN p.1).1 ≠ (ddraOut hRN p.1).2 ∧ H (ddraOut hRN p.1).1 = H (ddraOut hRN p.1).2 then
            ‖execFixedH ddraU H (ddraV0 hRN) 8 p‖ ^ 2 else 0 := by
      intro H hH
      rcases Finset.mem_biUnion.mp hH with ⟨q, _, hHq⟩
      exact fixedH_ddra_collProb_ge hR hRN H (Finset.mem_filter.mp hHq).2
    have h1 := Finset.sum_le_sum hpt
    rwa [Finset.sum_const, nsmul_eq_mul] at h1
  have hcard_union : (pairs.biUnion S_ab).card =
      pairs.card * (M.descFactorial (R - 1) * M ^ (M - R)) := by
    rw [Finset.card_biUnion hdisj]
    have hconst : ∀ q ∈ pairs, (S_ab q).card = M.descFactorial (R - 1) * M ^ (M - R) := by
      intro q hq
      exact card_exactOnePairAt (by omega) hRN (Finset.mem_filter.mp hq).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hdesc_div : (1 - ((R - 1 : Nat) : ℝ) ^ 2 / (2 * (M : ℝ))) ≤
      ((M.descFactorial (R - 1) : Nat) : ℝ) / ((M : ℝ) ^ (R - 1)) := by
    rw [descFactorial_eq_prod_range, Nat.cast_prod]
    have hpow : (M : ℝ) ^ (R - 1) = ∏ _j ∈ Finset.range (R - 1), (M : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow, ← Finset.prod_div_distrib]
    have hterm : ∀ j ∈ Finset.range (R - 1), (((M - j : Nat) : ℝ) / (M : ℝ)) = 1 - (j : ℝ) / (M : ℝ) := by
      intro j hj
      have hjM : j ≤ M := by
        have := Finset.mem_range.mp hj; omega
      rw [Nat.cast_sub hjM]; field_simp [ne_of_gt hM_pos]
    rw [Finset.prod_congr rfl hterm]
    exact prod_one_sub_ge hM_pos (R - 1) (by exact_mod_cast (by omega : R - 1 ≤ M))
  have h1m_le : 1 - (R : ℝ) ^ 2 / (2 * (M : ℝ)) ≤ 1 - ((R - 1 : Nat) : ℝ) ^ 2 / (2 * (M : ℝ)) := by
    have hrm1 : ((R - 1 : Nat) : ℝ) = (R : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ R by omega), Nat.cast_one]
    rw [hrm1]
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
    have hsq : ((R : ℝ) - 1) ^ 2 ≤ (R : ℝ) ^ 2 := by nlinarith only [hR1]
    have hdiv := div_le_div_of_nonneg_right hsq (show (0 : ℝ) ≤ 2 * (M : ℝ) by positivity)
    linarith
  have hratio_ge : ((R : ℝ) * ((R : ℝ) - 1) / (2 * (M : ℝ))) * (1 - (R : ℝ) ^ 2 / (2 * (M : ℝ))) ≤
      ((pairs.biUnion S_ab).card : ℝ) / (totH : ℝ) := by
    rw [hcard_union, htotH_eq]
    have hpairs_cast : (pairs.card : ℝ) = (R : ℝ) * ((R : ℝ) - 1) / 2 := by
      have h2 := card_lt_pairs R
      have h2r : (2 : ℝ) * (pairs.card : ℝ) = (R : ℝ) * ((R - 1 : Nat) : ℝ) := by exact_mod_cast h2
      rw [Nat.cast_sub (show 1 ≤ R by omega), Nat.cast_one] at h2r; linarith
    have hpow_split : (M : ℝ) ^ M = (M : ℝ) * (M : ℝ) ^ (R - 1) * (M : ℝ) ^ (M - R) := by
      rw [← pow_succ', ← pow_add]
      congr 1; omega
    push_cast
    rw [hpairs_cast, hpow_split]
    have hne1 : (M : ℝ) ^ (M - R) ≠ 0 := by positivity
    have hne2 : (M : ℝ) ^ (R - 1) ≠ 0 := by positivity
    have hsimpl : ((R : ℝ) * ((R : ℝ) - 1) / 2 * ((M.descFactorial (R - 1) : ℝ) * (M : ℝ) ^ (M - R))) /
        ((M : ℝ) * (M : ℝ) ^ (R - 1) * (M : ℝ) ^ (M - R)) =
        ((R : ℝ) * ((R : ℝ) - 1) / (2 * (M : ℝ))) * ((M.descFactorial (R - 1) : ℝ) / (M : ℝ) ^ (R - 1)) := by
      field_simp [ne_of_gt hM_pos, hne1, hne2]; ring
    rw [hsimpl]
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
    have hsub_nn : (0 : ℝ) ≤ (R : ℝ) - 1 := by linarith
    exact mul_le_mul_of_nonneg_left (le_trans h1m_le hdesc_div) (by positivity)
  have h1 : ((pairs.biUnion S_ab).card : ℝ) / (totH : ℝ) * c_val ≤
      (1 / (totH : ℝ)) * ∑ H : Fin M → (Fin n → Bool),
        ∑ p : DdraIdx R n,
          if (ddraOut hRN p.1).1 ≠ (ddraOut hRN p.1).2 ∧ H (ddraOut hRN p.1).1 = H (ddraOut hRN p.1).2 then
            ‖execFixedH ddraU H (ddraV0 hRN) 8 p‖ ^ 2 else 0 := by
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (show (0 : ℝ) ≤ 1 / (totH : ℝ) by positivity)
    linarith only [hmul, show (1 / (totH : ℝ)) * ((pairs.biUnion S_ab).card * c_val) = ((pairs.biUnion S_ab).card : ℝ) / (totH : ℝ) * c_val by ring]
  refine le_trans ?_ h1
  have hmul2 := mul_le_mul_of_nonneg_right hratio_ge (show 0 ≤ c_val by positivity)
  refine le_trans ?_ hmul2
  simp only [c_val]
  have heq : (((R : ℝ) - 1) / (2 * (R : ℝ))) * (1 - (R : ℝ) ^ 2 / (2 * (M : ℝ))) *
      ((exactState (R : ℝ) 8).s2 4 2) ^ 2 / (M : ℝ) =
      ((R : ℝ) * ((R : ℝ) - 1) / (2 * (M : ℝ))) * (1 - (R : ℝ) ^ 2 / (2 * (M : ℝ))) *
      ((exactState (R : ℝ) 8).s2 4 2 / (R : ℝ)) ^ 2 := by
    field_simp [ne_of_gt hR_pos, ne_of_gt hM_pos]; ring
  rw [heq]

/-- **HEADLINE THEOREM 1 (`n ≥ 64`, Including ALL 64/128/256-Bit Cryptographic Hashes):**
    For EVERY bit width `n ≥ 64`, our explicit 8-query literal bitstring XOR-QROM algorithm on
    `X = Fin (2^n)` (`R = 2^27`, ZERO idle port, ONLY two Pythagorean rotations) strictly beats
    BOTH the pinned-`r` ceiling `1/6` AND `17/100`:
      `(1 / 6) · 8^3 / 2^n < (17 / 100) · 8^3 / 2^n < stdCollisionFindProb (ddraOut ...) (...)`! -/
theorem unconditional_literal_crypto_hash_T8_ddra_beats_17_100_and_one_sixth (n : Nat) (hn : 64 ≤ n) :
    let R : Nat := 2 ^ 27
    let hRN : R ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    (∀ t, (ddraU (R := R) (n := n) t)ᴴ * ddraU t = 1) ∧
    (∑ p : DdraIdx R n, ‖ddraV0 hRN p‖ ^ 2 = 1) ∧
    (1 / 6 : ℝ) * (8 : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) <
      (17 / 100 : ℝ) * (8 : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) ∧
    (17 / 100 : ℝ) * (8 : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) <
      stdCollisionFindProb (ddraOut hRN)
        (execStdBitstringXorQROM n (ddraU (R := R) (n := n)) (applyAlgUnitary 1 (uniformInitState (ddraV0 hRN))) 8) := by
  dsimp only
  have hRN : 2 ^ 27 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  refine ⟨fun t => ddraU_unitary hRN t, ddraV0_norm_sq (by norm_num) hRN, ?_, ?_⟩
  · apply div_lt_div_of_pos_right _ h2n_pos; norm_num
  · have hmast := literal_crypto_hash_T8_ddra_master_lb (R := 2 ^ 27) (n := n) (by norm_num) hRN
    have hR_ge : (134000000 : ℝ) ≤ ((2 ^ 27 : Nat) : ℝ) := by
      have : 134000000 ≤ 2 ^ 27 := by norm_num
      exact_mod_cast this
    have hR_pos : (0 : ℝ) < ((2 ^ 27 : Nat) : ℝ) := by linarith
    have htrack := exactState8_s2_4_2_ge (R := ((2 ^ 27 : Nat) : ℝ)) (by linarith)
    have h6m_le : (6000000 : ℝ) / ((2 ^ 27 : Nat) : ℝ) ≤ 45 / 1000 := by
      rw [div_le_div_iff₀ hR_pos (by norm_num)]; linarith
    have hamp : (13214 / 1000 : ℝ) ≤ (exactState ((2 ^ 27 : Nat) : ℝ) 8).s2 4 2 := by linarith
    have h2n_ge : (2 ^ 64 : ℝ) ≤ ((2 ^ n : Nat) : ℝ) := by
      have : 2 ^ 64 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      exact_mod_cast this
    have hR2_le : ((2 ^ 27 : Nat) : ℝ) ^ 2 / (2 * ((2 ^ n : Nat) : ℝ)) ≤ 1 / 2048 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hpow_nat : (2 ^ 27 : Nat) ^ 2 * 2048 = 2 * 2 ^ 64 := by norm_num
      have hpow : ((2 ^ 27 : Nat) : ℝ) ^ 2 * 2048 = 2 * (2 ^ 64 : ℝ) := by exact_mod_cast hpow_nat
      linarith
    have h1m_ge : (2047 / 2048 : ℝ) ≤ 1 - ((2 ^ 27 : Nat) : ℝ) ^ 2 / (2 * ((2 ^ n : Nat) : ℝ)) := by linarith
    have hfac_ge : (499999 / 1000000 : ℝ) ≤ (((2 ^ 27 : Nat) : ℝ) - 1) / (2 * ((2 ^ 27 : Nat) : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hsq_ge : (13214 / 1000 : ℝ) ^ 2 ≤ ((exactState ((2 ^ 27 : Nat) : ℝ) 8).s2 4 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hamp 2
    have hnum_lt : (17 / 100 : ℝ) * (8 : ℝ) ^ 3 <
        (499999 / 1000000 : ℝ) * (2047 / 2048 : ℝ) * (13214 / 1000 : ℝ) ^ 2 := by
      norm_num
    have hnum_le : (499999 / 1000000 : ℝ) * (2047 / 2048 : ℝ) * (13214 / 1000 : ℝ) ^ 2 ≤
        ((((2 ^ 27 : Nat) : ℝ) - 1) / (2 * ((2 ^ 27 : Nat) : ℝ))) *
          (1 - ((2 ^ 27 : Nat) : ℝ) ^ 2 / (2 * ((2 ^ n : Nat) : ℝ))) *
          ((exactState ((2 ^ 27 : Nat) : ℝ) 8).s2 4 2) ^ 2 := by
      have h1 : (499999 / 1000000 : ℝ) * (2047 / 2048 : ℝ) ≤
          ((((2 ^ 27 : Nat) : ℝ) - 1) / (2 * ((2 ^ 27 : Nat) : ℝ))) *
            (1 - ((2 ^ 27 : Nat) : ℝ) ^ 2 / (2 * ((2 ^ n : Nat) : ℝ))) :=
        mul_le_mul hfac_ge h1m_ge (by norm_num) (by linarith)
      exact mul_le_mul h1 hsq_ge (by norm_num) (by linarith [show (0 : ℝ) ≤ (499999 / 1000000 : ℝ) * (2047 / 2048 : ℝ) by norm_num])
    exact lt_of_lt_of_le (div_lt_div_of_pos_right (lt_of_lt_of_le hnum_lt hnum_le) h2n_pos) hmast

/-- **HEADLINE THEOREM 2 (`n ≥ 67`, Including SHA-128, SHA-256 `n = 256`, SHA-512):**
    For EVERY bit width `n ≥ 67`, our explicit 8-query literal bitstring XOR-QROM algorithm on
    `X = Fin (2^n)` (`R = 2^29`) strictly beats EVEN the asymptotic single-packet Beltrami optimum
    `20/117 = 0.170940... > 17/100 > 1/6`:
      `(20 / 117) · 8^3 / 2^n < stdCollisionFindProb (ddraOut ...) (...)`! -/
theorem unconditional_literal_crypto_hash_T8_ddra_beats_20_117 (n : Nat) (hn : 67 ≤ n) :
    let R : Nat := 2 ^ 29
    let hRN : R ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    (∀ t, (ddraU (R := R) (n := n) t)ᴴ * ddraU t = 1) ∧
    (∑ p : DdraIdx R n, ‖ddraV0 hRN p‖ ^ 2 = 1) ∧
    (20 / 117 : ℝ) * (8 : ℝ) ^ 3 / ((2 ^ n : Nat) : ℝ) <
      stdCollisionFindProb (ddraOut hRN)
        (execStdBitstringXorQROM n (ddraU (R := R) (n := n)) (applyAlgUnitary 1 (uniformInitState (ddraV0 hRN))) 8) := by
  dsimp only
  have hRN : 2 ^ 29 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  refine ⟨fun t => ddraU_unitary hRN t, ddraV0_norm_sq (by norm_num) hRN, ?_⟩
  have hmast := literal_crypto_hash_T8_ddra_master_lb (R := 2 ^ 29) (n := n) (by norm_num) hRN
  have hR_ge : (536000000 : ℝ) ≤ ((2 ^ 29 : Nat) : ℝ) := by
    have : 536000000 ≤ 2 ^ 29 := by norm_num
    exact_mod_cast this
  have hR_pos : (0 : ℝ) < ((2 ^ 29 : Nat) : ℝ) := by linarith
  have htrack := exactState8_s2_4_2_ge (R := ((2 ^ 29 : Nat) : ℝ)) (by linarith)
  have h6m_le : (6000000 : ℝ) / ((2 ^ 29 : Nat) : ℝ) ≤ 12 / 1000 := by
    rw [div_le_div_iff₀ hR_pos (by norm_num)]; linarith
  have hamp : (13247 / 1000 : ℝ) ≤ (exactState ((2 ^ 29 : Nat) : ℝ) 8).s2 4 2 := by linarith
  have h2n_ge : (2 ^ 67 : ℝ) ≤ ((2 ^ n : Nat) : ℝ) := by
    have : 2 ^ 67 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact_mod_cast this
  have hR2_le : ((2 ^ 29 : Nat) : ℝ) ^ 2 / (2 * ((2 ^ n : Nat) : ℝ)) ≤ 1 / 1024 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hpow_nat : (2 ^ 29 : Nat) ^ 2 * 1024 = 2 * 2 ^ 67 := by norm_num
    have hpow : ((2 ^ 29 : Nat) : ℝ) ^ 2 * 1024 = 2 * (2 ^ 67 : ℝ) := by exact_mod_cast hpow_nat
    linarith
  have h1m_ge : (1023 / 1024 : ℝ) ≤ 1 - ((2 ^ 29 : Nat) : ℝ) ^ 2 / (2 * ((2 ^ n : Nat) : ℝ)) := by linarith
  have hfac_ge : (499999 / 1000000 : ℝ) ≤ (((2 ^ 29 : Nat) : ℝ) - 1) / (2 * ((2 ^ 29 : Nat) : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hsq_ge : (13247 / 1000 : ℝ) ^ 2 ≤ ((exactState ((2 ^ 29 : Nat) : ℝ) 8).s2 4 2) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hamp 2
  have hnum_lt : (20 / 117 : ℝ) * (8 : ℝ) ^ 3 <
      (499999 / 1000000 : ℝ) * (1023 / 1024 : ℝ) * (13247 / 1000 : ℝ) ^ 2 := by
    norm_num
  have hnum_le : (499999 / 1000000 : ℝ) * (1023 / 1024 : ℝ) * (13247 / 1000 : ℝ) ^ 2 ≤
      ((((2 ^ 29 : Nat) : ℝ) - 1) / (2 * ((2 ^ 29 : Nat) : ℝ))) *
        (1 - ((2 ^ 29 : Nat) : ℝ) ^ 2 / (2 * ((2 ^ n : Nat) : ℝ))) *
        ((exactState ((2 ^ 29 : Nat) : ℝ) 8).s2 4 2) ^ 2 := by
    have h1 : (499999 / 1000000 : ℝ) * (1023 / 1024 : ℝ) ≤
        ((((2 ^ 29 : Nat) : ℝ) - 1) / (2 * ((2 ^ 29 : Nat) : ℝ))) *
          (1 - ((2 ^ 29 : Nat) : ℝ) ^ 2 / (2 * ((2 ^ n : Nat) : ℝ))) :=
      mul_le_mul hfac_ge h1m_ge (by norm_num) (by linarith)
    exact mul_le_mul h1 hsq_ge (by norm_num) (by linarith [show (0 : ℝ) ≤ (499999 / 1000000 : ℝ) * (1023 / 1024 : ℝ) by norm_num])
  exact lt_of_lt_of_le (div_lt_div_of_pos_right (lt_of_lt_of_le hnum_lt hnum_le) h2n_pos) hmast

end QROMExactConstants.CanonicalSetDDRALiteralCryptoHash

