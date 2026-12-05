/-
StandardOracleCollisionFinding.lean
Round 11 Track 2 (Module 12) — Complete Closure of Standard-Model QROM Adequacy & Output Readout!

Directly addresses ALL three structural/cryptographic model checks from our adversarial PC audit:
  1. **G3 (Explicit Projector Identity):**
     `globalExp_globalCompPot_eq_sum_sq`: explicitly shows that `globalExp (globalCompPot W) ψ`
     equals `∑ a, ∑ x, ∑ c, ∑ D, W D * ‖allSlotsComp (ψ (a,x,c)) D‖²`.
  2. **G1 (Zero-Extra-Query Zhandry Standard-Oracle Output-to-Database Readout Bound — Pure Standard Axioms!):**
     For ANY finite `A, X, Y` (`[Nonempty Y]`), ANY normalized global state `ψ : GlobalState A X Y`,
     and ANY output extraction function `out : A → X × X`:
       `Real.sqrt (stdCollisionFindProb out ψ) ≤ Real.sqrt (compCollisionProb ψ) + Real.sqrt (12 / |Y|)`
     proved directly from Zhandry's isometric decompression `stdDecompIsom_transpose_mul_self` (`Vᵀ V = I`),
     with ZERO extra queries, ZERO `T + 2` shift, and PURE STANDARD AXIOMS (`[propext, Classical.choice, Quot.sound]`)!
  3. **G2 (Literal Standard Bitstring XOR-QROM Equivalence & Norm Preservation — Pure Standard Axioms!):**
     Defines the literal standard `n`-bit bitstring XOR random oracle
       `stdBitstringXorOracle n ψ ⟨a, x, y, H⟩ := ψ ⟨a, x, fun k => xor (y k) (H x k), H⟩`
     and `T`-query algorithm execution `execStdBitstringXorQROM n U ψ₀ T`, proves:
     - `execStdBitstringXorQROM_norm_sq`: exact global norm preservation `∑ ‖ψ_T‖² = 1`!
     - `hadamardAlg_conj_execStdBitstringXorQROM`: exact unitary conjugation by the response-register
       Hadamard transform `hadamardAlg n` turning `stdBitstringXorOracle n` identically into
       `xorQuery (bitstringXorChar n)` while leaving `stdCollisionFindProb out` identically invariant!
  4. **HEADLINE STANDARD-MODEL THEOREM (`unconditional_std_bitstring_xor_qrom_collision_finding_1800`):**
     For EVERY `n ≥ 113` (including `n = 256` bit output QROM), EVERY finite `A, X`, EVERY sequence
     of algorithm unitaries `U_init, U t`, EVERY normalized `v₀`, EVERY `T ≤ 1.800 * 2^{n/3}`, and
     EVERY output readout map `out : A → X × X`:
       `stdCollisionFindProb out (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T)`
       `  ≤ 9994155 / 10000000` (`< 1`)!
     ZERO compressed-database concepts, ZERO `W`, ZERO `χ`, ZERO `h_step`, ZERO `h_term` in the statement!
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import QROMExactConstants.HypothesisFreeCollisionBound

namespace QROMExactConstants.StandardOracleCollisionFinding

open Matrix BigOperators Real Complex
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.ConcreteMultiSlotQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.ExactPhysical4x4Block
  QROMExactConstants.HypothesisFreeCollisionBound

/-! ### Part 1: Explicit Definitions of Standard Collision-Finding Probability & G3 Identity -/

section StandardCollisionAndReadout

variable {A X Y : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

/-- Literal standard-model collision-finding probability of a global QROM state `ψ`
    with output extraction function `out : A → X × X`:
    `Pr_{H ∼ Unif(X → Y), measurement}[(out a).1 ≠ (out a).2 ∧ H ((out a).1) = H ((out a).2)]`. -/
noncomputable def stdCollisionFindProb (out : A → X × X) (ψ : GlobalState A X Y) : ℝ :=
  ∑ a : A, ∑ x : X, ∑ y : Y, ∑ H : X → Y,
    if (out a).1 ≠ (out a).2 ∧ H (out a).1 = H (out a).2 then ‖ψ ⟨a, x, y, H⟩‖ ^ 2 else 0

/-- Compressed-database 2-collision weight of a global QROM state `ψ`. -/
noncomputable def compCollisionProb (ψ : GlobalState A X Y) : ℝ :=
  letI : DecidablePred (has2Coll (X := X) (Y := Y)) := Classical.decPred _
  globalExp (globalCompPot (fun D => if has2Coll D then 1 else 0)) ψ

omit [DecidableEq A] in
/-- **G3 Explicit Projector Identity (Pure Standard Axioms):**
    `globalExp (globalCompPot W) ψ` is literally the exact compressed-basis expectation
    `∑ a, ∑ x, ∑ c, ∑ D, W D * ‖allSlotsComp (ψ (a, x, c)) D‖²`. -/
theorem globalExp_globalCompPot_eq_sum_sq (W : (X → Option Y) → ℝ) (ψ : GlobalState A X Y) :
    globalExp (globalCompPot W) ψ =
      ∑ a : A, ∑ x : X, ∑ c : Y, ∑ D : X → Option Y,
        W D * ‖allSlotsComp (fun H => ψ ⟨a, x, c, H⟩) D‖ ^ 2 := by
  rfl

/-! ### Part 2: Multi-Slot Isometric Decompression, Contraction, and 2-Slot Readout Bound (G1) -/

/-- Full multi-slot Zhandry decompression map `decompMap ι` from compressed states `(ι → Option Y) → ℂ`
    back to standard truth-table states `(ι → Y) → ℂ`. -/
noncomputable def decompMap (ι : Type*) [Fintype ι] [DecidableEq ι] (c : (ι → Option Y) → ℂ) : (ι → Y) → ℂ :=
  fun H => ∑ D : ι → Option Y, ((∏ k : ι, stdDecompIsom Y (D k) (H k) : ℝ) : ℂ) * c D

/-- Full multi-slot Zhandry compression map `compMap ι` from `(ι → Y) → ℂ` to `(ι → Option Y) → ℂ`. -/
noncomputable def compMap (ι : Type*) [Fintype ι] [DecidableEq ι] (φ : (ι → Y) → ℂ) : (ι → Option Y) → ℂ :=
  fun D => ∑ H : ι → Y, ((∏ k : ι, stdDecompIsom Y (D k) (H k) : ℝ) : ℂ) * φ H

lemma compMap_eq_allSlotsComp (φ : (X → Y) → ℂ) : compMap X φ = allSlotsComp φ := by
  funext D; unfold compMap allSlotsComp
  apply Finset.sum_congr rfl; intro H _
  rw [Complex.ofReal_prod]

/-- Exact multi-slot column orthogonality:
    `∑ D : ι → Option Y, (∏ k, V (D k) (H₁ k)) * (∏ k, V (D k) (H₂ k)) = if H₁ = H₂ then 1 else 0`. -/
lemma sum_fullWeight_mul [Nonempty Y] (ι : Type*) [Fintype ι] [DecidableEq ι] (H₁ H₂ : ι → Y) :
    ∑ D : ι → Option Y,
        (∏ k : ι, stdDecompIsom Y (D k) (H₁ k)) * (∏ k : ι, stdDecompIsom Y (D k) (H₂ k)) =
      if H₁ = H₂ then 1 else 0 := by
  have hterm : ∀ D : ι → Option Y,
      (∏ k : ι, stdDecompIsom Y (D k) (H₁ k)) * (∏ k : ι, stdDecompIsom Y (D k) (H₂ k)) =
        ∏ k : ι, (stdDecompIsom Y (D k) (H₁ k) * stdDecompIsom Y (D k) (H₂ k)) := fun D => by
    rw [← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (k : ι) (i : Option Y) =>
        stdDecompIsom Y i (H₁ k) * stdDecompIsom Y i (H₂ k))]
  have hcol : ∀ k : ι,
      ∑ i : Option Y, stdDecompIsom Y i (H₁ k) * stdDecompIsom Y i (H₂ k) =
        if H₁ k = H₂ k then 1 else 0 := fun k => by
    have hV := congrFun (congrFun (stdDecompIsom_transpose_mul_self Y) (H₁ k)) (H₂ k)
    simpa [Matrix.mul_apply, transpose_apply, one_apply] using hV
  simp_rw [hcol]
  by_cases heq : H₁ = H₂
  · subst heq; simp
  · rw [if_neg heq]
    have hex : ∃ k : ι, H₁ k ≠ H₂ k := by
      by_contra h; push_neg at h; exact heq (funext h)
    rcases hex with ⟨k₀, hk₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (if_neg hk₀)

/-- Exact left-inverse identity `decompMap ι (compMap ι φ) = φ` for EVERY `φ : (ι → Y) → ℂ`! -/
lemma decompMap_compMap [Nonempty Y] (ι : Type*) [Fintype ι] [DecidableEq ι] (φ : (ι → Y) → ℂ) :
    decompMap ι (compMap ι φ) = φ := by
  funext H
  unfold decompMap compMap
  have hexp : ∀ D : ι → Option Y,
      ((∏ k : ι, stdDecompIsom Y (D k) (H k) : ℝ) : ℂ) *
        (∑ H' : ι → Y, ((∏ k : ι, stdDecompIsom Y (D k) (H' k) : ℝ) : ℂ) * φ H') =
      ∑ H' : ι → Y,
        (((∏ k : ι, stdDecompIsom Y (D k) (H k)) * (∏ k : ι, stdDecompIsom Y (D k) (H' k)) : ℝ) : ℂ) * φ H' := by
    intro D; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro H' _
    rw [Complex.ofReal_mul]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ H' : ι → Y,
      ∑ D : ι → Option Y,
        (((∏ k : ι, stdDecompIsom Y (D k) (H k)) * (∏ k : ι, stdDecompIsom Y (D k) (H' k)) : ℝ) : ℂ) * φ H' =
      (if H = H' then (1 : ℂ) else 0) * φ H' := by
    intro H'
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_fullWeight_mul]
    split_ifs <;> simp
  simp_rw [hinner]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Exact Parseval isometry `∑ D, ‖compMap ι φ D‖² = ∑ H, ‖φ H‖²`. -/
lemma compMap_norm_sq [Nonempty Y] (ι : Type*) [Fintype ι] [DecidableEq ι] (φ : (ι → Y) → ℂ) :
    ∑ D : ι → Option Y, ‖compMap ι φ D‖ ^ 2 = ∑ H : ι → Y, ‖φ H‖ ^ 2 := by
  have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (starRingEnd ℂ z * z).re := fun z => by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [hnorm_re, compMap]
  rw [← Complex.re_sum, ← Complex.re_sum]
  congr 1
  have hexp : ∀ D : ι → Option Y,
      starRingEnd ℂ (∑ H : ι → Y, ((∏ k : ι, stdDecompIsom Y (D k) (H k) : ℝ) : ℂ) * φ H) *
        (∑ H : ι → Y, ((∏ k : ι, stdDecompIsom Y (D k) (H k) : ℝ) : ℂ) * φ H) =
      ∑ H₁ : ι → Y, ∑ H₂ : ι → Y,
        (((∏ k : ι, stdDecompIsom Y (D k) (H₁ k)) * (∏ k : ι, stdDecompIsom Y (D k) (H₂ k)) : ℝ) : ℂ) *
          (starRingEnd ℂ (φ H₁) * φ H₂) := by
    intro D; rw [map_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro H₁ _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro H₂ _
    rw [_root_.map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro H₁ _
  rw [Finset.sum_comm]
  have hinner : ∀ H₂ : ι → Y,
      ∑ D : ι → Option Y,
        (((∏ k : ι, stdDecompIsom Y (D k) (H₁ k)) * (∏ k : ι, stdDecompIsom Y (D k) (H₂ k)) : ℝ) : ℂ) *
          (starRingEnd ℂ (φ H₁) * φ H₂) =
      (if H₁ = H₂ then (1 : ℂ) else 0) * (starRingEnd ℂ (φ H₁) * φ H₂) := by
    intro H₂
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_fullWeight_mul]
    split_ifs <;> simp
  simp_rw [hinner]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Exact contraction of `decompMap`: `∑ H, ‖decompMap ι c H‖² ≤ ∑ D, ‖c D‖²`,
    proved directly via the nonnegative residual `∑ D, ‖c D - compMap ι (decompMap ι c) D‖² ≥ 0`! -/
lemma decompMap_norm_sq_le [Nonempty Y] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (c : (ι → Option Y) → ℂ) :
    ∑ H : ι → Y, ‖decompMap ι c H‖ ^ 2 ≤ ∑ D : ι → Option Y, ‖c D‖ ^ 2 := by
  let v := decompMap ι c
  let p := compMap ι v
  have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (starRingEnd ℂ z * z).re := fun z => by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hres_nn : 0 ≤ ∑ D : ι → Option Y, ‖c D - p D‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  -- Adjoint identity: `∑ D, conj (c D) * p D = ∑ H, conj (v H) * v H`:
  have hadj : ∑ D : ι → Option Y, starRingEnd ℂ (c D) * p D =
      ∑ H : ι → Y, starRingEnd ℂ (v H) * v H := by
    have hlhs : ∀ D : ι → Option Y, starRingEnd ℂ (c D) * p D =
        ∑ H : ι → Y, starRingEnd ℂ (c D) * (((∏ k : ι, stdDecompIsom Y (D k) (H k) : ℝ) : ℂ) * v H) := by
      intro D; simp only [p, compMap]; rw [Finset.mul_sum]
    simp_rw [hlhs]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro H _
    have hconj : starRingEnd ℂ (v H) =
        ∑ D : ι → Option Y, starRingEnd ℂ (c D) * ((∏ k : ι, stdDecompIsom Y (D k) (H k) : ℝ) : ℂ) := by
      simp only [v, decompMap, map_sum, _root_.map_mul, Complex.conj_ofReal]
      apply Finset.sum_congr rfl; intro D _; ring
    rw [hconj, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro D _; ring
  have hadj_sym : ∑ D : ι → Option Y, starRingEnd ℂ (p D) * c D =
      ∑ H : ι → Y, starRingEnd ℂ (v H) * v H := by
    have h1 := congrArg (starRingEnd ℂ) hadj
    simp only [map_sum, _root_.map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at h1
    convert h1 using 1
    · apply Finset.sum_congr rfl; intro D _; ring
    · apply Finset.sum_congr rfl; intro H _; ring
  have hp_norm : ∑ D : ι → Option Y, ‖p D‖ ^ 2 = ∑ H : ι → Y, ‖v H‖ ^ 2 := compMap_norm_sq ι v
  have hexpand : ∑ D : ι → Option Y, ‖c D - p D‖ ^ 2 =
      (∑ D : ι → Option Y, ‖c D‖ ^ 2) - (∑ H : ι → Y, ‖v H‖ ^ 2) := by
    have hpt : ∀ D : ι → Option Y,
        ‖c D - p D‖ ^ 2 =
          ‖c D‖ ^ 2 - (starRingEnd ℂ (c D) * p D).re - (starRingEnd ℂ (p D) * c D).re + ‖p D‖ ^ 2 := by
      intro D
      rw [hnorm_re (c D - p D), hnorm_re (c D), hnorm_re (p D)]
      rw [map_sub]
      have hmul : (starRingEnd ℂ (c D) - starRingEnd ℂ (p D)) * (c D - p D) =
          starRingEnd ℂ (c D) * c D - starRingEnd ℂ (c D) * p D -
          starRingEnd ℂ (p D) * c D + starRingEnd ℂ (p D) * p D := by ring
      rw [hmul]; simp
    simp_rw [hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Complex.re_sum]
    rw [hadj, hadj_sym, hp_norm]
    have hv_re : (∑ H : ι → Y, starRingEnd ℂ (v H) * v H).re = ∑ H : ι → Y, ‖v H‖ ^ 2 := by
      rw [Complex.re_sum]; apply Finset.sum_congr rfl; intro H _; exact (hnorm_re (v H)).symm
    rw [hv_re]; ring
  linarith

/-! ### Explicit entries of `stdDecompIsom` and the 2-slot diagonal no-collision bound (`12 / M`) -/

lemma stdDecompIsom_none [Nonempty Y] (y : Y) :
    stdDecompIsom Y none y = 1 / Real.sqrt (Fintype.card Y) := by
  simp [stdDecompIsom, stdDecompSlot, uVec, botVec]

lemma stdDecompIsom_some [Nonempty Y] (z y : Y) :
    stdDecompIsom Y (some z) y = (if z = y then (1 : ℝ) else 0) - 1 / (Fintype.card Y : ℝ) := by
  have hpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : Real.sqrt (Fintype.card Y) * Real.sqrt (Fintype.card Y) = Fintype.card Y :=
    Real.mul_self_sqrt (le_of_lt hpos)
  simp only [stdDecompIsom, stdDecompSlot, of_apply, sub_apply, one_apply, Option.some.injEq,
    uVec, botVec, sub_zero]
  have hdiv : (1 / Real.sqrt (Fintype.card Y)) * (1 / Real.sqrt (Fintype.card Y)) =
      1 / (Fintype.card Y : ℝ) := by
    rw [div_mul_div_comm, one_mul, hsq]
  rw [hdiv]

/-- Complex Cauchy-Schwarz on a finite sum: `‖∑ z, f z‖² ≤ |ι| * ∑ z, ‖f z‖²`. -/
lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    ‖∑ z : ι, f z‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ z : ι, ‖f z‖ ^ 2 := by
  have h1 : ‖∑ z : ι, f z‖ ≤ ∑ z : ι, ‖f z‖ := norm_sum_le _ _
  have h2 : ‖∑ z : ι, f z‖ ^ 2 ≤ (∑ z : ι, ‖f z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ => (1 : ℝ)) (fun z => ‖f z‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h3
  exact le_trans h2 h3

omit [DecidableEq Y] in
/-- Mean-centering reduces `L²` norm on `Y → ℂ`:
    `∑ y, ‖a y - (1 / M) * ∑ z, a z‖² ≤ ∑ y, ‖a y‖²`. -/
lemma sum_sub_mean_norm_sq_le [Nonempty Y] (a : Y → ℂ) :
    ∑ y : Y, ‖a y - (((1 / (Fintype.card Y : ℝ) : ℝ) : ℂ) * ∑ z : Y, a z)‖ ^ 2 ≤
      ∑ y : Y, ‖a y‖ ^ 2 := by
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hM_pos
  set μ : ℂ := ((1 / M : ℝ) : ℂ) * ∑ z : Y, a z
  have hsum_a : ∑ y : Y, a y = (M : ℂ) * μ := by
    simp only [μ, Complex.ofReal_div, Complex.ofReal_one]
    field_simp [hM_ne]
  have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (starRingEnd ℂ z * z).re := fun z => by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hpt : ∀ y : Y,
      ‖a y - μ‖ ^ 2 = ‖a y‖ ^ 2 - (starRingEnd ℂ (a y) * μ).re - (starRingEnd ℂ μ * a y).re + ‖μ‖ ^ 2 := by
    intro y
    rw [hnorm_re (a y - μ), hnorm_re (a y), hnorm_re μ, map_sub]
    have hmul : (starRingEnd ℂ (a y) - starRingEnd ℂ μ) * (a y - μ) =
        starRingEnd ℂ (a y) * a y - starRingEnd ℂ (a y) * μ -
        starRingEnd ℂ μ * a y + starRingEnd ℂ μ * μ := by ring
    rw [hmul]; simp
  simp_rw [hpt]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Complex.re_sum,
    ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum_a]
  have hMμ1 : (starRingEnd ℂ ((M : ℂ) * μ) * μ).re = M * ‖μ‖ ^ 2 := by
    rw [_root_.map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul, ← hnorm_re]
  have hMμ2 : (starRingEnd ℂ μ * ((M : ℂ) * μ)).re = M * ‖μ‖ ^ 2 := by
    have hcomm : starRingEnd ℂ μ * ((M : ℂ) * μ) = (M : ℂ) * (starRingEnd ℂ μ * μ) := by ring
    rw [hcomm]; simp [← hnorm_re]
  rw [hMμ1, hMμ2]
  have hnn : 0 ≤ M * ‖μ‖ ^ 2 := mul_nonneg (le_of_lt hM_pos) (sq_nonneg _)
  change (∑ y : Y, ‖a y‖ ^ 2) - M * ‖μ‖ ^ 2 - M * ‖μ‖ ^ 2 + M * ‖μ‖ ^ 2 ≤ ∑ y : Y, ‖a y‖ ^ 2
  linarith

/-- **2-Slot No-Collision Diagonal Readout Bound (`12 / |Y|`, Pure Standard Axioms):**
    If `c : Option Y → Option Y → ℂ` vanishes on the collision diagonal (`c (some z) (some z) = 0`),
    then the diagonal overlap after Zhandry decompression satisfies:
      `∑ y : Y, ‖∑ i₁ i₂, V(i₁, y) V(i₂, y) c(i₁, i₂)‖² ≤ (12 / |Y|) * ∑ i₁ i₂, ‖c(i₁, i₂)‖²`! -/
lemma twoSlot_diag_no_coll_norm_sq_le [Nonempty Y] (c : Option Y → Option Y → ℂ)
    (hdiag : ∀ z : Y, c (some z) (some z) = 0) :
    ∑ y : Y, ‖∑ i₁ : Option Y, ∑ i₂ : Option Y,
        ((stdDecompIsom Y i₁ y * stdDecompIsom Y i₂ y : ℝ) : ℂ) * c i₁ i₂‖ ^ 2 ≤
      (12 / (Fintype.card Y : ℝ)) * ∑ i₁ : Option Y, ∑ i₂ : Option Y, ‖c i₁ i₂‖ ^ 2 := by
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt (le_of_lt hM_pos)
  -- Split the inner double sum into 4 orthogonal pieces `(⊥,⊥), (⊥,·), (·,⊥), (·,·)`:
  let T00 : Y → ℂ := fun _ => ((1 / M : ℝ) : ℂ) * c none none
  let T01 : Y → ℂ := fun y =>
    ((1 / Real.sqrt M : ℝ) : ℂ) *
      (c none (some y) - ((1 / M : ℝ) : ℂ) * ∑ z : Y, c none (some z))
  let T10 : Y → ℂ := fun y =>
    ((1 / Real.sqrt M : ℝ) : ℂ) *
      (c (some y) none - ((1 / M : ℝ) : ℂ) * ∑ z : Y, c (some z) none)
  let T11 : Y → ℂ := fun y =>
    -(((1 / M : ℝ) : ℂ) * ∑ z₂ : Y, c (some y) (some z₂))
    - (((1 / M : ℝ) : ℂ) * ∑ z₁ : Y, c (some z₁) (some y))
    + (((1 / M ^ 2 : ℝ) : ℂ) * ∑ z₁ : Y, ∑ z₂ : Y, c (some z₁) (some z₂))
  have hdecomp : ∀ y : Y,
      (∑ i₁ : Option Y, ∑ i₂ : Option Y,
        ((stdDecompIsom Y i₁ y * stdDecompIsom Y i₂ y : ℝ) : ℂ) * c i₁ i₂) =
      T00 y + T01 y + T10 y + T11 y := by
    intro y
    rw [Fintype.sum_option]
    simp_rw [Fintype.sum_option]
    -- Piece 1: `(none, none)`
    have h00 : ((stdDecompIsom Y none y * stdDecompIsom Y none y : ℝ) : ℂ) * c none none = T00 y := by
      simp only [T00, stdDecompIsom_none]
      congr 1; exact_mod_cast (by rw [div_mul_div_comm, one_mul, ← sq, hsqM] :
        (1 / Real.sqrt M) * (1 / Real.sqrt M) = 1 / M)
    -- Piece 2: `(none, some z₂)`
    have h01 : ∑ z₂ : Y, ((stdDecompIsom Y none y * stdDecompIsom Y (some z₂) y : ℝ) : ℂ) * c none (some z₂) =
        T01 y := by
      have hterm : ∀ z₂ : Y,
          ((stdDecompIsom Y none y * stdDecompIsom Y (some z₂) y : ℝ) : ℂ) * c none (some z₂) =
          ((1 / Real.sqrt M : ℝ) : ℂ) *
            ((if z₂ = y then c none (some z₂) else 0) - ((1 / M : ℝ) : ℂ) * c none (some z₂)) := by
        intro z₂; simp only [stdDecompIsom_none, stdDecompIsom_some, show (Fintype.card Y : ℝ) = M from rfl,
          Complex.ofReal_mul, Complex.ofReal_sub]
        split_ifs <;> simp <;> ring
      simp only [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        T01]
    -- Piece 3: `(some z₁, none)`
    have h10 : ∑ z₁ : Y, ((stdDecompIsom Y (some z₁) y * stdDecompIsom Y none y : ℝ) : ℂ) * c (some z₁) none =
        T10 y := by
      have hterm : ∀ z₁ : Y,
          ((stdDecompIsom Y (some z₁) y * stdDecompIsom Y none y : ℝ) : ℂ) * c (some z₁) none =
          ((1 / Real.sqrt M : ℝ) : ℂ) *
            ((if z₁ = y then c (some z₁) none else 0) - ((1 / M : ℝ) : ℂ) * c (some z₁) none) := by
        intro z₁; simp only [stdDecompIsom_none, stdDecompIsom_some, show (Fintype.card Y : ℝ) = M from rfl,
          Complex.ofReal_mul, Complex.ofReal_sub]
        split_ifs <;> simp <;> ring
      simp only [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        T10]
    -- Piece 4: `(some z₁, some z₂)` using `c (some y) (some y) = 0`!
    have h11 : ∑ z₁ : Y, ∑ z₂ : Y,
          ((stdDecompIsom Y (some z₁) y * stdDecompIsom Y (some z₂) y : ℝ) : ℂ) * c (some z₁) (some z₂) =
        T11 y := by
      have hterm : ∀ z₁ z₂ : Y,
          ((stdDecompIsom Y (some z₁) y * stdDecompIsom Y (some z₂) y : ℝ) : ℂ) * c (some z₁) (some z₂) =
          (if z₁ = y ∧ z₂ = y then c (some z₁) (some z₂) else 0)
          - ((1 / M : ℝ) : ℂ) * (if z₁ = y then c (some z₁) (some z₂) else 0)
          - ((1 / M : ℝ) : ℂ) * (if z₂ = y then c (some z₁) (some z₂) else 0)
          + ((1 / M ^ 2 : ℝ) : ℂ) * c (some z₁) (some z₂) := by
        intro z₁ z₂
        simp only [stdDecompIsom_some, show (Fintype.card Y : ℝ) = M from rfl]
        by_cases h1 : z₁ = y <;> by_cases h2 : z₂ = y <;>
          simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_sub,
            Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_zero] <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hd0 : ∑ z₁ : Y, ∑ z₂ : Y, (if z₁ = y ∧ z₂ = y then c (some z₁) (some z₂) else 0) = 0 := by
        have hinner : ∀ z₁ : Y, ∑ z₂ : Y, (if z₁ = y ∧ z₂ = y then c (some z₁) (some z₂) else 0) =
            if z₁ = y then c (some y) (some y) else 0 := by
          intro z₁; by_cases h1 : z₁ = y
          · subst h1; simp [Finset.sum_ite_eq']
          · simp [h1]
        simp_rw [hinner, hdiag y]; simp
      have hS1 : ∑ z₁ : Y, ∑ z₂ : Y, (if z₁ = y then c (some z₁) (some z₂) else 0) =
          ∑ z₂ : Y, c (some y) (some z₂) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro z₂ _
        simp [Finset.sum_ite_eq']
      have hS2 : ∑ z₁ : Y, ∑ z₂ : Y, (if z₂ = y then c (some z₁) (some z₂) else 0) =
          ∑ z₁ : Y, c (some z₁) (some y) := by
        apply Finset.sum_congr rfl; intro z₁ _
        simp [Finset.sum_ite_eq']
      rw [hd0, hS1, hS2]
      simp only [T11]; ring
    rw [Finset.sum_add_distrib, h00, h01, h10, h11]; ring
  -- Bound each of the 4 pieces:
  have hB00 : ∑ y : Y, ‖T00 y‖ ^ 2 = (1 / M) * ‖c none none‖ ^ 2 := by
    have hpt : ∀ y : Y, ‖T00 y‖ ^ 2 = (1 / M ^ 2) * ‖c none none‖ ^ 2 := fun _ => by
      simp only [T00, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, _root_.sq_abs, one_div, inv_pow]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change M * (1 / M ^ 2 * ‖c none none‖ ^ 2) = 1 / M * ‖c none none‖ ^ 2
    field_simp [hM_ne]; ring
  have hB01 : ∑ y : Y, ‖T01 y‖ ^ 2 ≤ (1 / M) * ∑ z : Y, ‖c none (some z)‖ ^ 2 := by
    have hpt : ∀ y : Y, ‖T01 y‖ ^ 2 =
        (1 / M) * ‖c none (some y) - ((1 / M : ℝ) : ℂ) * ∑ z : Y, c none (some z)‖ ^ 2 := fun y => by
      simp only [T01, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        _root_.abs_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg M)), mul_pow, div_pow, one_pow, hsqM]
    simp_rw [hpt, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_sub_mean_norm_sq_le (fun z => c none (some z)))
      (div_nonneg zero_le_one (le_of_lt hM_pos))
  have hB10 : ∑ y : Y, ‖T10 y‖ ^ 2 ≤ (1 / M) * ∑ z : Y, ‖c (some z) none‖ ^ 2 := by
    have hpt : ∀ y : Y, ‖T10 y‖ ^ 2 =
        (1 / M) * ‖c (some y) none - ((1 / M : ℝ) : ℂ) * ∑ z : Y, c (some z) none‖ ^ 2 := fun y => by
      simp only [T10, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        _root_.abs_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg M)), mul_pow, div_pow, one_pow, hsqM]
    simp_rw [hpt, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_sub_mean_norm_sq_le (fun z => c (some z) none))
      (div_nonneg zero_le_one (le_of_lt hM_pos))
  have hB11 : ∑ y : Y, ‖T11 y‖ ^ 2 ≤ (9 / M) * ∑ z₁ : Y, ∑ z₂ : Y, ‖c (some z₁) (some z₂)‖ ^ 2 := by
    set S : ℝ := ∑ z₁ : Y, ∑ z₂ : Y, ‖c (some z₁) (some z₂)‖ ^ 2
    have hpt : ∀ y : Y, ‖T11 y‖ ^ 2 ≤
        3 * ((1 / M ^ 2) * ‖∑ z₂ : Y, c (some y) (some z₂)‖ ^ 2 +
             (1 / M ^ 2) * ‖∑ z₁ : Y, c (some z₁) (some y)‖ ^ 2 +
             (1 / M ^ 4) * ‖∑ z₁ : Y, ∑ z₂ : Y, c (some z₁) (some z₂)‖ ^ 2) := by
      intro y
      set u1 : ℂ := -(((1 / M : ℝ) : ℂ) * ∑ z₂ : Y, c (some y) (some z₂))
      set u2 : ℂ := -(((1 / M : ℝ) : ℂ) * ∑ z₁ : Y, c (some z₁) (some y))
      set u3 : ℂ := ((1 / M ^ 2 : ℝ) : ℂ) * ∑ z₁ : Y, ∑ z₂ : Y, c (some z₁) (some z₂)
      have hT : T11 y = u1 + u2 + u3 := by simp only [T11, u1, u2, u3]; ring
      rw [hT]
      have htri : ‖u1 + u2 + u3‖ ≤ ‖u1‖ + ‖u2‖ + ‖u3‖ :=
        le_trans (norm_add_le _ _) (add_le_add_right (norm_add_le _ _) _)
      have hsq3 : ‖u1 + u2 + u3‖ ^ 2 ≤ 3 * (‖u1‖ ^ 2 + ‖u2‖ ^ 2 + ‖u3‖ ^ 2) := by
        have hle := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖u1‖ - ‖u2‖), sq_nonneg (‖u1‖ - ‖u3‖), sq_nonneg (‖u2‖ - ‖u3‖)]
      have hu1 : ‖u1‖ ^ 2 = (1 / M ^ 2) * ‖∑ z₂ : Y, c (some y) (some z₂)‖ ^ 2 := by
        simp only [u1, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, _root_.sq_abs, one_div, inv_pow]
      have hu2 : ‖u2‖ ^ 2 = (1 / M ^ 2) * ‖∑ z₁ : Y, c (some z₁) (some y)‖ ^ 2 := by
        simp only [u2, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, _root_.sq_abs, one_div, inv_pow]
      have hu3 : ‖u3‖ ^ 2 = (1 / M ^ 4) * ‖∑ z₁ : Y, ∑ z₂ : Y, c (some z₁) (some z₂)‖ ^ 2 := by
        simp only [u3, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, _root_.sq_abs, div_pow, one_pow]
        ring
      rw [hu1, hu2, hu3] at hsq3; exact hsq3
    have hsum1 : ∑ y : Y, ‖∑ z₂ : Y, c (some y) (some z₂)‖ ^ 2 ≤ M * S := by
      have h1 : ∑ y : Y, ‖∑ z₂ : Y, c (some y) (some z₂)‖ ^ 2 ≤
          ∑ y : Y, (M * ∑ z₂ : Y, ‖c (some y) (some z₂)‖ ^ 2) :=
        Finset.sum_le_sum (fun y _ => norm_sum_sq_le_card_mul_sum_norm_sq (fun z₂ => c (some y) (some z₂)))
      rw [← Finset.mul_sum] at h1; exact h1
    have hsum2 : ∑ y : Y, ‖∑ z₁ : Y, c (some z₁) (some y)‖ ^ 2 ≤ M * S := by
      have h1 : ∑ y : Y, ‖∑ z₁ : Y, c (some z₁) (some y)‖ ^ 2 ≤
          ∑ y : Y, (M * ∑ z₁ : Y, ‖c (some z₁) (some y)‖ ^ 2) :=
        Finset.sum_le_sum (fun y _ => norm_sum_sq_le_card_mul_sum_norm_sq (fun z₁ => c (some z₁) (some y)))
      rw [← Finset.mul_sum, Finset.sum_comm] at h1; exact h1
    have hsum3 : ‖∑ z₁ : Y, ∑ z₂ : Y, c (some z₁) (some z₂)‖ ^ 2 ≤ M ^ 2 * S := by
      have h1 := norm_sum_sq_le_card_mul_sum_norm_sq (fun z₁ : Y => ∑ z₂ : Y, c (some z₁) (some z₂))
      have h2 : ∑ z₁ : Y, ‖∑ z₂ : Y, c (some z₁) (some z₂)‖ ^ 2 ≤ M * S := hsum1
      have h3 : M * ∑ z₁ : Y, ‖∑ z₂ : Y, c (some z₁) (some z₂)‖ ^ 2 ≤ M * (M * S) :=
        mul_le_mul_of_nonneg_left h2 (le_of_lt hM_pos)
      calc ‖∑ z₁ : Y, ∑ z₂ : Y, c (some z₁) (some z₂)‖ ^ 2 ≤ M * (M * S) := le_trans h1 h3
        _ = M ^ 2 * S := by ring
    have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset Y)) (fun y _ => hpt y)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_all
    have hinv2_nn : 0 ≤ 1 / M ^ 2 := div_nonneg zero_le_one (sq_nonneg M)
    have hinv4_nn : 0 ≤ 1 / M ^ 4 := div_nonneg zero_le_one (pow_nonneg (le_of_lt hM_pos) 4)
    have ht1 : (1 / M ^ 2) * ∑ y : Y, ‖∑ z₂ : Y, c (some y) (some z₂)‖ ^ 2 ≤ (1 / M) * S := by
      calc (1 / M ^ 2) * ∑ y : Y, ‖∑ z₂ : Y, c (some y) (some z₂)‖ ^ 2
          ≤ (1 / M ^ 2) * (M * S) := mul_le_mul_of_nonneg_left hsum1 hinv2_nn
        _ = (1 / M) * S := by field_simp [hM_ne]; ring
    have ht2 : (1 / M ^ 2) * ∑ y : Y, ‖∑ z₁ : Y, c (some z₁) (some y)‖ ^ 2 ≤ (1 / M) * S := by
      calc (1 / M ^ 2) * ∑ y : Y, ‖∑ z₁ : Y, c (some z₁) (some y)‖ ^ 2
          ≤ (1 / M ^ 2) * (M * S) := mul_le_mul_of_nonneg_left hsum2 hinv2_nn
        _ = (1 / M) * S := by field_simp [hM_ne]; ring
    have ht3 : (1 / M ^ 4) * (M * ‖∑ z₁ : Y, ∑ z₂ : Y, c (some z₁) (some z₂)‖ ^ 2) ≤ (1 / M) * S := by
      calc (1 / M ^ 4) * (M * ‖∑ z₁ : Y, ∑ z₂ : Y, c (some z₁) (some z₂)‖ ^ 2)
          ≤ (1 / M ^ 4) * (M * (M ^ 2 * S)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum3 (le_of_lt hM_pos)) hinv4_nn
        _ = (1 / M) * S := by field_simp [hM_ne]; ring
    change ∑ y : Y, ‖T11 y‖ ^ 2 ≤ _ at hsum_all
    calc ∑ y : Y, ‖T11 y‖ ^ 2
        ≤ 3 * ((1 / M) * S + (1 / M) * S + (1 / M) * S) := by linarith
      _ = (9 / M) * S := by ring
  -- Combine with weighted Cauchy-Schwarz `(x0 + x1 + x2 + x3)² ≤ 12 * (x0² + x1² + x2² + x3² / 9)`!
  have hcomb : ∀ y : Y, ‖T00 y + T01 y + T10 y + T11 y‖ ^ 2 ≤
      12 * (‖T00 y‖ ^ 2 + ‖T01 y‖ ^ 2 + ‖T10 y‖ ^ 2 + ‖T11 y‖ ^ 2 / 9) := by
    intro y
    have htri : ‖T00 y + T01 y + T10 y + T11 y‖ ≤ ‖T00 y‖ + ‖T01 y‖ + ‖T10 y‖ + ‖T11 y‖ :=
      le_trans (norm_add_le _ _)
        (add_le_add_right (le_trans (norm_add_le _ _) (add_le_add_right (norm_add_le _ _) _)) _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖T00 y‖ - ‖T01 y‖), sq_nonneg (‖T00 y‖ - ‖T10 y‖),
      sq_nonneg (‖T01 y‖ - ‖T10 y‖), sq_nonneg (3 * ‖T00 y‖ - ‖T11 y‖ / 3),
      sq_nonneg (3 * ‖T01 y‖ - ‖T11 y‖ / 3), sq_nonneg (3 * ‖T10 y‖ - ‖T11 y‖ / 3)]
  have hsum_c : ∑ i₁ : Option Y, ∑ i₂ : Option Y, ‖c i₁ i₂‖ ^ 2 =
      ‖c none none‖ ^ 2 + (∑ z : Y, ‖c none (some z)‖ ^ 2) +
      (∑ z : Y, ‖c (some z) none‖ ^ 2) + (∑ z₁ : Y, ∑ z₂ : Y, ‖c (some z₁) (some z₂)‖ ^ 2) := by
    rw [Fintype.sum_option]; simp_rw [Fintype.sum_option]; rw [Finset.sum_add_distrib]; ring
  have htot := Finset.sum_le_sum (s := (Finset.univ : Finset Y)) (fun y _ => hcomb y)
  simp_rw [hdecomp]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div] at htot
  change _ ≤ (12 / M) * _
  rw [hsum_c]
  have h11_div : (∑ y : Y, ‖T11 y‖ ^ 2) / 9 ≤ (1 / M) * ∑ z₁ : Y, ∑ z₂ : Y, ‖c (some z₁) (some z₂)‖ ^ 2 := by
    have h9 : (9 / M) * (∑ z₁ : Y, ∑ z₂ : Y, ‖c (some z₁) (some z₂)‖ ^ 2) =
        9 * ((1 / M) * ∑ z₁ : Y, ∑ z₂ : Y, ‖c (some z₁) (some z₂)‖ ^ 2) := by ring
    linarith
  have h12_mul : 12 * ((1 / M) * ‖c none none‖ ^ 2 + (1 / M) * ∑ z : Y, ‖c none (some z)‖ ^ 2 +
      (1 / M) * ∑ z : Y, ‖c (some z) none‖ ^ 2 +
      (1 / M) * ∑ z₁ : Y, ∑ z₂ : Y, ‖c (some z₁) (some z₂)‖ ^ 2) =
      (12 / M) * (‖c none none‖ ^ 2 + ∑ z : Y, ‖c none (some z)‖ ^ 2 +
        ∑ z : Y, ‖c (some z) none‖ ^ 2 + ∑ z₁ : Y, ∑ z₂ : Y, ‖c (some z₁) (some z₂)‖ ^ 2) := by ring
  linarith

/-! ### Full Multi-Slot No-Collision Diagonal Bound on `X → Y` -/

abbrev RestSlots (X : Type*) (x₁ x₂ : X) := {k : X // k ≠ x₁ ∧ k ≠ x₂}

def patch2Table (x₁ x₂ : X) (y₁ y₂ : Y) (g : RestSlots X x₁ x₂ → Y) : X → Y :=
  fun k => if h1 : k = x₁ then y₁ else if h2 : k = x₂ then y₂ else g ⟨k, h1, h2⟩

def patch2DB (x₁ x₂ : X) (i₁ i₂ : Option Y) (d : RestSlots X x₁ x₂ → Option Y) : X → Option Y :=
  fun k => if h1 : k = x₁ then i₁ else if h2 : k = x₂ then i₂ else d ⟨k, h1, h2⟩

def split2DBEquiv {x₁ x₂ : X} (hne : x₁ ≠ x₂) :
    (Option Y × Option Y × (RestSlots X x₁ x₂ → Option Y)) ≃ (X → Option Y) where
  toFun p := patch2DB x₁ x₂ p.1 p.2.1 p.2.2
  invFun D := (D x₁, D x₂, fun k => D k.1)
  left_inv p := by
    rcases p with ⟨i₁, i₂, d⟩
    refine Prod.ext (by simp [patch2DB]) (Prod.ext (by simp [patch2DB, hne.symm]) (funext fun k => by
      simp [patch2DB, k.2.1, k.2.2]))
  right_inv D := by
    funext k
    by_cases h1 : k = x₁
    · subst h1; simp [patch2DB]
    · by_cases h2 : k = x₂
      · subst h2; simp [patch2DB, h1]
      · simp [patch2DB, h1, h2]

lemma prod_patch2_eq {x₁ x₂ : X} (hne : x₁ ≠ x₂) (i₁ i₂ : Option Y) (y₁ y₂ : Y)
    (d : RestSlots X x₁ x₂ → Option Y) (g : RestSlots X x₁ x₂ → Y) :
    ∏ k : X, stdDecompIsom Y (patch2DB x₁ x₂ i₁ i₂ d k) (patch2Table x₁ x₂ y₁ y₂ g k) =
      stdDecompIsom Y i₁ y₁ * stdDecompIsom Y i₂ y₂ *
        ∏ k : RestSlots X x₁ x₂, stdDecompIsom Y (d k) (g k) := by
  have hx1_mem : x₁ ∈ (Finset.univ : Finset X) := Finset.mem_univ x₁
  rw [← Finset.mul_prod_erase Finset.univ _ hx1_mem]
  have hx2_mem : x₂ ∈ (Finset.univ : Finset X).erase x₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x₂⟩
  rw [← Finset.mul_prod_erase _ _ hx2_mem]
  have h1 : patch2DB x₁ x₂ i₁ i₂ d x₁ = i₁ := by simp [patch2DB]
  have h1' : patch2Table x₁ x₂ y₁ y₂ g x₁ = y₁ := by simp [patch2Table]
  have h2 : patch2DB x₁ x₂ i₁ i₂ d x₂ = i₂ := by simp [patch2DB, hne.symm]
  have h2' : patch2Table x₁ x₂ y₁ y₂ g x₂ = y₂ := by simp [patch2Table, hne.symm]
  rw [h1, h1', h2, h2', ← mul_assoc]
  congr 1
  refine Finset.prod_bij (fun k hk => ⟨k, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
      (Finset.mem_erase.mp hk).1⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a₁ _ a₂ _ heq; exact congrArg Subtype.val heq
  · intro b _
    exact ⟨b.1, Finset.mem_erase.mpr ⟨b.2.2, Finset.mem_erase.mpr ⟨b.2.1, Finset.mem_univ _⟩⟩, rfl⟩
  · intro k hk
    have hk2 : k ≠ x₂ := (Finset.mem_erase.mp hk).1
    have hk1 : k ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [patch2DB, patch2Table, hk1, hk2]

/-- **Multi-Slot No-Collision Readout Bound (`12 / |Y|`, Pure Standard Axioms):**
    For any `x₁ ≠ x₂` and any `c : (X → Option Y) → ℂ` supported on non-colliding databases
    (`has2Coll D → c D = 0`), the decompressed weight on `{H : H x₁ = H x₂}` is at most `(12 / |Y|) * ∑ ‖c D‖²`! -/
lemma multiSlot_no_coll_diag_norm_sq_le [Nonempty Y] {x₁ x₂ : X} (hne : x₁ ≠ x₂)
    (c : (X → Option Y) → ℂ) (hnc : ∀ D : X → Option Y, has2Coll D → c D = 0) :
    ∑ H : X → Y, (if H x₁ = H x₂ then ‖decompMap X c H‖ ^ 2 else 0) ≤
      (12 / (Fintype.card Y : ℝ)) * ∑ D : X → Option Y, ‖c D‖ ^ 2 := by
  -- Reindex `{H : H x₁ = H x₂}` via `(y, g) ↦ patch2Table x₁ x₂ y y g`:
  have hsum_H :
      ∑ H : X → Y, (if H x₁ = H x₂ then ‖decompMap X c H‖ ^ 2 else 0) =
      ∑ y : Y, ∑ g : RestSlots X x₁ x₂ → Y, ‖decompMap X c (patch2Table x₁ x₂ y y g)‖ ^ 2 := by
    let eH : (Y × Y × (RestSlots X x₁ x₂ → Y)) ≃ (X → Y) :=
      { toFun := fun p => patch2Table x₁ x₂ p.1 p.2.1 p.2.2
        invFun := fun H => (H x₁, H x₂, fun k => H k.1)
        left_inv := fun ⟨y₁, y₂, g⟩ =>
          Prod.ext (by simp [patch2Table]) (Prod.ext (by simp [patch2Table, hne.symm]) (funext fun k => by
            simp [patch2Table, k.2.1, k.2.2]))
        right_inv := fun H => by
          funext k; by_cases h1 : k = x₁
          · subst h1; simp [patch2Table]
          · by_cases h2 : k = x₂
            · subst h2; simp [patch2Table, h1]
            · simp [patch2Table, h1, h2] }
    rw [← Fintype.sum_equiv eH _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro y₁ _
    rw [Fintype.sum_prod_type]
    have hpt : ∀ y₂ : Y,
        ∑ g : RestSlots X x₁ x₂ → Y,
          (if eH (y₁, y₂, g) x₁ = eH (y₁, y₂, g) x₂ then ‖decompMap X c (eH (y₁, y₂, g))‖ ^ 2 else 0) =
        if y₂ = y₁ then ∑ g : RestSlots X x₁ x₂ → Y, ‖decompMap X c (patch2Table x₁ x₂ y₁ y₁ g)‖ ^ 2 else 0 := by
      intro y₂
      have heq1 : ∀ g, eH (y₁, y₂, g) x₁ = y₁ := fun _ => by simp [eH, patch2Table]
      have heq2 : ∀ g, eH (y₁, y₂, g) x₂ = y₂ := fun _ => by simp [eH, patch2Table, hne.symm]
      simp_rw [heq1, heq2]
      by_cases hy : y₂ = y₁
      · subst hy; simp [eH]
      · have hy' : y₁ ≠ y₂ := Ne.symm hy
        simp [hy, hy']
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum_H]
  -- For each `y`, factor `decompMap X c (patch2Table x₁ x₂ y y g) = decompMap (RestSlots X x₁ x₂) (w y) g`:
  let w : Y → (RestSlots X x₁ x₂ → Option Y) → ℂ := fun y d =>
    ∑ i₁ : Option Y, ∑ i₂ : Option Y,
      ((stdDecompIsom Y i₁ y * stdDecompIsom Y i₂ y : ℝ) : ℂ) * c (patch2DB x₁ x₂ i₁ i₂ d)
  have hfact : ∀ y g, decompMap X c (patch2Table x₁ x₂ y y g) = decompMap (RestSlots X x₁ x₂) (w y) g := by
    intro y g
    unfold decompMap
    rw [← Fintype.sum_equiv (split2DBEquiv hne) _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hsw : ∀ i₁ : Option Y,
        ∑ i₂ : Option Y, ∑ d : RestSlots X x₁ x₂ → Option Y,
          ((∏ k : X, stdDecompIsom Y (split2DBEquiv hne (i₁, i₂, d) k) (patch2Table x₁ x₂ y y g k) : ℝ) : ℂ) *
            c (split2DBEquiv hne (i₁, i₂, d)) =
        ∑ d : RestSlots X x₁ x₂ → Option Y, ∑ i₂ : Option Y,
          ((∏ k : X, stdDecompIsom Y (patch2DB x₁ x₂ i₁ i₂ d k) (patch2Table x₁ x₂ y y g k) : ℝ) : ℂ) *
            c (patch2DB x₁ x₂ i₁ i₂ d) := fun i₁ => by
      rw [Finset.sum_comm]; rfl
    simp_rw [hsw]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    simp only [w]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i₂ _
    rw [prod_patch2_eq hne, Complex.ofReal_mul, Complex.ofReal_mul]; ring
  have hstep1 : ∑ y : Y, ∑ g : RestSlots X x₁ x₂ → Y, ‖decompMap X c (patch2Table x₁ x₂ y y g)‖ ^ 2 ≤
      ∑ y : Y, ∑ d : RestSlots X x₁ x₂ → Option Y, ‖w y d‖ ^ 2 := by
    apply Finset.sum_le_sum; intro y _
    simp_rw [hfact y]
    exact decompMap_norm_sq_le (RestSlots X x₁ x₂) (w y)
  have hstep2 : ∑ y : Y, ∑ d : RestSlots X x₁ x₂ → Option Y, ‖w y d‖ ^ 2 ≤
      (12 / (Fintype.card Y : ℝ)) * ∑ D : X → Option Y, ‖c D‖ ^ 2 := by
    rw [Finset.sum_comm]
    have hper_d : ∀ d : RestSlots X x₁ x₂ → Option Y,
        ∑ y : Y, ‖w y d‖ ^ 2 ≤
          (12 / (Fintype.card Y : ℝ)) * ∑ i₁ : Option Y, ∑ i₂ : Option Y, ‖c (patch2DB x₁ x₂ i₁ i₂ d)‖ ^ 2 := by
      intro d
      apply twoSlot_diag_no_coll_norm_sq_le (fun i₁ i₂ => c (patch2DB x₁ x₂ i₁ i₂ d))
      intro z
      apply hnc
      exact ⟨x₁, x₂, hne, z, by simp [patch2DB], by simp [patch2DB, hne.symm]⟩
    have hsum_d := Finset.sum_le_sum (s := (Finset.univ : Finset (RestSlots X x₁ x₂ → Option Y))) (fun d _ => hper_d d)
    rw [← Finset.mul_sum] at hsum_d
    have hreidx : ∑ D : X → Option Y, ‖c D‖ ^ 2 =
        ∑ d : RestSlots X x₁ x₂ → Option Y, ∑ i₁ : Option Y, ∑ i₂ : Option Y, ‖c (patch2DB x₁ x₂ i₁ i₂ d)‖ ^ 2 := by
      rw [← Fintype.sum_equiv (split2DBEquiv hne) _ _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hsw2 : ∀ i₁ : Option Y,
          ∑ i₂ : Option Y, ∑ d : RestSlots X x₁ x₂ → Option Y, ‖c (patch2DB x₁ x₂ i₁ i₂ d)‖ ^ 2 =
          ∑ d : RestSlots X x₁ x₂ → Option Y, ∑ i₂ : Option Y, ‖c (patch2DB x₁ x₂ i₁ i₂ d)‖ ^ 2 :=
        fun _ => Finset.sum_comm
      change ∑ i₁ : Option Y, ∑ i₂ : Option Y, ∑ d : RestSlots X x₁ x₂ → Option Y, ‖c (patch2DB x₁ x₂ i₁ i₂ d)‖ ^ 2 = _
      simp_rw [hsw2]; rw [Finset.sum_comm]
    rw [← hreidx] at hsum_d
    exact hsum_d
  exact le_trans hstep1 hstep2

omit [DecidableEq A] in
/-- **G1 ZERO-EXTRA-QUERY ZHANDRY STANDARD-ORACLE OUTPUT-TO-DATABASE READOUT THEOREM (Pure Standard Axioms!):**
    For EVERY finite `A, X, Y` (`[Nonempty Y]`), EVERY readout map `out : A → X × X`,
    and EVERY normalized global QROM state `ψ` (`∑ ‖ψ‖² = 1`):
      `√(stdCollisionFindProb out ψ) ≤ √(compCollisionProb ψ) + √(12 / |Y|)`!
    Proved in 100% PURE STANDARD AXIOMS (`[propext, Classical.choice, Quot.sound]`) with ZERO extra queries! -/
theorem stdCollisionFindProb_sqrt_le [Nonempty Y]
    (out : A → X × X) (ψ : GlobalState A X Y)
    (hnorm : ∑ a : A, ∑ x : X, ∑ y : Y, ∑ H : X → Y, ‖ψ ⟨a, x, y, H⟩‖ ^ 2 = 1) :
    Real.sqrt (stdCollisionFindProb out ψ) ≤
      Real.sqrt (compCollisionProb ψ) + Real.sqrt (12 / (Fintype.card Y : ℝ)) := by
  classical
  letI : DecidablePred (has2Coll (X := X) (Y := Y)) := Classical.decPred _
  -- Split each branch `φ(a,x,y) = decompMap X c_coll + decompMap X c_nc`:
  let cColl : A → X → Y → (X → Option Y) → ℂ := fun a x y D =>
    if has2Coll D then allSlotsComp (fun H => ψ ⟨a, x, y, H⟩) D else 0
  let cNc : A → X → Y → (X → Option Y) → ℂ := fun a x y D =>
    if has2Coll D then 0 else allSlotsComp (fun H => ψ ⟨a, x, y, H⟩) D
  let U : A × X × Y × (X → Y) → ℂ := fun ⟨a, x, y, H⟩ =>
    if (out a).1 ≠ (out a).2 ∧ H (out a).1 = H (out a).2 then decompMap X (cColl a x y) H else 0
  let V : A × X × Y × (X → Y) → ℂ := fun ⟨a, x, y, H⟩ =>
    if (out a).1 ≠ (out a).2 ∧ H (out a).1 = H (out a).2 then decompMap X (cNc a x y) H else 0
  have hsplit_ψ : ∀ a x y H,
      (if (out a).1 ≠ (out a).2 ∧ H (out a).1 = H (out a).2 then ψ ⟨a, x, y, H⟩ else 0) =
        U (a, x, y, H) + V (a, x, y, H) := by
    intro a x y H
    simp only [U, V]
    split_ifs with h
    · have hadd : ∀ D, cColl a x y D + cNc a x y D = allSlotsComp (fun H' => ψ ⟨a, x, y, H'⟩) D := by
        intro D; simp only [cColl, cNc]; split_ifs <;> simp
      have hlin : decompMap X (cColl a x y) H + decompMap X (cNc a x y) H =
          decompMap X (compMap X (fun H' => ψ ⟨a, x, y, H'⟩)) H := by
        unfold decompMap; rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro D _
        rw [← mul_add, hadd D, compMap_eq_allSlotsComp]
      rw [hlin, decompMap_compMap]
    · simp
  have hP_eq : stdCollisionFindProb out ψ =
      ∑ p : A × X × Y × (X → Y), ‖U p + V p‖ ^ 2 := by
    unfold stdCollisionFindProb
    rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro a _
    rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro x _
    rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro H _
    rw [← hsplit_ψ a x y H]
    split_ifs <;> simp
  have hU_le : ∑ p : A × X × Y × (X → Y), ‖U p‖ ^ 2 ≤ compCollisionProb ψ := by
    unfold compCollisionProb globalExp globalCompPot
    rw [Fintype.sum_prod_type]; apply Finset.sum_le_sum; intro a _
    rw [Fintype.sum_prod_type]; apply Finset.sum_le_sum; intro x _
    rw [Fintype.sum_prod_type]; apply Finset.sum_le_sum; intro y _
    calc ∑ H : X → Y, ‖U (a, x, y, H)‖ ^ 2
        ≤ ∑ H : X → Y, ‖decompMap X (cColl a x y) H‖ ^ 2 := by
          apply Finset.sum_le_sum; intro H _; simp only [U]
          split_ifs <;> simp [sq_nonneg]
      _ ≤ ∑ D : X → Option Y, ‖cColl a x y D‖ ^ 2 := decompMap_norm_sq_le X (cColl a x y)
      _ = ∑ D : X → Option Y, (if has2Coll D then (1 : ℝ) else 0) *
            ‖allSlotsComp (fun H => ψ ⟨a, x, y, H⟩) D‖ ^ 2 := by
          apply Finset.sum_congr rfl; intro D _; simp only [cColl]; split_ifs <;> simp
  have hV_le : ∑ p : A × X × Y × (X → Y), ‖V p‖ ^ 2 ≤ 12 / (Fintype.card Y : ℝ) := by
    have h1 : ∑ p : A × X × Y × (X → Y), ‖V p‖ ^ 2 ≤
        (12 / (Fintype.card Y : ℝ)) *
          ∑ a : A, ∑ x : X, ∑ y : Y, ∑ H : X → Y, ‖ψ ⟨a, x, y, H⟩‖ ^ 2 := by
      rw [Finset.mul_sum, Fintype.sum_prod_type]; apply Finset.sum_le_sum; intro a _
      rw [Finset.mul_sum, Fintype.sum_prod_type]; apply Finset.sum_le_sum; intro x _
      rw [Finset.mul_sum, Fintype.sum_prod_type]; apply Finset.sum_le_sum; intro y _
      by_cases hne : (out a).1 ≠ (out a).2
      · have hfilt : ∑ H : X → Y, ‖V (a, x, y, H)‖ ^ 2 =
            ∑ H : X → Y, if H (out a).1 = H (out a).2 then ‖decompMap X (cNc a x y) H‖ ^ 2 else 0 := by
          apply Finset.sum_congr rfl; intro H _; simp only [V]
          by_cases hH : H (out a).1 = H (out a).2
          · simp [hne, hH]
          · simp [hH]
        rw [hfilt]
        have hnc_le := multiSlot_no_coll_diag_norm_sq_le hne (cNc a x y) (fun D hD => by simp [cNc, hD])
        have hcNc_le : ∑ D : X → Option Y, ‖cNc a x y D‖ ^ 2 ≤
            ∑ H : X → Y, ‖ψ ⟨a, x, y, H⟩‖ ^ 2 := by
          rw [← compMap_norm_sq X (fun H => ψ ⟨a, x, y, H⟩)]
          apply Finset.sum_le_sum; intro D _; simp only [cNc, compMap_eq_allSlotsComp]
          split_ifs <;> simp [sq_nonneg]
        exact le_trans hnc_le (mul_le_mul_of_nonneg_left hcNc_le
          (div_nonneg (by norm_num) (Nat.cast_nonneg _)))
      · have hzero : ∑ H : X → Y, ‖V (a, x, y, H)‖ ^ 2 = 0 := by
          apply Finset.sum_eq_zero; intro H _; simp [V, hne]
        rw [hzero]
        exact mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _))
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    rw [hnorm, mul_one] at h1; exact h1
  -- Minkowski triangle inequality via Cauchy-Schwarz on `p : A × X × Y × (X → Y)`:
  set SU := ∑ p : A × X × Y × (X → Y), ‖U p‖ ^ 2
  set SV := ∑ p : A × X × Y × (X → Y), ‖V p‖ ^ 2
  have hSU_nn : 0 ≤ SU := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hSV_nn : 0 ≤ SV := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hCS : ∑ p : A × X × Y × (X → Y), ‖U p‖ * ‖V p‖ ≤ Real.sqrt SU * Real.sqrt SV := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖U p‖) (fun p => ‖V p‖)
    have hrhs : Real.sqrt (SU * SV) = Real.sqrt SU * Real.sqrt SV := Real.sqrt_mul hSU_nn SV
    calc ∑ p : A × X × Y × (X → Y), ‖U p‖ * ‖V p‖
        = Real.sqrt ((∑ p : A × X × Y × (X → Y), ‖U p‖ * ‖V p‖) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))).symm
      _ ≤ Real.sqrt (SU * SV) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt SU * Real.sqrt SV := hrhs
  have hMink : stdCollisionFindProb out ψ ≤ (Real.sqrt SU + Real.sqrt SV) ^ 2 := by
    rw [hP_eq]
    have hpt : ∀ p, ‖U p + V p‖ ^ 2 ≤ ‖U p‖ ^ 2 + 2 * (‖U p‖ * ‖V p‖) + ‖V p‖ ^ 2 := fun p => by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (U p) (V p)) 2
      linarith
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (A × X × Y × (X → Y)))) (fun p _ => hpt p)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hsq_exp : (Real.sqrt SU + Real.sqrt SV) ^ 2 = SU + 2 * (Real.sqrt SU * Real.sqrt SV) + SV := by
      have h1 := Real.sq_sqrt hSU_nn
      have h2 := Real.sq_sqrt hSV_nn
      nlinarith
    linarith
  have hsqrt_le : Real.sqrt (stdCollisionFindProb out ψ) ≤ Real.sqrt SU + Real.sqrt SV := by
    calc Real.sqrt (stdCollisionFindProb out ψ)
        ≤ Real.sqrt ((Real.sqrt SU + Real.sqrt SV) ^ 2) := Real.sqrt_le_sqrt hMink
      _ = Real.sqrt SU + Real.sqrt SV :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  exact le_trans hsqrt_le (add_le_add (Real.sqrt_le_sqrt hU_le) (Real.sqrt_le_sqrt hV_le))

end StandardCollisionAndReadout

/-! ### Part 3: Literal Standard Bitstring XOR-QROM & Exact Hadamard Conjugation (G2) -/

section StandardBitstringXorQROM

variable {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]

/-- Literal standard `n`-bit bitstring XOR random-oracle query:
    `|a, x, y⟩ |H⟩ ↦ |a, x, y ⊕ H(x)⟩ |H⟩`.
    ZERO compressed databases, ZERO phase-character tables in its definition! -/
def stdBitstringXorOracle (n : Nat) (ψ : GlobalState A X (Fin n → Bool)) :
    GlobalState A X (Fin n → Bool) :=
  fun ⟨a, x, y, H⟩ => ψ ⟨a, x, fun k => xor (y k) (H x k), H⟩

/-- Literal standard `T`-query bitstring XOR-QROM algorithm execution alternating
    `stdBitstringXorOracle n` and arbitrary algorithm-side unitaries `U t`. -/
noncomputable def execStdBitstringXorQROM (n : Nat)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ)
    (ψ₀ : GlobalState A X (Fin n → Bool)) : Nat → GlobalState A X (Fin n → Bool)
  | 0 => ψ₀
  | t + 1 => applyAlgUnitary (U t) (stdBitstringXorOracle n (execStdBitstringXorQROM n U ψ₀ t))

omit [DecidableEq A] in
/-- Exact norm preservation of `stdBitstringXorOracle n`. -/
lemma stdBitstringXorOracle_norm_sq (n : Nat) (ψ : GlobalState A X (Fin n → Bool)) :
    ∑ a : A, ∑ x : X, ∑ y : Fin n → Bool, ∑ H : X → (Fin n → Bool),
        ‖stdBitstringXorOracle n ψ ⟨a, x, y, H⟩‖ ^ 2 =
      ∑ a : A, ∑ x : X, ∑ y : Fin n → Bool, ∑ H : X → (Fin n → Bool), ‖ψ ⟨a, x, y, H⟩‖ ^ 2 := by
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro H _
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun y k => xor (y k) (H x k)
      invFun := fun y k => xor (y k) (H x k)
      left_inv := fun y => by funext k; dsimp only; cases y k <;> cases H x k <;> rfl
      right_inv := fun y => by funext k; dsimp only; cases y k <;> cases H x k <;> rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

omit [DecidableEq A] in
private lemma global_norm_nested_eq {Y : Type*} [Fintype Y] [DecidableEq Y]
    (ψ : GlobalState A X Y) :
    ∑ a : A, ∑ x : X, ∑ y : Y, ∑ H : X → Y, ‖ψ ⟨a, x, y, H⟩‖ ^ 2 =
      ∑ s : A × X × Y × (X → Y), ‖ψ s‖ ^ 2 := by
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro a _
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro x _
  rw [Fintype.sum_prod_type]

/-- Exact global norm preservation of `execStdBitstringXorQROM`: `∑ ‖ψ_T‖² = 1` for EVERY `T`! -/
theorem execStdBitstringXorQROM_norm_sq (n : Nat)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1)
    (T : Nat) :
    ∑ a : A, ∑ x : X, ∑ y : Fin n → Bool, ∑ H : X → (Fin n → Bool),
        ‖execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T ⟨a, x, y, H⟩‖ ^ 2 = 1 := by
  induction T with
  | zero =>
    change ∑ a : A, ∑ x : X, ∑ y : Fin n → Bool, ∑ H : X → (Fin n → Bool),
        ‖applyAlgUnitary U_init (uniformInitState v₀) ⟨a, x, y, H⟩‖ ^ 2 = 1
    rw [global_norm_nested_eq, applyAlgUnitary_norm_sq U_init hU_init, uniformInitState_norm_sq v₀, hv₀]
  | succ t ih =>
    simp only [execStdBitstringXorQROM]
    rw [global_norm_nested_eq, applyAlgUnitary_norm_sq (U t) (hU t), ← global_norm_nested_eq,
      stdBitstringXorOracle_norm_sq, ih]

/-- Multiplicativity of `bitstringXorChar` under bitwise XOR in the second argument. -/
lemma bitstringXorChar_xor_right (n : Nat) (c y₁ y₂ : Fin n → Bool) :
    bitstringXorChar n c (fun k => xor (y₁ k) (y₂ k)) =
      bitstringXorChar n c y₁ * bitstringXorChar n c y₂ := by
  set S1 := Finset.univ.filter (fun k : Fin n => c k && y₁ k)
  set S2 := Finset.univ.filter (fun k : Fin n => c k && y₂ k)
  set S12 := Finset.univ.filter (fun k : Fin n => c k && xor (y₁ k) (y₂ k))
  have hS12_eq : S12 = (S1 \ S2) ∪ (S2 \ S1) := by
    ext k
    simp only [S12, S1, S2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    cases c k <;> cases y₁ k <;> cases y₂ k <;> decide
  have hdisj : Disjoint (S1 \ S2) (S2 \ S1) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    exact (Finset.mem_sdiff.mp hk1).2 (Finset.mem_sdiff.mp hk2).1
  have hc12 : S12.card = (S1 \ S2).card + (S2 \ S1).card := by
    rw [hS12_eq, Finset.card_union_of_disjoint hdisj]
  have hc1 : (S1 \ S2).card + (S1 ∩ S2).card = S1.card := Finset.card_sdiff_add_card_inter S1 S2
  have hc2 : (S2 \ S1).card + (S2 ∩ S1).card = S2.card := Finset.card_sdiff_add_card_inter S2 S1
  have hinter : (S2 ∩ S1).card = (S1 ∩ S2).card := by rw [Finset.inter_comm]
  have hpar : S12.card % 2 = (S1.card + S2.card) % 2 := by omega
  unfold bitstringXorChar
  change (if S12.card % 2 = 0 then (1 : ℝ) else -1) =
    (if S1.card % 2 = 0 then (1 : ℝ) else -1) * (if S2.card % 2 = 0 then (1 : ℝ) else -1)
  have h1 : S1.card % 2 = 0 ∨ S1.card % 2 = 1 := Nat.mod_two_eq_zero_or_one S1.card
  have h2 : S2.card % 2 = 0 ∨ S2.card % 2 = 1 := Nat.mod_two_eq_zero_or_one S2.card
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have : S12.card % 2 = 0 := by omega
    simp [this, h1, h2]
  · have : S12.card % 2 = 1 := by omega
    simp [this, h1, h2]
  · have : S12.card % 2 = 1 := by omega
    simp [this, h1, h2]
  · have : S12.card % 2 = 0 := by omega
    simp [this, h1, h2]

lemma bitstringXorChar_symm (n : Nat) (c y : Fin n → Bool) :
    bitstringXorChar n c y = bitstringXorChar n y c := by
  unfold bitstringXorChar
  have hf : Finset.univ.filter (fun k : Fin n => c k && y k) =
      Finset.univ.filter (fun k : Fin n => y k && c k) := by
    ext k; simp [Bool.and_comm]
  rw [hf]

lemma bitstringXorChar_xor_left (n : Nat) (c₁ c₂ y : Fin n → Bool) :
    bitstringXorChar n (fun k => xor (c₁ k) (c₂ k)) y =
      bitstringXorChar n c₁ y * bitstringXorChar n c₂ y := by
  rw [bitstringXorChar_symm, bitstringXorChar_xor_right, bitstringXorChar_symm, bitstringXorChar_symm n y c₂]

/-- `n`-qubit Hadamard matrix `H_n` on the response register `Fin n → Bool`. -/
noncomputable def hadamardY (n : Nat) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun c y => ((bitstringXorChar n c y / Real.sqrt ((2 ^ n : Nat) : ℝ) : ℝ) : ℂ)

lemma hadamardY_conjTranspose (n : Nat) : (hadamardY n)ᴴ = hadamardY n := by
  ext c y
  simp only [hadamardY, conjTranspose_apply, of_apply, Complex.star_def, Complex.conj_ofReal, bitstringXorChar_symm]

lemma hadamardY_mul_self (n : Nat) : hadamardY n * hadamardY n = 1 := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, hadamardY, of_apply, one_apply]
  have hpos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  have hsq : Real.sqrt ((2 ^ n : Nat) : ℝ) * Real.sqrt ((2 ^ n : Nat) : ℝ) = ((2 ^ n : Nat) : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hpos)
  have hterm : ∀ y : Fin n → Bool,
      ((bitstringXorChar n c₁ y / Real.sqrt ((2 ^ n : Nat) : ℝ) : ℝ) : ℂ) *
      ((bitstringXorChar n y c₂ / Real.sqrt ((2 ^ n : Nat) : ℝ) : ℝ) : ℂ) =
      ((1 / ((2 ^ n : Nat) : ℝ) : ℝ) : ℂ) *
        ((bitstringXorChar n (fun k => xor (c₁ k) (c₂ k)) y : ℝ) : ℂ) := by
    intro y
    rw [bitstringXorChar_symm n y c₂, bitstringXorChar_xor_left, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [div_mul_div_comm, hsq]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum]
  by_cases heq : c₁ = c₂
  · subst heq
    rw [if_pos rfl]
    have h0 : ∀ y : Fin n → Bool, bitstringXorChar n (fun k => xor (c₁ k) (c₁ k)) y = 1 := by
      intro y; unfold bitstringXorChar
      have hf : Finset.univ.filter (fun k : Fin n => xor (c₁ k) (c₁ k) && y k) = ∅ := by
        ext k; simp
      rw [hf]; simp
    simp_rw [h0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = ((2 ^ n : Nat) : ℝ) := by simp
    rw [hcard, ← Complex.ofReal_mul]
    exact_mod_cast (by field_simp [ne_of_gt hpos] : (1 / ((2 ^ n : Nat) : ℝ)) * ((2 ^ n : Nat) : ℝ) = 1)
  · rw [if_neg heq]
    have hneq_xor : ∃ k : Fin n, xor (c₁ k) (c₂ k) = true := by
      by_contra h; push_neg at h
      apply heq; funext k
      have hk := h k
      cases h1 : c₁ k <;> cases h2 : c₂ k <;> simp [h1, h2] at hk ⊢
    rcases hneq_xor with ⟨k₀, hk₀⟩
    rcases bitstringXorChar_balanced n (fun k => xor (c₁ k) (c₂ k)) with htriv | hbal
    · exfalso
      let y₀ : Fin n → Bool := fun k => if k = k₀ then true else false
      have h1 := htriv y₀
      unfold bitstringXorChar at h1
      have hf : Finset.univ.filter (fun k : Fin n => xor (c₁ k) (c₂ k) && y₀ k) = {k₀} := by
        ext k; simp only [y₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hk : k = k₀
        · subst hk; simp [hk₀]
        · simp [hk]
      rw [hf] at h1; norm_num at h1
    · rw [hbal]; simp

/-- Algorithm-register Hadamard matrix `I_A ⊗ I_X ⊗ H_n` acting ONLY on the response register `Y`. -/
noncomputable def hadamardAlg (n : Nat) :
    Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2.1 = q.2.1 then hadamardY n p.2.2 q.2.2 else 0

omit [Fintype A] [Fintype X] in
lemma hadamardAlg_conjTranspose (n : Nat) : (hadamardAlg (A := A) (X := X) n)ᴴ = hadamardAlg n := by
  ext p q
  simp only [hadamardAlg, conjTranspose_apply, of_apply]
  by_cases h : p.1 = q.1 ∧ p.2.1 = q.2.1
  · have h' : q.1 = p.1 ∧ q.2.1 = p.2.1 := ⟨h.1.symm, h.2.symm⟩
    rw [if_pos h', if_pos h]
    have hH := congrFun (congrFun (hadamardY_conjTranspose n) p.2.2) q.2.2
    simpa [conjTranspose_apply] using hH
  · have h' : ¬ (q.1 = p.1 ∧ q.2.1 = p.2.1) := fun hq => h ⟨hq.1.symm, hq.2.symm⟩
    rw [if_neg h', if_neg h, star_zero]

lemma hadamardAlg_mul_self (n : Nat) : hadamardAlg (A := A) (X := X) n * hadamardAlg n = 1 := by
  ext p q
  simp only [Matrix.mul_apply, hadamardAlg, of_apply, one_apply]
  have hterm : ∀ r : AlgIdx A X (Fin n → Bool),
      (if p.1 = r.1 ∧ p.2.1 = r.2.1 then hadamardY n p.2.2 r.2.2 else 0) *
      (if r.1 = q.1 ∧ r.2.1 = q.2.1 then hadamardY n r.2.2 q.2.2 else 0) =
      if r.1 = p.1 ∧ r.2.1 = p.2.1 ∧ p.1 = q.1 ∧ p.2.1 = q.2.1 then
        hadamardY n p.2.2 r.2.2 * hadamardY n r.2.2 q.2.2 else 0 := by
    intro r
    by_cases h1 : p.1 = r.1 ∧ p.2.1 = r.2.1 <;> by_cases h2 : r.1 = q.1 ∧ r.2.1 = q.2.1
    · have hp : r.1 = p.1 ∧ r.2.1 = p.2.1 ∧ p.1 = q.1 ∧ p.2.1 = q.2.1 :=
        ⟨h1.1.symm, h1.2.symm, h1.1.trans h2.1, h1.2.trans h2.2⟩
      rw [if_pos h1, if_pos h2, if_pos hp]
    · have hn : ¬ (r.1 = p.1 ∧ r.2.1 = p.2.1 ∧ p.1 = q.1 ∧ p.2.1 = q.2.1) :=
        fun ⟨hr1, hr2, hp1, hp2⟩ => h2 ⟨hr1.trans hp1, hr2.trans hp2⟩
      rw [if_pos h1, if_neg h2, mul_zero, if_neg hn]
    · have hn : ¬ (r.1 = p.1 ∧ r.2.1 = p.2.1 ∧ p.1 = q.1 ∧ p.2.1 = q.2.1) :=
        fun ⟨hr1, hr2, _, _⟩ => h1 ⟨hr1.symm, hr2.symm⟩
      rw [if_neg h1, zero_mul, if_neg hn]
    · have hn : ¬ (r.1 = p.1 ∧ r.2.1 = p.2.1 ∧ p.1 = q.1 ∧ p.2.1 = q.2.1) :=
        fun ⟨hr1, hr2, _, _⟩ => h1 ⟨hr1.symm, hr2.symm⟩
      rw [if_neg h1, zero_mul, if_neg hn]
  simp_rw [hterm]
  by_cases hpq : p.1 = q.1 ∧ p.2.1 = q.2.1
  · have hsum : ∑ r : AlgIdx A X (Fin n → Bool),
        (if r.1 = p.1 ∧ r.2.1 = p.2.1 ∧ p.1 = q.1 ∧ p.2.1 = q.2.1 then
          hadamardY n p.2.2 r.2.2 * hadamardY n r.2.2 q.2.2 else 0) =
        ∑ y : Fin n → Bool, hadamardY n p.2.2 y * hadamardY n y q.2.2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have h1 : ∀ a : A, ∑ x : X, ∑ y : Fin n → Bool,
          (if a = p.1 ∧ x = p.2.1 ∧ p.1 = q.1 ∧ p.2.1 = q.2.1 then
            hadamardY n p.2.2 y * hadamardY n y q.2.2 else 0) =
          if a = p.1 then ∑ y : Fin n → Bool, hadamardY n p.2.2 y * hadamardY n y q.2.2 else 0 := by
        intro a; by_cases ha : a = p.1
        · subst ha
          rw [if_pos rfl]
          have h2 : ∀ x : X, ∑ y : Fin n → Bool,
              (if p.1 = p.1 ∧ x = p.2.1 ∧ p.1 = q.1 ∧ p.2.1 = q.2.1 then
                hadamardY n p.2.2 y * hadamardY n y q.2.2 else 0) =
              if x = p.2.1 then ∑ y : Fin n → Bool, hadamardY n p.2.2 y * hadamardY n y q.2.2 else 0 := by
            intro x; by_cases hx : x = p.2.1
            · subst hx; simp [hpq]
            · simp [hx]
          rw [Finset.sum_congr rfl (fun x _ => h2 x)]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        · simp [ha]
      rw [Finset.sum_congr rfl (fun a _ => h1 a)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    have hH := congrFun (congrFun (hadamardY_mul_self n) p.2.2) q.2.2
    simp only [Matrix.mul_apply, one_apply] at hH
    rw [hH]
    by_cases hy : p.2.2 = q.2.2
    · have : p = q := Prod.ext hpq.1 (Prod.ext hpq.2 hy)
      simp [hy, this]
    · have : p ≠ q := fun h => hy (congrArg (fun z => z.2.2) h)
      simp [hy, this]
  · have hneq : p ≠ q := fun h => hpq ⟨congrArg Prod.fst h, congrArg (fun z => z.2.1) h⟩
    simp [hpq, hneq]

lemma hadamardAlg_unitary (n : Nat) :
    (hadamardAlg (A := A) (X := X) n)ᴴ * hadamardAlg n = 1 := by
  rw [hadamardAlg_conjTranspose, hadamardAlg_mul_self]

omit [DecidableEq A] [DecidableEq X] in
lemma applyAlgUnitary_mul {Y : Type*} [Fintype Y]
    (U V : Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ) (ψ : GlobalState A X Y) :
    applyAlgUnitary U (applyAlgUnitary V ψ) = applyAlgUnitary (U * V) ψ := by
  funext ⟨a, x, c, H⟩
  simp only [applyAlgUnitary, Matrix.mul_apply]
  have h1 : ∀ r : AlgIdx A X Y,
      U (a, x, c) r * ∑ p : AlgIdx A X Y, V r p * ψ ⟨p.1, p.2.1, p.2.2, H⟩ =
      ∑ p : AlgIdx A X Y, (U (a, x, c) r * V r p) * ψ ⟨p.1, p.2.1, p.2.2, H⟩ := by
    intro r; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  rw [← Finset.sum_mul]

lemma applyAlgUnitary_hadamardAlg (n : Nat) (ψ : GlobalState A X (Fin n → Bool))
    (a : A) (x : X) (c : Fin n → Bool) (H : X → (Fin n → Bool)) :
    applyAlgUnitary (hadamardAlg n) ψ ⟨a, x, c, H⟩ =
      ∑ y : Fin n → Bool, hadamardY n c y * ψ ⟨a, x, y, H⟩ := by
  simp only [applyAlgUnitary, hadamardAlg, of_apply]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a' : A, ∑ p : X × (Fin n → Bool),
      (if a = a' ∧ x = p.1 then hadamardY n c p.2 else 0) * ψ ⟨a', p.1, p.2, H⟩ =
      if a' = a then ∑ y : Fin n → Bool, hadamardY n c y * ψ ⟨a, x, y, H⟩ else 0 := by
    intro a'; by_cases ha : a' = a
    · subst ha; rw [if_pos rfl, Fintype.sum_prod_type]
      have h2 : ∀ x' : X, ∑ y : Fin n → Bool,
          (if a' = a' ∧ x = x' then hadamardY n c y else 0) * ψ ⟨a', x', y, H⟩ =
          if x' = x then ∑ y : Fin n → Bool, hadamardY n c y * ψ ⟨a', x, y, H⟩ else 0 := by
        intro x'; by_cases hx : x' = x
        · subst hx; simp
        · have hx' : x ≠ x' := Ne.symm hx
          simp [hx, hx']
      rw [Finset.sum_congr rfl (fun x' _ => h2 x')]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · have ha' : a ≠ a' := Ne.symm ha
      simp [ha, ha']
  rw [Finset.sum_congr rfl (fun a' _ => h1 a')]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **G2 Exact Unitary Conjugation of Standard Bitstring XOR Oracle to Phase Oracle:**
    `H_n · O_XOR = O_{phase, χ_n} · H_n` identically on the full Hilbert space `A × X × {0,1}^n × (X → {0,1}^n)`! -/
theorem hadamardAlg_conj_stdBitstringXorOracle (n : Nat) (ψ : GlobalState A X (Fin n → Bool)) :
    applyAlgUnitary (hadamardAlg n) (stdBitstringXorOracle n ψ) =
      xorQuery (bitstringXorChar n) (applyAlgUnitary (hadamardAlg n) ψ) := by
  funext ⟨a, x, c, H⟩
  rw [applyAlgUnitary_hadamardAlg]
  simp only [xorQuery, stdBitstringXorOracle]
  rw [applyAlgUnitary_hadamardAlg, Finset.mul_sum]
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun y k => xor (y k) (H x k)
      invFun := fun y k => xor (y k) (H x k)
      left_inv := fun y => by funext k; dsimp only; cases y k <;> cases H x k <;> rfl
      right_inv := fun y => by funext k; dsimp only; cases y k <;> cases H x k <;> rfl }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  apply Finset.sum_congr rfl; intro y _
  have hee : (fun k => xor ((e y) k) (H x k)) = y := e.left_inv y
  rw [hee]
  simp only [hadamardY, of_apply]
  have hchar : bitstringXorChar n c (e y) = bitstringXorChar n c y * bitstringXorChar n c (H x) :=
    bitstringXorChar_xor_right n c y (H x)
  rw [hchar]
  have hdiv : ((bitstringXorChar n c y * bitstringXorChar n c (H x) / Real.sqrt ((2 ^ n : Nat) : ℝ) : ℝ) : ℂ) =
      ((bitstringXorChar n c (H x) : ℝ) : ℂ) *
      ((bitstringXorChar n c y / Real.sqrt ((2 ^ n : Nat) : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; ring
  rw [hdiv]; ring

/-- Exact multi-query execution equivalence between standard bitstring XOR-QROM and phase-oracle QROM! -/
theorem hadamardAlg_conj_execStdBitstringXorQROM (n : Nat)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ)
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (T : Nat) :
    applyAlgUnitary (hadamardAlg n)
        (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T) =
      execFixedQROM (bitstringXorChar n)
        (fun t => hadamardAlg n * U t * hadamardAlg n)
        (applyAlgUnitary (hadamardAlg n * U_init) (uniformInitState v₀)) T := by
  induction T with
  | zero =>
    simp only [execStdBitstringXorQROM, execFixedQROM, applyAlgUnitary_mul]
  | succ t ih =>
    simp only [execStdBitstringXorQROM, execFixedQROM]
    rw [← ih, ← hadamardAlg_conj_stdBitstringXorOracle, applyAlgUnitary_mul, applyAlgUnitary_mul,
      Matrix.mul_assoc (hadamardAlg n * U t), hadamardAlg_mul_self, Matrix.mul_one]

/-- Response-register Hadamard leaves `stdCollisionFindProb out` identically invariant! -/
lemma stdCollisionFindProb_hadamardAlg_inv (n : Nat) (out : A → X × X)
    (ψ : GlobalState A X (Fin n → Bool)) :
    stdCollisionFindProb out (applyAlgUnitary (hadamardAlg n) ψ) = stdCollisionFindProb out ψ := by
  unfold stdCollisionFindProb
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro H _
  by_cases hcond : (out a).1 ≠ (out a).2 ∧ H (out a).1 = H (out a).2
  · have hlhs : ∀ y : Fin n → Bool,
        (if (out a).1 ≠ (out a).2 ∧ H (out a).1 = H (out a).2 then
          ‖applyAlgUnitary (hadamardAlg n) ψ ⟨a, x, y, H⟩‖ ^ 2 else 0) =
        ‖∑ p : Fin n → Bool, hadamardY n y p * ψ ⟨a, x, p, H⟩‖ ^ 2 := fun y => by
      rw [if_pos hcond, applyAlgUnitary_hadamardAlg]
    have hrhs : ∀ y : Fin n → Bool,
        (if (out a).1 ≠ (out a).2 ∧ H (out a).1 = H (out a).2 then ‖ψ ⟨a, x, y, H⟩‖ ^ 2 else 0) =
        ‖ψ ⟨a, x, y, H⟩‖ ^ 2 := fun y => if_pos hcond
    simp_rw [hlhs, hrhs]
    have hU : (hadamardY n)ᴴ * hadamardY n = 1 := by rw [hadamardY_conjTranspose, hadamardY_mul_self]
    exact unitary_mulVec_norm_sq (hadamardY n) hU (fun y => ψ ⟨a, x, y, H⟩)
  · simp [hcond]

/-! ### Part 4: HEADLINE STANDARD-MODEL BITSTRING XOR-QROM COLLISION-FINDING THEOREM -/

/-- **SINGLE HYPOTHESIS-FREE STANDARD-MODEL BITSTRING XOR-QROM COLLISION-FINDING BOUND (`n ≥ 113`):**
    For EVERY bit length `n ≥ 113` (including `n = 256`-bit output QROM), EVERY finite ancilla `A`,
    EVERY finite domain `X`, EVERY initial algorithm unitary `U_init`, EVERY sequence of algorithm
    unitaries `U t`, EVERY normalized initial algorithm state `v₀`, EVERY query count
    `T ≤ (1800 / 1000) * 2^{n/3}`, and EVERY output extraction map `out : A → X × X`:
      `stdCollisionFindProb out (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T)`
      `  ≤ 9994155 / 10000000` (`< 1`)!
    - Literal standard-model XOR oracle `|a, x, y⟩ |H⟩ ↦ |a, x, y ⊕ H(x)⟩ |H⟩` over uniform `H : X → {0,1}^n`!
    - Literal standard collision-finding output probability `Pr[(out a).1 ≠ (out a).2 ∧ H((out a).1) = H((out a).2)]`!
    - ZERO mention of compressed databases, Zhandry decompression, `W`, `χ`, `h_step`, or `h_term` in the statement!
    - ZERO extra queries (`T` exact, no `T + 2` shift)! -/
theorem unconditional_std_bitstring_xor_qrom_collision_finding_1800
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (n : Nat) (hn : 113 ≤ n)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1)
    (T : Nat)
    (hT : (T : ℝ) ≤ (1800 / 1000 : ℝ) * ((2 ^ n : Nat) : ℝ) ^ ((1 : ℝ) / 3))
    (out : A → X × X) :
    stdCollisionFindProb out
        (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      (9994155 : ℝ) / 10000000 := by
  let ψ_std := execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T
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
  have hcomp_le : compCollisionProb ψ_ph ≤ (9994154 : ℝ) / 10000000 := by
    unfold compCollisionProb
    rw [hψ_eq]
    exact unconditional_bitstring_xor_qrom_fixed_time_1800 n hn (Hmat * U_init) hU_init'
      (fun t => Hmat * U t * Hmat) hU' v₀ hv₀ T hT
  have hnorm_ph : ∑ a : A, ∑ x : X, ∑ c : Fin n → Bool, ∑ H : X → (Fin n → Bool),
      ‖ψ_ph ⟨a, x, c, H⟩‖ ^ 2 = 1 := by
    change ∑ a : A, ∑ x : X, ∑ c : Fin n → Bool, ∑ H : X → (Fin n → Bool),
      ‖applyAlgUnitary Hmat ψ_std ⟨a, x, c, H⟩‖ ^ 2 = 1
    rw [global_norm_nested_eq, applyAlgUnitary_norm_sq Hmat hH_unit, ← global_norm_nested_eq]
    exact execStdBitstringXorQROM_norm_sq n U_init hU_init U hU v₀ hv₀ T
  have hread := stdCollisionFindProb_sqrt_le out ψ_ph hnorm_ph
  have hprob_eq : stdCollisionFindProb out ψ_std = stdCollisionFindProb out ψ_ph :=
    (stdCollisionFindProb_hadamardAlg_inv n out ψ_std).symm
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = ((2 ^ n : Nat) : ℝ) := by simp
  have hM_big : (10 ^ 34 : ℝ) ≤ (Fintype.card (Fin n → Bool) : ℝ) := by
    rw [hcard]
    have hpow : 10 ^ 34 ≤ 2 ^ n := le_trans (by norm_num : 10 ^ 34 ≤ 2 ^ 113) (Nat.pow_le_pow_right (by omega) hn)
    exact_mod_cast hpow
  have h12M : 12 / (Fintype.card (Fin n → Bool) : ℝ) ≤ 16 / (10 ^ 34 : ℝ) := by
    have hMpos : (0 : ℝ) < (Fintype.card (Fin n → Bool) : ℝ) := by linarith
    rw [div_le_div_iff₀ hMpos (by positivity)]
    nlinarith only [hM_big]
  have hsqrt12 : Real.sqrt (12 / (Fintype.card (Fin n → Bool) : ℝ)) ≤ 4 / (10 ^ 17 : ℝ) := by
    calc Real.sqrt (12 / (Fintype.card (Fin n → Bool) : ℝ))
        ≤ Real.sqrt ((4 / (10 ^ 17 : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by norm_num at h12M ⊢; linarith)
      _ = 4 / (10 ^ 17 : ℝ) := Real.sqrt_sq (by norm_num)
  have hsqrt_comp : Real.sqrt (compCollisionProb ψ_ph) ≤ Real.sqrt ((9994154 : ℝ) / 10000000) :=
    Real.sqrt_le_sqrt hcomp_le
  have hsqrt_std_le : Real.sqrt (stdCollisionFindProb out ψ_std) ≤
      Real.sqrt ((9994154 : ℝ) / 10000000) + 4 / (10 ^ 17 : ℝ) := by
    rw [hprob_eq]; linarith
  have hstd_nn : 0 ≤ stdCollisionFindProb out ψ_std := by
    unfold stdCollisionFindProb
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> simp [sq_nonneg]))))
  have hsq_le : stdCollisionFindProb out ψ_std ≤
      (Real.sqrt ((9994154 : ℝ) / 10000000) + 4 / (10 ^ 17 : ℝ)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_std_le 2
    rwa [Real.sq_sqrt hstd_nn] at h1
  have hsqrt_le_one : Real.sqrt ((9994154 : ℝ) / 10000000) ≤ 1 := by
    calc Real.sqrt ((9994154 : ℝ) / 10000000) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by norm_num)
      _ = 1 := Real.sqrt_one
  have hsq_c : Real.sqrt ((9994154 : ℝ) / 10000000) ^ 2 = (9994154 : ℝ) / 10000000 :=
    Real.sq_sqrt (by norm_num)
  nlinarith only [hsq_le, hsqrt_le_one, hsq_c]

end StandardBitstringXorQROM

end QROMExactConstants.StandardOracleCollisionFinding
