/-
EndToEndAllT342AndDeepRegime2Below339.lean
Round 22 (/boost, Module 39b) — Unconditional Literal execStdBitstringXorQROM End-to-End Theorems:
  1. Universal All-T Bound Strictly Below 171/500 = 0.342 (c_all = 40/(117 λ^3) = 0.34197185...)
     with Exact Sharp √(2 / 2^n) Zero-Query Readout!
  2. Concrete 256-Bit Security Sharpened Below (341975/1000000)/2^64 < (171/500)/2^64 at T ≤ 2^64!
  3. Deep Regime 2 End-to-End Bound Strictly Below 339/1000 < 17/50 < 40/117
     (c_deep = 618700761229131776/1825725367017338913 = 0.33887942... < 339/1000)
     directly on literal execStdBitstringXorQROM, using Module 38's sign-sensitive 4×4 physical Schur
     theorem, Module 29's exponential hyperplane tail (μ = 23/20, ρ = 4981/5000), and
     ChatGPT's freeze-subtraction defective-step induction!

Proved exclusively in pure standard axioms ([propext, Classical.choice, Quot.sound],
zero sorry, zero admit, zero Lean.ofReduceBool, zero native_decide, zero maxHeartbeats).
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import QROMExactConstants.ExactSharpUniversalDROBound
import QROMExactConstants.Regime2UncomputationBarrierAndTwoNinths
import QROMExactConstants.ExactScalarDROInfimumAndRegime2Boundaries
import QROMExactConstants.SignSensitiveBlockAndSharpReadout
import QROMExactConstants.ShiftedCutoffPotentialCore

namespace QROMExactConstants.EndToEndAllT342AndDeepRegime2Below339

open Matrix BigOperators Real Complex Set
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.ConcreteMultiSlotQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.ExactPhysical4x4Block
  QROMExactConstants.HypothesisFreeCollisionBound
  QROMExactConstants.StandardOracleCollisionFinding
  QROMExactConstants.FourierBiasChernoffBarrier
  QROMExactConstants.ExactSharpUniversalDROBound
  QROMExactConstants.Regime2UncomputationBarrierAndTwoNinths
  QROMExactConstants.ExactScalarDROInfimumAndRegime2Boundaries
  QROMExactConstants.SignSensitiveBlockAndSharpReadout
  QROMExactConstants.ShiftedCutoffPotentialCore

/-! ### Part 5: Defective-Step End-to-End Induction & Exponential `θ = 19/25` Hyperplane Tail -/

section DefectiveInduction

variable {A X Y : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype Y]

/-- Exact Parseval identity for `singleSlotPot (fun _ => 1) 1`:
    `singleSlotPot (fun _ => 1) 1 v = ∑ y : Y, ‖v y‖ ^ 2`! -/
private lemma singleSlotPotReal_ones [Nonempty Y] (u : Y → ℝ) :
    singleSlotPotReal (fun _ => (1 : ℝ)) 1 u = ∑ y : Y, u y ^ 2 := by
  unfold singleSlotPotReal; dsimp only
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  set mean : ℝ := (1 / M) * ∑ y : Y, u y
  have hsum_eq : ∑ y : Y, u y = M * mean := by simp only [mean]; field_simp [hM_ne]
  have hexp : ∑ y : Y, 1 * (u y - mean) ^ 2 =
      (∑ y : Y, u y ^ 2) - 2 * mean * (∑ y : Y, u y) + M * mean ^ 2 := by
    have hpt : ∀ y : Y, 1 * (u y - mean) ^ 2 = u y ^ 2 - 2 * mean * u y + mean ^ 2 := fun y => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [M]
  rw [hexp, hsum_eq]; ring

private lemma singleSlotPot_ones [Nonempty Y] (v : Y → ℂ) :
    singleSlotPot (fun _ => (1 : ℝ)) 1 v = ∑ y : Y, ‖v y‖ ^ 2 := by
  rw [singleSlotPot_eq_real_plus_imag, singleSlotPotReal_ones, singleSlotPotReal_ones, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- Exact complex-to-real lift with an additive `δ * ∑ y, ‖v y‖^2` defect! -/
private lemma singleSlotPot_fixed_complex_of_real_defect (χ : Y → Y → ℝ) (c : Y)
    (d_curr d_next : Y → ℝ) (b_curr b_next δ : ℝ)
    (hreal : ∀ u : Y → ℝ,
      singleSlotPotReal d_next b_next (fun y => χ c y * u y) ≤
        singleSlotPotReal d_curr b_curr u + δ * ∑ y : Y, u y ^ 2) :
    ∀ v : Y → ℂ,
      singleSlotPot d_next b_next (slotPhase χ c v) ≤
        singleSlotPot d_curr b_curr v + δ * ∑ y : Y, ‖v y‖ ^ 2 := by
  intro v
  rw [singleSlotPot_eq_real_plus_imag, singleSlotPot_eq_real_plus_imag]
  have hre : (fun y => (slotPhase χ c v y).re) = (fun y => χ c y * (v y).re) := by funext y; simp [slotPhase]
  have him : (fun y => (slotPhase χ c v y).im) = (fun y => χ c y * (v y).im) := by funext y; simp [slotPhase]
  have hnorm : ∑ y : Y, ‖v y‖ ^ 2 = (∑ y : Y, (v y).re ^ 2) + (∑ y : Y, (v y).im ^ 2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hre, him, hnorm, mul_add]
  have h1 := hreal (fun y => (v y).re)
  have h2 := hreal (fun y => (v y).im)
  linarith only [h1, h2]

/-- **DEFECTIVE SUPPORT-AWARE END-TO-END `T`-QUERY INDUCTION (Pure Standard Axioms):**
    Generalizes Module 10's `end_to_end_fixed_time_T_query_bound_supported` to allow a per-slice
    additive defect `δ t * ∑ y, u y ^ 2` ONLY on bad slices `(x, d)` satisfying `badCtx t x d`
    (which imply `badDB t (patchOpt x i d)` for every `i : Option Y`)! -/
theorem end_to_end_fixed_time_T_query_bound_supported_defective [DecidableEq Y] [Nonempty Y]
    (χ : Y → Y → ℝ)
    (U_init : Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X Y → ℂ) (hv₀ : ∑ p : AlgIdx A X Y, ‖v₀ p‖ ^ 2 = 1)
    (W : Nat → (X → Option Y) → ℝ)
    (badDB : Nat → (X → Option Y) → Prop)
    (badCtx : Nat → (x : X) → CompCtx X Y x → Prop)
    (δ : Nat → ℝ) (hδ_nn : ∀ t, 0 ≤ δ t)
    (T : Nat)
    (h_bad_mono : ∀ t < T, ∀ x : X, ∀ d : CompCtx X Y x, ∀ i : Option Y,
      badCtx t x d → badDB t (patchOpt x i d))
    (h_good : ∀ t < T, ∀ x : X, ∀ c : Y, ∀ d : CompCtx X Y x,
      ctxSize d ≤ t → ¬ badCtx t x d → ∀ u : Y → ℝ,
      singleSlotPotReal (fun y => W (t + 1) (patchOpt x (some y) d)) (W (t + 1) (patchOpt x none d))
        (fun y => χ c y * u y) ≤
      singleSlotPotReal (fun y => W t (patchOpt x (some y) d)) (W t (patchOpt x none d)) u)
    (h_bad : ∀ t < T, ∀ x : X, ∀ c : Y, ∀ d : CompCtx X Y x,
      ctxSize d ≤ t → badCtx t x d → ∀ u : Y → ℝ,
      singleSlotPotReal (fun y => W (t + 1) (patchOpt x (some y) d)) (W (t + 1) (patchOpt x none d))
        (fun y => χ c y * u y) ≤
      singleSlotPotReal (fun y => W t (patchOpt x (some y) d)) (W t (patchOpt x none d)) u +
        δ t * ∑ y : Y, u y ^ 2) :
    let ψ := execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀))
    letI : ∀ t, DecidablePred (badDB t) := fun _ => Classical.decPred _
    globalExp (globalCompPot (W T)) (ψ T) ≤
      W 0 (fun _ => none) +
      ∑ t ∈ Finset.range T, δ t * globalExp (globalCompPot (fun D => if badDB t D then (1 : ℝ) else 0)) (ψ t) := by
  classical
  dsimp only
  set ψ := execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀))
  have hsingle_zero : ∀ (d_fn : Y → ℝ) (b_v : ℝ), singleSlotPot d_fn b_v (0 : Y → ℂ) = 0 := by
    intro d_fn b_v; unfold singleSlotPot; simp
  have hind : ∀ k ≤ T, globalExp (globalCompPot (W k)) (ψ k) ≤
      W 0 (fun _ => none) +
      ∑ t ∈ Finset.range k, δ t * globalExp (globalCompPot (fun D => if badDB t D then (1 : ℝ) else 0)) (ψ t) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [ψ, execFixedQROM, Finset.range_zero, Finset.sum_empty, add_zero]
      rw [globalExp_algUnitary_inv U_init hU_init (W 0), globalCompPot_uniform_init (W 0) v₀ hv₀]
    | succ t ih =>
      intro ht
      simp only [ψ, execFixedQROM, Finset.sum_range_succ]
      rw [globalExp_algUnitary_inv (U t) (hU t) (W (t + 1))]
      have hstep_glob : globalExp (globalCompPot (W (t + 1))) (xorQuery χ (ψ t)) ≤
          globalExp (globalCompPot (W t)) (ψ t) +
          δ t * globalExp (globalCompPot (fun D => if badDB t D then (1 : ℝ) else 0)) (ψ t) := by
        unfold globalExp
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro a _
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro x _
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro c _
        have hq : (fun H => xorQuery χ (ψ t) ⟨a, x, c, H⟩) = dbSlotPhase χ x c (fun H => ψ t ⟨a, x, c, H⟩) := rfl
        rw [hq, globalCompPot_eq_sum_singleSlotPot (W (t + 1)) x,
            globalCompPot_eq_sum_singleSlotPot (W t) x,
            globalCompPot_eq_sum_singleSlotPot (fun D => if badDB t D then (1 : ℝ) else 0) x,
            Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro d _
        rw [decompSlice_comm_dbSlotPhase]
        have hbad_pot_nn : 0 ≤ singleSlotPot
            (fun y => if badDB t (patchOpt x (some y) d) then (1 : ℝ) else 0)
            (if badDB t (patchOpt x none d) then (1 : ℝ) else 0)
            (decompSlice x d (fun H => ψ t ⟨a, x, c, H⟩)) := by
          unfold singleSlotPot; dsimp only
          refine add_nonneg (Finset.sum_nonneg (fun y _ => mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)))
            (mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
        by_cases hctx : ctxSize d ≤ t
        · by_cases hbc : badCtx t x d
          · have h1 := singleSlotPot_fixed_complex_of_real_defect χ c _ _ _ _ (δ t)
              (h_bad t (by omega) x c d hctx hbc) (decompSlice x d (fun H => ψ t ⟨a, x, c, H⟩))
            have hbad_eq : singleSlotPot
                (fun y => if badDB t (patchOpt x (some y) d) then (1 : ℝ) else 0)
                (if badDB t (patchOpt x none d) then (1 : ℝ) else 0)
                (decompSlice x d (fun H => ψ t ⟨a, x, c, H⟩)) =
                ∑ y : Y, ‖decompSlice x d (fun H => ψ t ⟨a, x, c, H⟩) y‖ ^ 2 := by
              have hsome : (fun y => if badDB t (patchOpt x (some y) d) then (1 : ℝ) else 0) = fun _ => (1 : ℝ) := by
                funext y; rw [if_pos (h_bad_mono t (by omega) x d (some y) hbc)]
              have hnone : (if badDB t (patchOpt x none d) then (1 : ℝ) else 0) = (1 : ℝ) :=
                if_pos (h_bad_mono t (by omega) x d none hbc)
              rw [hsome, hnone, singleSlotPot_ones]
            rw [hbad_eq]; exact h1
          · have h1 := singleSlotPot_fixed_complex_of_real χ c _ _ _ _
              (h_good t (by omega) x c d hctx hbc) (decompSlice x d (fun H => ψ t ⟨a, x, c, H⟩))
            have hnn := mul_nonneg (hδ_nn t) hbad_pot_nn
            linarith only [h1, hnn]
        · have hzero_sl : decompSlice x d (fun H => ψ t ⟨a, x, c, H⟩) = 0 := by
            apply decompSlice_eq_zero_of_allSlotsComp_zero
            intro i
            apply execFixedQROM_support_card_le χ U_init U v₀ t a x c (patchOpt x i d)
            cases i with
            | none => rw [dbSize_patchOpt_none]; omega
            | some y => rw [dbSize_patchOpt_some]; omega
          have hsp0 : slotPhase χ c (0 : Y → ℂ) = 0 := by funext y; simp [slotPhase]
          rw [hzero_sl, hsp0, hsingle_zero, hsingle_zero, hsingle_zero, mul_zero, add_zero]
      have hih := ih (by omega)
      linarith only [hstep_glob, hih]
  exact hind T (le_refl T)

end DefectiveInduction

/-- Monotonicity of `halfspaceCount` under `patchOpt x none d → patchOpt x i d`! -/
private lemma halfspaceCount_patchOpt_mono {X : Type*} [Fintype X] [DecidableEq X]
    (n : Nat) (c₀ : Fin n → Bool) (s : ℝ) (x : X) (d : CompCtx X (Fin n → Bool) x) (i : Option (Fin n → Bool)) :
    halfspaceCount n c₀ s (patchOpt x none d) ≤ halfspaceCount n c₀ s (patchOpt x i d) := by
  classical
  unfold halfspaceCount
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  by_cases hzx : z = x
  · subst hzx; simp [patchOpt] at hz
  · have h1 : patchOpt x none d z = d ⟨z, hzx⟩ := by simp [patchOpt, hzx]
    have h2 : patchOpt x i d z = d ⟨z, hzx⟩ := by simp [patchOpt, hzx]
    rwa [h2, ← h1]

/-- Cardinality of filtered `ctxValues d` is at most `halfspaceCount n c₀ s (patchOpt x none d)`! -/
private lemma ctxValues_filter_card_le_halfspaceCount {X : Type*} [Fintype X] [DecidableEq X]
    (n : Nat) (c₀ : Fin n → Bool) (s : ℝ) (x : X) (d : CompCtx X (Fin n → Bool) x) :
    letI : DecidablePred (fun y : Fin n → Bool => bitstringXorChar n c₀ y = s) := Classical.decPred _
    ((ctxValues d).filter (fun y => bitstringXorChar n c₀ y = s)).card ≤
      halfspaceCount n c₀ s (patchOpt x none d) := by
  classical
  unfold halfspaceCount
  -- Every `y ∈ (ctxValues d).filter ...` has some witness `z ≠ x` with `d ⟨z, _⟩ = some y`!
  have hwit : ∀ y ∈ (ctxValues d).filter (fun y => bitstringXorChar n c₀ y = s),
      ∃ z : X, (z ≠ x) ∧ patchOpt x none d z = some y := by
    intro y hy
    have hmem : y ∈ ctxValues d := (Finset.mem_filter.mp hy).1
    unfold ctxValues at hmem
    rcases (Finset.mem_filter.mp hmem).2 with ⟨⟨z, hzx⟩, hdz⟩
    exact ⟨z, hzx, by simp [patchOpt, hzx, hdz]⟩
  let S := (ctxValues d).filter (fun y => bitstringXorChar n c₀ y = s)
  let Tset := Finset.univ.filter (fun z : X =>
    match patchOpt x none d z with | some y => bitstringXorChar n c₀ y = s | none => false)
  let f : (y : Fin n → Bool) → y ∈ S → X := fun y hy => Classical.choose (hwit y hy)
  refine Finset.card_le_card_of_injOn (fun y => if h : y ∈ S then f y h else x) ?_ ?_
  · intro y hy
    have hyS : y ∈ S := hy
    simp only [Finset.mem_coe, Tset, Finset.mem_filter, Finset.mem_univ, true_and, dif_pos hyS, f]
    have hspec := Classical.choose_spec (hwit y hy)
    rw [hspec.2]
    exact (Finset.mem_filter.mp hy).2
  · intro y₁ hy₁ y₂ hy₂ heq
    have hy1S : y₁ ∈ S := hy₁
    have hy2S : y₂ ∈ S := hy₂
    simp only [dif_pos hy1S, dif_pos hy2S, f] at heq
    have h1 := (Classical.choose_spec (hwit y₁ hy1S)).2
    have h2 := (Classical.choose_spec (hwit y₂ hy2S)).2
    have h12 : (some y₁ : Option (Fin n → Bool)) = some y₂ := by
      rw [← h1, heq, h2]
    exact Option.some.inj h12

/-- **HEADLINE EXPONENTIAL `θ = 19/25` HYPERPLANE TAIL (Instantiating Module 29 at `μ = 23/20`, `ρ = 4981/5000`):**
    For EVERY `n, m : Nat`, EVERY literal `m`-query standard bitstring XOR-QROM execution `ψ_std`,
    letting `k_m = (19 * m) / 25 + 1`:
      `Pr_{D ~ comp(ψ_std)}[∃ c₀ ≠ 0, k_m ≤ halfspaceCount n c₀ (±1) D] ≤ 2 * (2^n - 1) * (4981 / 5000)^m`! -/
theorem unconditional_std_xor_qrom_076_hyperplane_exp_tail
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (n m : Nat)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1) :
    let ψ_std := execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) m
    let k : Nat := (19 * m) / 25 + 1
    let highBias : (X → Option (Fin n → Bool)) → Prop := fun D =>
      ∃ c₀ : Fin n → Bool, c₀ ≠ (fun _ => false) ∧
        (k ≤ halfspaceCount n c₀ 1 D ∨ k ≤ halfspaceCount n c₀ (-1) D)
    letI : DecidablePred highBias := Classical.decPred _
    globalExp (globalCompPot (fun D => if highBias D then (1 : ℝ) else 0)) ψ_std ≤
      2 * ((2 ^ n : Nat) - 1 : ℝ) * (4981 / 5000 : ℝ) ^ m := by
  dsimp only
  have hch := unconditional_std_xor_qrom_opt_hyperplane_chernoff n m ((19 * m) / 25 + 1)
    (u := (23 / 20 : ℝ)) (by norm_num) U_init hU_init U hU v₀ hv₀
  dsimp only at hch
  -- Rational certificate: `optB (23/20) ≤ (23/20)^3 * (16027/16000)` and `(16027/16000)^25 ≤ (4981/5000)^25 * (23/20)`!
  set μ : ℝ := 23 / 20
  set Bub : ℝ := μ ^ 3 * (16027 / 16000 : ℝ)
  have hoptB_ge1 : (1 : ℝ) ≤ optB μ := by
    have hb := optB_bounds (u := μ) (by simp only [μ]; norm_num)
    exact le_trans hb.1 hb.2.1
  have hoptB_le : optB μ ≤ Bub := by
    have hq0 := optB_quad_eq μ
    have hq_pos : 0 < 2 * Bub ^ 2 - (μ ^ 4 - 1) * Bub - 2 * μ ^ 4 := by
      simp only [Bub, μ]; norm_num
    have hsum_pos : 0 < 2 * (optB μ + Bub) - (μ ^ 4 - 1) := by
      have hnum : (0 : ℝ) < 2 * (1 + (23 / 20 : ℝ) ^ 3 * (16027 / 16000)) - ((23 / 20 : ℝ) ^ 4 - 1) := by norm_num
      have hBub : Bub = (23 / 20 : ℝ) ^ 3 * (16027 / 16000) := rfl
      have hμ4 : μ ^ 4 = (23 / 20 : ℝ) ^ 4 := rfl
      rw [← hBub, ← hμ4] at hnum
      linarith only [hoptB_ge1, hnum]
    have hfac : (2 * Bub ^ 2 - (μ ^ 4 - 1) * Bub - 2 * μ ^ 4) - (2 * optB μ ^ 2 - (μ ^ 4 - 1) * optB μ - 2 * μ ^ 4) =
        (Bub - optB μ) * (2 * (optB μ + Bub) - (μ ^ 4 - 1)) := by ring
    nlinarith only [hq0, hq_pos, hsum_pos, hfac]
  have hoptB_nn : 0 ≤ optB μ := by linarith only [hoptB_ge1]
  have hpow25 : Bub ^ 25 ≤ (4981 / 5000 : ℝ) ^ 25 * μ ^ 76 := by
    have h1 : (16027 / 16000 : ℝ) ^ 25 ≤ (4981 / 5000 : ℝ) ^ 25 * μ := by
      have ha : (16027 / 16000 : ℝ) ^ 5 ≤ (4981 / 5000 : ℝ) ^ 5 * (257 / 250 : ℝ) := by norm_num
      have hb : (257 / 250 : ℝ) ^ 5 ≤ μ := by simp only [μ]; norm_num
      calc (16027 / 16000 : ℝ) ^ 25 = ((16027 / 16000 : ℝ) ^ 5) ^ 5 := by rw [← pow_mul]
        _ ≤ ((4981 / 5000 : ℝ) ^ 5 * (257 / 250 : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) ha 5
        _ = (4981 / 5000 : ℝ) ^ 25 * (257 / 250 : ℝ) ^ 5 := by rw [mul_pow, ← pow_mul]
        _ ≤ (4981 / 5000 : ℝ) ^ 25 * μ := mul_le_mul_of_nonneg_left hb (by positivity)
    have h2 : Bub ^ 25 = μ ^ 75 * (16027 / 16000 : ℝ) ^ 25 := by simp only [Bub]; ring
    have h3 : (4981 / 5000 : ℝ) ^ 25 * μ ^ 76 = μ ^ 75 * ((4981 / 5000 : ℝ) ^ 25 * μ) := by ring
    rw [h2, h3]; exact mul_le_mul_of_nonneg_left h1 (by simp only [μ]; positivity)
  have hratio_le : (optB μ) ^ m / μ ^ (4 * ((19 * m) / 25 + 1)) ≤ (4981 / 5000 : ℝ) ^ m := by
    have hμ_ge1 : (1 : ℝ) ≤ μ := by simp only [μ]; norm_num
    have hμ_pos : 0 < μ ^ (4 * ((19 * m) / 25 + 1)) := by simp only [μ]; positivity
    rw [div_le_iff₀ hμ_pos]
    have hnat : 76 * m ≤ 25 * (4 * ((19 * m) / 25 + 1)) := by omega
    have h25 : ((optB μ) ^ m) ^ 25 ≤ ((4981 / 5000 : ℝ) ^ m * μ ^ (4 * ((19 * m) / 25 + 1))) ^ 25 := by
      calc ((optB μ) ^ m) ^ 25
          = ((optB μ) ^ 25) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (Bub ^ 25) ^ m := pow_le_pow_left₀ (pow_nonneg hoptB_nn 25) (pow_le_pow_left₀ hoptB_nn hoptB_le 25) m
        _ ≤ ((4981 / 5000 : ℝ) ^ 25 * μ ^ 76) ^ m := pow_le_pow_left₀ (by simp only [Bub, μ]; positivity) hpow25 m
        _ = ((4981 / 5000 : ℝ) ^ m) ^ 25 * μ ^ (76 * m) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 25 m]
        _ ≤ ((4981 / 5000 : ℝ) ^ m) ^ 25 * μ ^ (25 * (4 * ((19 * m) / 25 + 1))) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hμ_ge1 hnat) (by positivity)
        _ = ((4981 / 5000 : ℝ) ^ m * μ ^ (4 * ((19 * m) / 25 + 1))) ^ 25 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (4 * ((19 * m) / 25 + 1)) 25]
    by_contra hgt; push_neg at hgt
    have hlt := pow_lt_pow_left₀ hgt (by simp only [μ]; positivity) (by norm_num : 25 ≠ 0)
    linarith only [h25, hlt]
  have h2M_nn : 0 ≤ 2 * ((2 ^ n : Nat) - 1 : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((2 ^ n : Nat) : ℝ) := by exact_mod_cast Nat.one_le_pow n 2 (by omega)
    linarith only [h1]
  have hmul := mul_le_mul_of_nonneg_left hratio_le h2M_nn
  rw [mul_div_assoc'] at hmul
  exact le_trans hch hmul

/-! ### Part 6: Unified Shifted-Potential Local Step & All-`T` `< 0.342` + Deep Regime 2 `< 0.339` Headlines! -/

/-- Shifted collision profile `vShift T t r = f_h(u) - f_h((-w)_+)` with `h = lam78 / (T + 2)`. -/
noncomputable def vShift (T t r : Nat) : ℝ :=
  let h : ℝ := lam78 / ((T : ℝ) + 2)
  let u : ℝ := ((T : ℝ) - (t : ℝ) + (r : ℝ)) * h
  let w : ℝ := ((T : ℝ) - (t : ℝ) - (r : ℝ)) * h
  fExt (u + 2 * h) - fExt (max (-w) 0 + 2 * h)

/-- Shifted clean potential `FShift γ T M t r = (S^3 / M) * (PhiGamma γ u w + 2^27 * h^2 * (T - t))`. -/
noncomputable def FShift (γ : ℝ) (T : Nat) (M : ℝ) (t r : Nat) : ℝ :=
  let S : ℝ := ((T : ℝ) + 2) / lam78
  let h : ℝ := lam78 / ((T : ℝ) + 2)
  let u : ℝ := ((T : ℝ) - (t : ℝ) + (r : ℝ)) * h
  let w : ℝ := ((T : ℝ) - (t : ℝ) - (r : ℝ)) * h
  (S ^ 3 / M) * (PhiGamma γ u w + 2 ^ 27 * h ^ 2 * ((T : ℝ) - (t : ℝ)))

/-- Full compressed-database potential `WShift γ T M t D`. -/
noncomputable def WShift {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
    (γ : ℝ) (T : Nat) (M : ℝ) (t : Nat) (D : X → Option Y) : ℝ :=
  letI : DecidablePred (has2Coll (X := X) (Y := Y)) := Classical.decPred _
  if has2Coll D then
    if dbSize D ≤ t + 1 then 1 / (1 - vShift T t (dbSize D - 1)) else 1
  else
    FShift γ T M t (dbSize D)

/-- Exact collision-profile bounds & drop lower bounds (`vShift T (t+1) r < vShift T t r < 1`)! -/
private lemma vShift_props {T t r : Nat} (hT : 1 ≤ T) (ht : t < T) (hr : r ≤ t) :
    let h : ℝ := lam78 / ((T : ℝ) + 2)
    let u : ℝ := ((T : ℝ) - (t : ℝ) + (r : ℝ)) * h
    let w : ℝ := ((T : ℝ) - (t : ℝ) - (r : ℝ)) * h
    0 ≤ vShift T (t + 1) r ∧ vShift T (t + 1) r < vShift T t r ∧ vShift T t r < 1 ∧
    h * fDeriv (u + h) ≤ vShift T t r - vShift T (t + 1) r ∧
    (w ≤ 0 → 4 * (39 / 40 : ℝ) * (r : ℝ) * h ^ 2 ≤ vShift T t r - vShift T (t + 1) r) := by
  dsimp only
  set h : ℝ := lam78 / ((T : ℝ) + 2)
  set u : ℝ := ((T : ℝ) - (t : ℝ) + (r : ℝ)) * h
  set w : ℝ := ((T : ℝ) - (t : ℝ) - (r : ℝ)) * h
  have hh_pos : 0 < h := by simp only [h]; rw [lam78_eq]; positivity
  have hT_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have ht_r : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have hr_r : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hu2_le : u + 2 * h ≤ lam78 := by
    have h1 : ((T : ℝ) - (t : ℝ) + (r : ℝ) + 2) ≤ (T : ℝ) + 2 := by linarith only [hr_r]
    have h2 : u + 2 * h = ((T : ℝ) - (t : ℝ) + (r : ℝ) + 2) * h := by simp only [u]; ring
    rw [h2]; calc ((T : ℝ) - (t : ℝ) + (r : ℝ) + 2) * h ≤ ((T : ℝ) + 2) * h := mul_le_mul_of_nonneg_right h1 (le_of_lt hh_pos)
      _ = lam78 := by simp only [h]; field_simp [show (T : ℝ) + 2 ≠ 0 by linarith only [hT_r]]
  have hu1_nn : 0 ≤ u + h := by
    have : 0 ≤ (T : ℝ) - (t : ℝ) + (r : ℝ) + 1 := by linarith only [ht_r, hr_nn]
    have h2 : u + h = ((T : ℝ) - (t : ℝ) + (r : ℝ) + 1) * h := by simp only [u]; ring
    rw [h2]; positivity
  have hw'_le_u' : max (-(w - h)) 0 ≤ u - h := by
    apply max_le
    · simp only [u, w]
      have : 0 ≤ 2 * ((T : ℝ) - (t : ℝ) - 1) * h := by nlinarith only [ht_r, hh_pos]
      linarith only [this]
    · simp only [u]
      have : 0 ≤ ((T : ℝ) - (t : ℝ) + (r : ℝ) - 1) * h := by nlinarith only [ht_r, hr_nn, hh_pos]
      linarith only [this]
  have hv_next_eq : vShift T (t + 1) r = fExt (u + h) - fExt (max (-(w - h)) 0 + 2 * h) := by
    unfold vShift; push_cast; simp only [h, u, w]; congr 2 <;> ring_nf
  have hv_curr_eq : vShift T t r = fExt (u + 2 * h) - fExt (max (-w) 0 + 2 * h) := rfl
  have hv_next_nn : 0 ≤ vShift T (t + 1) r := by
    rw [hv_next_eq, sub_nonneg]
    exact fExt_mono (by positivity) (by linarith only [hu2_le, hh_pos]) (by linarith only [hw'_le_u'])
  have hv_curr_lt1 : vShift T t r < 1 := by
    rw [hv_curr_eq]
    have hf1 := (fExt_bounds (by linarith only [hu1_nn, hh_pos]) hu2_le).2
    have hmax_le : max (-w) 0 + 2 * h ≤ lam78 := by
      have hm : max (-w) 0 ≤ max (-(w - h)) 0 := max_le_max_right 0 (by linarith only [hh_pos])
      linarith only [hm, hw'_le_u', hu2_le, hh_pos]
    have hf2 := (fExt_bounds (by positivity) hmax_le).1
    linarith only [hf1, hf2]
  have hdrop_eq : vShift T t r - vShift T (t + 1) r =
      (fExt (u + 2 * h) - fExt (u + h)) +
      (fExt (max (-(w - h)) 0 + 2 * h) - fExt (max (-w) 0 + 2 * h)) := by
    rw [hv_curr_eq, hv_next_eq]; ring
  have hpiece1 := fExt_sub_ge_fDeriv hu1_nn hu2_le (by linarith only [hh_pos])
  have hpiece2_nn : 0 ≤ fExt (max (-(w - h)) 0 + 2 * h) - fExt (max (-w) 0 + 2 * h) := by
    rw [sub_nonneg]
    exact fExt_mono (by positivity) (by linarith only [hw'_le_u', hu2_le, hh_pos])
      (by linarith only [max_le_max_right 0 (by linarith only [hh_pos] : -w ≤ -(w - h))])
  have hdrop_pos : 0 < vShift T t r - vShift T (t + 1) r := by
    have hfd := fDeriv_ge_2nu hu1_nn (by linarith only [hu2_le, hh_pos])
    have hu1_pos : 0 < u + h := by
      have : 0 < (T : ℝ) - (t : ℝ) + (r : ℝ) + 1 := by linarith only [ht_r, hr_nn]
      have h2 : u + h = ((T : ℝ) - (t : ℝ) + (r : ℝ) + 1) * h := by simp only [u]; ring
      rw [h2]; positivity
    have hpos1 : 0 < fDeriv (u + h) * ((u + 2 * h) - (u + h)) := by nlinarith only [hfd, hu1_pos, hh_pos]
    linarith only [hdrop_eq, hpiece1, hpiece2_nn, hpos1]
  refine ⟨hv_next_nn, by linarith only [hdrop_pos], hv_curr_lt1, ?_, ?_⟩
  · linarith only [hdrop_eq, hpiece1, hpiece2_nn]
  · intro hw0
    have hm1 : max (-w) 0 = -w := max_eq_left (by linarith only [hw0])
    have hm2 : max (-(w - h)) 0 = -w + h := by rw [max_eq_left (by linarith only [hw0, hh_pos])]; ring
    rw [hdrop_eq, hm1, hm2]
    have hmw3_le : -w + h + 2 * h ≤ lam78 := by
      have h1 : -(w - h) ≤ max (-(w - h)) 0 := le_max_left _ _
      linarith only [h1, hw'_le_u', hu2_le, hh_pos]
    have hp2 := fExt_sub_ge_fDeriv (u₁ := -w + 2 * h) (u₂ := -w + h + 2 * h)
      (by linarith only [hw0, hh_pos]) hmw3_le (by linarith only [hh_pos])
    have hd1 := fDeriv_ge_2nu hu1_nn (by linarith only [hu2_le, hh_pos])
    have hd2 := fDeriv_ge_2nu (u := -w + 2 * h) (by linarith only [hw0, hh_pos]) (by linarith only [hmw3_le, hh_pos])
    have hdiff_uw : u - w = 2 * (r : ℝ) * h := by simp only [u, w]; ring
    nlinarith only [hpiece1, hp2, hd1, hd2, hh_pos, hdiff_uw]

/-- Helper: exact `FShift` vertical monotonicity & nonnegativity & `≤ 1` on `r ≤ t < T`. -/
private lemma FShift_basic_props {γ : ℝ} {T t r : Nat} {M : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hT : 1 ≤ T) (ht : t < T) (hr : r ≤ t) (hM_pos : 0 < M) :
    0 ≤ FShift γ T M (t + 1) (r + 1) ∧
    FShift γ T M (t + 1) (r + 1) ≤ FShift γ T M t (r + 1) ∧
    FShift γ T M (t + 1) r ≤ FShift γ T M t r ∧
    FShift γ T M t (r + 1) ≤ (((T : ℝ) + 2) / lam78) ^ 3 / M *
      ((HParam (7 / 8) - γ * JCont76 (7 / 8)) + 2 ^ 27 * (lam78 / ((T : ℝ) + 2)) ^ 2 * (T : ℝ)) := by
  set S : ℝ := ((T : ℝ) + 2) / lam78
  set h : ℝ := lam78 / ((T : ℝ) + 2)
  set u : ℝ := ((T : ℝ) - (t : ℝ) + (r : ℝ)) * h
  set w : ℝ := ((T : ℝ) - (t : ℝ) - (r : ℝ)) * h
  have hlam_pos : 0 < lam78 := by rw [lam78_eq]; norm_num
  have hT_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have ht_r : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have hr_r : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hh_pos : 0 < h := by simp only [h]; positivity
  have hS3M_nn : 0 ≤ S ^ 3 / M := by simp only [S]; positivity
  have hu_nn : 0 ≤ u := by simp only [u]; nlinarith only [ht_r, hr_nn, hh_pos]
  have hu_le : u + h ≤ lam78 := by
    have h1 : (T : ℝ) - (t : ℝ) + (r : ℝ) + 1 ≤ (T : ℝ) + 2 := by linarith only [hr_r]
    have h2 : u + h = ((T : ℝ) - (t : ℝ) + (r : ℝ) + 1) * h := by simp only [u]; ring
    rw [h2]; calc ((T : ℝ) - (t : ℝ) + (r : ℝ) + 1) * h ≤ ((T : ℝ) + 2) * h := mul_le_mul_of_nonneg_right h1 (le_of_lt hh_pos)
      _ = lam78 := by simp only [h]; field_simp [show (T : ℝ) + 2 ≠ 0 by linarith only [hT_r]]
  have hF_tr : FShift γ T M t r = (S ^ 3 / M) * (PhiGamma γ u w + 2 ^ 27 * h ^ 2 * ((T : ℝ) - (t : ℝ))) := rfl
  have hF_tr1 : FShift γ T M t (r + 1) = (S ^ 3 / M) * (PhiGamma γ (u + h) (w - h) + 2 ^ 27 * h ^ 2 * ((T : ℝ) - (t : ℝ))) := by
    unfold FShift; push_cast; simp only [S, h, u, w]; congr 2; congr 1 <;> ring
  have hF_t1r : FShift γ T M (t + 1) r = (S ^ 3 / M) * (PhiGamma γ (u - h) (w - h) + 2 ^ 27 * h ^ 2 * ((T : ℝ) - (t : ℝ) - 1)) := by
    unfold FShift; push_cast; simp only [S, h, u, w]; congr 1; congr 1
    · congr 1 <;> ring
    · ring
  have hF_t1r1 : FShift γ T M (t + 1) (r + 1) = (S ^ 3 / M) * (PhiGamma γ u (w - 2 * h) + 2 ^ 27 * h ^ 2 * ((T : ℝ) - (t : ℝ) - 1)) := by
    unfold FShift; push_cast; simp only [S, h, u, w]; congr 1; congr 1
    · congr 1 <;> ring
    · ring
  have hu_le_lam : u ≤ lam78 := by linarith only [hu_le, hh_pos]
  have hw2_lo : -u ≤ w - 2 * h := by simp only [u, w]; nlinarith only [ht_r, hh_pos]
  have hw2_hi : w - 2 * h ≤ u := by simp only [u, w]; nlinarith only [hr_nn, hh_pos]
  have hw1_lo : -(u + h) ≤ w - h := by simp only [u, w]; nlinarith only [ht_r, hh_pos]
  have hw1_hi : w - h ≤ u := by simp only [u, w]; nlinarith only [hr_nn, hh_pos]
  have hw1_hi_u1 : w - h ≤ u + h := by linarith only [hw1_hi, hh_pos]
  have hw_le_u : w ≤ u := by simp only [u, w]; nlinarith only [hr_nn, hh_pos]
  have hw1_le_umh : w - h ≤ u - h := by linarith only [hw_le_u]
  have hbound_t1r1 := PhiGamma_bounds (γ := γ) (u := u) (w := w - 2 * h) hγ0 hγ1 hu_nn hu_le_lam hw2_lo hw2_hi
  have hbound_tr1 := PhiGamma_bounds (γ := γ) (u := u + h) (w := w - h) hγ0 hγ1 (by linarith only [hu_nn, hh_pos]) hu_le hw1_lo hw1_hi_u1
  have hmono1 : PhiGamma γ u (w - 2 * h) ≤ PhiGamma γ (u + h) (w - h) := by
    have h1 := PhiGamma_mono_w (γ := γ) (u := u) (w₁ := w - 2 * h) (w₂ := w - h) hu_nn hu_le_lam (by linarith only [hh_pos]) hw1_hi
    have h2 := PhiGamma_mono_u (γ := γ) (w' := w - h) (u₁ := u) (u₂ := u + h) hγ0 hγ1 hu_nn hu_le (by linarith only [hh_pos]) hw1_hi
    exact le_trans h1 h2
  have hmono2 : PhiGamma γ (u - h) (w - h) ≤ PhiGamma γ u w := by
    have humh_nn : 0 ≤ u - h := by simp only [u]; nlinarith only [ht_r, hr_nn, hh_pos]
    have h1 := PhiGamma_mono_u (γ := γ) (w' := w - h) (u₁ := u - h) (u₂ := u) hγ0 hγ1 humh_nn hu_le_lam (by linarith only [hh_pos]) hw1_le_umh
    have h2 := PhiGamma_mono_w (γ := γ) (u := u) (w₁ := w - h) (w₂ := w) hu_nn hu_le_lam (by linarith only [hh_pos]) hw_le_u
    exact le_trans h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF_t1r1]; apply mul_nonneg hS3M_nn
    have : 0 ≤ 2 ^ 27 * h ^ 2 * ((T : ℝ) - (t : ℝ) - 1) := by nlinarith only [ht_r, sq_nonneg h]
    linarith only [hbound_t1r1.1, this]
  · rw [hF_t1r1, hF_tr1]; apply mul_le_mul_of_nonneg_left _ hS3M_nn; nlinarith only [hmono1, sq_nonneg h]
  · rw [hF_t1r, hF_tr]; apply mul_le_mul_of_nonneg_left _ hS3M_nn; nlinarith only [hmono2, sq_nonneg h]
  · rw [hF_tr1]; apply mul_le_mul_of_nonneg_left _ hS3M_nn
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    nlinarith only [hbound_tr1.2, ht_nn, sq_nonneg h]

/-- Helper: lift an unsigned harmonic-mean bound `q_ub * (dp + dm) ≤ dp * dm` into the 3-way sign-sensitive Schur inequality. -/
private lemma schur3_of_unsigned {M dV dpv dmv rp rm r q_ub : ℝ}
    (hM_pos : 0 < M) (hdV_pos : 0 < dV) (hr_pos : 0 < r)
    (hrp_nn : 0 ≤ rp) (hrm_nn : 0 ≤ rm) (hr_sum : rp + rm = r)
    (hqr : r / (M * dV) ≤ q_ub) (hdp_p : 0 < dpv) (hdm_p : 0 < dmv)
    (hprod : q_ub * (dpv + dmv) ≤ dpv * dmv) :
    r / (M * dV) ≤ dpv ∧ r / (M * dV) ≤ dmv ∧
    ((rp - rm) / (M * dV)) ^ 2 ≤ (dpv - r / (M * dV)) * (dmv - r / (M * dV)) := by
  set qr := r / (M * dV)
  have hqr_nn : 0 ≤ qr := div_nonneg (le_of_lt hr_pos) (mul_nonneg (le_of_lt hM_pos) (le_of_lt hdV_pos))
  have hprodr : qr * (dpv + dmv) ≤ dpv * dmv := by nlinarith only [hprod, hqr, hdp_p, hdm_p]
  have h1 : qr ≤ dpv := by nlinarith only [hprodr, hdp_p, hdm_p, hqr_nn]
  have h2 : qr ≤ dmv := by nlinarith only [hprodr, hdp_p, hdm_p, hqr_nn]
  have hrm_le : ((rp - rm) / (M * dV)) ^ 2 ≤ qr ^ 2 := by
    have habs : |rp - rm| ≤ r := by rw [abs_le]; constructor <;> linarith only [hr_sum, hrp_nn, hrm_nn]
    have hsq : (rp - rm) ^ 2 ≤ r ^ 2 := by rw [← _root_.sq_abs (rp - rm)]; nlinarith only [habs, abs_nonneg (rp - rm), hr_pos]
    simp only [qr, div_pow]; exact div_le_div_of_nonneg_right hsq (sq_nonneg _)
  exact ⟨h1, h2, by nlinarith only [hprodr, hrm_le]⟩

/-- Region 1 (`w ≤ 0`) 3-way Schur verification for `FShift`. -/
private lemma schur3_region1_W_le_zero {γ M rp rm : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hM_pos : 0 < M) {T t r : Nat} (hT : 1000000 ≤ T) (ht : t < T) (hr1 : 1 ≤ r) (hr : r ≤ t)
    (hrp_nn : 0 ≤ rp) (hrm_nn : 0 ≤ rm) (hr_sum : rp + rm = (r : ℝ))
    (hw_le0 : ((T : ℝ) - (t : ℝ) - (r : ℝ)) * (lam78 / ((T : ℝ) + 2)) ≤ 0) :
    let dV := vShift T t r - vShift T (t + 1) r
    let dpv := FShift γ T M t r - FShift γ T M (t + 1) (r + 1)
    let dmv := FShift γ T M t (r + 1) - FShift γ T M (t + 1) r
    (r : ℝ) / (M * dV) ≤ dpv ∧ (r : ℝ) / (M * dV) ≤ dmv ∧
    ((rp - rm) / (M * dV)) ^ 2 ≤ (dpv - (r : ℝ) / (M * dV)) * (dmv - (r : ℝ) / (M * dV)) := by
  dsimp only
  have hT1 : 1 ≤ T := by omega
  have hvp := vShift_props hT1 ht hr
  obtain ⟨S, hS_def⟩ : ∃ S : ℝ, S = ((T : ℝ) + 2) / lam78 := ⟨_, rfl⟩
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = lam78 / ((T : ℝ) + 2) := ⟨_, rfl⟩
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = ((T : ℝ) - (t : ℝ) + (r : ℝ)) * h := ⟨_, rfl⟩
  obtain ⟨w, hw_def⟩ : ∃ w : ℝ, w = ((T : ℝ) - (t : ℝ) - (r : ℝ)) * h := ⟨_, rfl⟩
  have hlam_pos : 0 < lam78 := by rw [lam78_eq]; norm_num
  have hT_r : (1000000 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have ht_r : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have hr_r : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hh_pos : 0 < h := by rw [hh_def]; positivity
  have hS_pos : 0 < S := by rw [hS_def]; positivity
  have hSh : S * h = 1 := by rw [hS_def, hh_def]; field_simp [ne_of_gt hlam_pos, show (T : ℝ) + 2 ≠ 0 by linarith only [hT_r]]
  have hS3M_pos : 0 < S ^ 3 / M := by positivity
  have hdV_pos : 0 < vShift T t r - vShift T (t + 1) r := by linarith only [hvp.2.1]
  have huh_le : u + h ≤ lam78 := by
    have h1 : (T : ℝ) - (t : ℝ) + (r : ℝ) + 1 ≤ (T : ℝ) + 2 := by linarith only [hr_r]
    have h2 : u + h = ((T : ℝ) - (t : ℝ) + (r : ℝ) + 1) * h := by rw [hu_def]; ring
    rw [h2]; calc ((T : ℝ) - (t : ℝ) + (r : ℝ) + 1) * h ≤ ((T : ℝ) + 2) * h := mul_le_mul_of_nonneg_right h1 (le_of_lt hh_pos)
      _ = lam78 := by rw [hh_def]; field_simp [show (T : ℝ) + 2 ≠ 0 by linarith only [hT_r]]
  have hdp_eq : FShift γ T M t r - FShift γ T M (t + 1) (r + 1) =
      (S ^ 3 / M) * (PhiGamma γ u w - PhiGamma γ u (w - 2 * h) + 2 ^ 27 * h ^ 2) := by
    unfold FShift; push_cast; rw [← hS_def, ← hh_def, ← hu_def, ← hw_def]
    have h1 : ((T : ℝ) - ((t : ℝ) + 1) + ((r : ℝ) + 1)) * h = u := by rw [hu_def]; ring
    have h2 : ((T : ℝ) - ((t : ℝ) + 1) - ((r : ℝ) + 1)) * h = w - 2 * h := by rw [hw_def]; ring
    rw [h1, h2]; ring
  have hdm_eq : FShift γ T M t (r + 1) - FShift γ T M (t + 1) r =
      (S ^ 3 / M) * (PhiGamma γ (u + h) (w - h) - PhiGamma γ (u - h) (w - h) + 2 ^ 27 * h ^ 2) := by
    unfold FShift; push_cast; rw [← hS_def, ← hh_def]
    have h1 : ((T : ℝ) - (t : ℝ) + ((r : ℝ) + 1)) * h = u + h := by rw [hu_def]; ring
    have h2 : ((T : ℝ) - (t : ℝ) - ((r : ℝ) + 1)) * h = w - h := by rw [hw_def]; ring
    have h3 : ((T : ℝ) - ((t : ℝ) + 1) + (r : ℝ)) * h = u - h := by rw [hu_def]; ring
    have h4 : ((T : ℝ) - ((t : ℝ) + 1) - (r : ℝ)) * h = w - h := by rw [hw_def]; ring
    rw [h1, h2, h3, h4]; ring
  have hu_ge_h : h ≤ u := by rw [hu_def]; nlinarith only [ht_r, hr_pos, hh_pos]
  have hw0 : w ≤ 0 := by rw [hw_def, hh_def]; exact hw_le0
  have hdrops := PhiGamma_W_le_zero_drops hγ0 hγ1 hh_pos hu_ge_h huh_le hw0
  have hk_ge : 4 * (39 / 40 : ℝ) * (r : ℝ) * h ^ 2 ≤ vShift T t r - vShift T (t + 1) r := by
    rw [hh_def]; exact hvp.2.2.2.2 hw_le0
  have hdp_ge : (S ^ 3 / M) * (2 * h * (10 / 39 : ℝ)) ≤ FShift γ T M t r - FShift γ T M (t + 1) (r + 1) := by
    rw [hdp_eq]; apply mul_le_mul_of_nonneg_left _ (le_of_lt hS3M_pos)
    have : 0 ≤ 2 ^ 27 * h ^ 2 := by positivity
    linarith only [hdrops.1, this]
  have hdm_ge : (S ^ 3 / M) * (2 * h * (10 / 39 : ℝ)) ≤ FShift γ T M t (r + 1) - FShift γ T M (t + 1) r := by
    rw [hdm_eq]; apply mul_le_mul_of_nonneg_left _ (le_of_lt hS3M_pos)
    have : 0 ≤ 2 ^ 27 * h ^ 2 := by positivity
    linarith only [hdrops.2, this]
  set c0 : ℝ := (S ^ 3 / M) * (2 * h * (10 / 39 : ℝ))
  have hc0_pos : 0 < c0 := by simp only [c0]; positivity
  have hq_ub : (r : ℝ) / (M * (vShift T t r - vShift T (t + 1) r)) ≤ c0 / 2 := by
    have h1 : (r : ℝ) / (M * (vShift T t r - vShift T (t + 1) r)) ≤
        (r : ℝ) / (M * (4 * (39 / 40 : ℝ) * (r : ℝ) * h ^ 2)) :=
      div_le_div_of_nonneg_left (le_of_lt hr_pos) (by positivity) (mul_le_mul_of_nonneg_left hk_ge (le_of_lt hM_pos))
    have hSh3 : S ^ 3 * h ^ 3 = 1 := by rw [← mul_pow, hSh]; norm_num
    have h2 : (r : ℝ) / (M * (4 * (39 / 40 : ℝ) * (r : ℝ) * h ^ 2)) = c0 / 2 := by
      simp only [c0]
      have hLHS : (r : ℝ) / (M * (4 * (39 / 40 : ℝ) * (r : ℝ) * h ^ 2)) = (10 / 39 : ℝ) / (M * h ^ 2) := by
        field_simp [ne_of_gt hM_pos, ne_of_gt hr_pos, ne_of_gt hh_pos]; ring
      have hRHS : (S ^ 3 / M) * (2 * h * (10 / 39 : ℝ)) / 2 = (10 / 39 : ℝ) * (S ^ 3 * h ^ 3) / (M * h ^ 2) := by
        field_simp [ne_of_gt hM_pos, ne_of_gt hh_pos]; ring
      rw [hLHS, hRHS, hSh3, mul_one]
    linarith only [h1, h2]
  exact schur3_of_unsigned hM_pos hdV_pos hr_pos hrp_nn hrm_nn hr_sum hq_ub
    (by linarith only [hc0_pos, hdp_ge]) (by linarith only [hc0_pos, hdm_ge]) (by nlinarith only [hdp_ge, hdm_ge, hc0_pos])

/-- Region 2 (`w > 0`, `u + h ≤ 10/13`) low-chart 3-way Schur verification for `FShift`. -/
private lemma schur3_region2_low_chart {γ M rp rm : ℝ} (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
    (hM_pos : 0 < M) {T t r : Nat} (hT : 1000000 ≤ T) (ht : t < T) (hr1 : 1 ≤ r) (hr : r ≤ t)
    (hrp_nn : 0 ≤ rp) (hrm_nn : 0 ≤ rm) (hr_sum : rp + rm = (r : ℝ))
    (hw_pos : 0 < ((T : ℝ) - (t : ℝ) - (r : ℝ)) * (lam78 / ((T : ℝ) + 2)))
    (huh_le_u0 : ((T : ℝ) - (t : ℝ) + (r : ℝ)) * (lam78 / ((T : ℝ) + 2)) + lam78 / ((T : ℝ) + 2) ≤ 10 / 13) :
    let dV := vShift T t r - vShift T (t + 1) r
    let dpv := FShift γ T M t r - FShift γ T M (t + 1) (r + 1)
    let dmv := FShift γ T M t (r + 1) - FShift γ T M (t + 1) r
    (r : ℝ) / (M * dV) ≤ dpv ∧ (r : ℝ) / (M * dV) ≤ dmv ∧
    ((rp - rm) / (M * dV)) ^ 2 ≤ (dpv - (r : ℝ) / (M * dV)) * (dmv - (r : ℝ) / (M * dV)) := by
  dsimp only
  have hT1 : 1 ≤ T := by omega
  have hvp := vShift_props hT1 ht hr
  obtain ⟨S, hS_def⟩ : ∃ S : ℝ, S = ((T : ℝ) + 2) / lam78 := ⟨_, rfl⟩
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = lam78 / ((T : ℝ) + 2) := ⟨_, rfl⟩
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = ((T : ℝ) - (t : ℝ) + (r : ℝ)) * h := ⟨_, rfl⟩
  obtain ⟨w, hw_def⟩ : ∃ w : ℝ, w = ((T : ℝ) - (t : ℝ) - (r : ℝ)) * h := ⟨_, rfl⟩
  have hlam_pos : 0 < lam78 := by rw [lam78_eq]; norm_num
  have hT_r : (1000000 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have ht_r : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have hr_r : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hh_pos : 0 < h := by rw [hh_def]; positivity
  have hS_pos : 0 < S := by rw [hS_def]; positivity
  have hSh : S * h = 1 := by rw [hS_def, hh_def]; field_simp [ne_of_gt hlam_pos, show (T : ℝ) + 2 ≠ 0 by linarith only [hT_r]]
  have hS3M_pos : 0 < S ^ 3 / M := by positivity
  have hdV_pos : 0 < vShift T t r - vShift T (t + 1) r := by linarith only [hvp.2.1]
  have huh_le : u + h ≤ lam78 := by
    have h1 : (T : ℝ) - (t : ℝ) + (r : ℝ) + 1 ≤ (T : ℝ) + 2 := by linarith only [hr_r]
    have h2 : u + h = ((T : ℝ) - (t : ℝ) + (r : ℝ) + 1) * h := by rw [hu_def]; ring
    rw [h2]; calc ((T : ℝ) - (t : ℝ) + (r : ℝ) + 1) * h ≤ ((T : ℝ) + 2) * h := mul_le_mul_of_nonneg_right h1 (le_of_lt hh_pos)
      _ = lam78 := by rw [hh_def]; field_simp [show (T : ℝ) + 2 ≠ 0 by linarith only [hT_r]]
  have hdp_eq : FShift γ T M t r - FShift γ T M (t + 1) (r + 1) =
      (S ^ 3 / M) * (PhiGamma γ u w - PhiGamma γ u (w - 2 * h) + 2 ^ 27 * h ^ 2) := by
    unfold FShift; push_cast; rw [← hS_def, ← hh_def, ← hu_def, ← hw_def]
    have h1 : ((T : ℝ) - ((t : ℝ) + 1) + ((r : ℝ) + 1)) * h = u := by rw [hu_def]; ring
    have h2 : ((T : ℝ) - ((t : ℝ) + 1) - ((r : ℝ) + 1)) * h = w - 2 * h := by rw [hw_def]; ring
    rw [h1, h2]; ring
  have hdm_eq : FShift γ T M t (r + 1) - FShift γ T M (t + 1) r =
      (S ^ 3 / M) * (PhiGamma γ (u + h) (w - h) - PhiGamma γ (u - h) (w - h) + 2 ^ 27 * h ^ 2) := by
    unfold FShift; push_cast; rw [← hS_def, ← hh_def]
    have h1 : ((T : ℝ) - (t : ℝ) + ((r : ℝ) + 1)) * h = u + h := by rw [hu_def]; ring
    have h2 : ((T : ℝ) - (t : ℝ) - ((r : ℝ) + 1)) * h = w - h := by rw [hw_def]; ring
    have h3 : ((T : ℝ) - ((t : ℝ) + 1) + (r : ℝ)) * h = u - h := by rw [hu_def]; ring
    have h4 : ((T : ℝ) - ((t : ℝ) + 1) - (r : ℝ)) * h = w - h := by rw [hw_def]; ring
    rw [h1, h2, h3, h4]; ring
  have hw_ge_h : h ≤ w := by
    have hle : t + r + 1 ≤ T := by
      by_contra hbad; push_neg at hbad
      have h1 : (T : ℝ) ≤ (t : ℝ) + (r : ℝ) := by exact_mod_cast (by omega : T ≤ t + r)
      have : w ≤ 0 := by rw [hw_def]; nlinarith only [h1, hh_pos]
      rw [hw_def, hh_def] at this; linarith only [this, hw_pos]
    have h1 : (1 : ℝ) ≤ (T : ℝ) - (t : ℝ) - (r : ℝ) := by
      have : (t : ℝ) + (r : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast hle
      linarith only [this]
    rw [hw_def]; nlinarith only [h1, hh_pos]
  have hw_le_u : w ≤ u := by rw [hu_def, hw_def]; nlinarith only [hr_pos, hh_pos]
  have huh_u0 : u + h ≤ 10 / 13 := by rw [hu_def, hh_def]; exact huh_le_u0
  have hu_le_u0 : u ≤ 10 / 13 := by linarith only [hh_pos, huh_u0]
  have hu_pos : 0 < u := by linarith only [hh_pos, hw_ge_h, hw_le_u]
  have hdp_low : (S ^ 3 / M) * (2 * h * ((10 / 39 : ℝ) / u * (u - w))) ≤
      FShift γ T M t r - FShift γ T M (t + 1) (r + 1) := by
    rw [hdp_eq]; apply mul_le_mul_of_nonneg_left _ (le_of_lt hS3M_pos)
    have hB := BExt_nonneg_and_mul_u_le_K (le_of_lt hu_pos) (by linarith only [hh_pos, huh_le])
    have hBu_eq : BExt u = (10 / 39 : ℝ) / u := by
      unfold BExt; rw [if_neg (not_le_of_gt hu_pos), if_pos hu_le_u0]
    have hdp_u : 2 * h * (BExt u * (u - w)) ≤ PhiGamma γ u w - PhiGamma γ u (w - 2 * h) := by
      unfold PhiGamma; rw [if_pos (by linarith only [hh_pos, hw_ge_h])]
      by_cases hw2 : 2 * h ≤ w
      · rw [if_pos (by linarith only [hw2])]
        have hid : (HExt u - BExt u * (u - w) ^ 2 / 2 - γ * JExt u) -
            (HExt u - BExt u * (u - (w - 2 * h)) ^ 2 / 2 - γ * JExt u) =
            2 * h * (BExt u * (u - w)) + 2 * h ^ 2 * BExt u := by ring
        rw [hid]; nlinarith only [hB.1, sq_nonneg h]
      · push_neg at hw2; rw [if_neg (by linarith only [hw2])]
        have hw0 := PhiGamma_w0 γ u (le_of_lt hu_pos) (by linarith only [hh_pos, huh_le])
        have hid : (HExt u - BExt u * (u - w) ^ 2 / 2 - γ * JExt u) -
            (EExt u + (10 / 39 : ℝ) * (u + (w - 2 * h)) - γ * JExt u) =
            (HExt u - BExt u * u ^ 2 / 2 - (EExt u + (10 / 39 : ℝ) * u)) +
            BExt u * (u ^ 2 - (u - w) ^ 2) / 2 + (10 / 39 : ℝ) * (2 * h - w) := by ring
        rw [hid, hw0, sub_self, zero_add]
        have hK_ge : BExt u * u * (2 * h - w) ≤ (10 / 39 : ℝ) * (2 * h - w) :=
          mul_le_mul_of_nonneg_right hB.2 (by linarith only [hw2])
        have halg : BExt u * (u ^ 2 - (u - w) ^ 2) / 2 + BExt u * u * (2 * h - w) -
            2 * h * (BExt u * (u - w)) = BExt u * w * (4 * h - w) / 2 := by ring
        have hnn : 0 ≤ BExt u * w * (4 * h - w) / 2 := by
          have : 0 ≤ 4 * h - w := by linarith only [hw2, hh_pos]
          have : 0 ≤ w := by linarith only [hh_pos, hw_ge_h]
          have := hB.1; positivity
        linarith only [hK_ge, halg, hnn]
    rw [hBu_eq] at hdp_u; have h27 : 0 ≤ 2 ^ 27 * h ^ 2 := by positivity
    linarith only [hdp_u, h27]
  have hdm_low : (S ^ 3 / M) * (2 * h * (10 / 39 : ℝ)) ≤
      FShift γ T M t (r + 1) - FShift γ T M (t + 1) r := by
    rw [hdm_eq]; apply mul_le_mul_of_nonneg_left _ (le_of_lt hS3M_pos)
    have h1 := PhiGamma_dm_low_ge (γ := γ) hh_pos huh_u0 hw_ge_h hw_le_u
    have h27 : 0 ≤ 2 ^ 27 * h ^ 2 := by positivity
    linarith only [h1, h27]
  have hk_low : h * (2 * (39 / 40 : ℝ) * u) ≤ vShift T t r - vShift T (t + 1) r := by
    have h1 : h * fDeriv (u + h) ≤ vShift T t r - vShift T (t + 1) r := by
      rw [hu_def, hh_def]; exact hvp.2.2.2.1
    have h2 := fDeriv_ge_2nu (by linarith only [hu_pos, hh_pos]) huh_le
    nlinarith only [h1, h2, hh_pos]
  obtain ⟨d_val, hd_def⟩ : ∃ d_val : ℝ, d_val = u - w := ⟨_, rfl⟩
  have hd_eq : d_val = 2 * (r : ℝ) * h := by rw [hd_def, hu_def, hw_def]; ring
  have hd_pos : 0 < d_val := by rw [hd_eq]; positivity
  have hd_le_u : d_val ≤ u := by rw [hd_def]; linarith only [hw_ge_h, hh_pos]
  set c1 : ℝ := (S ^ 3 / M) * (2 * h * ((10 / 39 : ℝ) / u * d_val))
  set c2 : ℝ := (S ^ 3 / M) * (2 * h * (10 / 39 : ℝ))
  set q_u : ℝ := (S ^ 3 / M) * (2 * h * (d_val / (4 * (2 * (39 / 40 : ℝ) * u))))
  have hc1_pos : 0 < c1 := by simp only [c1]; positivity
  have hc2_pos : 0 < c2 := by simp only [c2]; positivity
  have hq_nn : 0 ≤ q_u := by simp only [q_u]; positivity
  have hq_le : (r : ℝ) / (M * (vShift T t r - vShift T (t + 1) r)) ≤ q_u := by
    have h1 : (r : ℝ) / (M * (vShift T t r - vShift T (t + 1) r)) ≤
        (r : ℝ) / (M * (h * (2 * (39 / 40 : ℝ) * u))) :=
      div_le_div_of_nonneg_left (le_of_lt hr_pos) (by positivity) (mul_le_mul_of_nonneg_left hk_low (le_of_lt hM_pos))
    have hSh3 : S ^ 3 * h ^ 3 = 1 := by rw [← mul_pow, hSh]; norm_num
    have h2 : (r : ℝ) / (M * (h * (2 * (39 / 40 : ℝ) * u))) = q_u := by
      simp only [q_u]; rw [hd_eq]
      have hLHS : (r : ℝ) / (M * (h * (2 * (39 / 40 : ℝ) * u))) = (20 / 39 : ℝ) * (r : ℝ) / (M * h * u) := by
        field_simp [ne_of_gt hM_pos, ne_of_gt hh_pos, ne_of_gt hu_pos]; ring
      have hRHS : (S ^ 3 / M) * (2 * h * (2 * (r : ℝ) * h / (4 * (2 * (39 / 40 : ℝ) * u)))) =
          (20 / 39 : ℝ) * (r : ℝ) * (S ^ 3 * h ^ 3) / (M * h * u) := by
        field_simp [ne_of_gt hM_pos, ne_of_gt hh_pos, ne_of_gt hu_pos]; ring
      rw [hLHS, hRHS, hSh3, mul_one]
    linarith only [h1, h2]
  have hcore_low : q_u * (c1 + c2) ≤ c1 * c2 := by
    have hid : c1 * c2 - q_u * (c1 + c2) =
        ((S ^ 3 / M) * (2 * h)) ^ 2 * ((50 / 1521 : ℝ) * d_val * (u - d_val) / u ^ 2) := by
      simp only [c1, c2, q_u]; field_simp [ne_of_gt hu_pos]; ring
    have hnn : 0 ≤ ((S ^ 3 / M) * (2 * h)) ^ 2 * ((50 / 1521 : ℝ) * d_val * (u - d_val) / u ^ 2) := by
      have : 0 ≤ u - d_val := by linarith only [hd_le_u]
      positivity
    linarith only [hid, hnn]
  have hq_lt_c1 : q_u ≤ c1 := by nlinarith only [hcore_low, hc1_pos, hc2_pos, hq_nn]
  have hq_lt_c2 : q_u ≤ c2 := by nlinarith only [hcore_low, hc1_pos, hc2_pos, hq_nn]
  have hdp_low' : c1 ≤ FShift γ T M t r - FShift γ T M (t + 1) (r + 1) := by simpa only [c1, hd_def] using hdp_low
  exact schur3_of_unsigned hM_pos hdV_pos hr_pos hrp_nn hrm_nn hr_sum hq_le
    (by linarith only [hc1_pos, hdp_low']) (by linarith only [hc2_pos, hdm_low])
    (by nlinarith only [hcore_low, hdp_low', hdm_low, hq_lt_c1, hq_lt_c2])

/-- Region 3 (`w > 0`, `u + h > 10/13`) high-chart sign-sensitive 3-way Schur verification for `FShift`. -/
private lemma schur3_region3_high_chart {γ M rp rm : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hM_pos : 0 < M) {T t r : Nat} (hT : 1000000 ≤ T) (ht : t < T) (hr1 : 1 ≤ r) (hr : r ≤ t)
    (hrp_nn : 0 ≤ rp) (hrm_nn : 0 ≤ rm) (hr_sum : rp + rm = (r : ℝ))
    (hw_pos : 0 < ((T : ℝ) - (t : ℝ) - (r : ℝ)) * (lam78 / ((T : ℝ) + 2)))
    (huh_gt_u0 : 10 / 13 < ((T : ℝ) - (t : ℝ) + (r : ℝ)) * (lam78 / ((T : ℝ) + 2)) + lam78 / ((T : ℝ) + 2))
    (hgood : γ = 0 ∨ t < T / 4000 ∨ (rp ≤ (19 / 25 : ℝ) * (t : ℝ) ∧ rm ≤ (19 / 25 : ℝ) * (t : ℝ))) :
    let dV := vShift T t r - vShift T (t + 1) r
    let dpv := FShift γ T M t r - FShift γ T M (t + 1) (r + 1)
    let dmv := FShift γ T M t (r + 1) - FShift γ T M (t + 1) r
    (r : ℝ) / (M * dV) ≤ dpv ∧ (r : ℝ) / (M * dV) ≤ dmv ∧
    ((rp - rm) / (M * dV)) ^ 2 ≤ (dpv - (r : ℝ) / (M * dV)) * (dmv - (r : ℝ) / (M * dV)) := by
  dsimp only
  have hT1 : 1 ≤ T := by omega
  have hvp := vShift_props hT1 ht hr
  obtain ⟨S, hS_def⟩ : ∃ S : ℝ, S = ((T : ℝ) + 2) / lam78 := ⟨_, rfl⟩
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = lam78 / ((T : ℝ) + 2) := ⟨_, rfl⟩
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = ((T : ℝ) - (t : ℝ) + (r : ℝ)) * h := ⟨_, rfl⟩
  obtain ⟨w, hw_def⟩ : ∃ w : ℝ, w = ((T : ℝ) - (t : ℝ) - (r : ℝ)) * h := ⟨_, rfl⟩
  have hlam_pos : 0 < lam78 := by rw [lam78_eq]; norm_num
  have hT_r : (1000000 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have ht_r : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have hr_r : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hh_pos : 0 < h := by rw [hh_def]; positivity
  have hh_le : h ≤ 1 / 10000 := by
    rw [hh_def, lam78_eq, div_le_iff₀ (by linarith only [hT_r])]; linarith only [hT_r]
  have hS_pos : 0 < S := by rw [hS_def]; positivity
  have hSh : S * h = 1 := by rw [hS_def, hh_def]; field_simp [ne_of_gt hlam_pos, show (T : ℝ) + 2 ≠ 0 by linarith only [hT_r]]
  have hS3M_pos : 0 < S ^ 3 / M := by positivity
  have hdV_pos : 0 < vShift T t r - vShift T (t + 1) r := by linarith only [hvp.2.1]
  have huh_le : u + h ≤ lam78 := by
    have h1 : (T : ℝ) - (t : ℝ) + (r : ℝ) + 1 ≤ (T : ℝ) + 2 := by linarith only [hr_r]
    have h2 : u + h = ((T : ℝ) - (t : ℝ) + (r : ℝ) + 1) * h := by rw [hu_def]; ring
    rw [h2]; calc ((T : ℝ) - (t : ℝ) + (r : ℝ) + 1) * h ≤ ((T : ℝ) + 2) * h := mul_le_mul_of_nonneg_right h1 (le_of_lt hh_pos)
      _ = lam78 := by rw [hh_def]; field_simp [show (T : ℝ) + 2 ≠ 0 by linarith only [hT_r]]
  have hdp_eq : FShift γ T M t r - FShift γ T M (t + 1) (r + 1) =
      (S ^ 3 / M) * (PhiGamma γ u w - PhiGamma γ u (w - 2 * h) + 2 ^ 27 * h ^ 2) := by
    unfold FShift; push_cast; rw [← hS_def, ← hh_def, ← hu_def, ← hw_def]
    have h1 : ((T : ℝ) - ((t : ℝ) + 1) + ((r : ℝ) + 1)) * h = u := by rw [hu_def]; ring
    have h2 : ((T : ℝ) - ((t : ℝ) + 1) - ((r : ℝ) + 1)) * h = w - 2 * h := by rw [hw_def]; ring
    rw [h1, h2]; ring
  have hdm_eq : FShift γ T M t (r + 1) - FShift γ T M (t + 1) r =
      (S ^ 3 / M) * (PhiGamma γ (u + h) (w - h) - PhiGamma γ (u - h) (w - h) + 2 ^ 27 * h ^ 2) := by
    unfold FShift; push_cast; rw [← hS_def, ← hh_def]
    have h1 : ((T : ℝ) - (t : ℝ) + ((r : ℝ) + 1)) * h = u + h := by rw [hu_def]; ring
    have h2 : ((T : ℝ) - (t : ℝ) - ((r : ℝ) + 1)) * h = w - h := by rw [hw_def]; ring
    have h3 : ((T : ℝ) - ((t : ℝ) + 1) + (r : ℝ)) * h = u - h := by rw [hu_def]; ring
    have h4 : ((T : ℝ) - ((t : ℝ) + 1) - (r : ℝ)) * h = w - h := by rw [hw_def]; ring
    rw [h1, h2, h3, h4]; ring
  have hw_ge_h : h ≤ w := by
    have hle : t + r + 1 ≤ T := by
      by_contra hbad; push_neg at hbad
      have h1 : (T : ℝ) ≤ (t : ℝ) + (r : ℝ) := by exact_mod_cast (by omega : T ≤ t + r)
      have : w ≤ 0 := by rw [hw_def]; nlinarith only [h1, hh_pos]
      rw [hw_def, hh_def] at this; linarith only [this, hw_pos]
    have h1 : (1 : ℝ) ≤ (T : ℝ) - (t : ℝ) - (r : ℝ) := by
      have : (t : ℝ) + (r : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast hle
      linarith only [this]
    rw [hw_def]; nlinarith only [h1, hh_pos]
  have hw_le_u : w ≤ u := by rw [hu_def, hw_def]; nlinarith only [hr_pos, hh_pos]
  have huh_gt : 10 / 13 < u + h := by rw [hu_def, hh_def]; exact huh_gt_u0
  set ustar : ℝ := max u (10 / 13)
  set astar : ℝ := aOfU ustar
  obtain ⟨d_val, hd_def⟩ : ∃ d_val : ℝ, d_val = u - w := ⟨_, rfl⟩
  have hd_eq : d_val = 2 * (r : ℝ) * h := by rw [hd_def, hu_def, hw_def]; ring
  have hd_pos : 0 < d_val := by rw [hd_eq]; positivity
  have hustar_lo : 10 / 13 ≤ ustar := le_max_right _ _
  have hustar_hi : ustar ≤ lam78 := max_le (by linarith only [hh_pos, huh_le]) (by rw [lam78_eq]; norm_num)
  have hss := aOfU_spec hustar_lo hustar_hi
  have hustar_le_uh : ustar ≤ u + h := max_le (by linarith only [hh_pos]) (le_of_lt huh_gt)
  have hdp_hi : (S ^ 3 / M) * (2 * h * (BParam astar * d_val)) ≤
      FShift γ T M t r - FShift γ T M (t + 1) (r + 1) := by
    rw [hdp_eq]; apply mul_le_mul_of_nonneg_left _ (le_of_lt hS3M_pos)
    have h1 := PhiGamma_dp_ge (γ := γ) hh_pos (by linarith only [hh_pos, huh_le]) hw_ge_h hw_le_u
    have hB_eq : BExt ustar = BParam astar := by
      by_cases heq : ustar = 10 / 13
      · rw [heq, ext_at_u0.2.2.1]; simp only [astar, heq]
        rw [show aOfU (10 / 13) = 0 by rw [← algebraic_40_117_endpoints_and_seams.1]; exact aOfU_uParam le_rfl (by norm_num)]
      · unfold BExt; rw [if_neg (by linarith only [hustar_lo]), if_neg (fun hle => heq (le_antisymm hle hustar_lo))]
    rw [hd_def, ← hB_eq]; have h27 : 0 ≤ 2 ^ 27 * h ^ 2 := by positivity
    linarith only [h1, h27]
  have hdm_hi : (S ^ 3 / M) * (2 * h * (AHigh astar d_val - γ * rCont76 astar)) ≤
      FShift γ T M t (r + 1) - FShift γ T M (t + 1) r := by
    rw [hdm_eq]; apply mul_le_mul_of_nonneg_left _ (le_of_lt hS3M_pos)
    rw [hd_def]; exact PhiGamma_dm_high_ge hγ0 hγ1 hh_pos hh_le huh_gt huh_le hw_ge_h hw_le_u
  have hk_hi : h * ((3 / 2 : ℝ) * (1 + astar)) ≤ vShift T t r - vShift T (t + 1) r := by
    have h1 : h * fDeriv (u + h) ≤ vShift T t r - vShift T (t + 1) r := by
      rw [hu_def, hh_def]; exact hvp.2.2.2.1
    have h2 := fDeriv_mono (by linarith only [hustar_lo]) huh_le hustar_le_uh
    have hfd_eq : fDeriv ustar = (3 / 2 : ℝ) * (1 + astar) := by
      by_cases heq : ustar = 10 / 13
      · simp only [astar, heq, fDeriv, if_pos le_rfl]
        rw [show aOfU (10 / 13) = 0 by rw [← algebraic_40_117_endpoints_and_seams.1]; exact aOfU_uParam le_rfl (by norm_num)]
        norm_num
      · unfold fDeriv; rw [if_neg (fun hle => heq (le_antisymm hle hustar_lo))]
    rw [← hfd_eq]; nlinarith only [h1, h2, hh_pos]
  set xi : ℝ := (rp - rm) / (r : ℝ)
  have hxi1 : |xi| ≤ 1 := by
    simp only [xi]; rw [abs_div, _root_.abs_of_pos hr_pos, div_le_one hr_pos, abs_le]
    constructor <;> linarith only [hr_sum, hrp_nn, hrm_nn]
  have hcase_schur : γ * rCont76 astar = 0 ∨
      (γ * rCont76 astar ≤ R76 astar ∧
        (4 * (19 / 25 : ℝ) * (6 / 25)) * (d_val - (19 / 3 : ℝ) * (1 - uParam astar)) ≤
          d_val * (1 - xi ^ 2)) := by
    by_cases hrc0 : γ = 0 ∨ astar ≤ 23 / 100
    · left; rcases hrc0 with rfl | hale
      · ring
      · unfold rCont76; rw [if_pos hale, mul_zero]
    · push_neg at hrc0
      right
      have hgt23 : 23 / 100 < astar := hrc0.2
      have hustar_gt_u0 : 10 / 13 < ustar := by
        rw [← hss.2.2, ← algebraic_40_117_endpoints_and_seams.1]
        exact (uParam_strictMono_78 le_rfl hss.2.1 (by linarith only [hgt23])).1
      have hu_eq_ustar : u = ustar := by
        by_cases hle : u ≤ 10 / 13
        · exfalso; simp only [ustar, max_eq_right hle] at hustar_gt_u0; linarith only [hustar_gt_u0]
        · exact (max_eq_left (le_of_not_ge hle)).symm
      have hr_le_R : γ * rCont76 astar ≤ R76 astar := by
        have hdom := rCont76_dominance_bounds hss.1 hss.2.1
        have hrc_le : rCont76 astar ≤ R76 astar := by
          unfold rCont76; rw [if_neg (not_le_of_gt hgt23)]
          split_ifs with h14
          · exact (ramp76_le_R76 (le_of_lt hgt23) h14).2.1
          · exact le_rfl
        nlinarith only [hdom.1, hrc_le, hγ0, hγ1]
      have hgood_non0 : t < T / 4000 ∨ (rp ≤ (19 / 25 : ℝ) * (t : ℝ) ∧ rm ≤ (19 / 25 : ℝ) * (t : ℝ)) := by
        rcases hgood with h0 | h1 | h2
        · exact absurd h0 hrc0.1
        · exact Or.inl h1
        · exact Or.inr h2
      have hbias := good_context_xi_bound hT ht hr_pos hrp_nn hrm_nn hr_sum hr_r hgood_non0
      dsimp only at hbias
      rw [show uParam astar = ((T : ℝ) - (t : ℝ) + (r : ℝ)) * (lam78 / ((T : ℝ) + 2)) by rw [hss.2.2, ← hu_eq_ustar, hu_def, hh_def],
          show d_val = 2 * (r : ℝ) * (lam78 / ((T : ℝ) + 2)) by rw [hd_eq, hh_def]]
      exact ⟨hr_le_R, hbias⟩
  have hsc := high_chart_sign_sensitive_schur hss.1 hss.2.1 hd_pos hxi1 hcase_schur
  dsimp only at hsc
  set scale : ℝ := (S ^ 3 / M) * (2 * h)
  have hscale_pos : 0 < scale := by simp only [scale]; positivity
  set q_raw : ℝ := d_val / (4 * ((3 / 2 : ℝ) * (1 + astar)))
  set q_real : ℝ := (r : ℝ) / (M * (vShift T t r - vShift T (t + 1) r))
  have hq_real_le : q_real ≤ scale * q_raw := by
    have h1pa_pos : 0 < 1 + astar := by linarith only [hss.1]
    have h1 : q_real ≤ (r : ℝ) / (M * (h * ((3 / 2 : ℝ) * (1 + astar)))) :=
      div_le_div_of_nonneg_left (le_of_lt hr_pos) (by positivity)
        (mul_le_mul_of_nonneg_left hk_hi (le_of_lt hM_pos))
    have hSh3 : S ^ 3 * h ^ 3 = 1 := by rw [← mul_pow, hSh]; norm_num
    have h2 : (r : ℝ) / (M * (h * ((3 / 2 : ℝ) * (1 + astar)))) = scale * q_raw := by
      simp only [scale, q_raw]; rw [hd_eq]
      have h1pa : 1 + astar ≠ 0 := by linarith only [hss.1]
      have hLHS : (r : ℝ) / (M * (h * ((3 / 2 : ℝ) * (1 + astar)))) = (2 / 3 : ℝ) * (r : ℝ) / (M * h * (1 + astar)) := by
        field_simp [ne_of_gt hM_pos, ne_of_gt hh_pos, h1pa]; ring
      have hRHS : (S ^ 3 / M) * (2 * h) * (2 * (r : ℝ) * h / (4 * ((3 / 2 : ℝ) * (1 + astar)))) =
          (2 / 3 : ℝ) * (r : ℝ) * (S ^ 3 * h ^ 3) / (M * h * (1 + astar)) := by
        field_simp [ne_of_gt hM_pos, ne_of_gt hh_pos, h1pa]; ring
      rw [hLHS, hRHS, hSh3, mul_one]
    linarith only [h1, h2]
  have hq_real_nn : 0 ≤ q_real := div_nonneg (le_of_lt hr_pos) (mul_nonneg (le_of_lt hM_pos) (le_of_lt hdV_pos))
  have h1 : q_real ≤ FShift γ T M t r - FShift γ T M (t + 1) (r + 1) :=
    le_trans hq_real_le (le_trans (mul_le_mul_of_nonneg_left hsc.1 (le_of_lt hscale_pos)) (by simpa only [scale, mul_assoc] using hdp_hi))
  have h2 : q_real ≤ FShift γ T M t (r + 1) - FShift γ T M (t + 1) r :=
    le_trans hq_real_le (le_trans (mul_le_mul_of_nonneg_left hsc.2.1 (le_of_lt hscale_pos)) (by simpa only [scale, mul_assoc] using hdm_hi))
  have h3 : ((rp - rm) / (M * (vShift T t r - vShift T (t + 1) r))) ^ 2 ≤
      (FShift γ T M t r - FShift γ T M (t + 1) (r + 1) - q_real) *
      (FShift γ T M t (r + 1) - FShift γ T M (t + 1) r - q_real) := by
    have hxi_q : (rp - rm) / (M * (vShift T t r - vShift T (t + 1) r)) = xi * q_real := by
      simp only [xi, q_real]; field_simp [ne_of_gt hr_pos, ne_of_gt hM_pos, ne_of_gt hdV_pos]
    rw [hxi_q]
    have hsq_le : (xi * q_real) ^ 2 ≤ (xi * (scale * q_raw)) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_real_nn hq_real_le 2) (sq_nonneg xi)
    have hL_ge : scale * (BParam astar * d_val - q_raw) ≤
        FShift γ T M t r - FShift γ T M (t + 1) (r + 1) - q_real := by
      have hdp' : scale * (BParam astar * d_val) ≤ FShift γ T M t r - FShift γ T M (t + 1) (r + 1) := by
        simpa only [scale, mul_assoc] using hdp_hi
      linarith only [hdp', hq_real_le]
    have hA_ge : scale * ((AHigh astar d_val - γ * rCont76 astar) - q_raw) ≤
        FShift γ T M t (r + 1) - FShift γ T M (t + 1) r - q_real := by
      have hdm' : scale * (AHigh astar d_val - γ * rCont76 astar) ≤ FShift γ T M t (r + 1) - FShift γ T M (t + 1) r := by
        simpa only [scale, mul_assoc] using hdm_hi
      linarith only [hdm', hq_real_le]
    have hsc_scaled : (xi * (scale * q_raw)) ^ 2 ≤
        (scale * (BParam astar * d_val - q_raw)) *
        (scale * ((AHigh astar d_val - γ * rCont76 astar) - q_raw)) := by
      have h1 : (xi * (scale * q_raw)) ^ 2 = scale ^ 2 * (xi * q_raw) ^ 2 := by ring
      have h2 : (scale * (BParam astar * d_val - q_raw)) *
          (scale * ((AHigh astar d_val - γ * rCont76 astar) - q_raw)) =
          scale ^ 2 * ((BParam astar * d_val - q_raw) * ((AHigh astar d_val - γ * rCont76 astar) - q_raw)) := by ring
      rw [h1, h2]; exact mul_le_mul_of_nonneg_left hsc.2.2 (sq_nonneg scale)
    have hLm_nn : 0 ≤ scale * (BParam astar * d_val - q_raw) :=
      mul_nonneg (le_of_lt hscale_pos) (sub_nonneg.mpr hsc.1)
    have hAm_nn : 0 ≤ scale * ((AHigh astar d_val - γ * rCont76 astar) - q_raw) :=
      mul_nonneg (le_of_lt hscale_pos) (sub_nonneg.mpr hsc.2.1)
    have hmul_ge : (scale * (BParam astar * d_val - q_raw)) *
        (scale * ((AHigh astar d_val - γ * rCont76 astar) - q_raw)) ≤
        (FShift γ T M t r - FShift γ T M (t + 1) (r + 1) - q_real) *
        (FShift γ T M t (r + 1) - FShift γ T M (t + 1) r - q_real) :=
      mul_le_mul hL_ge hA_ge hAm_nn (le_trans hLm_nn hL_ge)
    exact le_trans hsq_le (le_trans hsc_scaled hmul_ge)
  exact ⟨h1, h2, h3⟩

/-- **Core Local Sign-Sensitive 1-Query Step (`FShift γ - Cshift`, `γ = 0` or `γ = 1`):**
    Works uniformly on EVERY clean context (`A.card = r`) for BOTH All-`T` (`γ = 0`, any bias!),
    Deep Regime 2 (`γ = 1`, good context), AND ChatGPT's frozen-subtraction bad-context reference
    (`γ = 0, Cshift = Cfr`)! -/
private lemma FShift_one_query_good_shifted {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {γ Cshift : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (T t r : Nat) (hT : 1000000 ≤ T) (ht : t < T) (hr : r ≤ t)
    (A : Finset Y) (hA_eq : A.card = r) (h2r_lt : 2 * r < Fintype.card Y)
    (χ_c : Y → ℝ) (hχ_sq : ∀ y, χ_c y ^ 2 = 1)
    (hχ_bal : (∀ y, χ_c y = 1) ∨ ∑ y : Y, χ_c y = 0)
    (hF'_nn : 0 ≤ FShift γ T (Fintype.card Y : ℝ) (t + 1) (r + 1) - Cshift)
    (hF_le1 : FShift γ T (Fintype.card Y : ℝ) t (r + 1) - Cshift ≤ 1)
    (hgood : γ = 0 ∨ t < T / 4000 ∨
      letI : DecidablePred (fun y => χ_c y = 1) := Classical.decPred _
      (((A.filter (fun y => χ_c y = 1)).card : ℝ) ≤ (19 / 25 : ℝ) * (t : ℝ) ∧
       ((A.filter (fun y => χ_c y ≠ 1)).card : ℝ) ≤ (19 / 25 : ℝ) * (t : ℝ)))
    (u_vec : Y → ℝ) :
    let M : ℝ := (Fintype.card Y : ℝ)
    singleSlotPotReal
      (fun y => if y ∈ A then 1 / (1 - vShift T (t + 1) r) else FShift γ T M (t + 1) (r + 1) - Cshift)
      (FShift γ T M (t + 1) r - Cshift) (fun y => χ_c y * u_vec y) ≤
    singleSlotPotReal
      (fun y => if y ∈ A then 1 / (1 - vShift T t r) else FShift γ T M t (r + 1) - Cshift)
      (FShift γ T M t r - Cshift) u_vec := by
  classical
  dsimp only at hgood ⊢
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hT1 : 1 ≤ T := by omega
  have hvp := vShift_props hT1 ht hr
  have hfp := FShift_basic_props hγ0 hγ1 hT1 ht hr hM_pos
  have hg'_ge1 : 1 ≤ 1 / (1 - vShift T (t + 1) r) := by
    rw [one_le_div (by linarith only [hvp.2.1, hvp.2.2.1])]; linarith only [hvp.1]
  have hf_le_g' : FShift γ T M t (r + 1) - Cshift ≤ 1 / (1 - vShift T (t + 1) r) := le_trans hF_le1 hg'_ge1
  have hf_mono : FShift γ T M (t + 1) (r + 1) - Cshift ≤ FShift γ T M t (r + 1) - Cshift := by
    linarith only [hfp.2.1]
  have hb_mono : FShift γ T M (t + 1) r - Cshift ≤ FShift γ T M t r - Cshift := by
    linarith only [hfp.2.2.1]
  have hg_mono : 1 / (1 - vShift T (t + 1) r) ≤ 1 / (1 - vShift T t r) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by linarith only [hvp.2.2.1]) (by linarith only [hvp.2.1])
  rcases hχ_bal with htriv | hbal
  · have hcu : (fun y => χ_c y * u_vec y) = (fun y => 1 * u_vec y) := by funext y; rw [htriv y]
    rw [hcu]
    exact singleSlotPotReal_c0_fixed A
      (FShift γ T M t r - Cshift) (FShift γ T M t (r + 1) - Cshift) (1 / (1 - vShift T t r))
      (FShift γ T M (t + 1) r - Cshift) (FShift γ T M (t + 1) (r + 1) - Cshift) (1 / (1 - vShift T (t + 1) r))
      hb_mono hf_mono hg_mono u_vec
  · have h2A_lt : 2 * A.card < Fintype.card Y := by omega
    set rp : ℝ := ((A.filter (fun y => χ_c y = 1)).card : ℝ)
    set rm : ℝ := ((A.filter (fun y => χ_c y ≠ 1)).card : ℝ)
    have hschur3 :
        (A.card : ℝ) / (M * (vShift T t r - vShift T (t + 1) r)) ≤
          FShift γ T M t r - FShift γ T M (t + 1) (r + 1) ∧
        (A.card : ℝ) / (M * (vShift T t r - vShift T (t + 1) r)) ≤
          FShift γ T M t (r + 1) - FShift γ T M (t + 1) r ∧
        ((rp - rm) / (M * (vShift T t r - vShift T (t + 1) r))) ^ 2 ≤
          (FShift γ T M t r - FShift γ T M (t + 1) (r + 1) -
            (A.card : ℝ) / (M * (vShift T t r - vShift T (t + 1) r))) *
          (FShift γ T M t (r + 1) - FShift γ T M (t + 1) r -
            (A.card : ℝ) / (M * (vShift T t r - vShift T (t + 1) r))) := by
      by_cases hA0 : A.card = 0
      · have hdp_nn : 0 ≤ FShift γ T M t r - FShift γ T M (t + 1) (r + 1) := by
          have hr0 : r = 0 := by omega
          subst hr0
          obtain ⟨S, hS_def⟩ : ∃ S : ℝ, S = ((T : ℝ) + 2) / lam78 := ⟨_, rfl⟩
          obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = lam78 / ((T : ℝ) + 2) := ⟨_, rfl⟩
          have hlam_pos : 0 < lam78 := by rw [lam78_eq]; norm_num
          have hT_r : (1000000 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
          have ht_r : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
          have hh_pos : 0 < h := by rw [hh_def]; positivity
          have hu_nn : 0 ≤ ((T : ℝ) - (t : ℝ)) * h := by nlinarith only [ht_r, hh_pos]
          have hu_le : ((T : ℝ) - (t : ℝ)) * h ≤ lam78 := by
            have h1 : (T : ℝ) - (t : ℝ) ≤ (T : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) t]
            calc ((T : ℝ) - (t : ℝ)) * h ≤ ((T : ℝ) + 2) * h := mul_le_mul_of_nonneg_right h1 (le_of_lt hh_pos)
              _ = lam78 := by rw [hh_def]; field_simp [show (T : ℝ) + 2 ≠ 0 by linarith only [hT_r]]
          have hm := PhiGamma_mono_w (γ := γ) (u := ((T : ℝ) - (t : ℝ)) * h)
            (w₁ := ((T : ℝ) - (t : ℝ)) * h - 2 * h) (w₂ := ((T : ℝ) - (t : ℝ)) * h)
            hu_nn hu_le (by linarith only [hh_pos]) le_rfl
          have hrew : FShift γ T M t 0 - FShift γ T M (t + 1) 1 =
              (S ^ 3 / M) * (PhiGamma γ (((T : ℝ) - (t : ℝ)) * h) (((T : ℝ) - (t : ℝ)) * h) -
                PhiGamma γ (((T : ℝ) - (t : ℝ)) * h) (((T : ℝ) - (t : ℝ)) * h - 2 * h) + 2 ^ 27 * h ^ 2) := by
            unfold FShift; push_cast; rw [← hS_def, ← hh_def]
            have h1 : ((T : ℝ) - (t : ℝ) + 0) * h = ((T : ℝ) - (t : ℝ)) * h := by ring
            have h2 : ((T : ℝ) - (t : ℝ) - 0) * h = ((T : ℝ) - (t : ℝ)) * h := by ring
            have h3 : ((T : ℝ) - ((t : ℝ) + 1) + 1) * h = ((T : ℝ) - (t : ℝ)) * h := by ring
            have h4 : ((T : ℝ) - ((t : ℝ) + 1) - 1) * h = ((T : ℝ) - (t : ℝ)) * h - 2 * h := by ring
            rw [h1, h2, h3, h4]; ring
          rw [hrew]; apply mul_nonneg (by rw [hS_def]; positivity)
          have h27 : 0 ≤ 2 ^ 27 * h ^ 2 := by positivity
          linarith only [hm, h27]
        have hdm_nn : 0 ≤ FShift γ T M t (r + 1) - FShift γ T M (t + 1) r := by
          have hr0 : r = 0 := by omega
          subst hr0
          obtain ⟨S, hS_def⟩ : ∃ S : ℝ, S = ((T : ℝ) + 2) / lam78 := ⟨_, rfl⟩
          obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = lam78 / ((T : ℝ) + 2) := ⟨_, rfl⟩
          have hlam_pos : 0 < lam78 := by rw [lam78_eq]; norm_num
          have hT_r : (1000000 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
          have ht_r : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
          have hh_pos : 0 < h := by rw [hh_def]; positivity
          have humh_nn : 0 ≤ ((T : ℝ) - (t : ℝ)) * h - h := by nlinarith only [ht_r, hh_pos]
          have huph_le : ((T : ℝ) - (t : ℝ)) * h + h ≤ lam78 := by
            have h1 : (T : ℝ) - (t : ℝ) + 1 ≤ (T : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) t]
            calc ((T : ℝ) - (t : ℝ)) * h + h = ((T : ℝ) - (t : ℝ) + 1) * h := by ring
              _ ≤ ((T : ℝ) + 2) * h := mul_le_mul_of_nonneg_right h1 (le_of_lt hh_pos)
              _ = lam78 := by rw [hh_def]; field_simp [show (T : ℝ) + 2 ≠ 0 by linarith only [hT_r]]
          have hm := PhiGamma_mono_u (γ := γ) (w' := ((T : ℝ) - (t : ℝ)) * h - h)
            (u₁ := ((T : ℝ) - (t : ℝ)) * h - h) (u₂ := ((T : ℝ) - (t : ℝ)) * h + h)
            hγ0 hγ1 humh_nn huph_le (by linarith only [hh_pos]) le_rfl
          have hrew : FShift γ T M t 1 - FShift γ T M (t + 1) 0 =
              (S ^ 3 / M) * (PhiGamma γ (((T : ℝ) - (t : ℝ)) * h + h) (((T : ℝ) - (t : ℝ)) * h - h) -
                PhiGamma γ (((T : ℝ) - (t : ℝ)) * h - h) (((T : ℝ) - (t : ℝ)) * h - h) + 2 ^ 27 * h ^ 2) := by
            unfold FShift; push_cast; rw [← hS_def, ← hh_def]
            have h1 : ((T : ℝ) - (t : ℝ) + 1) * h = ((T : ℝ) - (t : ℝ)) * h + h := by ring
            have h2 : ((T : ℝ) - (t : ℝ) - 1) * h = ((T : ℝ) - (t : ℝ)) * h - h := by ring
            have h3 : ((T : ℝ) - ((t : ℝ) + 1) + 0) * h = ((T : ℝ) - (t : ℝ)) * h - h := by ring
            have h4 : ((T : ℝ) - ((t : ℝ) + 1) - 0) * h = ((T : ℝ) - (t : ℝ)) * h - h := by ring
            rw [h1, h2, h3, h4]; ring
          rw [hrew]; apply mul_nonneg (by rw [hS_def]; positivity)
          have h27 : 0 ≤ 2 ^ 27 * h ^ 2 := by positivity
          linarith only [hm, h27]
        have hfp0 : (A.filter (fun y => χ_c y = 1)).card = 0 := by
          have := Finset.card_filter_le A (fun y => χ_c y = 1); omega
        have hfm0 : (A.filter (fun y => χ_c y ≠ 1)).card = 0 := by
          have := Finset.card_filter_le A (fun y => χ_c y ≠ 1); omega
        simp only [rp, rm, hA0, hfp0, hfm0, Nat.cast_zero, zero_div, sub_zero, zero_pow (by norm_num : 2 ≠ 0)]
        exact ⟨hdp_nn, hdm_nn, mul_nonneg hdp_nn hdm_nn⟩
      · have hr1 : 1 ≤ r := by omega
        have hA_r_eq : (A.card : ℝ) = (r : ℝ) := by exact_mod_cast hA_eq
        have hr_sum_r : rp + rm = (r : ℝ) := by
          have hc := Finset.filter_card_add_filter_neg_card_eq_card (s := A) (fun y => χ_c y = 1)
          simp only [rp, rm]; rw [← hA_r_eq]; exact_mod_cast hc
        rw [hA_r_eq]
        by_cases hw_le0 : ((T : ℝ) - (t : ℝ) - (r : ℝ)) * (lam78 / ((T : ℝ) + 2)) ≤ 0
        · exact schur3_region1_W_le_zero hγ0 hγ1 hM_pos hT ht hr1 hr (Nat.cast_nonneg _) (Nat.cast_nonneg _) hr_sum_r hw_le0
        · push_neg at hw_le0
          by_cases huh_le_u0 : ((T : ℝ) - (t : ℝ) + (r : ℝ)) * (lam78 / ((T : ℝ) + 2)) + lam78 / ((T : ℝ) + 2) ≤ 10 / 13
          · exact schur3_region2_low_chart hγ0 hγ1 hM_pos hT ht hr1 hr (Nat.cast_nonneg _) (Nat.cast_nonneg _) hr_sum_r hw_le0 huh_le_u0
          · push_neg at huh_le_u0
            exact schur3_region3_high_chart hγ0 hγ1 hM_pos hT ht hr1 hr (Nat.cast_nonneg _) (Nat.cast_nonneg _) hr_sum_r hw_le0 huh_le_u0 hgood
    have hsh1 : (FShift γ T M t r - Cshift) - (FShift γ T M (t + 1) (r + 1) - Cshift) =
        FShift γ T M t r - FShift γ T M (t + 1) (r + 1) := by ring
    have hsh2 : (FShift γ T M t (r + 1) - Cshift) - (FShift γ T M (t + 1) r - Cshift) =
        FShift γ T M t (r + 1) - FShift γ T M (t + 1) r := by ring
    exact physical_one_query_fixed_of_sign_sensitive_schur A χ_c hχ_sq hbal h2A_lt
      hF'_nn hf_mono hvp.1 hvp.2.1 hvp.2.2.1 hf_le_g'
      (by rw [hsh1]; exact hschur3.1) (by rw [hsh2]; exact hschur3.2.1)
      (by dsimp only; rw [hsh1, hsh2]; exact hschur3.2.2) u_vec

/-- Unshifted specialization (`Cshift = 0`) of `FShift_one_query_good_shifted`. -/
private lemma FShift_one_query_good {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (T t r : Nat) (hT : 1000000 ≤ T) (ht : t < T) (hr : r ≤ t)
    (A : Finset Y) (hA_eq : A.card = r) (h2r_lt : 2 * r < Fintype.card Y)
    (χ_c : Y → ℝ) (hχ_sq : ∀ y, χ_c y ^ 2 = 1)
    (hχ_bal : (∀ y, χ_c y = 1) ∨ ∑ y : Y, χ_c y = 0)
    (hF_le1 : FShift γ T (Fintype.card Y : ℝ) t (r + 1) ≤ 1)
    (hgood : γ = 0 ∨ t < T / 4000 ∨
      letI : DecidablePred (fun y => χ_c y = 1) := Classical.decPred _
      (((A.filter (fun y => χ_c y = 1)).card : ℝ) ≤ (19 / 25 : ℝ) * (t : ℝ) ∧
       ((A.filter (fun y => χ_c y ≠ 1)).card : ℝ) ≤ (19 / 25 : ℝ) * (t : ℝ)))
    (u_vec : Y → ℝ) :
    let M : ℝ := (Fintype.card Y : ℝ)
    singleSlotPotReal
      (fun y => if y ∈ A then 1 / (1 - vShift T (t + 1) r) else FShift γ T M (t + 1) (r + 1))
      (FShift γ T M (t + 1) r) (fun y => χ_c y * u_vec y) ≤
    singleSlotPotReal
      (fun y => if y ∈ A then 1 / (1 - vShift T t r) else FShift γ T M t (r + 1))
      (FShift γ T M t r) u_vec := by
  have hM_pos : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hfp := FShift_basic_props hγ0 hγ1 (by omega : 1 ≤ T) ht hr hM_pos
  have hres := FShift_one_query_good_shifted (Cshift := 0) hγ0 hγ1 T t r hT ht hr A hA_eq h2r_lt
    χ_c hχ_sq hχ_bal (by linarith only [hfp.1]) (by linarith only [hF_le1]) hgood u_vec
  simpa only [sub_zero] using hres

/-- **Bad-Context Freeze-Subtraction 1-Query Lemma (ChatGPT):**
    On ANY bad clean context (`γ = 1`), freezing the subtraction at `C_fr = (S^3 / M) * JExt (u - h)`
    recovers the unperturbed `γ = 0` drops with at most `(2 * S^2 / M) * ∑ y, u_vec y ^ 2` defect! -/
private lemma FShift_one_query_bad {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (T t r : Nat) (hT : 1000000 ≤ T) (ht : t < T) (hr : r ≤ t)
    (A : Finset Y) (hA_eq : A.card = r) (h2r_lt : 2 * r < Fintype.card Y)
    (χ_c : Y → ℝ) (hχ_sq : ∀ y, χ_c y ^ 2 = 1)
    (hχ_bal : (∀ y, χ_c y = 1) ∨ ∑ y : Y, χ_c y = 0)
    (hF1_margin : FShift 1 T (Fintype.card Y : ℝ) t (r + 1) +
        2 * (((T : ℝ) + 2) / lam78) ^ 2 / (Fintype.card Y : ℝ) ≤ 1)
    (u_vec : Y → ℝ) :
    let M : ℝ := (Fintype.card Y : ℝ)
    let S : ℝ := ((T : ℝ) + 2) / lam78
    singleSlotPotReal
      (fun y => if y ∈ A then 1 / (1 - vShift T (t + 1) r) else FShift 1 T M (t + 1) (r + 1))
      (FShift 1 T M (t + 1) r) (fun y => χ_c y * u_vec y) ≤
    singleSlotPotReal
      (fun y => if y ∈ A then 1 / (1 - vShift T t r) else FShift 1 T M t (r + 1))
      (FShift 1 T M t r) u_vec + (2 * S ^ 2 / M) * ∑ y : Y, u_vec y ^ 2 := by
  classical
  dsimp only
  set M : ℝ := (Fintype.card Y : ℝ)
  set S : ℝ := ((T : ℝ) + 2) / lam78
  set h : ℝ := lam78 / ((T : ℝ) + 2)
  set u : ℝ := ((T : ℝ) - (t : ℝ) + (r : ℝ)) * h
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hlam_pos : 0 < lam78 := by rw [lam78_eq]; norm_num
  have hT_r : (1000000 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have ht_r : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have hr_r : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hh_pos : 0 < h := by simp only [h]; positivity
  have hSh : S * h = 1 := by simp only [S, h]; field_simp [ne_of_gt hlam_pos, show (T : ℝ) + 2 ≠ 0 by linarith only [hT_r]]
  have hS3M_nn : 0 ≤ S ^ 3 / M := by simp only [S]; positivity
  have humh_nn : 0 ≤ u - h := by simp only [u]; nlinarith only [ht_r, hr_nn, hh_pos]
  have huh_le : u + h ≤ lam78 := by
    have h1 : (T : ℝ) - (t : ℝ) + (r : ℝ) + 1 ≤ (T : ℝ) + 2 := by linarith only [hr_r]
    have h2 : u + h = ((T : ℝ) - (t : ℝ) + (r : ℝ) + 1) * h := by simp only [u]; ring
    rw [h2]; calc ((T : ℝ) - (t : ℝ) + (r : ℝ) + 1) * h ≤ ((T : ℝ) + 2) * h := mul_le_mul_of_nonneg_right h1 (le_of_lt hh_pos)
      _ = lam78 := by simp only [h]; field_simp [show (T : ℝ) + 2 ≠ 0 by linarith only [hT_r]]
  -- Frozen subtraction `C_fr := (S^3 / M) * JExt (u - h)`!
  set Cfr : ℝ := (S ^ 3 / M) * JExt (u - h)
  set b_fr : ℝ := FShift 0 T M t r - Cfr
  set f_fr : ℝ := FShift 0 T M t (r + 1) - Cfr
  set b'_fr : ℝ := FShift 0 T M (t + 1) r - Cfr
  set f'_fr : ℝ := FShift 0 T M (t + 1) (r + 1) - Cfr
  -- Exact relations `FShift 0 - FShift 1 = (S^3 / M) * JExt`:
  have hrel_tr : FShift 0 T M t r - FShift 1 T M t r = (S ^ 3 / M) * JExt u := by
    unfold FShift PhiGamma; simp only [S, h, u]; split_ifs <;> ring
  have hrel_tr1 : FShift 0 T M t (r + 1) - FShift 1 T M t (r + 1) = (S ^ 3 / M) * JExt (u + h) := by
    unfold FShift PhiGamma; push_cast; simp only [S, h, u]
    have hu1 : ((T : ℝ) - (t : ℝ) + ((r : ℝ) + 1)) * h = u + h := by simp only [u]; ring
    rw [hu1]; split_ifs <;> ring
  have hrel_t1r : FShift 0 T M (t + 1) r - FShift 1 T M (t + 1) r = Cfr := by
    unfold FShift PhiGamma; push_cast; simp only [Cfr, S, h, u]
    have hu1 : ((T : ℝ) - ((t : ℝ) + 1) + (r : ℝ)) * h = u - h := by simp only [u]; ring
    rw [hu1]; split_ifs <;> ring
  have hrel_t1r1 : FShift 0 T M (t + 1) (r + 1) - FShift 1 T M (t + 1) (r + 1) = (S ^ 3 / M) * JExt u := by
    unfold FShift PhiGamma; push_cast; simp only [S, h, u]
    have hu1 : ((T : ℝ) - ((t : ℝ) + 1) + ((r : ℝ) + 1)) * h = u := by simp only [u]; ring
    rw [hu1]; split_ifs <;> ring
  have hJ_u := JExt_diff_bounds (u₁ := u - h) (u₂ := u) humh_nn (by linarith only [huh_le, hh_pos]) (by linarith only [hh_pos])
  have hJ_uh := JExt_diff_bounds (u₁ := u - h) (u₂ := u + h) humh_nn huh_le (by linarith only [hh_pos])
  have hS3h_eq : (S ^ 3 / M) * (2 * h) = 2 * S ^ 2 / M := by
    have : S ^ 3 * h = S ^ 2 := by
      calc S ^ 3 * h = S ^ 2 * (S * h) := by ring
        _ = S ^ 2 * 1 := by rw [hSh]
        _ = S ^ 2 := mul_one _
    field_simp [ne_of_gt hM_pos]; linear_combination 2 * this
  have hS3h_1 : (S ^ 3 / M) * h = S ^ 2 / M := by
    have h2 : (S ^ 3 / M) * (2 * h) = 2 * ((S ^ 3 / M) * h) := by ring
    have h2r : 2 * S ^ 2 / M = 2 * (S ^ 2 / M) := by ring
    linarith only [hS3h_eq, h2, h2r]
  -- Bounds comparing frozen weights `(b_fr, f_fr, b'_fr, f'_fr)` with `FShift 1`:
  have hb'_eq : FShift 1 T M (t + 1) r = b'_fr := by simp only [b'_fr]; linarith only [hrel_t1r]
  have hf'_le : FShift 1 T M (t + 1) (r + 1) ≤ f'_fr := by
    simp only [f'_fr, Cfr]; nlinarith only [hrel_t1r1, hJ_u.1, hS3M_nn]
  have hS2M_nn : 0 ≤ S ^ 2 / M := by simp only [S]; positivity
  have hb_diff : b_fr - FShift 1 T M t r ≤ 2 * S ^ 2 / M := by
    have h1 : b_fr - FShift 1 T M t r = (S ^ 3 / M) * (JExt u - JExt (u - h)) := by
      simp only [b_fr, Cfr]; rw [mul_sub]; linarith only [hrel_tr]
    have h2 : (S ^ 3 / M) * (JExt u - JExt (u - h)) ≤ (S ^ 3 / M) * ((1 / 12 : ℝ) * h) :=
      mul_le_mul_of_nonneg_left (by linarith only [hJ_u.2]) hS3M_nn
    calc b_fr - FShift 1 T M t r = (S ^ 3 / M) * (JExt u - JExt (u - h)) := h1
      _ ≤ (S ^ 3 / M) * ((1 / 12 : ℝ) * h) := h2
      _ = (1 / 12 : ℝ) * ((S ^ 3 / M) * h) := by ring
      _ = (1 / 12 : ℝ) * (S ^ 2 / M) := by rw [hS3h_1]
      _ ≤ 2 * (S ^ 2 / M) := by linarith only [hS2M_nn]
      _ = 2 * S ^ 2 / M := by ring
  have hf_diff : f_fr - FShift 1 T M t (r + 1) ≤ 2 * S ^ 2 / M := by
    have h1 : f_fr - FShift 1 T M t (r + 1) = (S ^ 3 / M) * (JExt (u + h) - JExt (u - h)) := by
      simp only [f_fr, Cfr]; rw [mul_sub]; linarith only [hrel_tr1]
    have h2 : (S ^ 3 / M) * (JExt (u + h) - JExt (u - h)) ≤ (S ^ 3 / M) * ((1 / 12 : ℝ) * (2 * h)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hJ_uh.2]) hS3M_nn
    have h2S2M_nn : 0 ≤ 2 * S ^ 2 / M := by simp only [S]; positivity
    calc f_fr - FShift 1 T M t (r + 1) = (S ^ 3 / M) * (JExt (u + h) - JExt (u - h)) := h1
      _ ≤ (S ^ 3 / M) * ((1 / 12 : ℝ) * (2 * h)) := h2
      _ = (1 / 12 : ℝ) * ((S ^ 3 / M) * (2 * h)) := by ring
      _ = (1 / 12 : ℝ) * (2 * S ^ 2 / M) := by rw [hS3h_eq]
      _ ≤ 2 * S ^ 2 / M := by linarith only [h2S2M_nn]
  have hmargin' : FShift 1 T M t (r + 1) + 2 * S ^ 2 / M ≤ 1 := hF1_margin
  have hf_fr_le1 : f_fr ≤ 1 := by
    calc f_fr = (f_fr - FShift 1 T M t (r + 1)) + FShift 1 T M t (r + 1) := by ring
      _ ≤ 2 * S ^ 2 / M + FShift 1 T M t (r + 1) := add_le_add_right hf_diff _
      _ = FShift 1 T M t (r + 1) + 2 * S ^ 2 / M := add_comm _ _
      _ ≤ 1 := hmargin'
  -- Step 1: Output side comparison (`FShift 1 ≤ frozen`)!
  have hstep1 :
      singleSlotPotReal (fun y => if y ∈ A then 1 / (1 - vShift T (t + 1) r) else FShift 1 T M (t + 1) (r + 1))
        (FShift 1 T M (t + 1) r) (fun y => χ_c y * u_vec y) ≤
      singleSlotPotReal (fun y => if y ∈ A then 1 / (1 - vShift T (t + 1) r) else f'_fr)
        b'_fr (fun y => χ_c y * u_vec y) := by
    unfold singleSlotPotReal; dsimp only; rw [hb'_eq]
    apply add_le_add_right
    apply Finset.sum_le_sum; intro y _
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right hf'_le (sq_nonneg _)
  -- Step 2: Frozen weights contract unconditionally (identical drops to `γ = 0`, `0 ≤ f'_fr ≤ f_fr ≤ 1 ≤ g'`)!
  have hstep2 :
      singleSlotPotReal (fun y => if y ∈ A then 1 / (1 - vShift T (t + 1) r) else f'_fr)
        b'_fr (fun y => χ_c y * u_vec y) ≤
      singleSlotPotReal (fun y => if y ∈ A then 1 / (1 - vShift T t r) else f_fr)
        b_fr u_vec := by
    have hfp1 := FShift_basic_props (γ := 1) (by norm_num) le_rfl (by omega : 1 ≤ T) ht hr hM_pos
    have hf'_fr_nn : 0 ≤ FShift 0 T M (t + 1) (r + 1) - Cfr := le_trans hfp1.1 hf'_le
    exact FShift_one_query_good_shifted (γ := 0) (Cshift := Cfr) le_rfl (by norm_num)
      T t r hT ht hr A hA_eq h2r_lt χ_c hχ_sq hχ_bal hf'_fr_nn hf_fr_le1 (Or.inl rfl) u_vec
  -- Step 3: Input side comparison (`frozen ≤ FShift 1 + (2 * S^2 / M) * ∑ u_vec^2`)!
  have hstep3 :
      singleSlotPotReal (fun y => if y ∈ A then 1 / (1 - vShift T t r) else f_fr) b_fr u_vec ≤
      singleSlotPotReal (fun y => if y ∈ A then 1 / (1 - vShift T t r) else FShift 1 T M t (r + 1))
        (FShift 1 T M t r) u_vec + (2 * S ^ 2 / M) * ∑ y : Y, u_vec y ^ 2 := by
    rw [← singleSlotPotReal_ones u_vec]
    unfold singleSlotPotReal; dsimp only
    set avg : ℝ := 1 / (Fintype.card Y : ℝ) * ∑ i : Y, u_vec i
    rw [mul_add]
    have hsum_le : ∑ y : Y, (if y ∈ A then 1 / (1 - vShift T t r) else f_fr) * (u_vec y - avg) ^ 2 ≤
        (∑ y : Y, (if y ∈ A then 1 / (1 - vShift T t r) else FShift 1 T M t (r + 1)) * (u_vec y - avg) ^ 2) +
        (2 * S ^ 2 / M) * ∑ y : Y, 1 * (u_vec y - avg) ^ 2 := by
      rw [Finset.mul_sum (a := 2 * S ^ 2 / M), ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro y _
      split_ifs
      · have : 0 ≤ (2 * S ^ 2 / M) * (1 * (u_vec y - avg) ^ 2) := by simp only [S]; positivity
        linarith only [this]
      · have hsq : 0 ≤ (u_vec y - avg) ^ 2 := sq_nonneg _
        nlinarith only [hf_diff, hsq]
    have hb_le : b_fr * ((Fintype.card Y : ℝ) * avg ^ 2) ≤
        FShift 1 T M t r * ((Fintype.card Y : ℝ) * avg ^ 2) +
        (2 * S ^ 2 / M) * (1 * ((Fintype.card Y : ℝ) * avg ^ 2)) := by
      have hnn : 0 ≤ (Fintype.card Y : ℝ) * avg ^ 2 := mul_nonneg (le_of_lt hM_pos) (sq_nonneg _)
      nlinarith only [hb_diff, hnn]
    linarith only [hsum_le, hb_le]
  exact le_trans hstep1 (le_trans hstep2 hstep3)

/-- On any non-collision context `¬ has2Coll (patchOpt x none d)`, all filled slots of `d` hold
    distinct values, so `(ctxValues d).card = ctxSize d` with EXACT equality! -/
private lemma ctxValues_card_eq_ctxSize_of_not_has2Coll {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]
    (x : X) (d : CompCtx X Y x) (hno : ¬ has2Coll (patchOpt x none d)) :
    (ctxValues d).card = ctxSize d := by
  classical
  unfold ctxValues ctxSize
  symm
  refine Finset.card_bij
    (fun (k : {z : X // z ≠ x}) (hk : k ∈ Finset.univ.filter (fun z => (d z).isSome)) =>
      (d k).get (by simpa using hk))
    ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨k, (Option.some_get _).symm⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    by_contra hne
    have hne_val : k₁.1 ≠ k₂.1 := fun hv => hne (Subtype.ext hv)
    set y₀ := (d k₁).get (by simpa using hk₁)
    have h1 : d k₁ = some y₀ := (Option.some_get _).symm
    have h2 : d k₂ = some y₀ := by rw [heq]; exact (Option.some_get _).symm
    exact hno ⟨k₁.1, k₂.1, hne_val, y₀, by simp [patchOpt, k₁.2, h1], by simp [patchOpt, k₂.2, h2]⟩
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨k, hk⟩
    refine ⟨k, by simp [hk], ?_⟩
    simp [hk]

/-- Exact 4-inequality monotonicity of `vShift` on collision contexts (`1 ≤ r ≤ t < T`). -/
private lemma vShift_coll_four_ineq {T t r : Nat} (hT : 1 ≤ T) (ht : t < T) (hr1 : 1 ≤ r) (hr : r ≤ t) :
    vShift T (t + 1) r ≤ vShift T t r ∧
    vShift T (t + 1) (r - 1) ≤ vShift T t (r - 1) ∧
    vShift T (t + 1) (r - 1) ≤ vShift T t r ∧
    vShift T (t + 1) r ≤ vShift T t (r - 1) ∧
    0 ≤ vShift T (t + 1) r ∧ 0 ≤ vShift T (t + 1) (r - 1) ∧
    vShift T t r < 1 ∧ vShift T t (r - 1) < 1 := by
  have hvp1 := vShift_props hT ht hr
  have hvp0 := vShift_props hT ht (by omega : r - 1 ≤ t)
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = lam78 / ((T : ℝ) + 2) := ⟨_, rfl⟩
  have hh_pos : 0 < h := by rw [hh_def, lam78_eq]; positivity
  have hT_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have ht_r : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have hr_r : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr
  have hr1_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hrm1_cast : ((r - 1 : Nat) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
  have hu2_le : ((T : ℝ) - (t : ℝ) + (r : ℝ)) * h + 2 * h ≤ lam78 := by
    have h1 : (T : ℝ) - (t : ℝ) + (r : ℝ) + 2 ≤ (T : ℝ) + 2 := by linarith only [hr_r]
    have h2 : ((T : ℝ) - (t : ℝ) + (r : ℝ)) * h + 2 * h = ((T : ℝ) - (t : ℝ) + (r : ℝ) + 2) * h := by ring
    rw [h2]; calc ((T : ℝ) - (t : ℝ) + (r : ℝ) + 2) * h ≤ ((T : ℝ) + 2) * h := mul_le_mul_of_nonneg_right h1 (le_of_lt hh_pos)
      _ = lam78 := by rw [hh_def]; field_simp [show (T : ℝ) + 2 ≠ 0 by linarith only [hT_r]]
  refine ⟨le_of_lt hvp1.2.1, le_of_lt hvp0.2.1, ?_, ?_, hvp1.1, hvp0.1, hvp1.2.2.1, hvp0.2.2.1⟩
  · -- `vShift T (t+1) (r-1) ≤ vShift T t r`: same `w`, smaller `u`!
    unfold vShift; push_cast; rw [hrm1_cast, ← hh_def]
    have hw_eq : -(((T : ℝ) - ((t : ℝ) + 1) - ((r : ℝ) - 1)) * h) = -(((T : ℝ) - (t : ℝ) - (r : ℝ)) * h) := by ring
    rw [hw_eq]
    have hf := fExt_mono
      (u₁ := ((T : ℝ) - ((t : ℝ) + 1) + ((r : ℝ) - 1)) * h + 2 * h)
      (u₂ := ((T : ℝ) - (t : ℝ) + (r : ℝ)) * h + 2 * h)
      (by nlinarith only [ht_r, hr1_r, hh_pos]) hu2_le (by nlinarith only [hh_pos])
    linarith only [hf]
  · -- `vShift T (t+1) r ≤ vShift T t (r-1)`: same `u`, smaller `w` (so larger `(-w)_+`)!
    unfold vShift; push_cast; rw [hrm1_cast, ← hh_def]
    have hu_eq : ((T : ℝ) - ((t : ℝ) + 1) + (r : ℝ)) * h + 2 * h =
        ((T : ℝ) - (t : ℝ) + ((r : ℝ) - 1)) * h + 2 * h := by ring
    rw [hu_eq]
    have hw_le : max (-(((T : ℝ) - (t : ℝ) - ((r : ℝ) - 1)) * h)) 0 ≤
        max (-(((T : ℝ) - ((t : ℝ) + 1) - (r : ℝ)) * h)) 0 :=
      max_le_max_right 0 (by nlinarith only [hh_pos])
    have hw_hi : max (-(((T : ℝ) - ((t : ℝ) + 1) - (r : ℝ)) * h)) 0 + 2 * h ≤ lam78 := by
      have h1 : max (-(((T : ℝ) - ((t : ℝ) + 1) - (r : ℝ)) * h)) 0 ≤ ((T : ℝ) - (t : ℝ) + (r : ℝ) - 1) * h := by
        apply max_le
        · nlinarith only [ht_r, hh_pos]
        · nlinarith only [ht_r, hr1_r, hh_pos]
      nlinarith only [h1, hu2_le, hh_pos]
    have hf := fExt_mono
      (u₁ := max (-(((T : ℝ) - (t : ℝ) - ((r : ℝ) - 1)) * h)) 0 + 2 * h)
      (u₂ := max (-(((T : ℝ) - ((t : ℝ) + 1) - (r : ℝ)) * h)) 0 + 2 * h)
      (by positivity) hw_hi (by linarith only [hw_le])
    linarith only [hf]

/-- Universal 3-line contraction for ANY constant-`y` single-slot potential (`b', f' ≤ min b f`)! -/
private lemma singleSlotPotReal_const_contraction {Y : Type*} [Fintype Y] [Nonempty Y]
    (χ_c : Y → ℝ) (hχ_sq : ∀ y, χ_c y ^ 2 = 1)
    {b f b' f' : ℝ} (hbb : b' ≤ b) (hbf : b' ≤ f) (hfb : f' ≤ b) (hff : f' ≤ f) (u : Y → ℝ) :
    singleSlotPotReal (fun _ => f') b' (fun y => χ_c y * u y) ≤
      singleSlotPotReal (fun _ => f) b u := by
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_eq : ∑ y : Y, (χ_c y * u y) ^ 2 = ∑ y : Y, u y ^ 2 := by
    apply Finset.sum_congr rfl; intro y _; rw [mul_pow, hχ_sq y, one_mul]
  have hup : singleSlotPotReal (fun _ => f') b' (fun y => χ_c y * u y) ≤ max b' f' * ∑ y : Y, (χ_c y * u y) ^ 2 := by
    rw [← singleSlotPotReal_ones (fun y => χ_c y * u y)]
    unfold singleSlotPotReal; dsimp only; rw [mul_add]
    set avg : ℝ := 1 / (Fintype.card Y : ℝ) * ∑ i : Y, χ_c i * u i
    apply add_le_add
    · rw [Finset.mul_sum (a := max b' f')]; apply Finset.sum_le_sum; intro y _
      have : f' ≤ max b' f' := le_max_right _ _
      have hsq : 0 ≤ (χ_c y * u y - avg) ^ 2 := sq_nonneg _
      nlinarith only [this, hsq]
    · have : b' ≤ max b' f' := le_max_left _ _
      have hnn : 0 ≤ (Fintype.card Y : ℝ) * avg ^ 2 := mul_nonneg (le_of_lt hM_pos) (sq_nonneg _)
      nlinarith only [this, hnn]
  have hlo : min b f * ∑ y : Y, u y ^ 2 ≤ singleSlotPotReal (fun _ => f) b u := by
    rw [← singleSlotPotReal_ones u]
    unfold singleSlotPotReal; dsimp only; rw [mul_add]
    set avg : ℝ := 1 / (Fintype.card Y : ℝ) * ∑ i : Y, u i
    set mbf : ℝ := min b f
    apply add_le_add
    · rw [Finset.mul_sum (a := mbf)]; apply Finset.sum_le_sum; intro y _
      have : mbf ≤ f := min_le_right _ _
      have hsq : 0 ≤ (u y - avg) ^ 2 := sq_nonneg _
      nlinarith only [this, hsq]
    · have : mbf ≤ b := min_le_left _ _
      have hnn : 0 ≤ (Fintype.card Y : ℝ) * avg ^ 2 := mul_nonneg (le_of_lt hM_pos) (sq_nonneg _)
      nlinarith only [this, hnn]
  have hmm : max b' f' ≤ min b f := max_le (le_min hbb hbf) (le_min hfb hff)
  have hsum_nn : 0 ≤ ∑ y : Y, u y ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc singleSlotPotReal (fun _ => f') b' (fun y => χ_c y * u y)
      ≤ max b' f' * ∑ y : Y, (χ_c y * u y) ^ 2 := hup
    _ = max b' f' * ∑ y : Y, u y ^ 2 := by rw [hsum_eq]
    _ ≤ min b f * ∑ y : Y, u y ^ 2 := mul_le_mul_of_nonneg_right hmm hsum_nn
    _ ≤ singleSlotPotReal (fun _ => f) b u := hlo

/-- Terminal dominance at `t = T`: `(if has2Coll D then 1 else 0) ≤ WShift γ T M T D` for `dbSize D ≤ T`! -/
private lemma WShift_terminal_ge_ind {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {T : Nat} (hT : 1 ≤ T) {M : ℝ} (hM_pos : 0 < M)
    (D : X → Option Y) (hsz : dbSize D ≤ T) :
    letI : DecidablePred (has2Coll (X := X) (Y := Y)) := Classical.decPred _
    (if has2Coll D then (1 : ℝ) else 0) ≤ WShift γ T M T D := by
  classical
  unfold WShift
  split_ifs with hcoll hle
  · -- `vShift T T (dbSize D - 1) = 0`, so `1 / (1 - 0) = 1`!
    have hv0 : vShift T T (dbSize D - 1) = 0 := by
      unfold vShift; simp only [sub_self, zero_add, zero_sub]
      have hnn : 0 ≤ ((dbSize D - 1 : Nat) : ℝ) * (lam78 / ((T : ℝ) + 2)) := by
        rw [lam78_eq]; positivity
      have hneg : -(-((dbSize D - 1 : Nat) : ℝ) * (lam78 / ((T : ℝ) + 2))) =
          ((dbSize D - 1 : Nat) : ℝ) * (lam78 / ((T : ℝ) + 2)) := by ring
      rw [hneg, max_eq_left hnn, sub_self]
    rw [hv0]; norm_num
  · exact le_rfl
  · -- Clean database at `t = T`: `PhiGamma γ (r*h) (-r*h) ≥ 0`!
    unfold FShift
    set S : ℝ := ((T : ℝ) + 2) / lam78
    set h : ℝ := lam78 / ((T : ℝ) + 2)
    have hlam_pos : 0 < lam78 := by rw [lam78_eq]; norm_num
    have hT_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hh_pos : 0 < h := by simp only [h]; positivity
    have hr_le : ((dbSize D : Nat) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hsz
    have hu_nn : 0 ≤ ((dbSize D : Nat) : ℝ) * h := by positivity
    have hu_le : ((dbSize D : Nat) : ℝ) * h ≤ lam78 := by
      calc ((dbSize D : Nat) : ℝ) * h ≤ ((T : ℝ) + 2) * h := mul_le_mul_of_nonneg_right (by linarith only [hr_le]) (le_of_lt hh_pos)
        _ = lam78 := by simp only [h]; field_simp [show (T : ℝ) + 2 ≠ 0 by linarith only [hT_r]]
    have hpb := PhiGamma_bounds (γ := γ) (u := ((dbSize D : Nat) : ℝ) * h) (w := -(((dbSize D : Nat) : ℝ) * h))
      hγ0 hγ1 hu_nn hu_le le_rfl (by linarith only [hu_nn])
    simp only [sub_self, zero_add, zero_sub, mul_zero, add_zero, neg_mul]
    exact mul_nonneg (by simp only [S]; positivity) hpb.1

/-- Helper: `compCollisionProb (ψ T) ≤ globalExp (globalCompPot (WShift γ T M T)) (ψ T)`! -/
private lemma compCollisionProb_le_WShift_term
    {A X Y : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (χ : Y → Y → ℝ)
    (U_init : Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ)
    (U : Nat → Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ)
    (v₀ : AlgIdx A X Y → ℂ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {T : Nat} (hT : 1 ≤ T) {M : ℝ} (hM_pos : 0 < M) :
    let ψT := execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T
    compCollisionProb ψT ≤ globalExp (globalCompPot (WShift γ T M T)) ψT := by
  classical
  dsimp only
  unfold compCollisionProb globalExp globalCompPot
  apply Finset.sum_le_sum; intro a _
  apply Finset.sum_le_sum; intro x _
  apply Finset.sum_le_sum; intro c _
  apply Finset.sum_le_sum; intro D _
  by_cases hsz : dbSize D ≤ T
  · exact mul_le_mul_of_nonneg_right (WShift_terminal_ge_ind hγ0 hγ1 hT hM_pos D hsz) (sq_nonneg _)
  · have hz := execFixedQROM_support_card_le χ U_init U v₀ T a x c D (by omega)
    rw [hz, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero]

/-- Helper: exact `WShift` initial & upper bound on `T ≥ 1000000`:
    `(((T + 2)/lam78)^3 / M) * (HParam (7/8) - γ * JCont76 (7/8) + 2^27 * h^2 * T)`
    - at `γ = 0`: `≤ (cAll342 * T^3 + 2^29 * T^2) / M`
    - at `γ = 1`: `≤ (cDeep339 * T^3 + 2^29 * T^2) / M`! -/
private lemma FShift_ceiling_bounds {T : Nat} {M : ℝ} (hT : 1000000 ≤ T) (hM_pos : 0 < M) :
    let S : ℝ := ((T : ℝ) + 2) / lam78
    let h : ℝ := lam78 / ((T : ℝ) + 2)
    (S ^ 3 / M) * (HParam (7 / 8) - 0 * JCont76 (7 / 8) + 2 ^ 27 * h ^ 2 * (T : ℝ)) ≤
      (cAll342 * (T : ℝ) ^ 3 + 2 ^ 29 * (T : ℝ) ^ 2) / M ∧
    (S ^ 3 / M) * (HParam (7 / 8) - 1 * JCont76 (7 / 8) + 2 ^ 27 * h ^ 2 * (T : ℝ)) +
      2 * S ^ 2 / M ≤ (cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / M ∧
    S ≤ 2 * (T : ℝ) := by
  dsimp only
  set S : ℝ := ((T : ℝ) + 2) / lam78
  set h : ℝ := lam78 / ((T : ℝ) + 2)
  have hT_r : (1000000 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlam_pos : 0 < lam78 := by rw [lam78_eq]; norm_num
  have hS_le : S ≤ 2 * (T : ℝ) := by
    simp only [S]; rw [lam78_eq, div_le_iff₀ (by norm_num)]; linarith only [hT_r]
  have hS3h2 : S ^ 3 * h ^ 2 = S := by
    simp only [S, h]; field_simp [ne_of_gt hlam_pos, show (T : ℝ) + 2 ≠ 0 by linarith only [hT_r]]; ring
  have hT2_cube : ((T : ℝ) + 2) ^ 3 ≤ (T : ℝ) ^ 3 + 7 * (T : ℝ) ^ 2 := by nlinarith only [hT_r]
  have hH_le : HParam (7 / 8) / lam78 ^ 3 ≤ cAll342 := by
    unfold cAll342; apply div_le_div_of_nonneg_right _ (by positivity)
    unfold HParam; norm_num
  have hH_deep : (HParam (7 / 8) - JCont76 (7 / 8)) / lam78 ^ 3 ≤ cDeep339 := le_of_lt JCont76_78_bound
  have hcAll_lt1 : cAll342 ≤ 1 := by have := cAll342_bounds; linarith only [this.2.1]
  have hcDeep_lt1 : cDeep339 ≤ 1 := by have := cDeep339_bounds; linarith only [this.1]
  have h1 : (S ^ 3 / M) * (HParam (7 / 8) - 0 * JCont76 (7 / 8) + 2 ^ 27 * h ^ 2 * (T : ℝ)) ≤
      (cAll342 * (T : ℝ) ^ 3 + 2 ^ 29 * (T : ℝ) ^ 2) / M := by
    have hrew : (S ^ 3 / M) * (HParam (7 / 8) - 0 * JCont76 (7 / 8) + 2 ^ 27 * h ^ 2 * (T : ℝ)) =
        (((T : ℝ) + 2) ^ 3 * (HParam (7 / 8) / lam78 ^ 3) + 2 ^ 27 * S * (T : ℝ)) / M := by
      have hS3 : S ^ 3 = ((T : ℝ) + 2) ^ 3 / lam78 ^ 3 := by simp only [S, div_pow]
      have h32 : S ^ 3 * (2 ^ 27 * h ^ 2 * (T : ℝ)) = 2 ^ 27 * S * (T : ℝ) := by
        calc S ^ 3 * (2 ^ 27 * h ^ 2 * (T : ℝ)) = 2 ^ 27 * (S ^ 3 * h ^ 2) * (T : ℝ) := by ring
          _ = 2 ^ 27 * S * (T : ℝ) := by rw [hS3h2]
      rw [zero_mul, sub_zero, mul_add, ← mul_div_right_comm, ← mul_div_right_comm, h32, hS3, ← add_div]
      congr 1; ring
    rw [hrew]; apply div_le_div_of_nonneg_right _ (le_of_lt hM_pos)
    have ha : ((T : ℝ) + 2) ^ 3 * (HParam (7 / 8) / lam78 ^ 3) ≤ ((T : ℝ) + 2) ^ 3 * cAll342 :=
      mul_le_mul_of_nonneg_left hH_le (by positivity)
    have hb : ((T : ℝ) + 2) ^ 3 * cAll342 ≤ ((T : ℝ) ^ 3 + 7 * (T : ℝ) ^ 2) * cAll342 :=
      mul_le_mul_of_nonneg_right hT2_cube (le_of_lt cAll342_bounds.2.2)
    nlinarith only [ha, hb, hcAll_lt1, hS_le, hT_r]
  have h2 : (S ^ 3 / M) * (HParam (7 / 8) - 1 * JCont76 (7 / 8) + 2 ^ 27 * h ^ 2 * (T : ℝ)) +
      2 * S ^ 2 / M ≤ (cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / M := by
    have hrew : (S ^ 3 / M) * (HParam (7 / 8) - 1 * JCont76 (7 / 8) + 2 ^ 27 * h ^ 2 * (T : ℝ)) + 2 * S ^ 2 / M =
        (((T : ℝ) + 2) ^ 3 * ((HParam (7 / 8) - JCont76 (7 / 8)) / lam78 ^ 3) +
          2 ^ 27 * S * (T : ℝ) + 2 * S ^ 2) / M := by
      have hS3 : S ^ 3 = ((T : ℝ) + 2) ^ 3 / lam78 ^ 3 := by simp only [S, div_pow]
      have h32 : S ^ 3 * (2 ^ 27 * h ^ 2 * (T : ℝ)) = 2 ^ 27 * S * (T : ℝ) := by
        calc S ^ 3 * (2 ^ 27 * h ^ 2 * (T : ℝ)) = 2 ^ 27 * (S ^ 3 * h ^ 2) * (T : ℝ) := by ring
          _ = 2 ^ 27 * S * (T : ℝ) := by rw [hS3h2]
      rw [one_mul, mul_add, ← mul_div_right_comm, ← mul_div_right_comm, h32, hS3, ← add_div, ← add_div]
      congr 1; ring
    rw [hrew]; apply div_le_div_of_nonneg_right _ (le_of_lt hM_pos)
    have hcDeep_pos : 0 < cDeep339 := by unfold cDeep339; norm_num
    have ha : ((T : ℝ) + 2) ^ 3 * ((HParam (7 / 8) - JCont76 (7 / 8)) / lam78 ^ 3) ≤
        ((T : ℝ) + 2) ^ 3 * cDeep339 := mul_le_mul_of_nonneg_left hH_deep (by positivity)
    have hb : ((T : ℝ) + 2) ^ 3 * cDeep339 ≤ ((T : ℝ) ^ 3 + 7 * (T : ℝ) ^ 2) * cDeep339 :=
      mul_le_mul_of_nonneg_right hT2_cube (le_of_lt hcDeep_pos)
    have hS_nn : 0 ≤ S := by simp only [S]; positivity
    have hS2 : S ^ 2 ≤ 4 * (T : ℝ) ^ 2 := by nlinarith only [hS_le, hS_nn, hT_r]
    nlinarith only [ha, hb, hcDeep_lt1, hS_le, hS2, hT_r]
  exact ⟨h1, h2, hS_le⟩

/-- Helper: `compCollisionProb (execFixedQROM ...) ≤ 1` for EVERY unitary execution. -/
private lemma compCollisionProb_execFixedQROM_le_one
    {A X Y : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (χ : Y → Y → ℝ) (hχ_sq : ∀ c y, χ c y ^ 2 = 1)
    (U_init : Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X Y → ℂ) (hv₀ : ∑ p : AlgIdx A X Y, ‖v₀ p‖ ^ 2 = 1) (T : Nat) :
    compCollisionProb (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤ 1 := by
  classical
  have hnorm : ∀ k : Nat, globalExp (globalCompPot (fun _ => (1 : ℝ)))
      (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) k) = 1 := by
    intro k; induction k with
    | zero =>
      simp only [execFixedQROM]
      rw [globalExp_algUnitary_inv U_init hU_init, globalCompPot_uniform_init _ v₀ hv₀]
    | succ m ih =>
      simp only [execFixedQROM]
      rw [globalExp_algUnitary_inv (U m) (hU m)]
      have hq : globalExp (globalCompPot (fun _ => (1 : ℝ))) (xorQuery χ
          (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) m)) =
          globalExp (globalCompPot (fun _ => (1 : ℝ)))
            (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) m) := by
        unfold globalExp; apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro c _
        rw [show (fun H => xorQuery χ (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) m) ⟨a, x, c, H⟩) =
            dbSlotPhase χ x c (fun H => execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) m ⟨a, x, c, H⟩) from rfl,
            globalCompPot_eq_sum_singleSlotPot _ x, globalCompPot_eq_sum_singleSlotPot _ x]
        apply Finset.sum_congr rfl; intro d _
        rw [decompSlice_comm_dbSlotPhase, singleSlotPot_ones, singleSlotPot_ones]
        apply Finset.sum_congr rfl; intro y _
        simp only [slotPhase, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        rw [_root_.sq_abs, hχ_sq c y, one_mul]
      rw [hq, ih]
  rw [← hnorm T]; unfold compCollisionProb globalExp globalCompPot
  apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro x _
  apply Finset.sum_le_sum; intro c _; apply Finset.sum_le_sum; intro D _
  apply mul_le_mul_of_nonneg_right (by dsimp only; split_ifs <;> norm_num) (sq_nonneg _)

/-- Shared helper: 1-step contraction of `WShift γ T M` on ANY collision context `has2Coll (patchOpt x none d)`! -/
private lemma WShift_coll_step {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {γ M : ℝ} {T t : Nat} (hT1 : 1 ≤ T) (ht : t < T)
    (x : X) (d : CompCtx X Y x) (hctx : ctxSize d ≤ t) (hcoll : has2Coll (patchOpt x none d))
    (χ_c : Y → ℝ) (hχ_sq : ∀ y, χ_c y ^ 2 = 1) (u : Y → ℝ) :
    singleSlotPotReal (fun y => WShift γ T M (t + 1) (patchOpt x (some y) d))
      (WShift γ T M (t + 1) (patchOpt x none d)) (fun y => χ_c y * u y) ≤
    singleSlotPotReal (fun y => WShift γ T M t (patchOpt x (some y) d))
      (WShift γ T M t (patchOpt x none d)) u := by
  classical
  set r : Nat := ctxSize d
  have hr1 : 1 ≤ r := by
    rcases hcoll with ⟨x₁, x₂, hne, y, h1, h2⟩
    have hx1 : x₁ ≠ x := by intro heq; subst heq; simp [patchOpt] at h1
    have hmem : ⟨x₁, hx1⟩ ∈ Finset.univ.filter (fun z : {z : X // z ≠ x} => (d z).isSome) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : d ⟨x₁, hx1⟩ = some y := by simpa [patchOpt, hx1] using h1
      simp [this]
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  have hvc := vShift_coll_four_ineq hT1 ht hr1 hctx
  have hsome_coll : ∀ y : Y, has2Coll (patchOpt x (some y) d) := fun y => by
    rcases hcoll with ⟨x₁, x₂, hne, y₀, h1, h2⟩
    have hx1 : x₁ ≠ x := by intro heq; subst heq; simp [patchOpt] at h1
    have hx2 : x₂ ≠ x := by intro heq; subst heq; simp [patchOpt] at h2
    exact ⟨x₁, x₂, hne, y₀, by simpa [patchOpt, hx1] using h1, by simpa [patchOpt, hx2] using h2⟩
  have hwn : WShift γ T M t (patchOpt x none d) = 1 / (1 - vShift T t (r - 1)) := by
    unfold WShift; rw [if_pos hcoll, dbSize_patchOpt_none, if_pos (by omega)]
  have hwn' : WShift γ T M (t + 1) (patchOpt x none d) = 1 / (1 - vShift T (t + 1) (r - 1)) := by
    unfold WShift; rw [if_pos hcoll, dbSize_patchOpt_none, if_pos (by omega)]
  have hws : (fun y => WShift γ T M t (patchOpt x (some y) d)) = fun _ => 1 / (1 - vShift T t r) := by
    funext y; unfold WShift; rw [if_pos (hsome_coll y), dbSize_patchOpt_some, if_pos (by omega)]; simp; rfl
  have hws' : (fun y => WShift γ T M (t + 1) (patchOpt x (some y) d)) = fun _ => 1 / (1 - vShift T (t + 1) r) := by
    funext y; unfold WShift; rw [if_pos (hsome_coll y), dbSize_patchOpt_some, if_pos (by omega)]; simp; rfl
  rw [hwn, hwn', hws, hws']
  have hinv_mono : ∀ {v₁ v₂ : ℝ}, v₁ ≤ v₂ → v₂ < 1 → 1 / (1 - v₁) ≤ 1 / (1 - v₂) := fun hle h1 =>
    div_le_div_of_nonneg_left (by norm_num) (by linarith only [h1]) (by linarith only [hle])
  exact singleSlotPotReal_const_contraction χ_c hχ_sq
    (hinv_mono hvc.2.1 hvc.2.2.2.2.2.2.2) (hinv_mono hvc.2.2.1 hvc.2.2.2.2.2.2.1)
    (hinv_mono hvc.2.2.2.1 hvc.2.2.2.2.2.2.2) (hinv_mono hvc.1 hvc.2.2.2.2.2.2.1) u

/-- Shared helper: exact slot weight identities for `WShift γ T M` on a non-collision context `¬ has2Coll (patchOpt x none d)`! -/
private lemma WShift_noncoll_rewrites {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {γ M : ℝ} {T t : Nat} (x : X) (d : CompCtx X Y x) (hctx : ctxSize d ≤ t)
    (hcoll : ¬ has2Coll (patchOpt x none d)) :
    WShift γ T M t (patchOpt x none d) = FShift γ T M t (ctxSize d) ∧
    WShift γ T M (t + 1) (patchOpt x none d) = FShift γ T M (t + 1) (ctxSize d) ∧
    (fun y => WShift γ T M t (patchOpt x (some y) d)) =
      (fun y => if y ∈ ctxValues d then 1 / (1 - vShift T t (ctxSize d)) else FShift γ T M t (ctxSize d + 1)) ∧
    (fun y => WShift γ T M (t + 1) (patchOpt x (some y) d)) =
      (fun y => if y ∈ ctxValues d then 1 / (1 - vShift T (t + 1) (ctxSize d)) else FShift γ T M (t + 1) (ctxSize d + 1)) := by
  classical
  have hcoll_iff : ∀ y : Y, has2Coll (patchOpt x (some y) d) ↔ y ∈ ctxValues d := by
    intro y; constructor
    · rintro ⟨x₁, x₂, hne, y₀, h1, h2⟩
      by_cases h1x : x₁ = x
      · rw [h1x] at h1 hne
        have hy0 : y₀ = y := Option.some.inj (by simpa [patchOpt] using h1.symm)
        rcases hy0 with rfl
        have hx2 : x₂ ≠ x := Ne.symm hne
        have hd2 : d ⟨x₂, hx2⟩ = some y₀ := by simpa [patchOpt, hx2] using h2
        unfold ctxValues; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨x₂, hx2⟩, hd2⟩⟩
      · by_cases h2x : x₂ = x
        · rw [h2x] at h2
          have hy0 : y₀ = y := Option.some.inj (by simpa [patchOpt] using h2.symm)
          rcases hy0 with rfl
          have hd1 : d ⟨x₁, h1x⟩ = some y₀ := by simpa [patchOpt, h1x] using h1
          unfold ctxValues; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨x₁, h1x⟩, hd1⟩⟩
        · exfalso; exact hcoll ⟨x₁, x₂, hne, y₀, by simpa [patchOpt, h1x] using h1, by simpa [patchOpt, h2x] using h2⟩
    · intro hy
      unfold ctxValues at hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨⟨z, hzx⟩, hdz⟩
      exact ⟨x, z, hzx.symm, y, by simp [patchOpt], by simp [patchOpt, hzx, hdz]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold WShift; rw [if_neg hcoll, dbSize_patchOpt_none]
  · unfold WShift; rw [if_neg hcoll, dbSize_patchOpt_none]
  · funext y; unfold WShift
    by_cases hy : y ∈ ctxValues d
    · rw [if_pos ((hcoll_iff y).mpr hy), if_pos hy, dbSize_patchOpt_some, if_pos (by omega)]; simp
    · rw [if_neg (mt (hcoll_iff y).mp hy), if_neg hy, dbSize_patchOpt_some]
  · funext y; unfold WShift
    by_cases hy : y ∈ ctxValues d
    · rw [if_pos ((hcoll_iff y).mpr hy), if_pos hy, dbSize_patchOpt_some, if_pos (by omega)]; simp
    · rw [if_neg (mt (hcoll_iff y).mp hy), if_neg hy, dbSize_patchOpt_some]

/-- **HEADLINE THEOREM 1 (Universal All-`T` Compressed Collision Bound `< 171/500 = 0.342`):**
    For EVERY finite nonempty `Y` (size `M = |Y|`), EVERY balanced `±1` character family `χ`,
    EVERY query count `T : Nat`, EVERY unitary algorithm `(U_init, U)`, and EVERY normalized `v₀`:
      `compCollisionProb ψ_T ≤ (cAll342 * T^3 + 2^30 * T^2) / |Y|`
    where `cAll342 = 40 / (117 * (212973/212992)^3) = 0.34197185... < 171/500 = 0.342`! -/
theorem unconditional_comp_all_T_lt_342
    {A X Y : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (χ : Y → Y → ℝ) (hχ_sq : ∀ c y, χ c y ^ 2 = 1)
    (hχ_bal : ∀ c, (∀ y, χ c y = 1) ∨ ∑ y : Y, χ c y = 0)
    (U_init : Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X Y → ℂ) (hv₀ : ∑ p : AlgIdx A X Y, ‖v₀ p‖ ^ 2 = 1)
    (T : Nat) :
    compCollisionProb (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      (cAll342 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / (Fintype.card Y : ℝ) := by
  classical
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hT_small : T < 1000000
  · by_cases hT0 : T = 0
    · subst hT0
      have h0 : compCollisionProb (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) 0) = 0 := by
        unfold compCollisionProb execFixedQROM
        rw [globalExp_algUnitary_inv U_init hU_init, globalCompPot_uniform_init _ v₀ hv₀]
        have hno : ¬ has2Coll (fun _ : X => (none : Option Y)) := by rintro ⟨_, _, _, _, h1, _⟩; simp at h1
        simp [hno]
      rw [h0]; simp
    · -- For `1 ≤ T < 10^6`, Module 30's `6893/20000 * T^3 / M` ALREADY beats `cAll342 * T^3 + 2^30 * T^2`!
      have h30 := unconditional_comp_6893_20000_curve χ hχ_sq hχ_bal U_init hU_init U hU v₀ hv₀ T (Nat.pos_of_ne_zero hT0)
      refine le_trans h30 ?_
      apply div_le_div_of_nonneg_right _ (le_of_lt hM_pos)
      have hT_r : (T : ℝ) ≤ 1000000 := by exact_mod_cast (le_of_lt hT_small)
      have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
      have hT2_nn : (0 : ℝ) ≤ (T : ℝ) ^ 2 := sq_nonneg _
      have hT3_le : (T : ℝ) ^ 3 ≤ 1000000 * (T : ℝ) ^ 2 := by nlinarith only [hT_r, hT2_nn]
      have hT3_nn : (0 : ℝ) ≤ (T : ℝ) ^ 3 := pow_nonneg hT_nn 3
      have hc : (34 / 100 : ℝ) < cAll342 := by unfold cAll342; rw [lam78_eq]; norm_num
      have hc_mul : (34 / 100 : ℝ) * (T : ℝ) ^ 3 ≤ cAll342 * (T : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right (le_of_lt hc) hT3_nn
      linarith only [hT3_le, hT2_nn, hc_mul]
  · push_neg at hT_small
    -- Trivial probability branch `(cAll342 * T^3 + 2^30 * T^2) / M ≥ 1`!
    by_cases htriv : 1 ≤ (cAll342 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / M
    · exact le_trans (compCollisionProb_execFixedQROM_le_one χ hχ_sq U_init hU_init U hU v₀ hv₀ T) htriv
    · push_neg at htriv
      have hceil := FShift_ceiling_bounds hT_small hM_pos
      dsimp only at hceil
      have hT1 : 1 ≤ T := by omega
      have h2T_ltM : 2 * T < Fintype.card Y := by
        have hM_gt : cAll342 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2 < M := (div_lt_one hM_pos).mp htriv
        have hT_r : (1000000 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_small
        have hT2 : 1000000 * (T : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith only [hT_r]
        have hc_pos : 0 < cAll342 := cAll342_bounds.2.2
        have hT3_nn : (0 : ℝ) ≤ (T : ℝ) ^ 3 := by positivity
        have h2T : ((2 * T : Nat) : ℝ) < (Fintype.card Y : ℝ) := by
          push_cast; simp only [M] at hM_gt; nlinarith only [hM_gt, hT2, hT3_nn, hc_pos]
        exact_mod_cast h2T
      -- Verify 1-step contraction for `WShift 0 T M` on every reachable context `ctxSize d ≤ t < T`!
      have hstep : ∀ t < T, ∀ x : X, ∀ c : Y, ∀ d : CompCtx X Y x, ctxSize d ≤ t → ∀ u : Y → ℝ,
          singleSlotPotReal (fun y => WShift 0 T M (t + 1) (patchOpt x (some y) d))
            (WShift 0 T M (t + 1) (patchOpt x none d)) (fun y => χ c y * u y) ≤
          singleSlotPotReal (fun y => WShift 0 T M t (patchOpt x (some y) d))
            (WShift 0 T M t (patchOpt x none d)) u := by
        intro t ht x c d hctx u
        set r : Nat := ctxSize d
        by_cases hcoll : has2Coll (patchOpt x none d)
        · exact WShift_coll_step hT1 ht x d hctx hcoll (χ c) (hχ_sq c) u
        · have hA_eq : (ctxValues d).card = r := ctxValues_card_eq_ctxSize_of_not_has2Coll x d hcoll
          have hrew := WShift_noncoll_rewrites (γ := 0) (M := M) (T := T) (t := t) x d hctx hcoll
          rw [hrew.1, hrew.2.1, hrew.2.2.1, hrew.2.2.2]
          have hfp0 := FShift_basic_props (γ := 0) le_rfl (by norm_num) hT1 ht hctx hM_pos
          have hF_le1 : FShift 0 T M t (r + 1) ≤ 1 := by
            have h1 := le_trans hfp0.2.2.2 hceil.1
            have hT_nn : (0 : ℝ) ≤ (T : ℝ) ^ 2 := sq_nonneg _
            have h2 : (cAll342 * (T : ℝ) ^ 3 + 2 ^ 29 * (T : ℝ) ^ 2) / M ≤
                (cAll342 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / M :=
              div_le_div_of_nonneg_right (by linarith only [hT_nn]) (le_of_lt hM_pos)
            linarith only [h1, h2, htriv]
          exact FShift_one_query_good (γ := 0) le_rfl (by norm_num) T t r hT_small ht hctx
            (ctxValues d) hA_eq (by omega) (χ c) (hχ_sq c) (hχ_bal c) hF_le1 (Or.inl rfl) u
      have hind := end_to_end_fixed_time_T_query_bound_supported χ U_init hU_init U hU v₀ hv₀ (WShift 0 T M) T hstep
      have hterm := compCollisionProb_le_WShift_term χ U_init U v₀ (γ := 0) le_rfl (by norm_num) hT1 hM_pos
      dsimp only at hterm
      have hinit : WShift 0 T M 0 (fun _ : X => (none : Option Y)) ≤
          (cAll342 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / M := by
        have hno : ¬ has2Coll (fun _ : X => (none : Option Y)) := by rintro ⟨_, _, _, _, h1, _⟩; simp at h1
        have hsz0 : dbSize (fun _ : X => (none : Option Y)) = 0 := by unfold dbSize; simp
        unfold WShift; rw [if_neg hno, hsz0]
        unfold FShift
        set S : ℝ := ((T : ℝ) + 2) / lam78
        set h : ℝ := lam78 / ((T : ℝ) + 2)
        have hlam_pos : 0 < lam78 := by rw [lam78_eq]; norm_num
        have hT_r : (1000000 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_small
        have hh_pos : 0 < h := by simp only [h]; positivity
        have hTh_nn : 0 ≤ (T : ℝ) * h := by positivity
        have hTh_le : (T : ℝ) * h ≤ lam78 := by
          simp only [h]; rw [mul_div_assoc', div_le_iff₀ (by linarith only [hT_r])]; nlinarith only [hlam_pos]
        have hpb := PhiGamma_bounds (γ := 0) le_rfl (by norm_num) hTh_nn hTh_le (by linarith only [hTh_nn]) le_rfl
        have hstep1 : (S ^ 3 / M) * (PhiGamma 0 (((T : ℝ) - (0 : Nat) + (0 : Nat)) * h)
            (((T : ℝ) - (0 : Nat) - (0 : Nat)) * h) + 2 ^ 27 * h ^ 2 * ((T : ℝ) - (0 : Nat))) ≤
            (S ^ 3 / M) * (HParam (7 / 8) - 0 * JCont76 (7 / 8) + 2 ^ 27 * h ^ 2 * (T : ℝ)) := by
          simp only [Nat.cast_zero, sub_zero, add_zero]
          apply mul_le_mul_of_nonneg_left _ (by simp only [S]; positivity)
          linarith only [hpb.2]
        have hT2_nn : (0 : ℝ) ≤ (T : ℝ) ^ 2 := sq_nonneg _
        have hstep2 : (cAll342 * (T : ℝ) ^ 3 + 2 ^ 29 * (T : ℝ) ^ 2) / M ≤
            (cAll342 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / M :=
          div_le_div_of_nonneg_right (by linarith only [hT2_nn]) (le_of_lt hM_pos)
        exact le_trans hstep1 (le_trans hceil.1 hstep2)
      exact le_trans hterm (le_trans hind hinit)

/-- **HEADLINE THEOREM 2 (Unconditional Literal Standard Bitstring XOR-QROM All-`T` `< 171/500 = 0.342` + Sharp `√2` Readout):**
    For EVERY `n, T : Nat`, EVERY finite `A, X`, EVERY unitary `(U_init, U)`, EVERY normalized `v₀`,
    and EVERY output map `out : A → X × X`:
      `stdCollisionFindProb out (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T)`
      `  ≤ (√((cAll342 * T^3 + 2^30 * T^2) / 2^n) + √(2 / 2^n))^2`
    with `cAll342 = 29730794415063040 / 86939303191301853 < 171/500 = 0.342`! -/
theorem unconditional_std_bitstring_xor_qrom_all_T_lt_342
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (n : Nat)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1)
    (T : Nat) (out : A → X × X) :
    stdCollisionFindProb out
        (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      (Real.sqrt ((cAll342 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / ((2 ^ n : Nat) : ℝ)) +
        Real.sqrt (2 / ((2 ^ n : Nat) : ℝ))) ^ 2 := by
  let ψ_std := execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T
  have hnorm_std : ∑ a : A, ∑ x : X, ∑ y : Fin n → Bool, ∑ H : X → (Fin n → Bool), ‖ψ_std ⟨a, x, y, H⟩‖ ^ 2 = 1 :=
    execStdBitstringXorQROM_norm_sq n U_init hU_init U hU v₀ hv₀ T
  have hprob_nn : 0 ≤ stdCollisionFindProb out ψ_std := by
    unfold stdCollisionFindProb
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> simp [sq_nonneg]))))
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = ((2 ^ n : Nat) : ℝ) := by simp
  let Hmat := hadamardAlg (A := A) (X := X) n
  let ψ_ph := applyAlgUnitary Hmat ψ_std
  have hH_unit : Hmatᴴ * Hmat = 1 := hadamardAlg_unitary n
  have hU_init' : (Hmat * U_init)ᴴ * (Hmat * U_init) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hmatᴴ, hH_unit, Matrix.one_mul, hU_init]
  have hU' : ∀ t, (Hmat * U t * Hmat)ᴴ * (Hmat * U t * Hmat) = 1 := fun t => by
    calc (Hmat * U t * Hmat)ᴴ * (Hmat * U t * Hmat)
        = Hmatᴴ * ((U t)ᴴ * ((Hmatᴴ * Hmat) * (U t * Hmat))) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Hmatᴴ * (((U t)ᴴ * U t) * Hmat) := by rw [hH_unit, Matrix.one_mul, Matrix.mul_assoc (U t)ᴴ]
      _ = 1 := by rw [hU t, Matrix.one_mul, hH_unit]
  have hψ_eq : ψ_ph = execFixedQROM (bitstringXorChar n) (fun t => Hmat * U t * Hmat)
      (applyAlgUnitary (Hmat * U_init) (uniformInitState v₀)) T :=
    hadamardAlg_conj_execStdBitstringXorQROM n U_init U v₀ T
  have hcomp_le : compCollisionProb ψ_ph ≤
      (cAll342 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / ((2 ^ n : Nat) : ℝ) := by
    rw [hψ_eq, ← hcard]
    exact unconditional_comp_all_T_lt_342 (bitstringXorChar n) (bitstringXorChar_sq n)
      (bitstringXorChar_balanced n) (Hmat * U_init) hU_init' (fun t => Hmat * U t * Hmat) hU' v₀ hv₀ T
  have hnorm_ph : ∑ a : A, ∑ x : X, ∑ c : Fin n → Bool, ∑ H : X → (Fin n → Bool), ‖ψ_ph ⟨a, x, c, H⟩‖ ^ 2 = 1 := by
    have hnested : ∀ φ : GlobalState A X (Fin n → Bool),
        ∑ a : A, ∑ x : X, ∑ c : Fin n → Bool, ∑ H : X → (Fin n → Bool), ‖φ ⟨a, x, c, H⟩‖ ^ 2 =
          ∑ s : A × X × (Fin n → Bool) × (X → Fin n → Bool), ‖φ s‖ ^ 2 := fun φ => by
      rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro a _
      rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro x _
      rw [Fintype.sum_prod_type]
    rw [hnested, applyAlgUnitary_norm_sq Hmat hH_unit, ← hnested]; exact hnorm_std
  have hread := stdCollisionFindProb_sqrt_le_sqrt2 out ψ_ph hnorm_ph
  rw [hcard] at hread
  have hprob_eq : stdCollisionFindProb out ψ_std = stdCollisionFindProb out ψ_ph :=
    (stdCollisionFindProb_hadamardAlg_inv n out ψ_std).symm
  have hsqrt_le : Real.sqrt (stdCollisionFindProb out ψ_std) ≤
      Real.sqrt ((cAll342 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / ((2 ^ n : Nat) : ℝ)) +
        Real.sqrt (2 / ((2 ^ n : Nat) : ℝ)) := by
    rw [hprob_eq]; exact le_trans hread (add_le_add_right (Real.sqrt_le_sqrt hcomp_le) _)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  rwa [Real.sq_sqrt hprob_nn] at hsq

/-- **HEADLINE THEOREM 3 (Sharpened 256-Bit Concrete Security `< 0.341975 / 2^64 < 0.342 / 2^64`):**
    Crushes Round 18's `(346/1000)/2^64` down to `(341975/1000000)/2^64 < (171/500)/2^64`! -/
theorem concrete_256bit_qrom_2pow64_security_lt_342
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (U_init : Matrix (AlgIdx A X (Fin 256 → Bool)) (AlgIdx A X (Fin 256 → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin 256 → Bool)) (AlgIdx A X (Fin 256 → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin 256 → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin 256 → Bool), ‖v₀ p‖ ^ 2 = 1)
    (T : Nat) (hT : T ≤ 2 ^ 64) (out : A → X × X) :
    stdCollisionFindProb out
        (execStdBitstringXorQROM 256 U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      (341975 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := by
  have hmain := unconditional_std_bitstring_xor_qrom_all_T_lt_342 256 U_init hU_init U hU v₀ hv₀ T out
  have hTr : (T : ℝ) ≤ ((2 ^ 64 : Nat) : ℝ) := by exact_mod_cast hT
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have h256_pos : (0 : ℝ) < ((2 ^ 256 : Nat) : ℝ) := by positivity
  have h64_pos : (0 : ℝ) < ((2 ^ 64 : Nat) : ℝ) := by positivity
  have hT3 : (T : ℝ) ^ 3 ≤ ((2 ^ 64 : Nat) : ℝ) ^ 3 := pow_le_pow_left₀ hT_nn hTr 3
  have hT2 : (T : ℝ) ^ 2 ≤ ((2 ^ 64 : Nat) : ℝ) ^ 2 := pow_le_pow_left₀ hT_nn hTr 2
  have hc_pos : 0 < cAll342 := cAll342_bounds.2.2
  have hnum_le : (cAll342 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / ((2 ^ 256 : Nat) : ℝ) ≤
      ((584784 / 1000000 : ℝ) ^ 2) / ((2 ^ 64 : Nat) : ℝ) := by
    rw [div_le_div_iff₀ h256_pos h64_pos]
    have h1 : cAll342 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2 ≤
        cAll342 * ((2 ^ 64 : Nat) : ℝ) ^ 3 + 2 ^ 30 * ((2 ^ 64 : Nat) : ℝ) ^ 2 := by
      nlinarith only [hT3, hT2, hc_pos]
    have h2 : (cAll342 * ((2 ^ 64 : Nat) : ℝ) ^ 3 + 2 ^ 30 * ((2 ^ 64 : Nat) : ℝ) ^ 2) * ((2 ^ 64 : Nat) : ℝ) ≤
        ((584784 / 1000000 : ℝ) ^ 2) * ((2 ^ 256 : Nat) : ℝ) := by
      have h256 : ((2 ^ 256 : Nat) : ℝ) = ((2 ^ 64 : Nat) : ℝ) ^ 4 := by
        have hnat : 2 ^ 256 = (2 ^ 64) ^ 4 := by rw [← pow_mul]
        exact_mod_cast hnat
      have hc : cAll342 + 2 ^ 30 / ((2 ^ 64 : Nat) : ℝ) ≤ (584784 / 1000000 : ℝ) ^ 2 := by
        rw [cAll342_bounds.1]; norm_num
      have hmul := mul_le_mul_of_nonneg_right hc (pow_nonneg (le_of_lt h64_pos) 4)
      have hlhs : (cAll342 + 2 ^ 30 / ((2 ^ 64 : Nat) : ℝ)) * ((2 ^ 64 : Nat) : ℝ) ^ 4 =
          (cAll342 * ((2 ^ 64 : Nat) : ℝ) ^ 3 + 2 ^ 30 * ((2 ^ 64 : Nat) : ℝ) ^ 2) * ((2 ^ 64 : Nat) : ℝ) := by
        field_simp [ne_of_gt h64_pos]; ring
      rw [h256, ← hlhs]; exact hmul
    exact le_trans (mul_le_mul_of_nonneg_right h1 (le_of_lt h64_pos)) h2
  have h2_le : 2 / ((2 ^ 256 : Nat) : ℝ) ≤ ((1 / 1000000 : ℝ) ^ 2) / ((2 ^ 64 : Nat) : ℝ) := by
    rw [div_le_div_iff₀ h256_pos h64_pos]; norm_num
  have hsq1 : Real.sqrt ((cAll342 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / ((2 ^ 256 : Nat) : ℝ)) ≤
      (584784 / 1000000 : ℝ) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := by
    calc Real.sqrt _ ≤ Real.sqrt (((584784 / 1000000 : ℝ) ^ 2) / ((2 ^ 64 : Nat) : ℝ)) := Real.sqrt_le_sqrt hnum_le
      _ = Real.sqrt ((584784 / 1000000 : ℝ) ^ 2) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := Real.sqrt_div (by positivity) _
      _ = (584784 / 1000000 : ℝ) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := by rw [Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt (2 / ((2 ^ 256 : Nat) : ℝ)) ≤
      (1 / 1000000 : ℝ) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := by
    calc Real.sqrt _ ≤ Real.sqrt (((1 / 1000000 : ℝ) ^ 2) / ((2 ^ 64 : Nat) : ℝ)) := Real.sqrt_le_sqrt h2_le
      _ = Real.sqrt ((1 / 1000000 : ℝ) ^ 2) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := Real.sqrt_div (by positivity) _
      _ = (1 / 1000000 : ℝ) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := by rw [Real.sqrt_sq (by norm_num)]
  have hsum : Real.sqrt ((cAll342 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / ((2 ^ 256 : Nat) : ℝ)) +
      Real.sqrt (2 / ((2 ^ 256 : Nat) : ℝ)) ≤
      ((584784 / 1000000 : ℝ) + (1 / 1000000 : ℝ)) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := by
    calc Real.sqrt ((cAll342 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / ((2 ^ 256 : Nat) : ℝ)) +
          Real.sqrt (2 / ((2 ^ 256 : Nat) : ℝ))
        ≤ (584784 / 1000000 : ℝ) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) +
          (1 / 1000000 : ℝ) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := add_le_add hsq1 hsq2
      _ = ((584784 / 1000000 : ℝ) + (1 / 1000000 : ℝ)) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := (add_div _ _ _).symm
  have hsq_all := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsum 2
  rw [div_pow, Real.sq_sqrt (le_of_lt h64_pos)] at hsq_all
  have hnum_ok : ((584784 / 1000000 : ℝ) + (1 / 1000000 : ℝ)) ^ 2 ≤ 341975 / 1000000 := by norm_num
  exact le_trans hmain (le_trans hsq_all (div_le_div_of_nonneg_right hnum_ok (le_of_lt h64_pos)))

/-- Decidable-instance bridge for indicator functions (avoids `whnf` unfolding `globalExp`/`globalCompPot`!). -/
private lemma ite_dec_eq {α β : Type*} (P Q : α → Prop) (dP : DecidablePred P) (dQ : DecidablePred Q)
    (hiff : ∀ a, P a ↔ Q a) (x y : β) :
    (fun a => @ite β (P a) (dP a) x y) = (fun a => @ite β (Q a) (dQ a) x y) := by
  funext a
  by_cases h : P a
  · rw [if_pos h, if_pos ((hiff a).mp h)]
  · rw [if_neg h, if_neg (mt (hiff a).mpr h)]

/-- Bad database predicate at query index `t`: some nonzero parity has `≥ (19*t)/25 + 1` bias! -/
private def badDB076 {X : Type*} [Fintype X] [DecidableEq X] (n t : Nat) (D : X → Option (Fin n → Bool)) : Prop :=
  ∃ c₀ : Fin n → Bool, c₀ ≠ (fun _ => false) ∧
    ((19 * t) / 25 + 1 ≤ halfspaceCount n c₀ 1 D ∨ (19 * t) / 25 + 1 ≤ halfspaceCount n c₀ (-1) D)

/-- Helper: cumulative exponential hyperplane tail bound across all `t ∈ Finset.range T`! -/
private lemma deep_regime2_tail_sum_bound
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (n T : Nat) (hT : 1000000 ≤ T)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1) :
    let M : ℝ := ((2 ^ n : Nat) : ℝ)
    let S : ℝ := ((T : ℝ) + 2) / lam78
    let Hmat := hadamardAlg (A := A) (X := X) n
    let δ : Nat → ℝ := fun t => if t < T / 4000 then 0 else 2 * S ^ 2 / M
    letI : ∀ t, DecidablePred (badDB076 (X := X) n t) := fun _ => Classical.decPred _
    ∑ t ∈ Finset.range T,
        δ t * globalExp (globalCompPot (fun D => if badDB076 n t D then (1 : ℝ) else 0))
          (execFixedQROM (bitstringXorChar n) (fun j => Hmat * U j * Hmat)
            (applyAlgUnitary (Hmat * U_init) (uniformInitState v₀)) t) ≤
      (144 * (M - 1) * (T : ℝ) ^ 3 * (4981 / 5000 : ℝ) ^ (T / 4000)) / M := by
  dsimp only
  set M : ℝ := ((2 ^ n : Nat) : ℝ)
  set S : ℝ := ((T : ℝ) + 2) / lam78
  set Hmat := hadamardAlg (A := A) (X := X) n
  let δ : Nat → ℝ := fun t => if t < T / 4000 then 0 else 2 * S ^ 2 / M
  have hM_pos : 0 < M := by simp only [M]; positivity
  have hM_ge1 : (1 : ℝ) ≤ M := by simp only [M]; exact_mod_cast Nat.one_le_pow n 2 (by omega)
  have hM1_nn : 0 ≤ M - 1 := by linarith only [hM_ge1]
  have hH_unit : Hmatᴴ * Hmat = 1 := hadamardAlg_unitary n
  have hceil := FShift_ceiling_bounds hT hM_pos
  dsimp only at hceil
  have hterm_le : ∀ t ∈ Finset.range T,
      δ t * globalExp (globalCompPot (fun D => @ite ℝ (badDB076 n t D) (Classical.decPred (badDB076 n t) D) 1 0))
        (execFixedQROM (bitstringXorChar n) (fun j => Hmat * U j * Hmat)
          (applyAlgUnitary (Hmat * U_init) (uniformInitState v₀)) t) ≤
      (4 * S ^ 2 * (M - 1) * (4981 / 5000 : ℝ) ^ (T / 4000)) / M := by
    intro t _
    by_cases ht_sm : t < T / 4000
    · have hδ0 : δ t = 0 := by dsimp only [δ]; rw [if_pos ht_sm]
      rw [hδ0, zero_mul]
      exact div_nonneg (mul_nonneg (mul_nonneg (by simp only [S]; rw [lam78_eq]; positivity) hM1_nn) (by positivity))
        (le_of_lt hM_pos)
    · push_neg at ht_sm
      have hδv : δ t = 2 * S ^ 2 / M := by dsimp only [δ]; rw [if_neg (not_lt.mpr ht_sm)]
      rw [hδv]
      have hconj_t := hadamardAlg_conj_execStdBitstringXorQROM n U_init U v₀ t
      have hexp_inv : globalExp (globalCompPot (fun D => @ite ℝ (badDB076 n t D) (Classical.decPred (badDB076 n t) D) 1 0))
          (execFixedQROM (bitstringXorChar n) (fun j => Hmat * U j * Hmat)
            (applyAlgUnitary (Hmat * U_init) (uniformInitState v₀)) t) =
          globalExp (globalCompPot (fun D => @ite ℝ (badDB076 n t D) (Classical.decPred (badDB076 n t) D) 1 0))
            (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) t) := by
        rw [← hconj_t]; exact globalExp_algUnitary_inv Hmat hH_unit _ _
      rw [hexp_inv]
      have htail_t := unconditional_std_xor_qrom_076_hyperplane_exp_tail n t U_init hU_init U hU v₀ hv₀
      dsimp only at htail_t
      let Q : (X → Option (Fin n → Bool)) → Prop := fun D =>
        ∃ c₀ : Fin n → Bool, c₀ ≠ (fun _ => false) ∧
          ((19 * t) / 25 + 1 ≤ halfspaceCount n c₀ 1 D ∨ (19 * t) / 25 + 1 ≤ halfspaceCount n c₀ (-1) D)
      have hdec : (fun D : X → Option (Fin n → Bool) =>
            @ite ℝ (badDB076 n t D) (Classical.decPred (badDB076 n t) D) 1 0) =
          (fun D => @ite ℝ (Q D) (Classical.decPred Q D) 1 0) :=
        ite_dec_eq (badDB076 n t) Q (Classical.decPred (badDB076 n t)) (Classical.decPred Q) (fun _ => Iff.rfl) 1 0
      rw [hdec]
      have hpow_mono : (4981 / 5000 : ℝ) ^ t ≤ (4981 / 5000 : ℝ) ^ (T / 4000) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ht_sm
      have h2M_nn : 0 ≤ 2 * (M - 1) := by linarith only [hM_ge1]
      have hle1 : globalExp (globalCompPot (fun D => @ite ℝ (Q D) (Classical.decPred Q D) 1 0))
          (execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) t) ≤
          2 * (M - 1) * (4981 / 5000 : ℝ) ^ (T / 4000) :=
        le_trans htail_t (mul_le_mul_of_nonneg_left hpow_mono h2M_nn)
      have hmul := mul_le_mul_of_nonneg_left hle1 (by simp only [S]; rw [lam78_eq]; positivity : 0 ≤ 2 * S ^ 2 / M)
      have hrhs_eq : (2 * S ^ 2 / M) * (2 * (M - 1) * (4981 / 5000 : ℝ) ^ (T / 4000)) =
          (4 * S ^ 2 * (M - 1) * (4981 / 5000 : ℝ) ^ (T / 4000)) / M := by ring
      linarith only [hmul, hrhs_eq]
  have hsum_c := Finset.sum_le_sum hterm_le
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_c
  refine le_trans hsum_c ?_
  have hrew : (T : ℝ) * ((4 * S ^ 2 * (M - 1) * (4981 / 5000 : ℝ) ^ (T / 4000)) / M) =
      ((4 * S ^ 2 * (T : ℝ)) * (M - 1) * (4981 / 5000 : ℝ) ^ (T / 4000)) / M := by ring
  rw [hrew]; apply div_le_div_of_nonneg_right _ (le_of_lt hM_pos)
  have hS_nn : 0 ≤ S := by simp only [S]; rw [lam78_eq]; positivity
  have hS_le : S ≤ 2 * (T : ℝ) := hceil.2.2
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hS2 : S ^ 2 ≤ 4 * (T : ℝ) ^ 2 := by nlinarith only [hS_nn, hS_le]
  have h4S2 : 4 * S ^ 2 * (T : ℝ) ≤ 144 * (T : ℝ) ^ 3 := by nlinarith only [hS2, hT_nn]
  have hfac_nn : 0 ≤ (M - 1) * (4981 / 5000 : ℝ) ^ (T / 4000) := mul_nonneg hM1_nn (by positivity)
  have hm := mul_le_mul_of_nonneg_right h4S2 hfac_nn
  linarith only [hm]

/-- Helper: Deep Regime 2 compressed collision bound on the main regime `T ≥ 1000000`, `B < 1`! -/
private lemma deep_regime2_comp_large_T
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (n T : Nat) (hT : 1000000 ≤ T)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1)
    (hB_lt1 : (cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / ((2 ^ n : Nat) : ℝ) < 1) :
    let Hmat := hadamardAlg (A := A) (X := X) n
    compCollisionProb (execFixedQROM (bitstringXorChar n) (fun t => Hmat * U t * Hmat)
        (applyAlgUnitary (Hmat * U_init) (uniformInitState v₀)) T) ≤
      (cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2 +
        144 * (((2 ^ n : Nat) : ℝ) - 1) * (T : ℝ) ^ 3 * (4981 / 5000 : ℝ) ^ (T / 4000)) / ((2 ^ n : Nat) : ℝ) := by
  classical
  dsimp only
  set M : ℝ := ((2 ^ n : Nat) : ℝ)
  set S : ℝ := ((T : ℝ) + 2) / lam78
  set Hmat := hadamardAlg (A := A) (X := X) n
  have hM_pos : 0 < M := by simp only [M]; positivity
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = M := by simp [M]
  have hT1 : 1 ≤ T := by omega
  have hH_unit : Hmatᴴ * Hmat = 1 := hadamardAlg_unitary n
  have hU_init' : (Hmat * U_init)ᴴ * (Hmat * U_init) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hmatᴴ, hH_unit, Matrix.one_mul, hU_init]
  have hU' : ∀ t, (Hmat * U t * Hmat)ᴴ * (Hmat * U t * Hmat) = 1 := fun t => by
    calc (Hmat * U t * Hmat)ᴴ * (Hmat * U t * Hmat)
        = Hmatᴴ * ((U t)ᴴ * ((Hmatᴴ * Hmat) * (U t * Hmat))) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Hmatᴴ * (((U t)ᴴ * U t) * Hmat) := by rw [hH_unit, Matrix.one_mul, Matrix.mul_assoc (U t)ᴴ]
      _ = 1 := by rw [hU t, Matrix.one_mul, hH_unit]
  have hceil := FShift_ceiling_bounds hT hM_pos
  dsimp only at hceil
  have h2T_ltM : 2 * T < Fintype.card (Fin n → Bool) := by
    have hM_gt : cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2 < M := (div_lt_one hM_pos).mp hB_lt1
    have hT_r : (1000000 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hT2 : 1000000 * (T : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith only [hT_r]
    have hc_pos : 0 < cDeep339 := by unfold cDeep339; norm_num
    have hT3_nn : (0 : ℝ) ≤ (T : ℝ) ^ 3 := by positivity
    have h2T : ((2 * T : Nat) : ℝ) < (Fintype.card (Fin n → Bool) : ℝ) := by
      push_cast; rw [hcard]; nlinarith only [hM_gt, hT2, hT3_nn, hc_pos]
    exact_mod_cast h2T
  let badCtx : Nat → (x : X) → CompCtx X (Fin n → Bool) x → Prop := fun t x d =>
    T / 4000 ≤ t ∧ badDB076 n t (patchOpt x none d)
  let δ : Nat → ℝ := fun t => if t < T / 4000 then 0 else 2 * S ^ 2 / M
  have hδ_nn : ∀ t, 0 ≤ δ t := fun t => by dsimp only [δ]; split_ifs; exact le_rfl; simp only [S]; rw [lam78_eq]; positivity
  have h_bad_mono : ∀ t < T, ∀ x : X, ∀ d : CompCtx X (Fin n → Bool) x, ∀ i : Option (Fin n → Bool),
      badCtx t x d → badDB076 n t (patchOpt x i d) := by
    intro t _ x d i ⟨_, ⟨c₀, hc₀, hle⟩⟩
    refine ⟨c₀, hc₀, ?_⟩
    rcases hle with h1 | h2
    · left; exact le_trans h1 (halfspaceCount_patchOpt_mono n c₀ 1 x d i)
    · right; exact le_trans h2 (halfspaceCount_patchOpt_mono n c₀ (-1) x d i)
  have hmargin : ∀ t < T, ∀ r ≤ t, FShift 1 T M t (r + 1) + 2 * S ^ 2 / M ≤ 1 := by
    intro t ht r hr
    have hfp := FShift_basic_props (γ := 1) (by norm_num) le_rfl hT1 ht hr hM_pos
    have h1 := add_le_add_right hfp.2.2.2 (2 * S ^ 2 / M)
    exact le_trans h1 (le_trans hceil.2.1 (le_of_lt hB_lt1))
  have h_good : ∀ t < T, ∀ x : X, ∀ c : Fin n → Bool, ∀ d : CompCtx X (Fin n → Bool) x,
      ctxSize d ≤ t → ¬ badCtx t x d → ∀ u : (Fin n → Bool) → ℝ,
      singleSlotPotReal (fun y => WShift 1 T M (t + 1) (patchOpt x (some y) d))
        (WShift 1 T M (t + 1) (patchOpt x none d)) (fun y => bitstringXorChar n c y * u y) ≤
      singleSlotPotReal (fun y => WShift 1 T M t (patchOpt x (some y) d))
        (WShift 1 T M t (patchOpt x none d)) u := by
    intro t ht x c d hctx hnbad u
    set r : Nat := ctxSize d
    by_cases hcoll : has2Coll (patchOpt x none d)
    · exact WShift_coll_step hT1 ht x d hctx hcoll (bitstringXorChar n c) (bitstringXorChar_sq n c) u
    · have hA_eq : (ctxValues d).card = r := ctxValues_card_eq_ctxSize_of_not_has2Coll x d hcoll
      have hrew := WShift_noncoll_rewrites (γ := 1) (M := M) (T := T) (t := t) x d hctx hcoll
      rw [hrew.1, hrew.2.1, hrew.2.2.1, hrew.2.2.2]
      have hF1_le : FShift 1 T (Fintype.card (Fin n → Bool) : ℝ) t (r + 1) ≤ 1 := by
        rw [hcard]; have hm := hmargin t ht r hctx
        have hS2_nn : 0 ≤ 2 * S ^ 2 / M := by simp only [S]; rw [lam78_eq]; positivity
        linarith only [hm, hS2_nn]
      by_cases hc0 : c = fun _ => false
      · subst hc0
        have htriv_c : ∀ y : Fin n → Bool, bitstringXorChar n (fun _ => false) y = 1 := fun y => by
          unfold bitstringXorChar; simp
        have hfp1 := FShift_basic_props (γ := 1) (by norm_num) le_rfl hT1 ht hctx hM_pos
        have hvp1 := vShift_props hT1 ht hctx
        have hg_mono : 1 / (1 - vShift T (t + 1) r) ≤ 1 / (1 - vShift T t r) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith only [hvp1.2.2.1]) (by linarith only [hvp1.2.1])
        have hcu : (fun y => bitstringXorChar n (fun _ => false) y * u y) = fun y => 1 * u y := by
          funext y; rw [htriv_c y]
        rw [hcu]
        exact singleSlotPotReal_c0_fixed (ctxValues d)
          (FShift 1 T M t r) (FShift 1 T M t (r + 1)) (1 / (1 - vShift T t r))
          (FShift 1 T M (t + 1) r) (FShift 1 T M (t + 1) (r + 1)) (1 / (1 - vShift T (t + 1) r))
          hfp1.2.2.1 hfp1.2.1 hg_mono u
      · have hgood_c : (1 : ℝ) = 0 ∨ t < T / 4000 ∨
            (((ctxValues d).filter (fun y => bitstringXorChar n c y = 1)).card : ℝ) ≤ (19 / 25 : ℝ) * (t : ℝ) ∧
            (((ctxValues d).filter (fun y => bitstringXorChar n c y ≠ 1)).card : ℝ) ≤ (19 / 25 : ℝ) * (t : ℝ) := by
          by_cases ht_sm : t < T / 4000
          · exact Or.inr (Or.inl ht_sm)
          · right; right
            have hnb : ¬ badDB076 n t (patchOpt x none d) := fun hb => hnbad ⟨by omega, hb⟩
            have hle1 : halfspaceCount n c 1 (patchOpt x none d) ≤ (19 * t) / 25 := by
              by_contra hgt; exact hnb ⟨c, hc0, Or.inl (by omega)⟩
            have hle2 : halfspaceCount n c (-1) (patchOpt x none d) ≤ (19 * t) / 25 := by
              by_contra hgt; exact hnb ⟨c, hc0, Or.inr (by omega)⟩
            have hdiv_le : (((19 * t) / 25 : Nat) : ℝ) ≤ (19 / 25 : ℝ) * (t : ℝ) := by
              have hnat : 25 * ((19 * t) / 25) ≤ 19 * t := Nat.mul_div_le (19 * t) 25
              have hr : (25 : ℝ) * (((19 * t) / 25 : Nat) : ℝ) ≤ 19 * (t : ℝ) := by exact_mod_cast hnat
              linarith only [hr]
            have hf_neg_eq : (ctxValues d).filter (fun y => bitstringXorChar n c y ≠ 1) =
                (ctxValues d).filter (fun y => bitstringXorChar n c y = -1) := by
              ext y; simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hy, hne⟩; refine ⟨hy, ?_⟩
                have hsq := bitstringXorChar_sq n c y
                rcases sq_eq_one_iff.mp hsq with h1 | hm1
                · exact absurd h1 hne
                · exact hm1
              · rintro ⟨hy, hm1⟩; exact ⟨hy, by linarith only [hm1]⟩
            have hc1 : (((ctxValues d).filter (fun y => bitstringXorChar n c y = 1)).card : ℝ) ≤
                (((19 * t) / 25 : Nat) : ℝ) := by
              exact_mod_cast le_trans (ctxValues_filter_card_le_halfspaceCount n c 1 x d) hle1
            have hc2 : (((ctxValues d).filter (fun y => bitstringXorChar n c y ≠ 1)).card : ℝ) ≤
                (((19 * t) / 25 : Nat) : ℝ) := by
              rw [hf_neg_eq]
              exact_mod_cast le_trans (ctxValues_filter_card_le_halfspaceCount n c (-1) x d) hle2
            exact ⟨le_trans hc1 hdiv_le, le_trans hc2 hdiv_le⟩
        rw [← hcard]
        exact FShift_one_query_good (γ := 1) (by norm_num) le_rfl T t r hT ht hctx
          (ctxValues d) hA_eq (by omega) (bitstringXorChar n c) (bitstringXorChar_sq n c)
          (bitstringXorChar_balanced n c) hF1_le hgood_c u
  have h_bad : ∀ t < T, ∀ x : X, ∀ c : Fin n → Bool, ∀ d : CompCtx X (Fin n → Bool) x,
      ctxSize d ≤ t → badCtx t x d → ∀ u : (Fin n → Bool) → ℝ,
      singleSlotPotReal (fun y => WShift 1 T M (t + 1) (patchOpt x (some y) d))
        (WShift 1 T M (t + 1) (patchOpt x none d)) (fun y => bitstringXorChar n c y * u y) ≤
      singleSlotPotReal (fun y => WShift 1 T M t (patchOpt x (some y) d))
        (WShift 1 T M t (patchOpt x none d)) u + δ t * ∑ y : Fin n → Bool, u y ^ 2 := by
    intro t ht x c d hctx hbc u
    set r : Nat := ctxSize d
    have hδ_eq : δ t = 2 * S ^ 2 / M := by dsimp only [δ]; rw [if_neg (by have := hbc.1; omega)]
    rw [hδ_eq]
    by_cases hcoll : has2Coll (patchOpt x none d)
    · have hcon := WShift_coll_step (γ := 1) (M := M) hT1 ht x d hctx hcoll
        (bitstringXorChar n c) (bitstringXorChar_sq n c) u
      have hnn : 0 ≤ (2 * S ^ 2 / M) * ∑ y : Fin n → Bool, u y ^ 2 :=
        mul_nonneg (by simp only [S]; rw [lam78_eq]; positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      linarith only [hcon, hnn]
    · have hA_eq : (ctxValues d).card = r := ctxValues_card_eq_ctxSize_of_not_has2Coll x d hcoll
      have hrew := WShift_noncoll_rewrites (γ := 1) (M := M) (T := T) (t := t) x d hctx hcoll
      rw [hrew.1, hrew.2.1, hrew.2.2.1, hrew.2.2.2, ← hcard]
      have hm_card : FShift 1 T (Fintype.card (Fin n → Bool) : ℝ) t (r + 1) +
          2 * (((T : ℝ) + 2) / lam78) ^ 2 / (Fintype.card (Fin n → Bool) : ℝ) ≤ 1 := by
        rw [hcard]; exact hmargin t ht r hctx
      exact FShift_one_query_bad T t r hT ht hctx (ctxValues d) hA_eq (by omega)
        (bitstringXorChar n c) (bitstringXorChar_sq n c) (bitstringXorChar_balanced n c) hm_card u
  have hind := end_to_end_fixed_time_T_query_bound_supported_defective (bitstringXorChar n)
    (Hmat * U_init) hU_init' (fun t => Hmat * U t * Hmat) hU' v₀ hv₀ (WShift 1 T M)
    (badDB076 n) badCtx δ hδ_nn T h_bad_mono h_good h_bad
  dsimp only at hind
  have hterm := compCollisionProb_le_WShift_term (bitstringXorChar n) (Hmat * U_init)
    (fun t => Hmat * U t * Hmat) v₀ (γ := 1) (by norm_num) le_rfl hT1 hM_pos
  dsimp only at hterm
  have hinit : WShift 1 T M 0 (fun _ : X => (none : Option (Fin n → Bool))) ≤
      (cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / M := by
    have hno : ¬ has2Coll (fun _ : X => (none : Option (Fin n → Bool))) := by rintro ⟨_, _, _, _, h1, _⟩; simp at h1
    have hsz0 : dbSize (fun _ : X => (none : Option (Fin n → Bool))) = 0 := by unfold dbSize; simp
    unfold WShift; rw [if_neg hno, hsz0]; unfold FShift
    set h : ℝ := lam78 / ((T : ℝ) + 2)
    have hlam_pos : 0 < lam78 := by rw [lam78_eq]; norm_num
    have hT_r : (1000000 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hh_pos : 0 < h := by simp only [h]; positivity
    have hTh_nn : 0 ≤ (T : ℝ) * h := by positivity
    have hTh_le : (T : ℝ) * h ≤ lam78 := by
      simp only [h]; rw [mul_div_assoc', div_le_iff₀ (by linarith only [hT_r])]; nlinarith only [hlam_pos]
    have hpb := PhiGamma_bounds (γ := 1) (by norm_num) le_rfl hTh_nn hTh_le (by linarith only [hTh_nn]) le_rfl
    have hstep1 : (S ^ 3 / M) * (PhiGamma 1 (((T : ℝ) - (0 : Nat) + (0 : Nat)) * h)
        (((T : ℝ) - (0 : Nat) - (0 : Nat)) * h) + 2 ^ 27 * h ^ 2 * ((T : ℝ) - (0 : Nat))) ≤
        (S ^ 3 / M) * (HParam (7 / 8) - 1 * JCont76 (7 / 8) + 2 ^ 27 * h ^ 2 * (T : ℝ)) := by
      simp only [Nat.cast_zero, sub_zero, add_zero]
      apply mul_le_mul_of_nonneg_left _ (by simp only [S]; positivity)
      linarith only [hpb.2]
    have hceil21 : (S ^ 3 / M) * (HParam (7 / 8) - 1 * JCont76 (7 / 8) + 2 ^ 27 * h ^ 2 * (T : ℝ)) +
        2 * S ^ 2 / M ≤ (cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / M := hceil.2.1
    have hS2_nn : 0 ≤ 2 * S ^ 2 / M := by simp only [S]; positivity
    linarith only [hstep1, hceil21, hS2_nn]
  have hsum_tail := deep_regime2_tail_sum_bound n T hT U_init hU_init U hU v₀ hv₀
  dsimp only at hsum_tail
  have hsum_eq : (cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / M +
      (144 * (M - 1) * (T : ℝ) ^ 3 * (4981 / 5000 : ℝ) ^ (T / 4000)) / M =
      (cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2 +
        144 * (M - 1) * (T : ℝ) ^ 3 * (4981 / 5000 : ℝ) ^ (T / 4000)) / M := by ring
  linarith only [hterm, hind, hinit, hsum_tail, hsum_eq]

/-- **HEADLINE THEOREM 4 (Unconditional Literal Standard Bitstring XOR-QROM Deep Regime 2 `< 339/1000 < 17/50 < 40/117`!):**
    For EVERY `n, T : Nat`, EVERY finite `A, X`, EVERY unitary `(U_init, U)`, EVERY normalized `v₀`,
    and EVERY output map `out : A → X × X`:
      `compCollisionProb ψ_T ≤ (cDeep339 * T^3 + 2^30 * T^2 + 144 * (2^n - 1) * T^3 * (4981/5000)^(T / 4000)) / 2^n`,
    AND consequently with exact sharp `√2` readout:
      `stdCollisionFindProb out ψ_T ≤ (√((cDeep339 * T^3 + 2^30 * T^2 + 144 * (2^n - 1) * T^3 * (4981/5000)^(T / 4000)) / 2^n) + √(2 / 2^n))^2`
    where `cDeep339 = 618700761229131776 / 1825725367017338913 = 0.33887942... < 339/1000 < 17/50 < 40/117`!
    Pure standard axioms `[propext, Classical.choice, Quot.sound]`! -/
theorem unconditional_std_bitstring_xor_qrom_deep_regime2_lt_339
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (n : Nat)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1)
    (T : Nat) (out : A → X × X) :
    let ψ_std := execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T
    let B : ℝ := (cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2 +
        144 * (((2 ^ n : Nat) : ℝ) - 1) * (T : ℝ) ^ 3 * (4981 / 5000 : ℝ) ^ (T / 4000)) / ((2 ^ n : Nat) : ℝ)
    compCollisionProb ψ_std ≤ B ∧
    stdCollisionFindProb out ψ_std ≤ (Real.sqrt B + Real.sqrt (2 / ((2 ^ n : Nat) : ℝ))) ^ 2 := by
  classical
  dsimp only
  set ψ_std := execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T
  set M : ℝ := ((2 ^ n : Nat) : ℝ)
  set B : ℝ := (cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2 +
      144 * (M - 1) * (T : ℝ) ^ 3 * (4981 / 5000 : ℝ) ^ (T / 4000)) / M
  have hM_pos : 0 < M := by simp only [M]; positivity
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = M := by simp [M]
  have hM_ge1 : (1 : ℝ) ≤ M := by simp only [M]; exact_mod_cast Nat.one_le_pow n 2 (by omega)
  have hM1_nn : 0 ≤ M - 1 := by linarith only [hM_ge1]
  have htail_nn : 0 ≤ 144 * (M - 1) * (T : ℝ) ^ 3 * (4981 / 5000 : ℝ) ^ (T / 4000) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1_nn) (by positivity)) (by positivity)
  let Hmat := hadamardAlg (A := A) (X := X) n
  let ψ_ph := applyAlgUnitary Hmat ψ_std
  have hH_unit : Hmatᴴ * Hmat = 1 := hadamardAlg_unitary n
  have hU_init' : (Hmat * U_init)ᴴ * (Hmat * U_init) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hmatᴴ, hH_unit, Matrix.one_mul, hU_init]
  have hU' : ∀ t, (Hmat * U t * Hmat)ᴴ * (Hmat * U t * Hmat) = 1 := fun t => by
    calc (Hmat * U t * Hmat)ᴴ * (Hmat * U t * Hmat)
        = Hmatᴴ * ((U t)ᴴ * ((Hmatᴴ * Hmat) * (U t * Hmat))) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Hmatᴴ * (((U t)ᴴ * U t) * Hmat) := by rw [hH_unit, Matrix.one_mul, Matrix.mul_assoc (U t)ᴴ]
      _ = 1 := by rw [hU t, Matrix.one_mul, hH_unit]
  have hcomp_eq : compCollisionProb ψ_std = compCollisionProb ψ_ph := by
    unfold compCollisionProb ψ_ph
    exact (globalExp_algUnitary_inv Hmat hH_unit _ ψ_std).symm
  have hcomp_le : compCollisionProb ψ_std ≤ B := by
    rw [hcomp_eq]
    have hψ_eq : ψ_ph = execFixedQROM (bitstringXorChar n) (fun t => Hmat * U t * Hmat)
        (applyAlgUnitary (Hmat * U_init) (uniformInitState v₀)) T :=
      hadamardAlg_conj_execStdBitstringXorQROM n U_init U v₀ T
    rw [hψ_eq]
    by_cases hT_small : T < 1000000
    · by_cases hT0 : T = 0
      · subst hT0
        have h0 : compCollisionProb (execFixedQROM (bitstringXorChar n) (fun t => Hmat * U t * Hmat)
            (applyAlgUnitary (Hmat * U_init) (uniformInitState v₀)) 0) = 0 := by
          unfold compCollisionProb execFixedQROM
          rw [globalExp_algUnitary_inv _ hU_init', globalCompPot_uniform_init _ v₀ hv₀]
          have hno : ¬ has2Coll (fun _ : X => (none : Option (Fin n → Bool))) := by rintro ⟨_, _, _, _, h1, _⟩; simp at h1
          simp [hno]
        rw [h0]; simp only [B, Nat.cast_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
          mul_zero, add_zero, zero_mul, zero_div, le_rfl]
      · have h30 := unconditional_comp_6893_20000_curve (bitstringXorChar n) (bitstringXorChar_sq n)
          (bitstringXorChar_balanced n) (Hmat * U_init) hU_init' (fun t => Hmat * U t * Hmat) hU' v₀ hv₀ T (Nat.pos_of_ne_zero hT0)
        rw [hcard] at h30; refine le_trans h30 ?_
        simp only [B]; apply div_le_div_of_nonneg_right _ (le_of_lt hM_pos)
        have hT_r : (T : ℝ) ≤ 1000000 := by exact_mod_cast (le_of_lt hT_small)
        have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
        have hT2_nn : (0 : ℝ) ≤ (T : ℝ) ^ 2 := sq_nonneg _
        have hT3_le : (T : ℝ) ^ 3 ≤ 1000000 * (T : ℝ) ^ 2 := by nlinarith only [hT_r, hT2_nn]
        have hT3_nn : (0 : ℝ) ≤ (T : ℝ) ^ 3 := pow_nonneg hT_nn 3
        have hc : (33 / 100 : ℝ) < cDeep339 := by unfold cDeep339; norm_num
        have hc_mul : (33 / 100 : ℝ) * (T : ℝ) ^ 3 ≤ cDeep339 * (T : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (le_of_lt hc) hT3_nn
        linarith only [hT3_le, hT2_nn, hc_mul, htail_nn]
    · push_neg at hT_small
      by_cases htriv : 1 ≤ B
      · exact le_trans (compCollisionProb_execFixedQROM_le_one (bitstringXorChar n) (bitstringXorChar_sq n)
          (Hmat * U_init) hU_init' (fun t => Hmat * U t * Hmat) hU' v₀ hv₀ T) htriv
      · push_neg at htriv
        have hB_lt1 : (cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / M < 1 := by
          have : (cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / M ≤ B :=
            div_le_div_of_nonneg_right (by linarith only [htail_nn]) (le_of_lt hM_pos)
          linarith only [this, htriv]
        exact deep_regime2_comp_large_T n T hT_small U_init hU_init U hU v₀ hv₀ hB_lt1
  -- Derive sharp `√2` readout bound from `hcomp_le`!
  refine ⟨hcomp_le, ?_⟩
  have hnorm_std : ∑ a : A, ∑ x : X, ∑ y : Fin n → Bool, ∑ H : X → (Fin n → Bool), ‖ψ_std ⟨a, x, y, H⟩‖ ^ 2 = 1 :=
    execStdBitstringXorQROM_norm_sq n U_init hU_init U hU v₀ hv₀ T
  have hprob_nn : 0 ≤ stdCollisionFindProb out ψ_std := by
    unfold stdCollisionFindProb
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> simp [sq_nonneg]))))
  have hread := stdCollisionFindProb_sqrt_le_sqrt2 out ψ_std hnorm_std
  rw [hcard] at hread
  have hsqrt_le : Real.sqrt (stdCollisionFindProb out ψ_std) ≤ Real.sqrt B + Real.sqrt (2 / M) :=
    le_trans hread (add_le_add_right (Real.sqrt_le_sqrt hcomp_le) _)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  rwa [Real.sq_sqrt hprob_nn] at hsq

/-- **HEADLINE THEOREM 5 (Concrete 256-Bit SHA-256 Security Strictly Below `339/1000 < 40/117` at ALL `T ≤ 2^64`!):**
    Even at the concrete cryptographic benchmark `n = 256` and EVERY `T ≤ 2^64`, the Deep Regime 2
    hyperplane dispersion tail is `< 144 / 2^320`, breaking the universal scalar DRO infimum `40/117`
    all the way down to:
      `stdCollisionFindProb out ψ_T ≤ (338885 / 1000000) / 2^64 < (339 / 1000) / 2^64 < (40 / 117) / 2^64`! -/
theorem concrete_256bit_qrom_2pow64_security_lt_339
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (U_init : Matrix (AlgIdx A X (Fin 256 → Bool)) (AlgIdx A X (Fin 256 → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin 256 → Bool)) (AlgIdx A X (Fin 256 → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin 256 → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin 256 → Bool), ‖v₀ p‖ ^ 2 = 1)
    (T : Nat) (hT : T ≤ 2 ^ 64) (out : A → X × X) :
    stdCollisionFindProb out
        (execStdBitstringXorQROM 256 U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      (338885 / 1000000 : ℝ) / ((2 ^ 64 : Nat) : ℝ) := by
  have h256_pos : (0 : ℝ) < ((2 ^ 256 : Nat) : ℝ) := by positivity
  have h64_pos : (0 : ℝ) < ((2 ^ 64 : Nat) : ℝ) := by positivity
  have h256_eq : ((2 ^ 256 : Nat) : ℝ) = ((2 ^ 64 : Nat) : ℝ) ^ 4 := by
    have hnat : 2 ^ 256 = (2 ^ 64) ^ 4 := by rw [← pow_mul]
    exact_mod_cast hnat
  have h2_le : 2 / ((2 ^ 256 : Nat) : ℝ) ≤ ((1 / 1000000 : ℝ) ^ 2) / ((2 ^ 64 : Nat) : ℝ) := by
    rw [div_le_div_iff₀ h256_pos h64_pos]; norm_num
  have hsq2 : Real.sqrt (2 / ((2 ^ 256 : Nat) : ℝ)) ≤
      (1 / 1000000 : ℝ) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := by
    calc Real.sqrt _ ≤ Real.sqrt (((1 / 1000000 : ℝ) ^ 2) / ((2 ^ 64 : Nat) : ℝ)) := Real.sqrt_le_sqrt h2_le
      _ = Real.sqrt ((1 / 1000000 : ℝ) ^ 2) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := Real.sqrt_div (by positivity) _
      _ = (1 / 1000000 : ℝ) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := by rw [Real.sqrt_sq (by norm_num)]
  by_cases hT_half : T ≤ 2 ^ 63
  · -- Subcase 1: `T ≤ 2^63` — All-`T` bound already gives `< 0.05 / 2^64 << 0.338885 / 2^64`!
    have hmain := unconditional_std_bitstring_xor_qrom_all_T_lt_342 256 U_init hU_init U hU v₀ hv₀ T out
    have hTr : (T : ℝ) ≤ ((2 ^ 63 : Nat) : ℝ) := by exact_mod_cast hT_half
    have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    have hc_lt : cAll342 < 171 / 500 := cAll342_bounds.2.1
    have hT3 : (T : ℝ) ^ 3 ≤ ((2 ^ 63 : Nat) : ℝ) ^ 3 := pow_le_pow_left₀ hT_nn hTr 3
    have hT2 : (T : ℝ) ^ 2 ≤ ((2 ^ 63 : Nat) : ℝ) ^ 2 := pow_le_pow_left₀ hT_nn hTr 2
    have hnum_le : (cAll342 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / ((2 ^ 256 : Nat) : ℝ) ≤
        ((1 / 4 : ℝ) ^ 2) / ((2 ^ 64 : Nat) : ℝ) := by
      rw [div_le_div_iff₀ h256_pos h64_pos]
      have h1a : cAll342 * (T : ℝ) ^ 3 ≤ (171 / 500 : ℝ) * ((2 ^ 63 : Nat) : ℝ) ^ 3 :=
        mul_le_mul (le_of_lt hc_lt) hT3 (pow_nonneg hT_nn 3) (by norm_num)
      have h1b : (2 : ℝ) ^ 30 * (T : ℝ) ^ 2 ≤ (2 : ℝ) ^ 30 * ((2 ^ 63 : Nat) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hT2 (by positivity)
      have h1 : cAll342 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2 ≤
          (171 / 500 : ℝ) * ((2 ^ 63 : Nat) : ℝ) ^ 3 + 2 ^ 30 * ((2 ^ 63 : Nat) : ℝ) ^ 2 :=
        add_le_add h1a h1b
      have h2 : ((171 / 500 : ℝ) * ((2 ^ 63 : Nat) : ℝ) ^ 3 + 2 ^ 30 * ((2 ^ 63 : Nat) : ℝ) ^ 2) * ((2 ^ 64 : Nat) : ℝ) ≤
          ((1 / 4 : ℝ) ^ 2) * ((2 ^ 256 : Nat) : ℝ) := by norm_num
      exact le_trans (mul_le_mul_of_nonneg_right h1 (le_of_lt h64_pos)) h2
    have hsq1 : Real.sqrt ((cAll342 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / ((2 ^ 256 : Nat) : ℝ)) ≤
        (1 / 4 : ℝ) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := by
      calc Real.sqrt _ ≤ Real.sqrt (((1 / 4 : ℝ) ^ 2) / ((2 ^ 64 : Nat) : ℝ)) := Real.sqrt_le_sqrt hnum_le
        _ = Real.sqrt ((1 / 4 : ℝ) ^ 2) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := Real.sqrt_div (by positivity) _
        _ = (1 / 4 : ℝ) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := by rw [Real.sqrt_sq (by norm_num)]
    have hsum : Real.sqrt ((cAll342 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / ((2 ^ 256 : Nat) : ℝ)) +
        Real.sqrt (2 / ((2 ^ 256 : Nat) : ℝ)) ≤
        ((1 / 4 : ℝ) + (1 / 1000000 : ℝ)) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := by
      calc Real.sqrt ((cAll342 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2) / ((2 ^ 256 : Nat) : ℝ)) +
            Real.sqrt (2 / ((2 ^ 256 : Nat) : ℝ))
          ≤ (1 / 4 : ℝ) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) +
            (1 / 1000000 : ℝ) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := add_le_add hsq1 hsq2
        _ = ((1 / 4 : ℝ) + (1 / 1000000 : ℝ)) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := (add_div _ _ _).symm
    have hsq_all := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsum 2
    rw [div_pow, Real.sq_sqrt (le_of_lt h64_pos)] at hsq_all
    have hnum_ok : ((1 / 4 : ℝ) + (1 / 1000000 : ℝ)) ^ 2 ≤ 338885 / 1000000 := by norm_num
    exact le_trans hmain (le_trans hsq_all (div_le_div_of_nonneg_right hnum_ok (le_of_lt h64_pos)))
  · -- Subcase 2: `2^63 < T ≤ 2^64` — Deep Regime 2 tail `< 144 / 2^320`, breaking `339/1000`!
    push_neg at hT_half
    have hdeep := (unconditional_std_bitstring_xor_qrom_deep_regime2_lt_339 256 U_init hU_init U hU v₀ hv₀ T out).2
    have hTr : (T : ℝ) ≤ ((2 ^ 64 : Nat) : ℝ) := by exact_mod_cast hT
    have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    have hc_pos : 0 < cDeep339 := by unfold cDeep339; norm_num
    have hT3 : (T : ℝ) ^ 3 ≤ ((2 ^ 64 : Nat) : ℝ) ^ 3 := pow_le_pow_left₀ hT_nn hTr 3
    have hT2 : (T : ℝ) ^ 2 ≤ ((2 ^ 64 : Nat) : ℝ) ^ 2 := pow_le_pow_left₀ hT_nn hTr 2
    -- Fast exponential tail bound: `(4981/5000)^11 ≤ 24/25`, `(24/25)^17 ≤ 1/2`, so `(4981/5000)^(T/4000) ≤ (1/2)^512`!
    have hrho187 : (4981 / 5000 : ℝ) ^ 187 ≤ 1 / 2 := by
      have h11 : (4981 / 5000 : ℝ) ^ 11 ≤ 24 / 25 := by norm_num
      have h17 : (24 / 25 : ℝ) ^ 17 ≤ 1 / 2 := by norm_num
      calc (4981 / 5000 : ℝ) ^ 187 = ((4981 / 5000 : ℝ) ^ 11) ^ 17 := by rw [← pow_mul]
        _ ≤ (24 / 25 : ℝ) ^ 17 := pow_le_pow_left₀ (by positivity) h11 17
        _ ≤ 1 / 2 := h17
    have hk_ge : 187 * 512 ≤ T / 4000 := by omega
    have hrho_tail : (4981 / 5000 : ℝ) ^ (T / 4000) ≤ (1 / 2 : ℝ) ^ 512 := by
      calc (4981 / 5000 : ℝ) ^ (T / 4000)
          ≤ (4981 / 5000 : ℝ) ^ (187 * 512) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge
        _ = ((4981 / 5000 : ℝ) ^ 187) ^ 512 := by rw [pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ 512 := pow_le_pow_left₀ (by positivity) hrho187 512
    have htail_small : 144 * (((2 ^ 256 : Nat) : ℝ) - 1) * (T : ℝ) ^ 3 * (4981 / 5000 : ℝ) ^ (T / 4000) ≤ 1 := by
      have hm1 : (((2 ^ 256 : Nat) : ℝ) - 1) ≤ ((2 ^ 256 : Nat) : ℝ) := by linarith
      have h1 : 144 * (((2 ^ 256 : Nat) : ℝ) - 1) * (T : ℝ) ^ 3 * (4981 / 5000 : ℝ) ^ (T / 4000) ≤
          144 * ((2 ^ 256 : Nat) : ℝ) * ((2 ^ 64 : Nat) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ 512 := by
        have hM1_nn : 0 ≤ (((2 ^ 256 : Nat) : ℝ) - 1) := by
          have : (1 : ℝ) ≤ ((2 ^ 256 : Nat) : ℝ) := by exact_mod_cast Nat.one_le_pow 256 2 (by omega)
          linarith only [this]
        have ha : 144 * (((2 ^ 256 : Nat) : ℝ) - 1) ≤ 144 * ((2 ^ 256 : Nat) : ℝ) := by linarith only [hm1]
        have hb : 144 * (((2 ^ 256 : Nat) : ℝ) - 1) * (T : ℝ) ^ 3 ≤
            144 * ((2 ^ 256 : Nat) : ℝ) * ((2 ^ 64 : Nat) : ℝ) ^ 3 :=
          mul_le_mul ha hT3 (by positivity) (by positivity)
        exact mul_le_mul hb hrho_tail (by positivity) (by positivity)
      have h2 : 144 * ((2 ^ 256 : Nat) : ℝ) * ((2 ^ 64 : Nat) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ 512 ≤ 1 := by
        have hpow_eq : ((2 ^ 256 : Nat) : ℝ) * ((2 ^ 64 : Nat) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ 512 = (1 / 2 : ℝ) ^ 64 := by
          have h448 : ((2 ^ 256 : Nat) : ℝ) * ((2 ^ 64 : Nat) : ℝ) ^ 3 = (2 : ℝ) ^ 448 := by
            rw [h256_eq, ← pow_add, show (4 : Nat) + 3 = 7 from rfl, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
          rw [h448, one_div, inv_pow, show (512 : Nat) = 448 + 64 from rfl, pow_add, mul_inv,
              ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, ← inv_pow]
        rw [show 144 * ((2 ^ 256 : Nat) : ℝ) * ((2 ^ 64 : Nat) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ 512 =
            144 * (((2 ^ 256 : Nat) : ℝ) * ((2 ^ 64 : Nat) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ 512) by ring, hpow_eq]
        norm_num
      exact le_trans h1 h2
    have hnum_le : (cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2 +
        144 * (((2 ^ 256 : Nat) : ℝ) - 1) * (T : ℝ) ^ 3 * (4981 / 5000 : ℝ) ^ (T / 4000)) / ((2 ^ 256 : Nat) : ℝ) ≤
        ((582134 / 1000000 : ℝ) ^ 2) / ((2 ^ 64 : Nat) : ℝ) := by
      rw [div_le_div_iff₀ h256_pos h64_pos]
      have h1 : cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2 +
          144 * (((2 ^ 256 : Nat) : ℝ) - 1) * (T : ℝ) ^ 3 * (4981 / 5000 : ℝ) ^ (T / 4000) ≤
          cDeep339 * ((2 ^ 64 : Nat) : ℝ) ^ 3 + 2 ^ 30 * ((2 ^ 64 : Nat) : ℝ) ^ 2 + 1 := by
        have h1a : cDeep339 * (T : ℝ) ^ 3 ≤ cDeep339 * ((2 ^ 64 : Nat) : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hT3 (le_of_lt hc_pos)
        have h1b : (2 : ℝ) ^ 30 * (T : ℝ) ^ 2 ≤ (2 : ℝ) ^ 30 * ((2 ^ 64 : Nat) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hT2 (by positivity)
        exact add_le_add (add_le_add h1a h1b) htail_small
      have h2 : (cDeep339 * ((2 ^ 64 : Nat) : ℝ) ^ 3 + 2 ^ 30 * ((2 ^ 64 : Nat) : ℝ) ^ 2 + 1) * ((2 ^ 64 : Nat) : ℝ) ≤
          ((582134 / 1000000 : ℝ) ^ 2) * ((2 ^ 256 : Nat) : ℝ) := by
        have hc : cDeep339 + (2 ^ 30 + 1) / ((2 ^ 64 : Nat) : ℝ) ≤ (582134 / 1000000 : ℝ) ^ 2 := by
          unfold cDeep339; norm_num
        have hmul := mul_le_mul_of_nonneg_right hc (pow_nonneg (le_of_lt h64_pos) 4)
        have h1le : (1 : ℝ) ≤ ((2 ^ 64 : Nat) : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ ((2 ^ 64 : Nat) : ℝ) := by exact_mod_cast Nat.one_le_pow 64 2 (by omega)
          nlinarith only [this]
        have hlhs : (cDeep339 + (2 ^ 30 + 1) / ((2 ^ 64 : Nat) : ℝ)) * ((2 ^ 64 : Nat) : ℝ) ^ 4 =
            (cDeep339 * ((2 ^ 64 : Nat) : ℝ) ^ 3 + (2 ^ 30 + 1) * ((2 ^ 64 : Nat) : ℝ) ^ 2) * ((2 ^ 64 : Nat) : ℝ) := by
          field_simp [ne_of_gt h64_pos]; ring
        rw [h256_eq]; nlinarith only [hmul, hlhs, h1le, h64_pos]
      exact le_trans (mul_le_mul_of_nonneg_right h1 (le_of_lt h64_pos)) h2
    have hsq1 : Real.sqrt ((cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2 +
        144 * (((2 ^ 256 : Nat) : ℝ) - 1) * (T : ℝ) ^ 3 * (4981 / 5000 : ℝ) ^ (T / 4000)) / ((2 ^ 256 : Nat) : ℝ)) ≤
        (582134 / 1000000 : ℝ) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := by
      calc Real.sqrt _ ≤ Real.sqrt (((582134 / 1000000 : ℝ) ^ 2) / ((2 ^ 64 : Nat) : ℝ)) := Real.sqrt_le_sqrt hnum_le
        _ = Real.sqrt ((582134 / 1000000 : ℝ) ^ 2) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := Real.sqrt_div (by positivity) _
        _ = (582134 / 1000000 : ℝ) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := by rw [Real.sqrt_sq (by norm_num)]
    have hsum : Real.sqrt ((cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2 +
        144 * (((2 ^ 256 : Nat) : ℝ) - 1) * (T : ℝ) ^ 3 * (4981 / 5000 : ℝ) ^ (T / 4000)) / ((2 ^ 256 : Nat) : ℝ)) +
        Real.sqrt (2 / ((2 ^ 256 : Nat) : ℝ)) ≤
        ((582134 / 1000000 : ℝ) + (1 / 1000000 : ℝ)) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := by
      calc Real.sqrt ((cDeep339 * (T : ℝ) ^ 3 + 2 ^ 30 * (T : ℝ) ^ 2 +
              144 * (((2 ^ 256 : Nat) : ℝ) - 1) * (T : ℝ) ^ 3 * (4981 / 5000 : ℝ) ^ (T / 4000)) / ((2 ^ 256 : Nat) : ℝ)) +
            Real.sqrt (2 / ((2 ^ 256 : Nat) : ℝ))
          ≤ (582134 / 1000000 : ℝ) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) +
            (1 / 1000000 : ℝ) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := add_le_add hsq1 hsq2
        _ = ((582134 / 1000000 : ℝ) + (1 / 1000000 : ℝ)) / Real.sqrt ((2 ^ 64 : Nat) : ℝ) := (add_div _ _ _).symm
    have hsq_all := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsum 2
    have hrhs_sq : (((582134 / 1000000 : ℝ) + (1 / 1000000 : ℝ)) / Real.sqrt ((2 ^ 64 : Nat) : ℝ)) ^ 2 =
        ((582134 / 1000000 : ℝ) + (1 / 1000000 : ℝ)) ^ 2 / ((2 ^ 64 : Nat) : ℝ) := by
      rw [div_pow, Real.sq_sqrt (le_of_lt h64_pos)]
    rw [hrhs_sq] at hsq_all
    have hnum_ok : ((582134 / 1000000 : ℝ) + (1 / 1000000 : ℝ)) ^ 2 ≤ 338885 / 1000000 := by norm_num
    exact le_trans hdeep (le_trans hsq_all (div_le_div_of_nonneg_right hnum_ok (le_of_lt h64_pos)))

end QROMExactConstants.EndToEndAllT342AndDeepRegime2Below339
