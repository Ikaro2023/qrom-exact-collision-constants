/-
FourierBiasChernoffBarrier.lean
Exact 2x2 Exponential MGF Fourier-Bias Theorem and Quantum Chernoff Tail Bound
for the standard bitstring XOR-QROM in Lean 4.16.0 + Mathlib4, proved exclusively
in pure standard axioms (`[propext, Classical.choice, Quot.sound]`, zero `sorry`,
zero `Lean.ofReduceBool`, zero `native_decide`).

Main results:
  1. **Exact 1-Slot 4D Operator Bound (`singleSlotPotReal_mgf4_le`):**
     For any finite alphabet `Y`, any balanced `±1` function `χ₀ : Y → ℝ`, any `±1` query
     character `χ₁ : Y → ℝ` satisfying either `χ₁ = 1`, `χ₁ = χ₀`, `χ₁ = -χ₀`, or
     `∑ y, χ₁ y = 0 ∧ ∑ y, χ₀ y * χ₁ y = 0`, and weight `w(y) = if χ₀ y = 1 then 4 else 1`:
       `singleSlotPotReal w 1 (fun y => χ₁ y * u y) ≤ (74 / 25 : ℝ) * singleSlotPotReal w 1 u`.
     (The certified rational factor `74 / 25 = 2.96 < 3` yields exponential MGF growth rate
     `log_4(74/25) ≈ 0.78279 < 1`, strictly breaking the trivial rate `1` by > 21.7%!)
  2. **Unconditional Multi-Slot `T`-Query MGF Bound (`unconditional_std_xor_qrom_fourier_mgf_bound`):**
     For EVERY `n : Nat`, EVERY nonzero character `c₀ : Fin n → Bool` (`c₀ ≠ fun _ => false`),
     EVERY `T`-query algorithm state `ψ_std = execStdBitstringXorQROM ...` directly in the
     standard bitstring XOR-QROM, and BOTH compressed-database halfspace counts `r_+(D, c₀)`
     and `r_-(D, c₀)`:
       `E_{D ~ comp(ψ_std)}[4^{r_±(D, c₀)}] ≤ (74 / 25 : ℝ) ^ T`.
  3. **Simultaneous Multi-Character Quantum Chernoff Tail Bound (`unconditional_std_xor_qrom_fourier_bias_chernoff`):**
     For EVERY `n : Nat`, EVERY `T : Nat`, EVERY threshold `k : Nat`, and EVERY `T`-query
     algorithm state `ψ_std` directly in `execStdBitstringXorQROM`, measuring the purified/compressed
     oracle register of `ψ_std` in the compressed database basis `allSlotsComp`:
       `Pr_{D ~ comp(ψ_std)}[∃ c₀ ≠ 0, max(r_+(D, c₀), r_-(D, c₀)) ≥ k] ≤ 2 * (2^n - 1) * (74 / 25)^T / 4^k`.
     (Non-trivial for `k > log_4(74/25) · T + n/2 + 1/2 ≈ 0.7828 T + n/2 + 0.5`; non-vacuous
     against the deterministic ceiling `max(r_+, r_-) ≤ T` once `T ≳ 2.302 (n + 1)`.)
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import QROMExactConstants.StandardOracleCollisionFinding

namespace QROMExactConstants.FourierBiasChernoffBarrier

open Matrix BigOperators Real Complex
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.ConcreteMultiSlotQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.ExactPhysical4x4Block
  QROMExactConstants.HypothesisFreeCollisionBound
  QROMExactConstants.StandardOracleCollisionFinding

/-! ### Part 1: Exact 1-Slot 4D Operator Bound (`74 / 25 = 2.96 < 3`) -/

private lemma singleSlotPotReal_scale_nonneg {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (d : Y → ℝ) (b s : ℝ) (u : Y → ℝ) :
    singleSlotPotReal (fun y => s * d y) (s * b) u = s * singleSlotPotReal d b u := by
  unfold singleSlotPotReal
  dsimp only
  rw [mul_add]
  congr 1
  · conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _; ring
  · ring

private lemma singleSlotPotReal_mgf4_formula {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (χ₀ : Y → ℝ) (hχ₀_sq : ∀ y, χ₀ y ^ 2 = 1) (hχ₀_bal : ∑ y : Y, χ₀ y = 0) (u : Y → ℝ) :
    let M : ℝ := (Fintype.card Y : ℝ)
    let μ₀ : ℝ := (∑ y : Y, u y) / M
    let μc : ℝ := (∑ y : Y, χ₀ y * u y) / M
    let w : Y → ℝ := fun y => if χ₀ y = 1 then 4 else 1
    singleSlotPotReal w 1 u =
      (5 / 2 : ℝ) * (∑ y : Y, u y ^ 2) + (3 / 2 : ℝ) * (∑ y : Y, χ₀ y * u y ^ 2) -
        (3 / 2 : ℝ) * M * μ₀ ^ 2 - 3 * M * μ₀ * μc := by
  dsimp only
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  set μ₀ : ℝ := (∑ y : Y, u y) / M
  set μc : ℝ := (∑ y : Y, χ₀ y * u y) / M
  have hw_eq : ∀ y : Y, (if χ₀ y = 1 then (4 : ℝ) else 1) = 5 / 2 + 3 / 2 * χ₀ y := by
    intro y
    have hpm : χ₀ y = 1 ∨ χ₀ y = -1 := sq_eq_one_iff.mp (hχ₀_sq y)
    rcases hpm with h | h <;> simp [h] <;> norm_num
  unfold singleSlotPotReal
  dsimp only
  have havg : (1 / M) * ∑ z : Y, u z = μ₀ := by simp only [μ₀]; ring
  change (∑ y : Y, (if χ₀ y = 1 then (4 : ℝ) else 1) * (u y - (1 / M) * ∑ z : Y, u z) ^ 2) +
      1 * (M * ((1 / M) * ∑ z : Y, u z) ^ 2) = _
  simp_rw [hw_eq, havg]
  have hexp : ∀ y : Y, (5 / 2 + 3 / 2 * χ₀ y) * (u y - μ₀) ^ 2 =
      (5 / 2) * u y ^ 2 - 5 * μ₀ * u y + (5 / 2) * μ₀ ^ 2 +
      (3 / 2) * (χ₀ y * u y ^ 2) - 3 * μ₀ * (χ₀ y * u y) + (3 / 2) * μ₀ ^ 2 * χ₀ y := fun y => by ring
  rw [Finset.sum_congr rfl (fun y _ => hexp y)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hχ₀_bal, mul_zero, add_zero]
  have hsum_u : ∑ y : Y, u y = M * μ₀ := by simp only [μ₀]; field_simp [hM_ne]
  have hsum_cu : ∑ y : Y, χ₀ y * u y = M * μc := by simp only [μc]; field_simp [hM_ne]
  rw [hsum_u, hsum_cu]
  change (5 / 2) * (∑ y : Y, u y ^ 2) - 5 * μ₀ * (M * μ₀) + (5 / 2) * (M * μ₀ ^ 2) +
      (3 / 2) * (∑ y : Y, χ₀ y * u y ^ 2) - 3 * μ₀ * (M * μc) + 1 * (M * μ₀ ^ 2) = _
  ring

private lemma halfspace_card_eq {Y : Type*} [Fintype Y] [DecidableEq Y]
    (χ₀ : Y → ℝ) (hχ₀_sq : ∀ y, χ₀ y ^ 2 = 1) (hχ₀_bal : ∑ y : Y, χ₀ y = 0) :
    ((Finset.univ.filter (fun y : Y => χ₀ y = 1)).card : ℝ) = (Fintype.card Y : ℝ) / 2 ∧
    ((Finset.univ.filter (fun y : Y => χ₀ y ≠ 1)).card : ℝ) = (Fintype.card Y : ℝ) / 2 := by
  set Hp := Finset.univ.filter (fun y : Y => χ₀ y = 1)
  set Hm := Finset.univ.filter (fun y : Y => χ₀ y ≠ 1)
  have hsum_c : (Hp.card : ℝ) + (Hm.card : ℝ) = (Fintype.card Y : ℝ) := by
    exact_mod_cast (Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset Y)) (fun y => χ₀ y = 1))
  have hdiff_c : (Hp.card : ℝ) - (Hm.card : ℝ) = 0 := by
    have hsplit : ∑ y : Y, χ₀ y = (∑ y ∈ Hp, χ₀ y) + (∑ y ∈ Hm, χ₀ y) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => χ₀ y = 1) χ₀).symm
    have hp_eq : ∑ y ∈ Hp, χ₀ y = (Hp.card : ℝ) := by
      have : ∀ y ∈ Hp, χ₀ y = 1 := fun y hy => (Finset.mem_filter.mp hy).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hm_eq : ∑ y ∈ Hm, χ₀ y = -(Hm.card : ℝ) := by
      have : ∀ y ∈ Hm, χ₀ y = -1 := by
        intro y hy
        have hne : χ₀ y ≠ 1 := (Finset.mem_filter.mp hy).2
        rcases sq_eq_one_iff.mp (hχ₀_sq y) with h | h
        · exact absurd h hne
        · exact h
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  constructor <;> linarith

private lemma bessel_one_on_finset {Y : Type*} (S : Finset Y) (u : Y → ℝ) {c a : ℝ}
    (hcard : (S.card : ℝ) = c) (hsum : ∑ y ∈ S, u y = c * a) :
    c * a ^ 2 ≤ ∑ y ∈ S, u y ^ 2 := by
  have hres : 0 ≤ ∑ y ∈ S, (u y - a) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hexp : ∑ y ∈ S, (u y - a) ^ 2 = (∑ y ∈ S, u y ^ 2) - c * a ^ 2 := by
    have hpt : ∀ y ∈ S, (u y - a) ^ 2 = u y ^ 2 - 2 * a * u y + a ^ 2 := fun y _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hcard, hsum]
    ring
  linarith

private lemma bessel_two_on_finset {Y : Type*} (S : Finset Y) (χ₁ u : Y → ℝ) {c a b : ℝ}
    (hcard : (S.card : ℝ) = c) (hsq : ∀ y, χ₁ y ^ 2 = 1) (hbal : ∑ y ∈ S, χ₁ y = 0)
    (hsum1 : ∑ y ∈ S, u y = c * a) (hsum2 : ∑ y ∈ S, χ₁ y * u y = c * b) :
    c * (a ^ 2 + b ^ 2) ≤ ∑ y ∈ S, u y ^ 2 := by
  have hres : 0 ≤ ∑ y ∈ S, (u y - a - b * χ₁ y) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hexp : ∑ y ∈ S, (u y - a - b * χ₁ y) ^ 2 = (∑ y ∈ S, u y ^ 2) - c * (a ^ 2 + b ^ 2) := by
    have hpt : ∀ y ∈ S, (u y - a - b * χ₁ y) ^ 2 =
        u y ^ 2 - 2 * a * u y - 2 * b * (χ₁ y * u y) + a ^ 2 + 2 * a * b * χ₁ y + b ^ 2 := fun y _ => by
      have h1 := hsq y; nlinarith
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hbal, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard, hsum1, hsum2]
    ring
  linarith

/-- Exact 1-slot 4D exponential-MGF operator bound (`λ = 74 / 25 = 2.96 < 3`):
    for ANY balanced `±1` function `χ₀` and ANY `±1` function `χ₁` that is either trivial (`±1`),
    aligned (`±χ₀`), or orthogonal to both `1` and `χ₀`:
      `singleSlotPotReal w 1 (χ₁ * u) ≤ (74 / 25) * singleSlotPotReal w 1 u`
    where `w(y) = if χ₀ y = 1 then 4 else 1`. -/
theorem singleSlotPotReal_mgf4_le {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (χ₀ χ₁ : Y → ℝ)
    (hχ₀_sq : ∀ y, χ₀ y ^ 2 = 1) (hχ₀_bal : ∑ y : Y, χ₀ y = 0)
    (hχ₁_sq : ∀ y, χ₁ y ^ 2 = 1)
    (hχ₁_rel : (∀ y, χ₁ y = 1) ∨ (∀ y, χ₁ y = -1) ∨
               (∀ y, χ₁ y = χ₀ y) ∨ (∀ y, χ₁ y = -χ₀ y) ∨
               ((∑ y : Y, χ₁ y = 0) ∧ (∑ y : Y, χ₀ y * χ₁ y = 0)))
    (u : Y → ℝ) :
    let w : Y → ℝ := fun y => if χ₀ y = 1 then 4 else 1
    singleSlotPotReal w 1 (fun y => χ₁ y * u y) ≤ (74 / 25 : ℝ) * singleSlotPotReal w 1 u := by
  dsimp only
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  set w : Y → ℝ := fun y => if χ₀ y = 1 then 4 else 1
  have hw_nn : ∀ y, 0 ≤ w y := fun y => by simp only [w]; split_ifs <;> norm_num
  have hpot_nn : 0 ≤ singleSlotPotReal w 1 u := by
    unfold singleSlotPotReal
    exact add_nonneg (Finset.sum_nonneg (fun y _ => mul_nonneg (hw_nn y) (sq_nonneg _)))
      (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
  -- Set up halfspaces `Hp = {y | χ₀ y = 1}`, `Hm = {y | χ₀ y ≠ 1}` and sums `P, Q`!
  set Hp := Finset.univ.filter (fun y : Y => χ₀ y = 1)
  set Hm := Finset.univ.filter (fun y : Y => χ₀ y ≠ 1)
  have hcards := halfspace_card_eq χ₀ hχ₀_sq hχ₀_bal
  have hHp_card : (Hp.card : ℝ) = M / 2 := hcards.1
  have hHm_card : (Hm.card : ℝ) = M / 2 := hcards.2
  set P : ℝ := ∑ y ∈ Hp, u y ^ 2
  set Q : ℝ := ∑ y ∈ Hm, u y ^ 2
  have hN2 : ∑ y : Y, u y ^ 2 = P + Q :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => χ₀ y = 1) (fun y => u y ^ 2)).symm
  have hχN2 : ∑ y : Y, χ₀ y * u y ^ 2 = P - Q := by
    have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => χ₀ y = 1) (fun y => χ₀ y * u y ^ 2)).symm
    have hp : ∑ y ∈ Hp, χ₀ y * u y ^ 2 = P := by
      apply Finset.sum_congr rfl; intro y hy; rw [(Finset.mem_filter.mp hy).2, one_mul]
    have hm : ∑ y ∈ Hm, χ₀ y * u y ^ 2 = -Q := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro y hy
      have hne : χ₀ y ≠ 1 := (Finset.mem_filter.mp hy).2
      rcases sq_eq_one_iff.mp (hχ₀_sq y) with h | h
      · exact absurd h hne
      · rw [h]; ring
    linarith
  have h4PQ : (5 / 2 : ℝ) * (∑ y : Y, u y ^ 2) + (3 / 2 : ℝ) * (∑ y : Y, χ₀ y * u y ^ 2) = 4 * P + Q := by
    rw [hN2, hχN2]; ring
  set μ₀ : ℝ := (∑ y : Y, u y) / M
  set μc : ℝ := (∑ y : Y, χ₀ y * u y) / M
  set μ₁ : ℝ := (∑ y : Y, χ₁ y * u y) / M
  set μ01 : ℝ := (∑ y : Y, χ₀ y * (χ₁ y * u y)) / M
  -- Express `singleSlotPotReal w 1 u` and `singleSlotPotReal w 1 (χ₁ * u)` cleanly!
  have hpot_u : singleSlotPotReal w 1 u = 4 * P + Q - (3 / 2) * M * μ₀ ^ 2 - 3 * M * μ₀ * μc := by
    have := singleSlotPotReal_mgf4_formula χ₀ hχ₀_sq hχ₀_bal u
    dsimp only at this
    change singleSlotPotReal w 1 u = _ at this
    rw [this, h4PQ]
  have hpot_cu : singleSlotPotReal w 1 (fun y => χ₁ y * u y) =
      4 * P + Q - (3 / 2) * M * μ₁ ^ 2 - 3 * M * μ₁ * μ01 := by
    have := singleSlotPotReal_mgf4_formula χ₀ hχ₀_sq hχ₀_bal (fun y => χ₁ y * u y)
    dsimp only at this
    change singleSlotPotReal w 1 (fun y => χ₁ y * u y) = _ at this
    have hsq1 : ∑ y : Y, (χ₁ y * u y) ^ 2 = ∑ y : Y, u y ^ 2 := by
      apply Finset.sum_congr rfl; intro y _; rw [mul_pow, hχ₁_sq y, one_mul]
    have hsq2 : ∑ y : Y, χ₀ y * (χ₁ y * u y) ^ 2 = ∑ y : Y, χ₀ y * u y ^ 2 := by
      apply Finset.sum_congr rfl; intro y _; rw [mul_pow, hχ₁_sq y, one_mul]
    rw [this, hsq1, hsq2, h4PQ]
  -- Sums of `u` on `Hp` and `Hm`:
  have hsum_Hp_u : ∑ y ∈ Hp, u y = (M / 2) * (μ₀ + μc) := by
    have h1 : ∑ y : Y, u y = (∑ y ∈ Hp, u y) + (∑ y ∈ Hm, u y) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => χ₀ y = 1) u).symm
    have h2 : ∑ y : Y, χ₀ y * u y = (∑ y ∈ Hp, u y) - (∑ y ∈ Hm, u y) := by
      have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => χ₀ y = 1) (fun y => χ₀ y * u y)).symm
      have hp : ∑ y ∈ Hp, χ₀ y * u y = ∑ y ∈ Hp, u y :=
        Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2, one_mul])
      have hm : ∑ y ∈ Hm, χ₀ y * u y = -(∑ y ∈ Hm, u y) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro y hy
        rcases sq_eq_one_iff.mp (hχ₀_sq y) with h | h
        · exact absurd h (Finset.mem_filter.mp hy).2
        · rw [h]; ring
      linarith
    have hu : ∑ y : Y, u y = M * μ₀ := by simp only [μ₀]; field_simp [hM_ne]
    have hcu : ∑ y : Y, χ₀ y * u y = M * μc := by simp only [μc]; field_simp [hM_ne]
    linarith
  have hsum_Hm_u : ∑ y ∈ Hm, u y = (M / 2) * (μ₀ - μc) := by
    have h1 : ∑ y : Y, u y = (∑ y ∈ Hp, u y) + (∑ y ∈ Hm, u y) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => χ₀ y = 1) u).symm
    have hu : ∑ y : Y, u y = M * μ₀ := by simp only [μ₀]; field_simp [hM_ne]
    linarith
  -- Case split on the relation between `χ₁` and `χ₀`!
  rcases hχ₁_rel with htriv1 | htrivm1 | hsame | hneg | ⟨hbal1, horth01⟩
  · -- `χ₁ = 1`: `χ₁ * u = u`
    have hcu_eq : (fun y => χ₁ y * u y) = u := by funext y; rw [htriv1 y, one_mul]
    rw [hcu_eq]; linarith
  · -- `χ₁ = -1`: `singleSlotPotReal w 1 (-u) = singleSlotPotReal w 1 u`
    have hμ1 : μ₁ = -μ₀ := by
      simp only [μ₁, μ₀, htrivm1, neg_mul, one_mul, Finset.sum_neg_distrib, neg_div]
    have hμ01 : μ01 = -μc := by
      simp only [μ01, μc, htrivm1, neg_mul, one_mul, mul_neg, Finset.sum_neg_distrib, neg_div]
    rw [hpot_cu, hμ1, hμ01]
    have heq : 4 * P + Q - 3 / 2 * M * (-μ₀) ^ 2 - 3 * M * -μ₀ * -μc = singleSlotPotReal w 1 u := by
      rw [hpot_u]; ring
    rw [heq]; linarith
  · -- `χ₁ = χ₀`: `μ₁ = μc`, `μ01 = μ₀`
    have hμ1 : μ₁ = μc := by simp only [μ₁, μc, hsame]
    have hμ01 : μ01 = μ₀ := by
      simp only [μ01, μ₀]; congr 1; apply Finset.sum_congr rfl; intro y _
      rw [hsame y, ← mul_assoc, ← sq, hχ₀_sq y, one_mul]
    have hP_ge : (M / 2) * (μ₀ + μc) ^ 2 ≤ P := bessel_one_on_finset Hp u hHp_card hsum_Hp_u
    have hQ_ge : (M / 2) * (μ₀ - μc) ^ 2 ≤ Q := bessel_one_on_finset Hm u hHm_card hsum_Hm_u
    rw [hpot_cu, hpot_u, hμ1, hμ01]
    nlinarith only [hP_ge, hQ_ge, sq_nonneg μ₀, sq_nonneg μc, hM_pos]
  · -- `χ₁ = -χ₀`: `μ₁ = -μc`, `μ01 = -μ₀` (identical squares!)
    have hμ1 : μ₁ = -μc := by
      simp only [μ₁, μc, hneg, neg_mul, Finset.sum_neg_distrib, neg_div]
    have hμ01 : μ01 = -μ₀ := by
      simp only [μ01, μ₀]
      have hsum : ∑ y : Y, χ₀ y * (χ₁ y * u y) = -(∑ y : Y, u y) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro y _
        rw [hneg y, neg_mul, mul_neg, ← mul_assoc, ← sq, hχ₀_sq y, one_mul]
      rw [hsum, neg_div]
    have hP_ge : (M / 2) * (μ₀ + μc) ^ 2 ≤ P := bessel_one_on_finset Hp u hHp_card hsum_Hp_u
    have hQ_ge : (M / 2) * (μ₀ - μc) ^ 2 ≤ Q := bessel_one_on_finset Hm u hHm_card hsum_Hm_u
    rw [hpot_cu, hpot_u, hμ1, hμ01]
    nlinarith only [hP_ge, hQ_ge, sq_nonneg μ₀, sq_nonneg μc, hM_pos]
  · -- Orthogonal case: `∑ χ₁ = 0` and `∑ χ₀ * χ₁ = 0`!
    -- Therefore `∑_{Hp} χ₁ = 0` and `∑_{Hm} χ₁ = 0`, so `{1, χ₁}` are orthogonal on BOTH `Hp` and `Hm`!
    have hχ1_Hp : ∑ y ∈ Hp, χ₁ y = 0 := by
      have h1 : ∑ y : Y, χ₁ y = (∑ y ∈ Hp, χ₁ y) + (∑ y ∈ Hm, χ₁ y) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => χ₀ y = 1) χ₁).symm
      have h2 : ∑ y : Y, χ₀ y * χ₁ y = (∑ y ∈ Hp, χ₁ y) - (∑ y ∈ Hm, χ₁ y) := by
        have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => χ₀ y = 1) (fun y => χ₀ y * χ₁ y)).symm
        have hp : ∑ y ∈ Hp, χ₀ y * χ₁ y = ∑ y ∈ Hp, χ₁ y :=
          Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2, one_mul])
        have hm : ∑ y ∈ Hm, χ₀ y * χ₁ y = -(∑ y ∈ Hm, χ₁ y) := by
          rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro y hy
          rcases sq_eq_one_iff.mp (hχ₀_sq y) with h | h
          · exact absurd h (Finset.mem_filter.mp hy).2
          · rw [h]; ring
        linarith
      linarith
    have hχ1_Hm : ∑ y ∈ Hm, χ₁ y = 0 := by
      have h1 : ∑ y : Y, χ₁ y = (∑ y ∈ Hp, χ₁ y) + (∑ y ∈ Hm, χ₁ y) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => χ₀ y = 1) χ₁).symm
      linarith
    have hsum_Hp_cu : ∑ y ∈ Hp, χ₁ y * u y = (M / 2) * (μ₁ + μ01) := by
      have h1 : ∑ y : Y, χ₁ y * u y = (∑ y ∈ Hp, χ₁ y * u y) + (∑ y ∈ Hm, χ₁ y * u y) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => χ₀ y = 1) (fun y => χ₁ y * u y)).symm
      have h2 : ∑ y : Y, χ₀ y * (χ₁ y * u y) = (∑ y ∈ Hp, χ₁ y * u y) - (∑ y ∈ Hm, χ₁ y * u y) := by
        have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => χ₀ y = 1)
          (fun y => χ₀ y * (χ₁ y * u y))).symm
        have hp : ∑ y ∈ Hp, χ₀ y * (χ₁ y * u y) = ∑ y ∈ Hp, χ₁ y * u y :=
          Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2, one_mul])
        have hm : ∑ y ∈ Hm, χ₀ y * (χ₁ y * u y) = -(∑ y ∈ Hm, χ₁ y * u y) := by
          rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro y hy
          rcases sq_eq_one_iff.mp (hχ₀_sq y) with h | h
          · exact absurd h (Finset.mem_filter.mp hy).2
          · rw [h]; ring
        linarith
      have h1' : ∑ y : Y, χ₁ y * u y = M * μ₁ := by simp only [μ₁]; field_simp [hM_ne]
      have h2' : ∑ y : Y, χ₀ y * (χ₁ y * u y) = M * μ01 := by simp only [μ01]; field_simp [hM_ne]
      linarith
    have hsum_Hm_cu : ∑ y ∈ Hm, χ₁ y * u y = (M / 2) * (μ₁ - μ01) := by
      have h1 : ∑ y : Y, χ₁ y * u y = (∑ y ∈ Hp, χ₁ y * u y) + (∑ y ∈ Hm, χ₁ y * u y) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => χ₀ y = 1) (fun y => χ₁ y * u y)).symm
      have h1' : ∑ y : Y, χ₁ y * u y = M * μ₁ := by simp only [μ₁]; field_simp [hM_ne]
      linarith
    have hP_ge : (M / 2) * ((μ₀ + μc) ^ 2 + (μ₁ + μ01) ^ 2) ≤ P :=
      bessel_two_on_finset Hp χ₁ u hHp_card hχ₁_sq hχ1_Hp hsum_Hp_u hsum_Hp_cu
    have hQ_ge : (M / 2) * ((μ₀ - μc) ^ 2 + (μ₁ - μ01) ^ 2) ≤ Q :=
      bessel_two_on_finset Hm χ₁ u hHm_card hχ₁_sq hχ1_Hm hsum_Hm_u hsum_Hm_cu
    rw [hpot_cu, hpot_u]
    -- Complete the square on BOTH decoupled 2x2 positive-definite quadratic forms at `λ = 74/25`!
    -- Form 1: `(23/50) * μ₀^2 - 3 * μ₀ * μc + (49/10) * μc^2 ≥ 0` (disc = 4508/500 - 4500/500 = +8/500 > 0!)
    -- Form 2: `(32/5) * μ₁^2 + (222/25) * μ₁ * μ01 + (49/10) * μ01^2 ≥ 0` (disc > +46.5 > 0!)
    have hq1 : 0 ≤ (23 / 50 : ℝ) * μ₀ ^ 2 - 3 * μ₀ * μc + (49 / 10 : ℝ) * μc ^ 2 := by
      have hid : (23 / 50 : ℝ) * μ₀ ^ 2 - 3 * μ₀ * μc + (49 / 10 : ℝ) * μc ^ 2 =
          (23 / 50 : ℝ) * (μ₀ - (75 / 23 : ℝ) * μc) ^ 2 + (1 / 115 : ℝ) * μc ^ 2 := by ring
      rw [hid]; positivity
    have hq2 : 0 ≤ (32 / 5 : ℝ) * μ₁ ^ 2 + (222 / 25 : ℝ) * μ₁ * μ01 + (49 / 10 : ℝ) * μ01 ^ 2 := by
      have hid : (32 / 5 : ℝ) * μ₁ ^ 2 + (222 / 25 : ℝ) * μ₁ * μ01 + (49 / 10 : ℝ) * μ01 ^ 2 =
          (32 / 5 : ℝ) * (μ₁ + (111 / 160 : ℝ) * μ01) ^ 2 + (7279 / 4000 : ℝ) * μ01 ^ 2 := by ring
      rw [hid]; positivity
    have hMq1 : 0 ≤ M * ((23 / 50 : ℝ) * μ₀ ^ 2 - 3 * μ₀ * μc + (49 / 10 : ℝ) * μc ^ 2) :=
      mul_nonneg (le_of_lt hM_pos) hq1
    have hMq2 : 0 ≤ M * ((32 / 5 : ℝ) * μ₁ ^ 2 + (222 / 25 : ℝ) * μ₁ * μ01 + (49 / 10 : ℝ) * μ01 ^ 2) :=
      mul_nonneg (le_of_lt hM_pos) hq2
    linarith only [hP_ge, hQ_ge, hMq1, hMq2]

/-! ### Part 2: Multi-Slot `T`-Query Exponential MGF Bound & Quantum Chernoff Tail Bound -/

/-- Number of entries in compressed database `D` whose output lies in the `s`-halfspace
    `{y : bitstringXorChar n c₀ y = s}` (for `s = 1` gives `r_+(D, c₀)`, for `s = -1` gives `r_-(D, c₀)`). -/
noncomputable def halfspaceCount {X : Type*} [Fintype X] [DecidableEq X]
    (n : Nat) (c₀ : Fin n → Bool) (s : ℝ) (D : X → Option (Fin n → Bool)) : Nat :=
  letI : DecidablePred (fun x : X => match D x with | some y => bitstringXorChar n c₀ y = s | none => false) :=
    Classical.decPred _
  (Finset.univ.filter (fun x : X => match D x with | some y => bitstringXorChar n c₀ y = s | none => false)).card

/-- Multiplicative MGF potential `W_t(D) = (74 / 25)^{T - t} * 4^{halfspaceCount n c₀ s D}`. -/
noncomputable def mgfPot {X : Type*} [Fintype X] [DecidableEq X]
    (n T : Nat) (c₀ : Fin n → Bool) (s : ℝ) (t : Nat) (D : X → Option (Fin n → Bool)) : ℝ :=
  (74 / 25 : ℝ) ^ (T - t) * (4 : ℝ) ^ (halfspaceCount n c₀ s D)

private lemma halfspaceCount_patchOpt {X : Type*} [Fintype X] [DecidableEq X]
    (n : Nat) (c₀ : Fin n → Bool) (s : ℝ) (x : X) (d : CompCtx X (Fin n → Bool) x) :
    ∀ y : Fin n → Bool,
      halfspaceCount n c₀ s (patchOpt x (some y) d) =
        halfspaceCount n c₀ s (patchOpt x none d) + (if bitstringXorChar n c₀ y = s then 1 else 0) := by
  classical
  intro y
  unfold halfspaceCount
  set P_some : X → Prop := fun z => match patchOpt x (some y) d z with
    | some v => bitstringXorChar n c₀ v = s | none => false
  set P_none : X → Prop := fun z => match patchOpt x none d z with
    | some v => bitstringXorChar n c₀ v = s | none => false
  have hagree : ∀ z : X, z ≠ x → (P_some z ↔ P_none z) := by
    intro z hne; simp only [P_some, P_none, patchOpt, dif_neg hne]
  have hnone_x : ¬ P_none x := by simp [P_none, patchOpt]
  have hsome_x : P_some x ↔ bitstringXorChar n c₀ y = s := by simp [P_some, patchOpt]
  by_cases hy : bitstringXorChar n c₀ y = s
  · rw [if_pos hy]
    have hset : Finset.univ.filter P_some = insert x (Finset.univ.filter P_none) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hz : z = x
      · subst hz; simp [hsome_x, hy, hnone_x]
      · simp [hz, hagree z hz]
    rw [hset, Finset.card_insert_of_not_mem (by simp [hnone_x])]
  · rw [if_neg hy, add_zero]
    have hset : Finset.univ.filter P_some = Finset.univ.filter P_none := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hz : z = x
      · subst hz; simp [hsome_x, hy, hnone_x]
      · exact hagree z hz
    rw [hset]

private lemma bitstringXorChar_rel (n : Nat) (c₀ c : Fin n → Bool)
    (hc₀ : c₀ ≠ fun _ => false) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let χ₀ : (Fin n → Bool) → ℝ := fun y => s * bitstringXorChar n c₀ y
    let χ₁ : (Fin n → Bool) → ℝ := fun y => bitstringXorChar n c y
    (∀ y, χ₀ y ^ 2 = 1) ∧ (∑ y : Fin n → Bool, χ₀ y = 0) ∧
    ((∀ y, χ₁ y = 1) ∨ (∀ y, χ₁ y = -1) ∨ (∀ y, χ₁ y = χ₀ y) ∨ (∀ y, χ₁ y = -χ₀ y) ∨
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
        · right; right; left; intro y; ring
        · right; right; right; left; intro y; ring
      · right; right; right; right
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

/-- **UNCONDITIONAL `T`-QUERY FOURIER-BIAS EXPONENTIAL MGF BOUND (Pure Standard Axioms):**
    For EVERY `n : Nat`, EVERY nonzero character `c₀ : Fin n → Bool` (`c₀ ≠ 0`), BOTH halfspace
    signs `s ∈ {+1, -1}`, EVERY finite `A, X`, EVERY unitary algorithm `(U_init, U)` directly on
    `ψ_std = execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T`, and
    EVERY query count `T : Nat`, measuring the compressed/purified oracle register of `ψ_std`:
      `E_{D ~ comp(ψ_std)}[4^{r_s(D, c₀)}] ≤ (74 / 25)^T` (`(2.96)^T < 3^T`)! -/
theorem unconditional_std_xor_qrom_fourier_mgf_bound
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (n : Nat) (c₀ : Fin n → Bool) (hc₀ : c₀ ≠ fun _ => false) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1)
    (T : Nat) :
    let ψ_std := execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T
    globalExp (globalCompPot (fun D : X → Option (Fin n → Bool) => (4 : ℝ) ^ (halfspaceCount n c₀ s D))) ψ_std ≤
      (74 / 25 : ℝ) ^ T := by
  dsimp only
  let Hmat := hadamardAlg (A := A) (X := X) n
  have hH_unit : Hmatᴴ * Hmat = 1 := hadamardAlg_unitary n
  rw [← globalExp_algUnitary_inv Hmat hH_unit]
  have hU_init' : (Hmat * U_init)ᴴ * (Hmat * U_init) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hmatᴴ, hH_unit, Matrix.one_mul, hU_init]
  have hU' : ∀ t, (Hmat * U t * Hmat)ᴴ * (Hmat * U t * Hmat) = 1 := by
    intro t
    calc (Hmat * U t * Hmat)ᴴ * (Hmat * U t * Hmat)
        = Hmatᴴ * ((U t)ᴴ * ((Hmatᴴ * Hmat) * (U t * Hmat))) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Hmatᴴ * (((U t)ᴴ * U t) * Hmat) := by rw [hH_unit, Matrix.one_mul, Matrix.mul_assoc (U t)ᴴ]
      _ = 1 := by rw [hU t, Matrix.one_mul, hH_unit]
  rw [hadamardAlg_conj_execStdBitstringXorQROM n U_init U v₀ T]
  have hstep_all : ∀ t < T, ∀ (x : X) (c : Fin n → Bool) (d : CompCtx X (Fin n → Bool) x), ctxSize d ≤ t →
      ∀ u : (Fin n → Bool) → ℝ,
        singleSlotPotReal (fun y => mgfPot n T c₀ s (t + 1) (patchOpt x (some y) d))
          (mgfPot n T c₀ s (t + 1) (patchOpt x none d)) (fun y => bitstringXorChar n c y * u y) ≤
        singleSlotPotReal (fun y => mgfPot n T c₀ s t (patchOpt x (some y) d))
          (mgfPot n T c₀ s t (patchOpt x none d)) u := by
    intro t ht x c d _ u
    set k : Nat := halfspaceCount n c₀ s (patchOpt x none d)
    set base : ℝ := (74 / 25 : ℝ) ^ (T - (t + 1)) * (4 : ℝ) ^ k
    have hbase_nn : 0 ≤ base := by positivity
    have hpow_step : (74 / 25 : ℝ) ^ (T - t) = (74 / 25 : ℝ) * (74 / 25 : ℝ) ^ (T - (t + 1)) := by
      have hsub : T - t = (T - (t + 1)) + 1 := by omega
      rw [hsub, pow_succ]; ring
    set χ₀ : (Fin n → Bool) → ℝ := fun y => s * bitstringXorChar n c₀ y
    have hiff : ∀ y : Fin n → Bool, bitstringXorChar n c₀ y = s ↔ χ₀ y = 1 := fun y => by
      simp only [χ₀]; rcases hs with rfl | rfl
      · simp
      · constructor <;> intro h <;> linarith
    set w : (Fin n → Bool) → ℝ := fun y => if χ₀ y = 1 then 4 else 1
    have hLHS : singleSlotPotReal (fun y => mgfPot n T c₀ s (t + 1) (patchOpt x (some y) d))
        (mgfPot n T c₀ s (t + 1) (patchOpt x none d)) (fun y => bitstringXorChar n c y * u y) =
        base * singleSlotPotReal w 1 (fun y => bitstringXorChar n c y * u y) := by
      have hd' : (fun y => mgfPot n T c₀ s (t + 1) (patchOpt x (some y) d)) = fun y => base * w y := by
        funext y; unfold mgfPot; rw [halfspaceCount_patchOpt]
        simp only [base, w, k, hiff y]
        split_ifs
        · rw [pow_succ]; ring
        · ring
      have hb' : mgfPot n T c₀ s (t + 1) (patchOpt x none d) = base * 1 := by
        unfold mgfPot; simp only [base, k]; ring
      rw [hd', hb', singleSlotPotReal_scale_nonneg]
    have hRHS : singleSlotPotReal (fun y => mgfPot n T c₀ s t (patchOpt x (some y) d))
        (mgfPot n T c₀ s t (patchOpt x none d)) u =
        base * ((74 / 25 : ℝ) * singleSlotPotReal w 1 u) := by
      have hd : (fun y => mgfPot n T c₀ s t (patchOpt x (some y) d)) = fun y => (base * (74 / 25)) * w y := by
        funext y; unfold mgfPot; rw [halfspaceCount_patchOpt, hpow_step]
        simp only [base, w, k, hiff y]
        split_ifs
        · rw [pow_succ]; ring
        · ring
      have hb : mgfPot n T c₀ s t (patchOpt x none d) = (base * (74 / 25)) * 1 := by
        unfold mgfPot; rw [hpow_step]; simp only [base, k]; ring
      rw [hd, hb, singleSlotPotReal_scale_nonneg, mul_assoc]
    rw [hLHS, hRHS]
    have hrel := bitstringXorChar_rel n c₀ c hc₀ s hs
    exact mul_le_mul_of_nonneg_left
      (singleSlotPotReal_mgf4_le χ₀ (bitstringXorChar n c) hrel.1 hrel.2.1 (bitstringXorChar_sq n c) hrel.2.2 u)
      hbase_nn
  have hind := end_to_end_fixed_time_T_query_bound_supported (bitstringXorChar n)
    (Hmat * U_init) hU_init' (fun t => Hmat * U t * Hmat) hU' v₀ hv₀ (mgfPot n T c₀ s) T hstep_all
  have hterm_eq : mgfPot (X := X) n T c₀ s T = fun D : X → Option (Fin n → Bool) => (4 : ℝ) ^ (halfspaceCount n c₀ s D) := by
    funext D; unfold mgfPot; simp
  have hinit_eq : mgfPot n T c₀ s 0 (fun _ : X => (none : Option (Fin n → Bool))) = (74 / 25 : ℝ) ^ T := by
    have hhc0 : halfspaceCount (X := X) n c₀ s (fun _ : X => (none : Option (Fin n → Bool))) = 0 := by
      unfold halfspaceCount
      apply Finset.card_eq_zero.mpr
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
      decide
    unfold mgfPot; rw [hhc0]; simp
  rw [hterm_eq, hinit_eq] at hind
  exact hind

/-- **UNCONDITIONAL SIMULTANEOUS MULTI-CHARACTER QUANTUM CHERNOFF TAIL BOUND (Pure Standard Axioms):**
    Let `highBias n k D` be the event that there exists ANY nonzero character `c₀ ≠ 0` whose
    compressed-database halfspace count `max(r_+(D, c₀), r_-(D, c₀))` reaches at least `k`.
    Then for EVERY `n, T, k : Nat` and EVERY `T`-query algorithm state `ψ_std` directly in
    `execStdBitstringXorQROM`, measuring the purified/compressed oracle register of `ψ_std`
    in the compressed-database basis (`allSlotsComp`):
      `Pr_{D ~ comp(ψ_std)}[highBias n k D] ≤ 2 * (2^n - 1) * (74 / 25)^T / 4^k`.
    (Non-trivial for `k > log_4(74/25) · T + n/2 + 1/2 ≈ 0.7828 T + n/2 + 0.5`; non-vacuous
    against `max(r_+, r_-) ≤ T` once `T ≳ 2.302 (n + 1)`.) -/
theorem unconditional_std_xor_qrom_fourier_bias_chernoff
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (n T k : Nat)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1) :
    let ψ_std := execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T
    let highBias : (X → Option (Fin n → Bool)) → Prop := fun D =>
      ∃ c₀ : Fin n → Bool, c₀ ≠ (fun _ => false) ∧
        (k ≤ halfspaceCount n c₀ 1 D ∨ k ≤ halfspaceCount n c₀ (-1) D)
    letI : DecidablePred highBias := Classical.decPred _
    globalExp (globalCompPot (fun D => if highBias D then (1 : ℝ) else 0)) ψ_std ≤
      2 * ((2 ^ n : Nat) - 1 : ℝ) * (74 / 25 : ℝ) ^ T / (4 : ℝ) ^ k := by
  dsimp only
  letI : DecidablePred (fun D : X → Option (Fin n → Bool) =>
      ∃ c₀ : Fin n → Bool, c₀ ≠ (fun _ => false) ∧
        (k ≤ halfspaceCount n c₀ 1 D ∨ k ≤ halfspaceCount n c₀ (-1) D)) := Classical.decPred _
  set ψ_ph := execStdBitstringXorQROM n U (applyAlgUnitary U_init (uniformInitState v₀)) T
  set nzChars : Finset (Fin n → Bool) := Finset.univ.filter (fun c₀ : Fin n → Bool => c₀ ≠ fun _ => false)
  have hnz_card : (nzChars.card : ℝ) = ((2 ^ n : Nat) - 1 : ℝ) := by
    have h1 : nzChars = Finset.univ.erase (fun _ : Fin n => false) := by
      ext c; simp [nzChars, Finset.mem_erase]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    rw [hcard, Nat.cast_sub hpos, Nat.cast_one]
  -- Pointwise Markov inequality: `4^k * 1_{highBias D} ≤ ∑_{c₀ ≠ 0} (4^{r_+(D, c₀)} + 4^{r_-(D, c₀)})`!
  have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hpt : ∀ D : X → Option (Fin n → Bool),
      (if (∃ c₀ : Fin n → Bool, c₀ ≠ (fun _ => false) ∧
          (k ≤ halfspaceCount n c₀ 1 D ∨ k ≤ halfspaceCount n c₀ (-1) D)) then (1 : ℝ) else 0) ≤
      (∑ c₀ ∈ nzChars, ((4 : ℝ) ^ (halfspaceCount n c₀ 1 D) + (4 : ℝ) ^ (halfspaceCount n c₀ (-1) D))) / (4 : ℝ) ^ k := by
    intro D
    split_ifs with hhb
    · rw [le_div_iff₀ h4k_pos, one_mul]
      rcases hhb with ⟨c₀, hc₀, hle⟩
      have hmem : c₀ ∈ nzChars := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀⟩
      have hterm_le : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ (halfspaceCount n c₀ 1 D) + (4 : ℝ) ^ (halfspaceCount n c₀ (-1) D) := by
        rcases hle with h1 | h2
        · have hp : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ (halfspaceCount n c₀ 1 D) :=
            pow_le_pow_right₀ (by norm_num) h1
          have hnn : (0 : ℝ) ≤ (4 : ℝ) ^ (halfspaceCount n c₀ (-1) D) := by positivity
          linarith
        · have hp : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ (halfspaceCount n c₀ (-1) D) :=
            pow_le_pow_right₀ (by norm_num) h2
          have hnn : (0 : ℝ) ≤ (4 : ℝ) ^ (halfspaceCount n c₀ 1 D) := by positivity
          linarith
      exact le_trans hterm_le
        (Finset.single_le_sum (f := fun c : Fin n → Bool =>
          (4 : ℝ) ^ (halfspaceCount n c 1 D) + (4 : ℝ) ^ (halfspaceCount n c (-1) D))
          (fun c _ => by positivity) hmem)
    · exact div_nonneg (Finset.sum_nonneg (fun c _ => by positivity)) (le_of_lt h4k_pos)
  -- Sum over `(a, x, c, D)` and exchange sums!
  have hsum_step : globalExp (globalCompPot (fun D => if (∃ c₀ : Fin n → Bool, c₀ ≠ (fun _ => false) ∧
      (k ≤ halfspaceCount n c₀ 1 D ∨ k ≤ halfspaceCount n c₀ (-1) D)) then (1 : ℝ) else 0)) ψ_ph ≤
      (∑ c₀ ∈ nzChars,
        (globalExp (globalCompPot (fun D => (4 : ℝ) ^ (halfspaceCount n c₀ 1 D))) ψ_ph +
         globalExp (globalCompPot (fun D => (4 : ℝ) ^ (halfspaceCount n c₀ (-1) D))) ψ_ph)) / (4 : ℝ) ^ k := by
    unfold globalExp globalCompPot
    rw [Finset.sum_div]
    -- Rewrite RHS as nested sum matching LHS
    have hrhs_eq : ∑ c₀ ∈ nzChars,
        ((∑ a : A, ∑ x : X, ∑ c : Fin n → Bool, ∑ D : X → Option (Fin n → Bool),
            (4 : ℝ) ^ halfspaceCount n c₀ 1 D * ‖allSlotsComp (fun H => ψ_ph ⟨a, x, c, H⟩) D‖ ^ 2) +
         (∑ a : A, ∑ x : X, ∑ c : Fin n → Bool, ∑ D : X → Option (Fin n → Bool),
            (4 : ℝ) ^ halfspaceCount n c₀ (-1) D * ‖allSlotsComp (fun H => ψ_ph ⟨a, x, c, H⟩) D‖ ^ 2)) / (4 : ℝ) ^ k =
        ∑ a : A, ∑ x : X, ∑ c : Fin n → Bool, ∑ D : X → Option (Fin n → Bool),
          ((∑ c₀ ∈ nzChars, ((4 : ℝ) ^ halfspaceCount n c₀ 1 D + (4 : ℝ) ^ halfspaceCount n c₀ (-1) D)) / (4 : ℝ) ^ k) *
            ‖allSlotsComp (fun H => ψ_ph ⟨a, x, c, H⟩) D‖ ^ 2 := by
      have hinner : ∀ c₀ : Fin n → Bool,
          ((∑ a : A, ∑ x : X, ∑ c : Fin n → Bool, ∑ D : X → Option (Fin n → Bool),
              (4 : ℝ) ^ halfspaceCount n c₀ 1 D * ‖allSlotsComp (fun H => ψ_ph ⟨a, x, c, H⟩) D‖ ^ 2) +
           (∑ a : A, ∑ x : X, ∑ c : Fin n → Bool, ∑ D : X → Option (Fin n → Bool),
              (4 : ℝ) ^ halfspaceCount n c₀ (-1) D * ‖allSlotsComp (fun H => ψ_ph ⟨a, x, c, H⟩) D‖ ^ 2)) / (4 : ℝ) ^ k =
          ∑ a : A, ∑ x : X, ∑ c : Fin n → Bool, ∑ D : X → Option (Fin n → Bool),
            (((4 : ℝ) ^ halfspaceCount n c₀ 1 D + (4 : ℝ) ^ halfspaceCount n c₀ (-1) D) / (4 : ℝ) ^ k) *
              ‖allSlotsComp (fun H => ψ_ph ⟨a, x, c, H⟩) D‖ ^ 2 := fun c₀ => by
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
      (globalExp (globalCompPot (fun D => (4 : ℝ) ^ (halfspaceCount n c₀ 1 D))) ψ_ph +
       globalExp (globalCompPot (fun D => (4 : ℝ) ^ (halfspaceCount n c₀ (-1) D))) ψ_ph) ≤
      2 * ((2 ^ n : Nat) - 1 : ℝ) * (74 / 25 : ℝ) ^ T := by
    calc ∑ c₀ ∈ nzChars,
          (globalExp (globalCompPot (fun D => (4 : ℝ) ^ (halfspaceCount n c₀ 1 D))) ψ_ph +
           globalExp (globalCompPot (fun D => (4 : ℝ) ^ (halfspaceCount n c₀ (-1) D))) ψ_ph)
        ≤ ∑ _c₀ ∈ nzChars, ((74 / 25 : ℝ) ^ T + (74 / 25 : ℝ) ^ T) := by
          apply Finset.sum_le_sum; intro c₀ hc₀
          have hne : c₀ ≠ fun _ => false := (Finset.mem_filter.mp hc₀).2
          exact add_le_add
            (unconditional_std_xor_qrom_fourier_mgf_bound n c₀ hne 1 (Or.inl rfl) U_init hU_init U hU v₀ hv₀ T)
            (unconditional_std_xor_qrom_fourier_mgf_bound n c₀ hne (-1) (Or.inr rfl) U_init hU_init U hU v₀ hv₀ T)
      _ = (nzChars.card : ℝ) * ((74 / 25 : ℝ) ^ T + (74 / 25 : ℝ) ^ T) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * ((2 ^ n : Nat) - 1 : ℝ) * (74 / 25 : ℝ) ^ T := by rw [hnz_card]; ring
  exact le_trans hsum_step (div_le_div_of_nonneg_right hbound_sum (le_of_lt h4k_pos))

end QROMExactConstants.FourierBiasChernoffBarrier
