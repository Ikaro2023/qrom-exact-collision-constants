/-
V3BalancedEmbedding.lean
Round 14 Module 2 — Finite-M Parity/Support Invariant of `v3Run`, Elementary Chebyshev
Counting of δ-Balanced Truth Tables `H : Fin N → (Fin n → Bool)`, and Exact Table
Combinatorics + Quantitative Balance Bounds for `TR H r`, `collSet H τ`, `ncSet H τ`.

Proved exclusively in pure standard axioms (`[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `Lean.ofReduceBool`, zero `native_decide`).
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import QROMExactConstants.V3CircuitUnitary

namespace QROMExactConstants.V3BalancedEmbedding

open BigOperators Real
  QROMExactConstants.CoherentDynamicTableBHT
  QROMExactConstants.V3CircuitUnitary

/-! ### Part 1: Exact Finite-`M` Parity & Support Invariant of `v3Run` -/

/-- Exact finite-`M` parity, support, and zero-level vanishing invariant of `v3Run`
    for `p = v3Prob M` and `η = singleSwapEta T`. -/
theorem v3Run_parity_support {T M : Nat} (hT : 2 ≤ T) (θ : Nat → Nat → ℝ) :
    let p := v3Prob M
    let η := singleSwapEta T
    ∀ t ≤ T,
      let st := v3Run p θ η t
      (∀ r, (t = 0 → 1 ≤ r → st.u r = 0 ∧ st.v r = 0 ∧ st.c1 r = 0 ∧ st.c0 r = 0 ∧ st.ic r = 0) ∧
            (1 ≤ t → t ≤ r → st.u r = 0 ∧ st.v r = 0 ∧ st.c1 r = 0 ∧ st.c0 r = 0 ∧ st.ic r = 0)) ∧
      (st.c1 0 = 0 ∧ st.c0 0 = 0 ∧ st.ic 0 = 0) ∧
      (t < T →
        (∀ r, r % 2 ≠ t % 2 → st.u r = 0 ∧ st.c0 r = 0) ∧
        (∀ r, r % 2 = t % 2 → st.v r = 0 ∧ st.c1 r = 0) ∧
        (∀ r, st.ic r = 0)) := by
  dsimp only
  have hp0 : v3Prob M 0 = 0 := by unfold v3Prob; simp
  intro t
  induction t with
  | zero =>
    intro _
    unfold v3Run v3Init; dsimp only
    refine ⟨fun r => ⟨fun _ hr => ?_, fun h => by omega⟩, ⟨rfl, rfl, rfl⟩, fun _ => ⟨fun r hr => ?_, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩⟩
    · simp [show r ≠ 0 by omega]
    · simp [show r ≠ 0 by omega]
  | succ t ih =>
    intro ht1
    rcases ih (by omega) with ⟨hsupp_ih, h0_ih, hpar_ih⟩
    rcases hpar_ih (by omega) with ⟨hu_par, hv_par, hic_zero⟩
    set st := v3Run (v3Prob M) θ (singleSwapEta T) t
    have hst_next : v3Run (v3Prob M) θ (singleSwapEta T) (t + 1) =
        v3Step (v3Prob M) θ (singleSwapEta T) t st := rfl
    rw [hst_next]
    -- Helper: after algorithm step 1 of `v3Step`, check support & parity of `(u1, v1, c0_1, c1_1, ic_1)`!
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
      else if 1 ≤ r ∧ r ≤ t then -Real.cos (singleSwapEta T t r) * st.c1 r + Real.sin (singleSwapEta T t r) * st.ic r
      else st.c1 r
    let ic_1 : Nat → ℝ := fun r =>
      if t = 0 then st.ic r
      else if 1 ≤ r ∧ r ≤ t then Real.sin (singleSwapEta T t r) * st.c1 r + Real.cos (singleSwapEta T t r) * st.ic r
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
      · rw [(hv_par r hr).2, hic_zero r]; ring
      · exact (hv_par r hr).2
    refine ⟨fun r => ⟨fun h => by omega, fun _ hr => ?_⟩, ?_, fun hlt => ?_⟩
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
    · have heta0 : ∀ r, singleSwapEta T t r = 0 := fun r => by unfold singleSwapEta; rw [if_neg (by omega)]
      refine ⟨fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
      · unfold v3Step; dsimp only
        change (Real.sqrt (1 - v3Prob M r) * v1 r + Real.sqrt (v3Prob M r) * c1_1 r = 0) ∧
               (Real.sqrt (v3Prob M r) * v1 r - Real.sqrt (1 - v3Prob M r) * c1_1 r = 0)
        rw [hv1_par r (by omega), hc1_1_par r (by omega)]; simp
      · unfold v3Step; dsimp only
        change (Real.sqrt (1 - v3Prob M r) * u1 r + Real.sqrt (v3Prob M r) * c0_1 r = 0) ∧
               (Real.sqrt (v3Prob M r) * u1 r - Real.sqrt (1 - v3Prob M r) * c0_1 r = 0)
        rw [hu1_par r (by omega), hc0_1_par r (by omega)]; simp
      · unfold v3Step; dsimp only
        change ic_1 r = 0
        simp only [ic_1]; split_ifs
        · exact hic_zero r
        · rw [heta0 r, Real.sin_zero, Real.cos_zero, hic_zero r]; ring
        · exact hic_zero r

/-! ### Part 2: Elementary Chebyshev Counting of `δ`-Balanced Truth Tables -/

/-- Exact fiber size `|H⁻¹(y)|` of a truth table `H : Fin N → (Fin n → Bool)`. -/
def fiberCard {N n : Nat} (H : Fin N → (Fin n → Bool)) (y : Fin n → Bool) : Nat :=
  (Finset.univ.filter (fun x : Fin N => H x = y)).card

/-- A truth table `H : Fin N → (Fin n → Bool)` is `δ`-balanced iff every output fiber has
    relative frequency within `δ` of `1 / 2^n`. -/
def isBalanced {N n : Nat} (H : Fin N → (Fin n → Bool)) (δ : ℝ) : Prop :=
  ∀ y : Fin n → Bool, |((fiberCard H y : ℝ) / (N : ℝ)) - 1 / ((2 ^ n : Nat) : ℝ)| ≤ δ

private lemma sum_eval_split1 {N n : Nat} (x : Fin N) (f : (Fin n → Bool) → ℝ) :
    ∑ H : Fin N → (Fin n → Bool), f (H x) =
      (((2 ^ n : Nat) ^ (N - 1) : Nat) : ℝ) * ∑ y : Fin n → Bool, f y := by
  let e : (Fin N → (Fin n → Bool)) ≃ (Fin n → Bool) × ({k : Fin N // k ≠ x} → (Fin n → Bool)) :=
    { toFun := fun H => (H x, fun k => H k.val)
      invFun := fun ⟨y, g⟩ k => if h : k = x then y else g ⟨k, h⟩
      left_inv := fun H => by funext k; by_cases h : k = x <;> simp [h]
      right_inv := fun ⟨y, g⟩ =>
        Prod.ext (by simp) (by funext ⟨k, hk⟩; simp [hk]) }
  rw [Fintype.sum_equiv e (fun H => f (H x)) (fun p => f p.1) (fun _ => rfl), Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  congr 1
  have hcard_sub : Fintype.card {k : Fin N // k ≠ x} = N - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hcard_fun : Fintype.card ({k : Fin N // k ≠ x} → (Fin n → Bool)) = (2 ^ n) ^ (N - 1) := by
    rw [Fintype.card_fun, hcard_sub]; simp
  rw [hcard_fun]

private lemma sum_eval_split2 {N n : Nat} {x₁ x₂ : Fin N} (hne : x₁ ≠ x₂)
    (f₁ f₂ : (Fin n → Bool) → ℝ) :
    ∑ H : Fin N → (Fin n → Bool), f₁ (H x₁) * f₂ (H x₂) =
      (((2 ^ n : Nat) ^ (N - 2) : Nat) : ℝ) *
        (∑ y₁ : Fin n → Bool, f₁ y₁) * (∑ y₂ : Fin n → Bool, f₂ y₂) := by
  let e : (Fin N → (Fin n → Bool)) ≃
      (Fin n → Bool) × (Fin n → Bool) × ({k : Fin N // k ≠ x₁ ∧ k ≠ x₂} → (Fin n → Bool)) :=
    { toFun := fun H => (H x₁, H x₂, fun k => H k.val)
      invFun := fun ⟨y₁, y₂, g⟩ k =>
        if h1 : k = x₁ then y₁ else if h2 : k = x₂ then y₂ else g ⟨k, ⟨h1, h2⟩⟩
      left_inv := fun H => by
        funext k
        by_cases h1 : k = x₁
        · subst h1; simp
        · by_cases h2 : k = x₂
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun ⟨y₁, y₂, g⟩ => by
        refine Prod.ext (by simp) (Prod.ext (by simp [Ne.symm hne]) ?_)
        funext ⟨k, hk1, hk2⟩; simp [hk1, hk2] }
  rw [Fintype.sum_equiv e (fun H => f₁ (H x₁) * f₂ (H x₂)) (fun p => f₁ p.1 * f₂ p.2.1) (fun _ => rfl),
      Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
           ← Finset.mul_sum, ← Finset.sum_mul]
  have hcard_sub : Fintype.card {k : Fin N // k ≠ x₁ ∧ k ≠ x₂} = N - 2 := by
    have heq : Finset.univ.filter (fun k : Fin N => k ≠ x₁ ∧ k ≠ x₂) =
        (Finset.univ.erase x₁).erase x₂ := by
      ext k; simp [Finset.mem_erase, and_comm]
    rw [Fintype.card_subtype, heq,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hcard_fun : Fintype.card ({k : Fin N // k ≠ x₁ ∧ k ≠ x₂} → (Fin n → Bool)) = (2 ^ n) ^ (N - 2) := by
    rw [Fintype.card_fun, hcard_sub]; simp
  rw [hcard_fun]; ring

/-- **ELEMENTARY CHEBYSHEV FIBER-BALANCE COUNTING THEOREM (Pure Standard Axioms):**
    For EVERY `N ≥ 1`, `n : Nat`, and `δ > 0`, the fraction of `δ`-balanced truth tables
    `H : Fin N → (Fin n → Bool)` is at least `1 - 1 / (δ^2 * N)`:
      `(1 - 1 / (δ^2 * N)) * (2^n)^N ≤ |{H | isBalanced H δ}|`! -/
theorem card_balanced_truth_tables_ge {N n : Nat} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    letI : DecidablePred (fun H : Fin N → (Fin n → Bool) => isBalanced H δ) := Classical.decPred _
    (1 - 1 / (δ ^ 2 * (N : ℝ))) * (((2 ^ n : Nat) ^ N : Nat) : ℝ) ≤
      ((Finset.univ.filter (fun H : Fin N → (Fin n → Bool) => isBalanced H δ)).card : ℝ) := by
  classical
  set Y := Fin n → Bool
  set M : Nat := 2 ^ n
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  -- Step 1: Exact second moment for a fixed `y₀ : Y`:
  have hvar : ∀ y₀ : Y,
      ∑ H : Fin N → Y, ((fiberCard H y₀ : ℝ) - (N : ℝ) / (M : ℝ)) ^ 2 ≤
        (N : ℝ) * ((M ^ (N - 1) : Nat) : ℝ) := by
    intro y₀
    let ind : Fin N → (Fin N → Y) → ℝ := fun x H => (if H x = y₀ then (1 : ℝ) else 0) - 1 / (M : ℝ)
    have hdiff : ∀ H : Fin N → Y, (fiberCard H y₀ : ℝ) - (N : ℝ) / (M : ℝ) = ∑ x : Fin N, ind x H := by
      intro H
      simp only [ind, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold fiberCard
      have hc : ∑ x : Fin N, (if H x = y₀ then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun x : Fin N => H x = y₀)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hc]; ring
    simp_rw [hdiff, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∀ x₁ : Fin N,
        ∑ H : Fin N → Y, ∑ x₂ : Fin N, ind x₁ H * ind x₂ H =
        ∑ x₂ : Fin N, ∑ H : Fin N → Y, ind x₁ H * ind x₂ H := fun _ => Finset.sum_comm
    simp_rw [hswap]
    have hzero_f : ∑ y : Y, ((if y = y₀ then (1 : ℝ) else 0) - 1 / (M : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hite : ∑ y : Y, (if y = y₀ then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single y₀ (fun y _ hy => if_neg hy) (fun h => absurd (Finset.mem_univ y₀) h), if_pos rfl]
      have hcard : (Fintype.card Y : ℝ) = (M : ℝ) := by simp [Y, M]
      rw [hite, hcard]; field_simp [ne_of_gt hM_pos]
    have hsq_f : ∑ y : Y, ((if y = y₀ then (1 : ℝ) else 0) - 1 / (M : ℝ)) ^ 2 ≤ 1 := by
      have hexp : ∀ y : Y, ((if y = y₀ then (1 : ℝ) else 0) - 1 / (M : ℝ)) ^ 2 =
          (if y = y₀ then (1 : ℝ) - 2 / (M : ℝ) else 0) + 1 / (M : ℝ) ^ 2 := by
        intro y; split_ifs <;> ring
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hite : ∑ y : Y, (if y = y₀ then (1 : ℝ) - 2 / (M : ℝ) else 0) = 1 - 2 / (M : ℝ) := by
        rw [Finset.sum_eq_single y₀ (fun y _ hy => if_neg hy) (fun h => absurd (Finset.mem_univ y₀) h), if_pos rfl]
      have hcard : (Fintype.card Y : ℝ) = (M : ℝ) := by simp [Y, M]
      rw [hite, hcard]
      have hid : 1 - 2 / (M : ℝ) + (M : ℝ) * (1 / (M : ℝ) ^ 2) = 1 - 1 / (M : ℝ) := by
        field_simp [ne_of_gt hM_pos]; ring
      rw [hid]; linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
    have hpair : ∀ x₁ x₂ : Fin N,
        ∑ H : Fin N → Y, ind x₁ H * ind x₂ H ≤ if x₁ = x₂ then ((M ^ (N - 1) : Nat) : ℝ) else 0 := by
      intro x₁ x₂
      by_cases h12 : x₁ = x₂
      · subst h12; rw [if_pos rfl]
        have hrew : (fun H : Fin N → Y => ind x₁ H * ind x₁ H) =
            fun H => ((if H x₁ = y₀ then (1 : ℝ) else 0) - 1 / (M : ℝ)) ^ 2 := by
          funext H; simp [ind, sq]
        have hs1 := sum_eval_split1 x₁ (fun y => ((if y = y₀ then (1 : ℝ) else 0) - 1 / (M : ℝ)) ^ 2)
        rw [hrew]
        change ∑ H : Fin N → (Fin n → Bool), ((if H x₁ = y₀ then (1 : ℝ) else 0) - 1 / (M : ℝ)) ^ 2 ≤ _
        rw [hs1]
        exact le_trans (mul_le_mul_of_nonneg_left hsq_f (by positivity)) (by ring_nf; exact le_refl _)
      · rw [if_neg h12]
        have heq := sum_eval_split2 h12 (fun y => (if y = y₀ then (1 : ℝ) else 0) - 1 / (M : ℝ))
          (fun y => (if y = y₀ then (1 : ℝ) else 0) - 1 / (M : ℝ))
        change ∑ H : Fin N → Y, ((if H x₁ = y₀ then (1 : ℝ) else 0) - 1 / (M : ℝ)) *
            ((if H x₂ = y₀ then (1 : ℝ) else 0) - 1 / (M : ℝ)) ≤ 0
        rw [heq, hzero_f]; simp
    calc ∑ x₁ : Fin N, ∑ x₂ : Fin N, ∑ H : Fin N → Y, ind x₁ H * ind x₂ H
        ≤ ∑ x₁ : Fin N, ∑ x₂ : Fin N, (if x₁ = x₂ then ((M ^ (N - 1) : Nat) : ℝ) else 0) :=
          Finset.sum_le_sum (fun x₁ _ => Finset.sum_le_sum (fun x₂ _ => hpair x₁ x₂))
      _ = ∑ _x₁ : Fin N, ((M ^ (N - 1) : Nat) : ℝ) := by
          apply Finset.sum_congr rfl; intro x₁ _; simp [Finset.sum_ite_eq]
      _ = (N : ℝ) * ((M ^ (N - 1) : Nat) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Step 2: Markov on each `y₀` + union bound over `y₀ : Y`:
  have hbad_y : ∀ y₀ : Y,
      (δ * (N : ℝ)) ^ 2 *
        ((Finset.univ.filter (fun H : Fin N → Y => δ < |(fiberCard H y₀ : ℝ) / (N : ℝ) - 1 / (M : ℝ)|)).card : ℝ) ≤
      (N : ℝ) * ((M ^ (N - 1) : Nat) : ℝ) := by
    intro y₀
    refine le_trans ?_ (hvar y₀)
    have hsub : ∑ H ∈ Finset.univ.filter (fun H : Fin N → Y => δ < |(fiberCard H y₀ : ℝ) / (N : ℝ) - 1 / (M : ℝ)|),
        (δ * (N : ℝ)) ^ 2 ≤
        ∑ H : Fin N → Y, ((fiberCard H y₀ : ℝ) - (N : ℝ) / (M : ℝ)) ^ 2 := by
      calc ∑ H ∈ Finset.univ.filter (fun H : Fin N → Y => δ < |(fiberCard H y₀ : ℝ) / (N : ℝ) - 1 / (M : ℝ)|),
              (δ * (N : ℝ)) ^ 2
          ≤ ∑ H ∈ Finset.univ.filter (fun H : Fin N → Y => δ < |(fiberCard H y₀ : ℝ) / (N : ℝ) - 1 / (M : ℝ)|),
              ((fiberCard H y₀ : ℝ) - (N : ℝ) / (M : ℝ)) ^ 2 := by
            apply Finset.sum_le_sum; intro H hH
            have hgt := (Finset.mem_filter.mp hH).2
            have habs : δ * (N : ℝ) ≤ |(fiberCard H y₀ : ℝ) - (N : ℝ) / (M : ℝ)| := by
              have hdiv : (fiberCard H y₀ : ℝ) / (N : ℝ) - 1 / (M : ℝ) =
                  ((fiberCard H y₀ : ℝ) - (N : ℝ) / (M : ℝ)) / (N : ℝ) := by
                rw [sub_div, div_div, mul_comm (M : ℝ) (N : ℝ), ← div_div, div_self (ne_of_gt hN_pos)]
              rw [hdiv, abs_div, _root_.abs_of_pos hN_pos, lt_div_iff₀ hN_pos] at hgt
              exact le_of_lt hgt
            have hsq := pow_le_pow_left₀ (by positivity) habs 2
            rwa [sq_abs] at hsq
        _ ≤ ∑ H : Fin N → Y, ((fiberCard H y₀ : ℝ) - (N : ℝ) / (M : ℝ)) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hsub
    exact hsub
  have hunion : (Finset.univ.filter (fun H : Fin N → Y => ¬ isBalanced H δ)).card ≤
      ∑ y₀ : Y, (Finset.univ.filter (fun H : Fin N → Y => δ < |(fiberCard H y₀ : ℝ) / (N : ℝ) - 1 / (M : ℝ)|)).card := by
    have hsub : Finset.univ.filter (fun H : Fin N → Y => ¬ isBalanced H δ) ⊆
        Finset.univ.biUnion (fun y₀ : Y => Finset.univ.filter (fun H : Fin N → Y => δ < |(fiberCard H y₀ : ℝ) / (N : ℝ) - 1 / (M : ℝ)|)) := by
      intro H hH
      have hnot := (Finset.mem_filter.mp hH).2
      unfold isBalanced at hnot; push_neg at hnot
      rcases hnot with ⟨y₀, hy₀⟩
      exact Finset.mem_biUnion.mpr ⟨y₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀⟩⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hbad_le : ((Finset.univ.filter (fun H : Fin N → Y => ¬ isBalanced H δ)).card : ℝ) ≤
      ((M ^ N : Nat) : ℝ) / (δ ^ 2 * (N : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : ((Finset.univ.filter (fun H : Fin N → Y => ¬ isBalanced H δ)).card : ℝ) ≤
        ∑ y₀ : Y, ((Finset.univ.filter (fun H : Fin N → Y => δ < |(fiberCard H y₀ : ℝ) / (N : ℝ) - 1 / (M : ℝ)|)).card : ℝ) := by
      exact_mod_cast hunion
    have h2 : (δ * (N : ℝ)) ^ 2 *
        ((Finset.univ.filter (fun H : Fin N → Y => ¬ isBalanced H δ)).card : ℝ) ≤
        (M : ℝ) * ((N : ℝ) * ((M ^ (N - 1) : Nat) : ℝ)) := by
      calc (δ * (N : ℝ)) ^ 2 * ((Finset.univ.filter (fun H : Fin N → Y => ¬ isBalanced H δ)).card : ℝ)
          ≤ (δ * (N : ℝ)) ^ 2 * ∑ y₀ : Y, ((Finset.univ.filter (fun H : Fin N → Y => δ < |(fiberCard H y₀ : ℝ) / (N : ℝ) - 1 / (M : ℝ)|)).card : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ∑ y₀ : Y, (δ * (N : ℝ)) ^ 2 * ((Finset.univ.filter (fun H : Fin N → Y => δ < |(fiberCard H y₀ : ℝ) / (N : ℝ) - 1 / (M : ℝ)|)).card : ℝ) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ _y₀ : Y, ((N : ℝ) * ((M ^ (N - 1) : Nat) : ℝ)) := Finset.sum_le_sum (fun y₀ _ => hbad_y y₀)
        _ = (M : ℝ) * ((N : ℝ) * ((M ^ (N - 1) : Nat) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hcard : (Fintype.card Y : ℝ) = (M : ℝ) := by simp [Y, M]
            rw [hcard]
    have hpow : (M : ℝ) * ((M ^ (N - 1) : Nat) : ℝ) = ((M ^ N : Nat) : ℝ) := by
      have hnat : M * M ^ (N - 1) = M ^ N := by
        rw [← pow_succ', show N - 1 + 1 = N by omega]
      exact_mod_cast hnat
    have h3 : (δ ^ 2 * (N : ℝ)) * (N : ℝ) *
        ((Finset.univ.filter (fun H : Fin N → Y => ¬ isBalanced H δ)).card : ℝ) ≤
        ((M ^ N : Nat) : ℝ) * (N : ℝ) := by
      have hl : (δ ^ 2 * (N : ℝ)) * (N : ℝ) = (δ * (N : ℝ)) ^ 2 := by ring
      have hr : ((M ^ N : Nat) : ℝ) * (N : ℝ) = (M : ℝ) * ((N : ℝ) * ((M ^ (N - 1) : Nat) : ℝ)) := by
        rw [← hpow]; ring
      rw [hl, hr]; exact h2
    have h4 : (((Finset.univ.filter (fun H : Fin N → Y => ¬ isBalanced H δ)).card : ℝ) * (δ ^ 2 * (N : ℝ))) * (N : ℝ) ≤
        ((M ^ N : Nat) : ℝ) * (N : ℝ) := by linarith only [h3]
    exact le_of_mul_le_mul_right h4 hN_pos
  have hcomp : ((Finset.univ.filter (fun H : Fin N → Y => isBalanced H δ)).card : ℝ) +
      ((Finset.univ.filter (fun H : Fin N → Y => ¬ isBalanced H δ)).card : ℝ) = ((M ^ N : Nat) : ℝ) := by
    have hnat := Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset (Fin N → Y))) (p := fun H => isBalanced H δ)
    have htot : (Finset.univ : Finset (Fin N → Y)).card = M ^ N := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; simp [Y, M]
    rw [htot] at hnat
    exact_mod_cast hnat
  have halg : (1 - 1 / (δ ^ 2 * (N : ℝ))) * ((M ^ N : Nat) : ℝ) =
      ((M ^ N : Nat) : ℝ) - ((M ^ N : Nat) : ℝ) / (δ ^ 2 * (N : ℝ)) := by ring
  linarith only [hcomp, hbad_le, halg]

/-! ### Part 3: Exact Table Combinatorics & Balance Bounds for a Fixed `δ`-Balanced `H` -/

/-- Consistency of a table `τ : RawTab T N n` with truth table `H`: `τ.ys i = H (τ.xs i)` for `i < r`. -/
def tabConsistent {T N n : Nat} (H : Fin N → (Fin n → Bool)) (τ : RawTab T N n) : Prop :=
  ∀ i : Fin T, i.val < τ.r.val → τ.ys i = H (τ.xs i)

instance instDecidableTabConsistent {T N n : Nat} (H : Fin N → (Fin n → Bool)) (τ : RawTab T N n) :
    Decidable (tabConsistent H τ) := by
  unfold tabConsistent; infer_instance

/-- Set `TR H r` of all valid `H`-consistent collision-free ordered `r`-tables. -/
noncomputable def TR (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat) (H : Fin N → (Fin n → Bool)) (r : Nat) :
    Finset (RawTab T N n) :=
  Finset.univ.filter (fun τ => validTab hN τ ∧ τ.r.val = r ∧ tabConsistent H τ)

/-- Colliding fresh inputs outside `τ`: `x ∉ τ.xs[0..r-1]` with `H x ∈ τ.ys[0..r-1]`. -/
def collSet {T N n : Nat} (H : Fin N → (Fin n → Bool)) (τ : RawTab T N n) : Finset (Fin N) :=
  Finset.univ.filter (fun x => ¬ memTabX τ x ∧ memTabY τ (H x))

/-- Non-colliding fresh inputs outside `τ`: `x ∉ τ.xs[0..r-1]` with `H x ∉ τ.ys[0..r-1]`. -/
def ncSet {T N n : Nat} (H : Fin N → (Fin n → Bool)) (τ : RawTab T N n) : Finset (Fin N) :=
  Finset.univ.filter (fun x => ¬ memTabX τ x ∧ ¬ memTabY τ (H x))

/-- Exact per-table collision fraction `pTab H τ = |collSet H τ| / (N - r)`. -/
noncomputable def pTab {T N n : Nat} (H : Fin N → (Fin n → Bool)) (τ : RawTab T N n) : ℝ :=
  ((collSet H τ).card : ℝ) / ((N - τ.r.val : Nat) : ℝ)

lemma ncSet_add_collSet_card {T N n : Nat} {hN : 1 ≤ N} (H : Fin N → (Fin n → Bool))
    {τ : RawTab T N n} (hv : validTab hN τ) :
    (collSet H τ).card + (ncSet H τ).card = N - τ.r.val := by
  have h1 : collSet H τ = (Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x)).filter (fun x => memTabY τ (H x)) := by
    ext x; simp [collSet]
  have h2 : ncSet H τ = (Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x)).filter (fun x => ¬ memTabY τ (H x)) := by
    ext x; simp [ncSet]
  rw [h1, h2, Finset.filter_card_add_filter_neg_card_eq_card, card_unqueried_eq hv]

/-- Exact disjoint-fiber formula: `|collSet H τ| = ∑_{i < r} (fiberCard H (τ.ys i) - 1)`! -/
lemma collSet_card_eq {T N n : Nat} {hN : 1 ≤ N} (H : Fin N → (Fin n → Bool))
    {τ : RawTab T N n} (hv : validTab hN τ) (hH : tabConsistent H τ) :
    (collSet H τ).card =
      ∑ i ∈ Finset.univ.filter (fun i : Fin T => i.val < τ.r.val), (fiberCard H (τ.ys i) - 1) := by
  let idxSet : Finset (Fin T) := Finset.univ.filter (fun i : Fin T => i.val < τ.r.val)
  let fiberExcl : Fin T → Finset (Fin N) := fun i =>
    (Finset.univ.filter (fun x : Fin N => H x = τ.ys i)).erase (τ.xs i)
  have hbi : collSet H τ = idxSet.biUnion fiberExcl := by
    ext x
    simp only [collSet, idxSet, fiberExcl, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_erase, memTabX, memTabY]
    constructor
    · rintro ⟨hnx, ⟨i, hi, hyi⟩⟩
      refine ⟨i, hi, ?_, hyi.symm⟩
      intro heq; exact hnx ⟨i, hi, heq.symm⟩
    · rintro ⟨i, hi, hne, hHx⟩
      refine ⟨?_, ⟨i, hi, hHx.symm⟩⟩
      rintro ⟨j, hj, hxj⟩
      by_cases hij : i = j
      · subst hij; exact hne hxj.symm
      · have hy_eq : τ.ys i = τ.ys j := by rw [← hHx, ← hxj, ← hH j hj]
        exact hv.2.2 i j hi hj hij hy_eq
  have hdisj : Set.PairwiseDisjoint (idxSet : Set (Fin T)) fiberExcl := by
    intro i hi j hj hij
    simp only [Finset.mem_coe, idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    change Disjoint (fiberExcl i) (fiberExcl j)
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [fiberExcl, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact hv.2.2 i j hi hj hij (hx1.2.symm.trans hx2.2)
  rw [hbi, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl; intro i hi
  simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold fiberCard
  have hmem : τ.xs i ∈ Finset.univ.filter (fun x : Fin N => H x = τ.ys i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hH i hi).symm⟩
  exact Finset.card_erase_of_mem hmem

private lemma extTab_inj {T N n : Nat} {hN : 1 ≤ N}
    {τ₁ τ₂ : RawTab T N n} (hv₁ : validTab hN τ₁) (hv₂ : validTab hN τ₂)
    (hr₁ : τ₁.r.val < T) (hr₂ : τ₂.r.val < T)
    {x₁ x₂ : Fin N} {y₁ y₂ : Fin n → Bool}
    (heq : extTab τ₁ hr₁ x₁ y₁ = extTab τ₂ hr₂ x₂ y₂) :
    τ₁ = τ₂ ∧ x₁ = x₂ := by
  have hr_eq : τ₁.r.val = τ₂.r.val := by
    have := congrArg (fun τ => τ.r.val) heq
    simp only [extTab] at this; omega
  have hx_eq : x₁ = x₂ := by
    have hxs := congrFun (congrArg RawTab.xs heq) ⟨τ₁.r.val, hr₁⟩
    simp only [extTab] at hxs
    have hi2 : (⟨τ₁.r.val, hr₁⟩ : Fin T) = ⟨τ₂.r.val, hr₂⟩ := Fin.ext hr_eq
    rw [Function.update_self, hi2, Function.update_self] at hxs
    exact hxs
  have hτ_eq : τ₁ = τ₂ := by
    have h1 := popTab_extTab hv₁ hr₁ x₁ y₁
    have h2 := popTab_extTab hv₂ hr₂ x₂ y₂
    have hp := congrArg (fun τ : RawTab T N n =>
      if h : 1 ≤ τ.r.val then popTab hN τ h else τ) heq
    have h1' : (if h : 1 ≤ (extTab τ₁ hr₁ x₁ y₁).r.val then popTab hN (extTab τ₁ hr₁ x₁ y₁) h
        else extTab τ₁ hr₁ x₁ y₁) = τ₁ := by
      rw [dif_pos (by simp [extTab])]; exact h1
    have h2' : (if h : 1 ≤ (extTab τ₂ hr₂ x₂ y₂).r.val then popTab hN (extTab τ₂ hr₂ x₂ y₂) h
        else extTab τ₂ hr₂ x₂ y₂) = τ₂ := by
      rw [dif_pos (by simp [extTab])]; exact h2
    exact h1'.symm.trans (hp.trans h2')
  exact ⟨hτ_eq, hx_eq⟩

/-- Exact recursion for table count `|TR H (r + 1)| = ∑_{τ ∈ TR H r} |ncSet H τ|`! -/
lemma TR_succ_card {T N n : Nat} (hN : 1 ≤ N) (H : Fin N → (Fin n → Bool)) {r : Nat} (hr : r < T) :
    (TR T hN n H (r + 1)).card = ∑ τ ∈ TR T hN n H r, (ncSet H τ).card := by
  rw [← Finset.card_sigma]
  symm
  apply Finset.card_bij (fun (p : (_ : RawTab T N n) × Fin N) hp =>
    extTab p.1 (by have := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2.2.1; omega)
      p.2 (H p.2))
  · -- Maps into `TR (r + 1)`
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
    rcases (Finset.mem_filter.mp h1).2 with ⟨hv, hreq, hH⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨hnx, hny⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, validTab_extTab hv (by omega) hnx hny, ?_, ?_⟩
    · simp [extTab, hreq]
    · intro i hi; simp only [extTab] at hi ⊢
      by_cases heq : i = ⟨p.1.r.val, by omega⟩
      · rw [heq, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne heq, Function.update_of_ne heq]
        have : i.val ≠ p.1.r.val := fun h => heq (Fin.ext h)
        exact hH i (by omega)
  · -- Injective via `extTab_inj`!
    intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_sigma.mp hp₁ with ⟨h1₁, _⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨h1₂, _⟩
    rcases (Finset.mem_filter.mp h1₁).2 with ⟨hv₁, hr₁, _⟩
    rcases (Finset.mem_filter.mp h1₂).2 with ⟨hv₂, hr₂, _⟩
    have ⟨hfst, hsnd⟩ := extTab_inj hv₁ hv₂ (by omega) (by omega) heq
    cases p₁; cases p₂; simp only at hfst hsnd; subst hfst; subst hsnd; rfl
  · -- Surjective via `popTab`!
    intro τ' hτ'
    rcases (Finset.mem_filter.mp hτ').2 with ⟨hv', hr', hH'⟩
    have hr1 : 1 ≤ τ'.r.val := by omega
    let idx : Fin T := ⟨τ'.r.val - 1, by omega⟩
    let τ := popTab hN τ' hr1
    let x := τ'.xs idx
    have hv_pop := validTab_popTab hv' hr1
    have hτ_mem : τ ∈ TR T hN n H r := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_pop.1, by simp [τ, popTab, hr'], ?_⟩
      intro i hi; simp only [τ, popTab] at hi ⊢
      have hne : i ≠ idx := by intro h; have := congrArg Fin.val h; simp [idx] at this; omega
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
      exact hH' i (by omega)
    have hHx : H x = τ'.ys idx := (hH' idx (by simp [idx]; omega)).symm
    have hx_mem : x ∈ ncSet H τ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_pop.2.1, by rw [hHx]; exact hv_pop.2.2⟩
    refine ⟨⟨τ, x⟩, Finset.mem_sigma.mpr ⟨hτ_mem, hx_mem⟩, ?_⟩
    dsimp only
    rw [hHx]
    exact extTab_popTab hr1

/-- Quantitative fiber, collision-fraction, and non-colliding-count bounds for any `δ`-balanced `H`. -/
theorem balanced_table_bounds {T N n : Nat} (hT : 2 ≤ T) (hN : 1 ≤ N)
    (hTM : T < 2 ^ n) (h2TN : 2 * T < N)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hδM : 12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ ≤ 1)
    (hδN : 4 * ((2 ^ n : Nat) : ℝ) ≤ δ * (N : ℝ))
    {H : Fin N → (Fin n → Bool)} (hbal : isBalanced H δ) :
    let M : Nat := 2 ^ n
    (∀ y, 3 ≤ fiberCard H y) ∧
    (∀ r ≤ T, 1 ≤ (TR T hN n H r).card) ∧
    (∀ r ≤ T, ∀ τ ∈ TR T hN n H r,
      (1 ≤ r → 1 ≤ (collSet H τ).card) ∧
      (1 ≤ (ncSet H τ).card) ∧
      |pTab H τ - (r : ℝ) / (M : ℝ)| ≤ 6 * (T : ℝ) * δ ∧
      |Real.sqrt (pTab H τ) - Real.sqrt ((r : ℝ) / (M : ℝ))| ≤ 6 * (T : ℝ) * (M : ℝ) * δ ∧
      |Real.sqrt (1 - pTab H τ) - Real.sqrt (1 - (r : ℝ) / (M : ℝ))| ≤ 6 * (T : ℝ) * (M : ℝ) * δ ∧
      |((ncSet H τ).card : ℝ) - (N : ℝ) * (1 - (r : ℝ) / (M : ℝ))| ≤ 3 * (T : ℝ) * δ * (N : ℝ)) ∧
    (∀ r < T,
      |((TR T hN n H (r + 1)).card : ℝ) / ((TR T hN n H r).card : ℝ) - (N : ℝ) * (1 - (r : ℝ) / (M : ℝ))| ≤
        3 * (T : ℝ) * δ * (N : ℝ)) := by
  dsimp only
  set M : Nat := 2 ^ n
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.one_le_pow n 2 (by omega))
  have hδN_ge4 : 4 ≤ δ * (N : ℝ) := by nlinarith only [hδN, hM_ge1]
  have h1_le_δN : 1 ≤ δ * (N : ℝ) := by linarith only [hδN_ge4]
  have hδM_small : (M : ℝ) * δ ≤ 1 / 24 := by nlinarith only [hδM, hT_ge2, hM_pos, hδ_pos]
  have hfiber_diff : ∀ y, |(fiberCard H y : ℝ) - (N : ℝ) / (M : ℝ)| ≤ δ * (N : ℝ) := by
    intro y
    have hb := hbal y
    have hdiv : (fiberCard H y : ℝ) / (N : ℝ) - 1 / (M : ℝ) =
        ((fiberCard H y : ℝ) - (N : ℝ) / (M : ℝ)) / (N : ℝ) := by
      rw [sub_div, div_div, mul_comm (M : ℝ) (N : ℝ), ← div_div, div_self (ne_of_gt hN_pos)]
    rw [hdiv, abs_div, _root_.abs_of_pos hN_pos, div_le_iff₀ hN_pos] at hb
    exact hb
  have hfiber_ge3 : ∀ y, 3 ≤ fiberCard H y := by
    intro y
    have h1 := (abs_le.mp (hfiber_diff y)).1
    have h2 : (N : ℝ) / (M : ℝ) ≥ 4 / δ := by
      rw [ge_iff_le, div_le_div_iff₀ hδ_pos hM_pos]; linarith only [hδN]
    have h3 : 4 / δ - δ * (N : ℝ) = (N : ℝ) / (M : ℝ) * 0 + (4 / δ - δ * (N : ℝ)) := by ring
    have h4 : (3 / (4 * (M : ℝ))) * (N : ℝ) ≤ (fiberCard H y : ℝ) := by
      have hlo : (N : ℝ) / (M : ℝ) - δ * (N : ℝ) ≤ (fiberCard H y : ℝ) := by linarith only [h1]
      have hdm : δ ≤ 1 / (4 * (M : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith only [hδM_small]
      have hdmN : δ * (N : ℝ) ≤ (1 / (4 * (M : ℝ))) * (N : ℝ) := mul_le_mul_of_nonneg_right hdm (le_of_lt hN_pos)
      have heq : (N : ℝ) / (M : ℝ) - (1 / (4 * (M : ℝ))) * (N : ℝ) = (3 / (4 * (M : ℝ))) * (N : ℝ) := by
        field_simp [ne_of_gt hM_pos]; ring
      linarith only [hlo, hdmN, heq]
    have h5 : (3 : ℝ) ≤ (3 / (4 * (M : ℝ))) * (N : ℝ) := by
      have hNM : 4 * (M : ℝ) ≤ (N : ℝ) := by
        have hδ1 : δ ≤ 1 := by nlinarith only [hδM_small, hM_ge1, hδ_pos]
        nlinarith only [hδN, hδ1, hN_pos]
      have heq : (3 / (4 * (M : ℝ))) * (4 * (M : ℝ)) = 3 := by field_simp [ne_of_gt hM_pos]
      have hmul := mul_le_mul_of_nonneg_left hNM (by positivity : (0 : ℝ) ≤ 3 / (4 * (M : ℝ)))
      linarith only [heq, hmul]
    have h6 : (3 : ℝ) ≤ (fiberCard H y : ℝ) := le_trans h5 h4
    exact_mod_cast h6
  -- Per-table bounds (proved first before `TR` cardinality recursion!):
  have hper_tau : ∀ r ≤ T, ∀ τ ∈ TR T hN n H r,
      (1 ≤ r → 1 ≤ (collSet H τ).card) ∧
      (1 ≤ (ncSet H τ).card) ∧
      |pTab H τ - (r : ℝ) / (M : ℝ)| ≤ 6 * (T : ℝ) * δ ∧
      |Real.sqrt (pTab H τ) - Real.sqrt ((r : ℝ) / (M : ℝ))| ≤ 6 * (T : ℝ) * (M : ℝ) * δ ∧
      |Real.sqrt (1 - pTab H τ) - Real.sqrt (1 - (r : ℝ) / (M : ℝ))| ≤ 6 * (T : ℝ) * (M : ℝ) * δ ∧
      |((ncSet H τ).card : ℝ) - (N : ℝ) * (1 - (r : ℝ) / (M : ℝ))| ≤ 3 * (T : ℝ) * δ * (N : ℝ) := by
    intro r hrT τ hτ
    rcases (Finset.mem_filter.mp hτ).2 with ⟨hv, hreq, hH⟩
    have hcoll_eq := collSet_card_eq H hv hH
    have hnc_add := ncSet_add_collSet_card H hv
    have hr_le_T : (r : ℝ) ≤ (T : ℝ) := by exact_mod_cast hrT
    have hlt_card : (Finset.univ.filter (fun i : Fin T => i.val < τ.r.val)).card = r := by
      have heq : (Finset.univ.filter (fun i : Fin T => i.val < τ.r.val)).card = (Finset.range r).card := by
        apply Finset.card_bij (fun i _ => i.val)
        · intro i hi; simp at hi ⊢; omega
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro m hm; simp at hm; exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩
      rw [heq, Finset.card_range]
    -- Bound `|(collSet H τ).card - r * (N / M)| ≤ 2 * r * δ * N`:
    have hcoll_diff : |((collSet H τ).card : ℝ) - (r : ℝ) * ((N : ℝ) / (M : ℝ))| ≤ 2 * (r : ℝ) * δ * (N : ℝ) := by
      have hcast : ((collSet H τ).card : ℝ) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin T => i.val < τ.r.val), ((fiberCard H (τ.ys i) : ℝ) - 1) := by
        rw [hcoll_eq, Nat.cast_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Nat.cast_sub (by have := hfiber_ge3 (τ.ys i); omega), Nat.cast_one]
      have hrNM : (r : ℝ) * ((N : ℝ) / (M : ℝ)) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin T => i.val < τ.r.val), ((N : ℝ) / (M : ℝ)) := by
        rw [Finset.sum_const, hlt_card, nsmul_eq_mul]
      rw [hcast, hrNM, ← Finset.sum_sub_distrib]
      calc |∑ i ∈ Finset.univ.filter (fun i : Fin T => i.val < τ.r.val), (((fiberCard H (τ.ys i) : ℝ) - 1) - (N : ℝ) / (M : ℝ))|
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin T => i.val < τ.r.val), |((fiberCard H (τ.ys i) : ℝ) - 1) - (N : ℝ) / (M : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin T => i.val < τ.r.val), (2 * δ * (N : ℝ)) := by
            apply Finset.sum_le_sum; intro i _
            have h1 : |((fiberCard H (τ.ys i) : ℝ) - 1) - (N : ℝ) / (M : ℝ)| ≤
                |(fiberCard H (τ.ys i) : ℝ) - (N : ℝ) / (M : ℝ)| + |(-1 : ℝ)| := by
              simpa [show ((fiberCard H (τ.ys i) : ℝ) - 1) - (N : ℝ) / (M : ℝ) =
                ((fiberCard H (τ.ys i) : ℝ) - (N : ℝ) / (M : ℝ)) + (-1) by ring] using
                abs_add_le ((fiberCard H (τ.ys i) : ℝ) - (N : ℝ) / (M : ℝ)) (-1)
            have h2 := hfiber_diff (τ.ys i)
            have h3 : |(-1 : ℝ)| = 1 := by norm_num
            linarith only [h1, h2, h3, h1_le_δN]
        _ = (r : ℝ) * (2 * δ * (N : ℝ)) := by rw [Finset.sum_const, hlt_card, nsmul_eq_mul]
        _ = 2 * (r : ℝ) * δ * (N : ℝ) := by ring
    have hcoll_pos : 1 ≤ r → 1 ≤ (collSet H τ).card := by
      intro hr1
      rw [hcoll_eq]
      have hmem : (⟨0, by omega⟩ : Fin T) ∈ Finset.univ.filter (fun i : Fin T => i.val < τ.r.val) := by
        simp; omega
      have hle := Finset.single_le_sum (f := fun i : Fin T => fiberCard H (τ.ys i) - 1)
        (fun _ _ => Nat.zero_le _) hmem
      dsimp only at hle
      have h3 := hfiber_ge3 (τ.ys ⟨0, by omega⟩)
      omega
    have hnc_diff : |((ncSet H τ).card : ℝ) - (N : ℝ) * (1 - (r : ℝ) / (M : ℝ))| ≤ 3 * (T : ℝ) * δ * (N : ℝ) := by
      have hnc_eq : ((ncSet H τ).card : ℝ) = (N : ℝ) - (r : ℝ) - ((collSet H τ).card : ℝ) := by
        have h1 : ((collSet H τ).card : ℝ) + ((ncSet H τ).card : ℝ) = (N : ℝ) - (r : ℝ) := by
          have h2 : (collSet H τ).card + (ncSet H τ).card = N - r := by rw [← hreq]; exact hnc_add
          have h3 : ((collSet H τ).card : ℝ) + ((ncSet H τ).card : ℝ) = ((N - r : Nat) : ℝ) := by exact_mod_cast h2
          rw [h3, Nat.cast_sub (by omega)]
        linarith only [h1]
      have hrew : ((ncSet H τ).card : ℝ) - (N : ℝ) * (1 - (r : ℝ) / (M : ℝ)) =
          -(((collSet H τ).card : ℝ) - (r : ℝ) * ((N : ℝ) / (M : ℝ))) - (r : ℝ) := by
        rw [hnc_eq]; ring
      rw [hrew]
      have htri := abs_sub (-(((collSet H τ).card : ℝ) - (r : ℝ) * ((N : ℝ) / (M : ℝ)))) (r : ℝ)
      have habsr : |(r : ℝ)| = (r : ℝ) := _root_.abs_of_nonneg (Nat.cast_nonneg r)
      rw [abs_neg, habsr] at htri
      have hr_le_δN : (r : ℝ) ≤ (r : ℝ) * δ * (N : ℝ) := by
        nlinarith only [h1_le_δN, Nat.cast_nonneg (α := ℝ) r]
      have hδN_pos : (0 : ℝ) < δ * (N : ℝ) := mul_pos hδ_pos hN_pos
      have h3r : 3 * (r : ℝ) * δ * (N : ℝ) ≤ 3 * (T : ℝ) * δ * (N : ℝ) := by
        nlinarith only [hr_le_T, hδN_pos]
      linarith only [htri, hcoll_diff, hr_le_δN, h3r]
    have hnc_pos : 1 ≤ (ncSet H τ).card := by
      have h1 := (abs_le.mp hnc_diff).1
      have h2 : (1 : ℝ) / (M : ℝ) ≤ 1 - (r : ℝ) / (M : ℝ) := by
        have hrm : (r : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ M)
        rw [le_sub_iff_add_le, ← add_div, div_le_one hM_pos]; linarith only [hrm]
      have h3 : (N : ℝ) / (M : ℝ) ≤ (N : ℝ) * (1 - (r : ℝ) / (M : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left h2 (le_of_lt hN_pos)
        linarith only [hm, show (N : ℝ) * (1 / (M : ℝ)) = (N : ℝ) / (M : ℝ) by ring]
      have h4 : 3 * (T : ℝ) * δ * (N : ℝ) ≤ (1 / 4) * ((N : ℝ) / (M : ℝ)) := by
        have hm : 12 * (T : ℝ) * (M : ℝ) * δ * (N : ℝ) ≤ 1 * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hδM (le_of_lt hN_pos)
        rw [show (1 / 4 : ℝ) * ((N : ℝ) / (M : ℝ)) = (N : ℝ) / (4 * (M : ℝ)) by ring, le_div_iff₀ (by positivity)]
        linarith only [hm]
      have h5 : (3 / 4 : ℝ) * ((N : ℝ) / (M : ℝ)) ≤ ((ncSet H τ).card : ℝ) := by linarith only [h1, h3, h4]
      have hNM_ge4 : (4 : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hM_pos]
        have hδ1 : δ ≤ 1 := by nlinarith only [hδM_small, hM_ge1, hδ_pos]
        nlinarith only [hδN, hδ1, hN_pos]
      have h6 : (1 : ℝ) ≤ ((ncSet H τ).card : ℝ) := by linarith only [h5, hNM_ge4]
      exact_mod_cast h6
    have hp_diff : |pTab H τ - (r : ℝ) / (M : ℝ)| ≤ 6 * (T : ℝ) * δ := by
      unfold pTab; rw [hreq]
      have hNr_pos : (0 : ℝ) < ((N - r : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < N - r)
      have hNr_ge : (N : ℝ) / 2 ≤ ((N - r : Nat) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; have : 2 * (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * r ≤ N)
        linarith only [this]
      have hrew : ((collSet H τ).card : ℝ) / ((N - r : Nat) : ℝ) - (r : ℝ) / (M : ℝ) =
          (((collSet H τ).card : ℝ) - (r : ℝ) * ((N : ℝ) / (M : ℝ)) + (r : ℝ) ^ 2 / (M : ℝ)) / ((N - r : Nat) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        have hNr_ne : (N : ℝ) - (r : ℝ) ≠ 0 := by
          have : ((N - r : Nat) : ℝ) = (N : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
          linarith only [this, hNr_pos]
        field_simp [hNr_ne, ne_of_gt hM_pos]; ring
      rw [hrew, abs_div, _root_.abs_of_pos hNr_pos, div_le_iff₀ hNr_pos]
      have htri := abs_add_le (((collSet H τ).card : ℝ) - (r : ℝ) * ((N : ℝ) / (M : ℝ))) ((r : ℝ) ^ 2 / (M : ℝ))
      rw [_root_.abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 2 / (M : ℝ))] at htri
      have hr2M : (r : ℝ) ^ 2 / (M : ℝ) ≤ (r : ℝ) := by
        rw [div_le_iff₀ hM_pos]
        have hrM : (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : r ≤ M)
        nlinarith only [hrM, Nat.cast_nonneg (α := ℝ) r]
      have hr_le_δN : (r : ℝ) ≤ (r : ℝ) * δ * (N : ℝ) := by
        nlinarith only [h1_le_δN, Nat.cast_nonneg (α := ℝ) r]
      have hnum : |((collSet H τ).card : ℝ) - (r : ℝ) * ((N : ℝ) / (M : ℝ)) + (r : ℝ) ^ 2 / (M : ℝ)| ≤
          3 * (T : ℝ) * δ * (N : ℝ) := by
        have hδN_pos : (0 : ℝ) < δ * (N : ℝ) := mul_pos hδ_pos hN_pos
        have h3r : 3 * (r : ℝ) * δ * (N : ℝ) ≤ 3 * (T : ℝ) * δ * (N : ℝ) := by
          nlinarith only [hr_le_T, hδN_pos]
        linarith only [htri, hcoll_diff, hr2M, hr_le_δN, h3r]
      have hden : 3 * (T : ℝ) * δ * (N : ℝ) ≤ 6 * (T : ℝ) * δ * ((N - r : Nat) : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hNr_ge (by positivity : 0 ≤ 6 * (T : ℝ) * δ)
        linarith only [hm]
      exact le_trans hnum hden
    -- Elementary sqrt Lipschitz helper: `|√a - √b| ≤ |a - b| / √b` for `a ≥ 0, b > 0`!
    have hsqrt_lip : ∀ a b : ℝ, 0 ≤ a → 0 < b → |Real.sqrt a - Real.sqrt b| ≤ |a - b| / Real.sqrt b := by
      intro a b ha hb
      have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
      have hden_pos : 0 < Real.sqrt a + Real.sqrt b := by linarith [Real.sqrt_nonneg a]
      have hdiff_sq : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
        have h1 := Real.sq_sqrt ha; have h2 := Real.sq_sqrt (le_of_lt hb); nlinarith only [h1, h2]
      have hrew : Real.sqrt a - Real.sqrt b = (a - b) / (Real.sqrt a + Real.sqrt b) := by
        rw [eq_div_iff (ne_of_gt hden_pos)]; exact hdiff_sq
      rw [hrew, abs_div, _root_.abs_of_pos hden_pos]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hsb_pos (by linarith [Real.sqrt_nonneg a])
    have hp_nn : 0 ≤ pTab H τ := by unfold pTab; positivity
    have hp_le1 : pTab H τ ≤ 1 := by
      unfold pTab; rw [hreq]
      have hNr_pos : (0 : ℝ) < ((N - r : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < N - r)
      rw [div_le_one hNr_pos]
      have : (collSet H τ).card ≤ N - r := by rw [← hreq]; omega
      exact_mod_cast this
    have hsq_p : |Real.sqrt (pTab H τ) - Real.sqrt ((r : ℝ) / (M : ℝ))| ≤ 6 * (T : ℝ) * (M : ℝ) * δ := by
      by_cases hr0 : r = 0
      · subst hr0
        have hc0 : (collSet H τ).card = 0 := by
          rw [hcoll_eq]; apply Finset.sum_eq_zero; intro i hi; simp [hreq] at hi
        have hp0 : pTab H τ = 0 := by unfold pTab; rw [hc0]; simp
        rw [hp0]; simp; positivity
      · have hrM_pos : 0 < (r : ℝ) / (M : ℝ) := div_pos (by exact_mod_cast (by omega : 0 < r)) hM_pos
        have h1 := hsqrt_lip (pTab H τ) ((r : ℝ) / (M : ℝ)) hp_nn hrM_pos
        have hsb_ge : 1 / (M : ℝ) ≤ Real.sqrt ((r : ℝ) / (M : ℝ)) := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))]
          apply Real.sqrt_le_sqrt
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hM_pos]
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
          nlinarith only [hr1, hM_ge1]
        have h2 : |pTab H τ - (r : ℝ) / (M : ℝ)| / Real.sqrt ((r : ℝ) / (M : ℝ)) ≤
            (6 * (T : ℝ) * δ) / (1 / (M : ℝ)) :=
          div_le_div₀ (by positivity) hp_diff (by positivity) hsb_ge
        have h3 : (6 * (T : ℝ) * δ) / (1 / (M : ℝ)) = 6 * (T : ℝ) * (M : ℝ) * δ := by
          field_simp [ne_of_gt hM_pos]; ring
        linarith only [h1, h2, h3]
    have hsq_1mp : |Real.sqrt (1 - pTab H τ) - Real.sqrt (1 - (r : ℝ) / (M : ℝ))| ≤ 6 * (T : ℝ) * (M : ℝ) * δ := by
      have h1mr_ge : 1 / (M : ℝ) ≤ 1 - (r : ℝ) / (M : ℝ) := by
        have hrm : (r : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ M)
        rw [le_sub_iff_add_le, ← add_div, div_le_one hM_pos]; linarith only [hrm]
      have h1mr_pos : 0 < 1 - (r : ℝ) / (M : ℝ) := lt_of_lt_of_le (by positivity) h1mr_ge
      have h1 := hsqrt_lip (1 - pTab H τ) (1 - (r : ℝ) / (M : ℝ)) (by linarith only [hp_le1]) h1mr_pos
      have habs_eq : |(1 - pTab H τ) - (1 - (r : ℝ) / (M : ℝ))| = |pTab H τ - (r : ℝ) / (M : ℝ)| := by
        rw [show (1 - pTab H τ) - (1 - (r : ℝ) / (M : ℝ)) = -(pTab H τ - (r : ℝ) / (M : ℝ)) by ring, abs_neg]
      rw [habs_eq] at h1
      have hsb_ge : 1 / (M : ℝ) ≤ Real.sqrt (1 - (r : ℝ) / (M : ℝ)) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))]
        apply Real.sqrt_le_sqrt
        have h1m2 : (1 / (M : ℝ)) ^ 2 ≤ 1 / (M : ℝ) := by
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hM_pos]; nlinarith only [hM_ge1]
        exact le_trans h1m2 h1mr_ge
      have h2 : |pTab H τ - (r : ℝ) / (M : ℝ)| / Real.sqrt (1 - (r : ℝ) / (M : ℝ)) ≤
          (6 * (T : ℝ) * δ) / (1 / (M : ℝ)) :=
        div_le_div₀ (by positivity) hp_diff (by positivity) hsb_ge
      have h3 : (6 * (T : ℝ) * δ) / (1 / (M : ℝ)) = 6 * (T : ℝ) * (M : ℝ) * δ := by
        field_simp [ne_of_gt hM_pos]; ring
      linarith only [h1, h2, h3]
    exact ⟨hcoll_pos, hnc_pos, hp_diff, hsq_p, hsq_1mp, hnc_diff⟩
  -- Induction for `1 ≤ (TR H r).card`:
  have hTR_pos : ∀ r ≤ T, 1 ≤ (TR T hN n H r).card := by
    intro r
    induction r with
    | zero =>
      intro _
      have hmem : emptyTab T hN n ∈ TR T hN n H 0 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, validTab_emptyTab T hN n, rfl, fun i hi => ?_⟩
        simp [emptyTab] at hi
      exact Finset.card_pos.mpr ⟨emptyTab T hN n, hmem⟩
    | succ r ihr =>
      intro hr1
      rw [TR_succ_card hN H (by omega)]
      have hne : (TR T hN n H r).Nonempty := Finset.card_pos.mp (ihr (by omega))
      rcases hne with ⟨τ₀, hτ₀⟩
      have hle := Finset.single_le_sum (f := fun τ => (ncSet H τ).card) (fun _ _ => Nat.zero_le _) hτ₀
      dsimp only at hle
      have hpos := (hper_tau r (by omega) τ₀ hτ₀).2.1
      omega
  -- Average ratio bound for `|TR (r+1)| / |TR r|`:
  have hTR_ratio : ∀ r < T,
      |((TR T hN n H (r + 1)).card : ℝ) / ((TR T hN n H r).card : ℝ) - (N : ℝ) * (1 - (r : ℝ) / (M : ℝ))| ≤
        3 * (T : ℝ) * δ * (N : ℝ) := by
    intro r hr
    have hcard_pos : (0 : ℝ) < ((TR T hN n H r).card : ℝ) := by exact_mod_cast hTR_pos r (by omega)
    rw [TR_succ_card hN H hr, Nat.cast_sum]
    have hrew : (∑ τ ∈ TR T hN n H r, ((ncSet H τ).card : ℝ)) / ((TR T hN n H r).card : ℝ) -
        (N : ℝ) * (1 - (r : ℝ) / (M : ℝ)) =
        (∑ τ ∈ TR T hN n H r, (((ncSet H τ).card : ℝ) - (N : ℝ) * (1 - (r : ℝ) / (M : ℝ)))) /
          ((TR T hN n H r).card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hcard_pos)]
    rw [hrew, abs_div, _root_.abs_of_pos hcard_pos, div_le_iff₀ hcard_pos]
    calc |∑ τ ∈ TR T hN n H r, (((ncSet H τ).card : ℝ) - (N : ℝ) * (1 - (r : ℝ) / (M : ℝ)))|
        ≤ ∑ τ ∈ TR T hN n H r, |((ncSet H τ).card : ℝ) - (N : ℝ) * (1 - (r : ℝ) / (M : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _τ ∈ TR T hN n H r, (3 * (T : ℝ) * δ * (N : ℝ)) :=
          Finset.sum_le_sum (fun τ hτ => (hper_tau r (by omega) τ hτ).2.2.2.2.2)
      _ = ((TR T hN n H r).card : ℝ) * (3 * (T : ℝ) * δ * (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 3 * (T : ℝ) * δ * (N : ℝ) * ((TR T hN n H r).card : ℝ) := by ring
  exact ⟨hfiber_ge3, hTR_pos, hper_tau, hTR_ratio⟩

end QROMExactConstants.V3BalancedEmbedding
