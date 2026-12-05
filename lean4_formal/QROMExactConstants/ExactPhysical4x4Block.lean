/-
ExactPhysical4x4Block.lean
Round 11 Track 2 — Module 10 (Closes Gap (i): Exact Finite-M 4×4 Physical Block Identification & Support Invariant!)
ALL theorems proved in PURE STANDARD AXIOMS (`[propext, Classical.choice, Quot.sound]`, ZERO `native_decide`, ZERO `sorry`)!

Contains:
  1. Exact Trivial-Character (`χ_c ≡ 1`) One-Query Identities (`singleSlotPotReal_c0_fixed`, `singleSlotPotReal_c0_lv`):
     handles the `c = 0` no-op character cleanly for ALL finite alphabets `Y`!
  2. **EXACT FINITE-`M` 4×4 PHYSICAL BLOCK THEOREM (`singleSlotPotReal_exact_4x4_fixed` & `singleSlotPotReal_exact_4x4_lv`):**
     For EVERY finite alphabet `Y` (`M = |Y|`), EVERY balanced `±1`-character `χ_c` (`χ_c^2 = 1`, `∑ y, χ_c y = 0`),
     EVERY collision subset `A : Finset Y` with `2 * |A_+| < M` and `2 * |A_-| < M` (automatically covering
     degenerate dimensions `< 4`, `r_+ = 0`, `r_- = 0`, AND Case 0 `A = ∅`!), EVERY `(b, f, g, b', f', g') : ℝ`,
     and EVERY real vector `u : Y → ℝ`, proves the EXACT CLOSED-FORM ORTHONORMAL-BASIS 4×4 IDENTITY connecting
     `singleSlotPotReal d b u - singleSlotPotReal d' b' (χ_c * u)` (and Las Vegas `+ ∑ y, u y^2`) directly to the
     exact 10-entry physical 4×4 matrix on `(x0, x1, zp, zm)` plus orthogonal complement `(g - g') ‖u_{A,⊥}‖² + (f - f') ‖u_{Q,⊥}‖²`!
  3. **EXACT FINITE-`M` BRIDGE FROM 3×3 CERTIFIED PSD TO FULL `M`-DIMENSIONAL PHYSICAL INEQUALITY
     (`physical_one_query_fixed_of_3x3_psd` & `physical_one_query_lv_of_3x3_psd`):**
     Directly bridges `fixed_time_1805_continuous_domain_psd` (and `las_vegas_1505_continuous_domain_psd`) to the
     FULL `M`-dimensional physical `singleSlotPotReal` one-query inequality with explicit finite-`M` budget!
  4. **DETERMINISTIC DATABASE-SIZE SUPPORT INVARIANT (`execFixedQROM_support_card_le` & `end_to_end_fixed_time_T_query_bound_supported`):**
     Proves inductively that at step `t` of `execFixedQROM`, `allSlotsComp (ψ t) D = 0` whenever `t < dbSize D`,
     refining the end-to-end `T`-query induction so `h_step` is only needed on reachable contexts `ctxSize d ≤ t`!
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
import QROMExactConstants.EndToEndQROMInduction

namespace QROMExactConstants.ExactPhysical4x4Block

open Matrix BigOperators Real Complex
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.ConcreteMultiSlotQROM
  QROMExactConstants.EndToEndQROMInduction

/-! ### Part 1: Trivial Character (`c = 0`, `χ_c ≡ 1`) Exact Single-Slot Identities -/

section TrivialCharacter

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Exact fixed-time one-query identity for the trivial character `χ_c ≡ 1` (`c = 0`):
    nonnegative whenever `b' ≤ b`, `f' ≤ f`, `g' ≤ g`! -/
theorem singleSlotPotReal_c0_fixed (A : Finset Y) (b f g b' f' g' : ℝ)
    (hb : b' ≤ b) (hf : f' ≤ f) (hg : g' ≤ g) (u : Y → ℝ) :
    let d : Y → ℝ := fun y => if y ∈ A then g else f
    let d' : Y → ℝ := fun y => if y ∈ A then g' else f'
    singleSlotPotReal d' b' (fun y => 1 * u y) ≤ singleSlotPotReal d b u := by
  dsimp only
  simp_rw [one_mul]
  unfold singleSlotPotReal
  dsimp only
  apply add_le_add
  · apply Finset.sum_le_sum; intro y _
    split_ifs
    · exact mul_le_mul_of_nonneg_right hg (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right hf (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right hb (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- Exact Las Vegas one-query identity for the trivial character `χ_c ≡ 1` (`c = 0`):
    holds whenever `b ≤ 1 + b'`, `f ≤ 1 + f'`, `g ≤ 1 + g'`! -/
theorem singleSlotPotReal_c0_lv [Nonempty Y] (A : Finset Y) (b f g b' f' g' : ℝ)
    (hb : b ≤ 1 + b') (hf : f ≤ 1 + f') (hg : g ≤ 1 + g') (u : Y → ℝ) :
    let d : Y → ℝ := fun y => if y ∈ A then g else f
    let d' : Y → ℝ := fun y => if y ∈ A then g' else f'
    singleSlotPotReal d b u ≤ (∑ y : Y, u y ^ 2) + singleSlotPotReal d' b' (fun y => 1 * u y) := by
  dsimp only
  simp_rw [one_mul]
  unfold singleSlotPotReal
  dsimp only
  set M : ℝ := (Fintype.card Y : ℝ)
  set μ : ℝ := (1 / M) * ∑ y : Y, u y
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr Fintype.card_pos
  have hvar : ∑ y : Y, u y ^ 2 = (∑ y : Y, (u y - μ) ^ 2) + M * μ ^ 2 := by
    have hpt : ∀ y : Y, (u y - μ) ^ 2 = u y ^ 2 - 2 * μ * u y + μ ^ 2 := fun y => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hS : ∑ y : Y, u y = M * μ := by
      simp only [μ]; field_simp [ne_of_gt hM]
    rw [hS]; ring
  rw [hvar]
  have hsum :
      ∑ y : Y, (if y ∈ A then g else f) * (u y - μ) ^ 2 ≤
      (∑ y : Y, (u y - μ) ^ 2) + ∑ y : Y, (if y ∈ A then g' else f') * (u y - μ) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro y _
    split_ifs
    · nlinarith [sq_nonneg (u y - μ)]
    · nlinarith [sq_nonneg (u y - μ)]
  have hmean : b * (M * μ ^ 2) ≤ M * μ ^ 2 + b' * (M * μ ^ 2) := by
    nlinarith [mul_nonneg (le_of_lt hM) (sq_nonneg μ)]
  linarith

end TrivialCharacter

/-! ### Part 2: Exact Finite-`M` 4×4 Physical Block Identity on `(x0, x1, zp, zm)` -/

section Exact4x4Block

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

private lemma balanced_piece_cards (A : Finset Y) (χ_c : Y → ℝ)
    (hχ : ∀ y, χ_c y ^ 2 = 1) (hbal : ∑ y : Y, χ_c y = 0) :
    letI : DecidablePred (fun y => χ_c y = 1) := Classical.decPred _
    let n0 : ℝ := ((A.filter (fun y => χ_c y = 1)).card : ℝ)
    let n1 : ℝ := ((A.filter (fun y => χ_c y ≠ 1)).card : ℝ)
    let n2 : ℝ := ((Aᶜ.filter (fun y => χ_c y = 1)).card : ℝ)
    let n3 : ℝ := ((Aᶜ.filter (fun y => χ_c y ≠ 1)).card : ℝ)
    n0 + n2 = (Fintype.card Y : ℝ) / 2 ∧ n1 + n3 = (Fintype.card Y : ℝ) / 2 := by
  classical
  dsimp only
  have hchi_neg : ∀ y, χ_c y ≠ 1 → χ_c y = -1 := fun y hne =>
    (sq_eq_one_iff.mp (hχ y)).resolve_left hne
  have htot :
      ((A.filter (fun y => χ_c y = 1)).card : ℝ) + ((A.filter (fun y => χ_c y ≠ 1)).card : ℝ) +
      (((Aᶜ.filter (fun y => χ_c y = 1)).card : ℝ) + ((Aᶜ.filter (fun y => χ_c y ≠ 1)).card : ℝ)) =
      (Fintype.card Y : ℝ) := by
    have hA : (A.filter (fun y => χ_c y = 1)).card + (A.filter (fun y => χ_c y ≠ 1)).card = A.card :=
      Finset.filter_card_add_filter_neg_card_eq_card (fun y => χ_c y = 1)
    have hQ : (Aᶜ.filter (fun y => χ_c y = 1)).card + (Aᶜ.filter (fun y => χ_c y ≠ 1)).card = Aᶜ.card :=
      Finset.filter_card_add_filter_neg_card_eq_card (fun y => χ_c y = 1)
    have hAQ : A.card + Aᶜ.card = Fintype.card Y := Finset.card_add_card_compl A
    exact_mod_cast (by omega : (A.filter (fun y => χ_c y = 1)).card + (A.filter (fun y => χ_c y ≠ 1)).card +
      ((Aᶜ.filter (fun y => χ_c y = 1)).card + (Aᶜ.filter (fun y => χ_c y ≠ 1)).card) = Fintype.card Y)
  have hdiff :
      (((A.filter (fun y => χ_c y = 1)).card : ℝ) + ((Aᶜ.filter (fun y => χ_c y = 1)).card : ℝ)) -
      (((A.filter (fun y => χ_c y ≠ 1)).card : ℝ) + ((Aᶜ.filter (fun y => χ_c y ≠ 1)).card : ℝ)) = 0 := by
    have hsplit : ∑ y : Y, χ_c y =
        (∑ y ∈ A.filter (fun y => χ_c y = 1), χ_c y) + (∑ y ∈ A.filter (fun y => χ_c y ≠ 1), χ_c y) +
        ((∑ y ∈ Aᶜ.filter (fun y => χ_c y = 1), χ_c y) + (∑ y ∈ Aᶜ.filter (fun y => χ_c y ≠ 1), χ_c y)) := by
      rw [← Finset.sum_add_sum_compl A χ_c,
          Finset.sum_filter_add_sum_filter_not A (fun y => χ_c y = 1),
          Finset.sum_filter_add_sum_filter_not Aᶜ (fun y => χ_c y = 1)]
    have h1 : ∑ y ∈ A.filter (fun y => χ_c y = 1), χ_c y = ((A.filter (fun y => χ_c y = 1)).card : ℝ) := by
      rw [Finset.sum_congr rfl (fun y hy => (Finset.mem_filter.mp hy).2)]; simp
    have h2 : ∑ y ∈ A.filter (fun y => χ_c y ≠ 1), χ_c y = -((A.filter (fun y => χ_c y ≠ 1)).card : ℝ) := by
      rw [Finset.sum_congr rfl (fun y hy => hchi_neg y (Finset.mem_filter.mp hy).2)]; simp
    have h3 : ∑ y ∈ Aᶜ.filter (fun y => χ_c y = 1), χ_c y = ((Aᶜ.filter (fun y => χ_c y = 1)).card : ℝ) := by
      rw [Finset.sum_congr rfl (fun y hy => (Finset.mem_filter.mp hy).2)]; simp
    have h4 : ∑ y ∈ Aᶜ.filter (fun y => χ_c y ≠ 1), χ_c y = -((Aᶜ.filter (fun y => χ_c y ≠ 1)).card : ℝ) := by
      rw [Finset.sum_congr rfl (fun y hy => hchi_neg y (Finset.mem_filter.mp hy).2)]; simp
    rw [h1, h2, h3, h4] at hsplit
    linarith
  constructor <;> linarith

/-- Pure real-algebra core of the exact finite-`M` 4×4 orthonormal-basis block identity
    (zero `Finset` terms in context for instant elaboration!). -/
private theorem four_piece_exact_4x4_algebra
    {M n0 n1 n2 n3 m0 m1 m2 m3 b f g b' f' g' : ℝ}
    (hM_pos : 0 < M) (hn0_nn : 0 ≤ n0) (hn1_nn : 0 ≤ n1) (hn2_pos : 0 < n2) (hn3_pos : 0 < n3)
    (hn02 : n0 + n2 = M / 2) (hn13 : n1 + n3 = M / 2) :
    let μ : ℝ := (1 / M) * (n0 * m0 + n1 * m1 + n2 * m2 + n3 * m3)
    let μ_c : ℝ := (1 / M) * (n0 * m0 - n1 * m1 + n2 * m2 - n3 * m3)
    let Q_curr : ℝ := g * (n0 * (m0 - μ) ^ 2 + n1 * (m1 - μ) ^ 2) +
      f * (n2 * (m2 - μ) ^ 2 + n3 * (m3 - μ) ^ 2) + b * (M * μ ^ 2)
    let Q_next : ℝ := g' * (n0 * (m0 - μ_c) ^ 2 + n1 * (-m1 - μ_c) ^ 2) +
      f' * (n2 * (m2 - μ_c) ^ 2 + n3 * (-m3 - μ_c) ^ 2) + b' * (M * μ_c ^ 2)
    ∃ x0 x1 zp zm : ℝ,
      (n0 * m0 ^ 2 + n1 * m1 ^ 2 + n2 * m2 ^ 2 + n3 * m3 ^ 2 = x0 ^ 2 + x1 ^ 2 + zp ^ 2 + zm ^ 2) ∧
      (Q_curr - Q_next =
        ((b - f') - ((n0 + n1) / M) * (g' - f')) * x0 ^ 2 +
        ((f - b') + ((n0 + n1) / M) * (g - f)) * x1 ^ 2 +
        ((g - g') - (2 * n0 / M) * ((g - g') - (f - f'))) * zp ^ 2 +
        ((g - g') - (2 * n1 / M) * ((g - g') - (f - f'))) * zm ^ 2 -
        2 * (g' - f') * Real.sqrt ((n0 / M) * (1 - 2 * n0 / M)) * x0 * zp +
        2 * (g - f) * Real.sqrt ((n0 / M) * (1 - 2 * n0 / M)) * x1 * zp -
        2 * (g' - f') * Real.sqrt ((n1 / M) * (1 - 2 * n1 / M)) * x0 * zm -
        2 * (g - f) * Real.sqrt ((n1 / M) * (1 - 2 * n1 / M)) * x1 * zm) := by
  dsimp only
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt (le_of_lt hM_pos)
  have hsqM_ne : Real.sqrt M ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hM_pos)
  set μ : ℝ := (1 / M) * (n0 * m0 + n1 * m1 + n2 * m2 + n3 * m3)
  set μ_c : ℝ := (1 / M) * (n0 * m0 - n1 * m1 + n2 * m2 - n3 * m3)
  set pp : ℝ := 2 * n0 / M
  set pm : ℝ := 2 * n1 / M
  have hpp_nn : 0 ≤ pp := by positivity
  have hpm_nn : 0 ≤ pm := by positivity
  have h1mpp_eq : 1 - pp = 2 * n2 / M := by simp only [pp]; field_simp [hM_ne]; linarith
  have h1mpm_eq : 1 - pm = 2 * n3 / M := by simp only [pm]; field_simp [hM_ne]; linarith
  have h1mpp_pos : 0 < 1 - pp := by rw [h1mpp_eq]; positivity
  have h1mpm_pos : 0 < 1 - pm := by rw [h1mpm_eq]; positivity
  set x0 : ℝ := Real.sqrt M * μ
  set x1 : ℝ := Real.sqrt M * μ_c
  set x2 : ℝ := Real.sqrt n0 * m0
  set x3 : ℝ := Real.sqrt n1 * m1
  set yp : ℝ := (x0 + x1) / Real.sqrt 2
  set ym : ℝ := (x0 - x1) / Real.sqrt 2
  set zp : ℝ := (x2 - Real.sqrt pp * yp) / Real.sqrt (1 - pp)
  set zm : ℝ := (x3 - Real.sqrt pm * ym) / Real.sqrt (1 - pm)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsqn0 : Real.sqrt n0 ^ 2 = n0 := Real.sq_sqrt hn0_nn
  have hsqn1 : Real.sqrt n1 ^ 2 = n1 := Real.sq_sqrt hn1_nn
  have hsqpp : Real.sqrt pp ^ 2 = pp := Real.sq_sqrt hpp_nn
  have hsqpm : Real.sqrt pm ^ 2 = pm := Real.sq_sqrt hpm_nn
  have hsq1mpp : Real.sqrt (1 - pp) ^ 2 = 1 - pp := Real.sq_sqrt (le_of_lt h1mpp_pos)
  have hsq1mpm : Real.sqrt (1 - pm) ^ 2 = 1 - pm := Real.sq_sqrt (le_of_lt h1mpm_pos)
  have hsq1mpp_ne : Real.sqrt (1 - pp) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mpp_pos)
  have hsq1mpm_ne : Real.sqrt (1 - pm) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mpm_pos)
  have hn2m2 : n2 * m2 = (M / 2) * (μ + μ_c) - n0 * m0 := by simp only [μ, μ_c]; field_simp [hM_ne]; ring
  have hn3m3 : n3 * m3 = (M / 2) * (μ - μ_c) - n1 * m1 := by simp only [μ, μ_c]; field_simp [hM_ne]; ring
  have hx0_sq : x0 ^ 2 = M * μ ^ 2 := by simp only [x0]; rw [mul_pow, hsqM]
  have hx1_sq : x1 ^ 2 = M * μ_c ^ 2 := by simp only [x1]; rw [mul_pow, hsqM]
  have hsqrt_pp_prod : Real.sqrt pp * Real.sqrt (M / 2) = Real.sqrt n0 := by
    rw [← Real.sqrt_mul hpp_nn]; congr 1; simp only [pp]; field_simp [hM_ne]
  have hsqrt_pm_prod : Real.sqrt pm * Real.sqrt (M / 2) = Real.sqrt n1 := by
    rw [← Real.sqrt_mul hpm_nn]; congr 1; simp only [pm]; field_simp [hM_ne]
  have hsqrt_2M : Real.sqrt M / Real.sqrt 2 = Real.sqrt (M / 2) := (Real.sqrt_div (le_of_lt hM_pos) 2).symm
  have hsqrt_pp2 : Real.sqrt pp / Real.sqrt 2 = Real.sqrt n0 / Real.sqrt M := by
    rw [← Real.sqrt_div hpp_nn, ← Real.sqrt_div hn0_nn]; congr 1; simp only [pp]; field_simp [hM_ne]; ring
  have hsqrt_pm2 : Real.sqrt pm / Real.sqrt 2 = Real.sqrt n1 / Real.sqrt M := by
    rw [← Real.sqrt_div hpm_nn, ← Real.sqrt_div hn1_nn]; congr 1; simp only [pm]; field_simp [hM_ne]; ring
  have hsqrt_cp : Real.sqrt (1 - pp) * (Real.sqrt pp / Real.sqrt 2) =
      Real.sqrt ((n0 / M) * (1 - 2 * n0 / M)) := by
    rw [hsqrt_pp2, ← Real.sqrt_div hn0_nn, ← Real.sqrt_mul (le_of_lt h1mpp_pos)]; congr 1; simp only [pp]; ring
  have hsqrt_cm : Real.sqrt (1 - pm) * (Real.sqrt pm / Real.sqrt 2) =
      Real.sqrt ((n1 / M) * (1 - 2 * n1 / M)) := by
    rw [hsqrt_pm2, ← Real.sqrt_div hn1_nn, ← Real.sqrt_mul (le_of_lt h1mpm_pos)]; congr 1; simp only [pm]; ring
  have hhalf_p : n0 * m0 ^ 2 + n2 * m2 ^ 2 = yp ^ 2 + zp ^ 2 := by
    have hn2_eq : n2 = (M / 2) * (1 - pp) := by rw [h1mpp_eq]; field_simp [hM_ne]; ring
    have hnum : n2 * m2 = Real.sqrt (M / 2) * (yp - Real.sqrt pp * x2) := by
      have h1 : Real.sqrt (M / 2) * yp = (M / 2) * (μ + μ_c) := by
        simp only [yp, x0, x1]
        rw [show (Real.sqrt M * μ + Real.sqrt M * μ_c) / Real.sqrt 2 = (Real.sqrt M / Real.sqrt 2) * (μ + μ_c) by ring,
            hsqrt_2M, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
      have h2 : Real.sqrt (M / 2) * (Real.sqrt pp * x2) = n0 * m0 := by
        calc Real.sqrt (M / 2) * (Real.sqrt pp * x2)
            = (Real.sqrt pp * Real.sqrt (M / 2)) * (Real.sqrt n0 * m0) := by simp only [x2]; ring
          _ = Real.sqrt n0 * (Real.sqrt n0 * m0) := by rw [hsqrt_pp_prod]
          _ = Real.sqrt n0 ^ 2 * m0 := by ring
          _ = n0 * m0 := by rw [hsqn0]
      rw [mul_sub, h1, h2, hn2m2]
    have hm2_sq : n2 * m2 ^ 2 = (yp - Real.sqrt pp * x2) ^ 2 / (1 - pp) := by
      have hsq : (n2 * m2) ^ 2 = (M / 2) * (yp - Real.sqrt pp * x2) ^ 2 := by
        rw [hnum, mul_pow, Real.sq_sqrt (by positivity)]
      have hn2_ne : n2 ≠ 0 := ne_of_gt hn2_pos
      have h1mpp_ne : 1 - pp ≠ 0 := ne_of_gt h1mpp_pos
      rw [show n2 * m2 ^ 2 = (n2 * m2) ^ 2 / n2 by field_simp [hn2_ne]; ring, hsq, hn2_eq]
      field_simp [hM_ne, h1mpp_ne]; ring
    have hx2_sq : x2 ^ 2 = n0 * m0 ^ 2 := by simp only [x2]; rw [mul_pow, hsqn0]
    have hzp_sq : zp ^ 2 = (x2 - Real.sqrt pp * yp) ^ 2 / (1 - pp) := by simp only [zp]; rw [div_pow, hsq1mpp]
    rw [← hx2_sq, hm2_sq, hzp_sq]
    have h1mpp_ne : 1 - pp ≠ 0 := ne_of_gt h1mpp_pos
    field_simp [h1mpp_ne]
    linear_combination (x2 ^ 2 - yp ^ 2) * hsqpp
  have hhalf_m : n1 * m1 ^ 2 + n3 * m3 ^ 2 = ym ^ 2 + zm ^ 2 := by
    have hn3_eq : n3 = (M / 2) * (1 - pm) := by rw [h1mpm_eq]; field_simp [hM_ne]; ring
    have hnum : n3 * m3 = Real.sqrt (M / 2) * (ym - Real.sqrt pm * x3) := by
      have h1 : Real.sqrt (M / 2) * ym = (M / 2) * (μ - μ_c) := by
        simp only [ym, x0, x1]
        rw [show (Real.sqrt M * μ - Real.sqrt M * μ_c) / Real.sqrt 2 = (Real.sqrt M / Real.sqrt 2) * (μ - μ_c) by ring,
            hsqrt_2M, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
      have h2 : Real.sqrt (M / 2) * (Real.sqrt pm * x3) = n1 * m1 := by
        calc Real.sqrt (M / 2) * (Real.sqrt pm * x3)
            = (Real.sqrt pm * Real.sqrt (M / 2)) * (Real.sqrt n1 * m1) := by simp only [x3]; ring
          _ = Real.sqrt n1 * (Real.sqrt n1 * m1) := by rw [hsqrt_pm_prod]
          _ = Real.sqrt n1 ^ 2 * m1 := by ring
          _ = n1 * m1 := by rw [hsqn1]
      rw [mul_sub, h1, h2, hn3m3]
    have hm3_sq : n3 * m3 ^ 2 = (ym - Real.sqrt pm * x3) ^ 2 / (1 - pm) := by
      have hsq : (n3 * m3) ^ 2 = (M / 2) * (ym - Real.sqrt pm * x3) ^ 2 := by
        rw [hnum, mul_pow, Real.sq_sqrt (by positivity)]
      have hn3_ne : n3 ≠ 0 := ne_of_gt hn3_pos
      have h1mpm_ne : 1 - pm ≠ 0 := ne_of_gt h1mpm_pos
      rw [show n3 * m3 ^ 2 = (n3 * m3) ^ 2 / n3 by field_simp [hn3_ne]; ring, hsq, hn3_eq]
      field_simp [hM_ne, h1mpm_ne]; ring
    have hx3_sq : x3 ^ 2 = n1 * m1 ^ 2 := by simp only [x3]; rw [mul_pow, hsqn1]
    have hzm_sq : zm ^ 2 = (x3 - Real.sqrt pm * ym) ^ 2 / (1 - pm) := by simp only [zm]; rw [div_pow, hsq1mpm]
    rw [← hx3_sq, hm3_sq, hzm_sq]
    have h1mpm_ne : 1 - pm ≠ 0 := ne_of_gt h1mpm_pos
    field_simp [h1mpm_ne]
    linear_combination (x3 ^ 2 - ym ^ 2) * hsqpm
  have hyp_ym : yp ^ 2 + ym ^ 2 = x0 ^ 2 + x1 ^ 2 := by simp only [yp, ym]; rw [div_pow, div_pow, hsq2]; ring
  have hparseval : n0 * m0 ^ 2 + n1 * m1 ^ 2 + n2 * m2 ^ 2 + n3 * m3 ^ 2 =
      x0 ^ 2 + x1 ^ 2 + zp ^ 2 + zm ^ 2 := by linarith
  have hx2_eq : x2 = Real.sqrt (1 - pp) * zp + (Real.sqrt pp / Real.sqrt 2) * x0 + (Real.sqrt pp / Real.sqrt 2) * x1 := by
    simp only [zp, yp]; field_simp [hsq1mpp_ne, hsq2_ne]; ring
  have hx3_eq : x3 = Real.sqrt (1 - pm) * zm + (Real.sqrt pm / Real.sqrt 2) * x0 - (Real.sqrt pm / Real.sqrt 2) * x1 := by
    simp only [zm, ym]; field_simp [hsq1mpm_ne, hsq2_ne]; ring
  have hA0_curr : n0 * (m0 - μ) ^ 2 = (Real.sqrt (1 - pp) * zp + (Real.sqrt pp / Real.sqrt 2) * x1) ^ 2 := by
    have hlin : Real.sqrt n0 * (m0 - μ) = Real.sqrt (1 - pp) * zp + (Real.sqrt pp / Real.sqrt 2) * x1 := by
      have hμ : Real.sqrt n0 * μ = (Real.sqrt pp / Real.sqrt 2) * x0 := by
        rw [hsqrt_pp2]; simp only [x0]; field_simp [hsqM_ne]; ring
      have hsub : Real.sqrt n0 * (m0 - μ) = x2 - Real.sqrt n0 * μ := by simp only [x2]; ring
      linear_combination hsub + hx2_eq - hμ
    rw [← hlin, mul_pow, hsqn0]
  have hA1_curr : n1 * (m1 - μ) ^ 2 = (Real.sqrt (1 - pm) * zm - (Real.sqrt pm / Real.sqrt 2) * x1) ^ 2 := by
    have hlin : Real.sqrt n1 * (m1 - μ) = Real.sqrt (1 - pm) * zm - (Real.sqrt pm / Real.sqrt 2) * x1 := by
      have hμ : Real.sqrt n1 * μ = (Real.sqrt pm / Real.sqrt 2) * x0 := by
        rw [hsqrt_pm2]; simp only [x0]; field_simp [hsqM_ne]; ring
      have hsub : Real.sqrt n1 * (m1 - μ) = x3 - Real.sqrt n1 * μ := by simp only [x3]; ring
      linear_combination hsub + hx3_eq - hμ
    rw [← hlin, mul_pow, hsqn1]
  have hA0_next : n0 * (m0 - μ_c) ^ 2 = (Real.sqrt (1 - pp) * zp + (Real.sqrt pp / Real.sqrt 2) * x0) ^ 2 := by
    have hlin : Real.sqrt n0 * (m0 - μ_c) = Real.sqrt (1 - pp) * zp + (Real.sqrt pp / Real.sqrt 2) * x0 := by
      have hμ : Real.sqrt n0 * μ_c = (Real.sqrt pp / Real.sqrt 2) * x1 := by
        rw [hsqrt_pp2]; simp only [x1]; field_simp [hsqM_ne]; ring
      have hsub : Real.sqrt n0 * (m0 - μ_c) = x2 - Real.sqrt n0 * μ_c := by simp only [x2]; ring
      linear_combination hsub + hx2_eq - hμ
    rw [← hlin, mul_pow, hsqn0]
  have hA1_next : n1 * (-m1 - μ_c) ^ 2 = (Real.sqrt (1 - pm) * zm + (Real.sqrt pm / Real.sqrt 2) * x0) ^ 2 := by
    have hlin : Real.sqrt n1 * (m1 + μ_c) = Real.sqrt (1 - pm) * zm + (Real.sqrt pm / Real.sqrt 2) * x0 := by
      have hμ : Real.sqrt n1 * μ_c = (Real.sqrt pm / Real.sqrt 2) * x1 := by
        rw [hsqrt_pm2]; simp only [x1]; field_simp [hsqM_ne]; ring
      have hadd : Real.sqrt n1 * (m1 + μ_c) = x3 + Real.sqrt n1 * μ_c := by simp only [x3]; ring
      linear_combination hadd + hx3_eq + hμ
    rw [show (-m1 - μ_c) ^ 2 = (m1 + μ_c) ^ 2 by ring, ← hlin, mul_pow, hsqn1]
  have hvar_curr :
      n0 * (m0 - μ) ^ 2 + n1 * (m1 - μ) ^ 2 + n2 * (m2 - μ) ^ 2 + n3 * (m3 - μ) ^ 2 =
      (x0 ^ 2 + x1 ^ 2 + zp ^ 2 + zm ^ 2) - x0 ^ 2 := by
    rw [← hparseval, hx0_sq]
    have htotM : n0 + n1 + n2 + n3 = M := by linear_combination hn02 + hn13
    have hsum_eq : n0 * m0 + n1 * m1 + n2 * m2 + n3 * m3 = M * μ := by simp only [μ]; field_simp [hM_ne]
    linear_combination -2 * μ * hsum_eq + μ ^ 2 * htotM
  have hvar_next :
      n0 * (m0 - μ_c) ^ 2 + n1 * (-m1 - μ_c) ^ 2 + n2 * (m2 - μ_c) ^ 2 + n3 * (-m3 - μ_c) ^ 2 =
      (x0 ^ 2 + x1 ^ 2 + zp ^ 2 + zm ^ 2) - x1 ^ 2 := by
    rw [← hparseval, hx1_sq]
    have htotM : n0 + n1 + n2 + n3 = M := by linear_combination hn02 + hn13
    have hsum_eq : n0 * m0 - n1 * m1 + n2 * m2 - n3 * m3 = M * μ_c := by simp only [μ_c]; field_simp [hM_ne]
    linear_combination -2 * μ_c * hsum_eq + μ_c ^ 2 * htotM
  have hQc_rw :
      g * (n0 * (m0 - μ) ^ 2 + n1 * (m1 - μ) ^ 2) + f * (n2 * (m2 - μ) ^ 2 + n3 * (m3 - μ) ^ 2) + b * (M * μ ^ 2) =
      f * (x0 ^ 2 + x1 ^ 2 + zp ^ 2 + zm ^ 2) + (b - f) * x0 ^ 2 +
      (g - f) * (n0 * (m0 - μ) ^ 2 + n1 * (m1 - μ) ^ 2) := by
    linear_combination f * hvar_curr - b * hx0_sq
  have hQn_rw :
      g' * (n0 * (m0 - μ_c) ^ 2 + n1 * (-m1 - μ_c) ^ 2) + f' * (n2 * (m2 - μ_c) ^ 2 + n3 * (-m3 - μ_c) ^ 2) + b' * (M * μ_c ^ 2) =
      f' * (x0 ^ 2 + x1 ^ 2 + zp ^ 2 + zm ^ 2) + (b' - f') * x1 ^ 2 +
      (g' - f') * (n0 * (m0 - μ_c) ^ 2 + n1 * (-m1 - μ_c) ^ 2) := by
    linear_combination f' * hvar_next - b' * hx1_sq
  have hpp_half : (Real.sqrt pp / Real.sqrt 2) ^ 2 = n0 / M := by
    rw [div_pow, hsqpp, hsq2]; simp only [pp]; field_simp [hM_ne]; ring
  have hpm_half : (Real.sqrt pm / Real.sqrt 2) ^ 2 = n1 / M := by
    rw [div_pow, hsqpm, hsq2]; simp only [pm]; field_simp [hM_ne]; ring
  set cp := Real.sqrt ((n0 / M) * (1 - 2 * n0 / M))
  set cm := Real.sqrt ((n1 / M) * (1 - 2 * n1 / M))
  have hsq_A0c : (Real.sqrt (1 - pp) * zp + (Real.sqrt pp / Real.sqrt 2) * x1) ^ 2 =
      (1 - pp) * zp ^ 2 + 2 * cp * x1 * zp + (n0 / M) * x1 ^ 2 := by
    calc _ = Real.sqrt (1 - pp) ^ 2 * zp ^ 2 +
            2 * (Real.sqrt (1 - pp) * (Real.sqrt pp / Real.sqrt 2)) * x1 * zp +
            (Real.sqrt pp / Real.sqrt 2) ^ 2 * x1 ^ 2 := by ring
      _ = _ := by rw [hsq1mpp, hsqrt_cp, hpp_half]
  have hsq_A1c : (Real.sqrt (1 - pm) * zm - (Real.sqrt pm / Real.sqrt 2) * x1) ^ 2 =
      (1 - pm) * zm ^ 2 - 2 * cm * x1 * zm + (n1 / M) * x1 ^ 2 := by
    calc _ = Real.sqrt (1 - pm) ^ 2 * zm ^ 2 -
            2 * (Real.sqrt (1 - pm) * (Real.sqrt pm / Real.sqrt 2)) * x1 * zm +
            (Real.sqrt pm / Real.sqrt 2) ^ 2 * x1 ^ 2 := by ring
      _ = _ := by rw [hsq1mpm, hsqrt_cm, hpm_half]
  have hsq_A0n : (Real.sqrt (1 - pp) * zp + (Real.sqrt pp / Real.sqrt 2) * x0) ^ 2 =
      (1 - pp) * zp ^ 2 + 2 * cp * x0 * zp + (n0 / M) * x0 ^ 2 := by
    calc _ = Real.sqrt (1 - pp) ^ 2 * zp ^ 2 +
            2 * (Real.sqrt (1 - pp) * (Real.sqrt pp / Real.sqrt 2)) * x0 * zp +
            (Real.sqrt pp / Real.sqrt 2) ^ 2 * x0 ^ 2 := by ring
      _ = _ := by rw [hsq1mpp, hsqrt_cp, hpp_half]
  have hsq_A1n : (Real.sqrt (1 - pm) * zm + (Real.sqrt pm / Real.sqrt 2) * x0) ^ 2 =
      (1 - pm) * zm ^ 2 + 2 * cm * x0 * zm + (n1 / M) * x0 ^ 2 := by
    calc _ = Real.sqrt (1 - pm) ^ 2 * zm ^ 2 +
            2 * (Real.sqrt (1 - pm) * (Real.sqrt pm / Real.sqrt 2)) * x0 * zm +
            (Real.sqrt pm / Real.sqrt 2) ^ 2 * x0 ^ 2 := by ring
      _ = _ := by rw [hsq1mpm, hsqrt_cm, hpm_half]
  refine ⟨x0, x1, zp, zm, hparseval, ?_⟩
  rw [hQc_rw, hQn_rw, hA0_curr, hA1_curr, hA0_next, hA1_next, hsq_A0c, hsq_A1c, hsq_A0n, hsq_A1n]
  simp only [pp, pm]
  clear_value x0 x1 zp zm cp cm
  ring

/-- **EXACT FINITE-`M` 4×4 PHYSICAL BLOCK IDENTITY (FIXED-TIME, PURE STANDARD AXIOMS):**
    For EVERY finite nonempty alphabet `Y`, EVERY balanced `±1`-character `χ_c`, EVERY collision
    subset `A : Finset Y` with `2 * |A_+| < |Y|` and `2 * |A_-| < |Y|` (covering ALL degenerate
    dimensions `< 4`, `r_+ = 0`, `r_- = 0`, and Case 0 `A = ∅`!), EVERY `(b, f, g, b', f', g') : ℝ`,
    and EVERY real vector `u : Y → ℝ`, there exist explicit orthonormal-basis active coordinates
    `(x0, x1, zp, zm) ∈ ℝ⁴` satisfying BOTH:
      1. `∑ y, (activeProj4D A χ_c u y)^2 = x0^2 + x1^2 + zp^2 + zm^2` (exact 4D Parseval!), AND
      2. `singleSlotPotReal d b u - singleSlotPotReal d' b' (χ_c * u)` equals the EXACT 10-entry
         physical 4×4 quadratic form on `(x0, x1, zp, zm)` plus `(g - g') ‖u_{A,⊥}‖² + (f - f') ‖u_{Q,⊥}‖²`! -/
theorem singleSlotPotReal_exact_4x4_fixed [Nonempty Y]
    (A : Finset Y) (χ_c : Y → ℝ)
    (hχ : ∀ y, χ_c y ^ 2 = 1) (hbal : ∑ y : Y, χ_c y = 0)
    (hr : 2 * A.card < Fintype.card Y)
    (b f g b' f' g' : ℝ) (u : Y → ℝ) :
    letI : DecidablePred (fun y => χ_c y = 1) := Classical.decPred _
    let M : ℝ := (Fintype.card Y : ℝ)
    let r_p : ℝ := ((A.filter (fun y => χ_c y = 1)).card : ℝ)
    let r_m : ℝ := ((A.filter (fun y => χ_c y ≠ 1)).card : ℝ)
    let r : ℝ := r_p + r_m
    let d : Y → ℝ := fun y => if y ∈ A then g else f
    let d' : Y → ℝ := fun y => if y ∈ A then g' else f'
    let u_act := activeProj4D A χ_c u
    let u_perp := perpProj4D A χ_c u
    ∃ x0 x1 zp zm : ℝ,
      (∑ y : Y, u_act y ^ 2 = x0 ^ 2 + x1 ^ 2 + zp ^ 2 + zm ^ 2) ∧
      (singleSlotPotReal d b u - singleSlotPotReal d' b' (fun y => χ_c y * u y) =
        ((b - f') - (r / M) * (g' - f')) * x0 ^ 2 +
        ((f - b') + (r / M) * (g - f)) * x1 ^ 2 +
        ((g - g') - (2 * r_p / M) * ((g - g') - (f - f'))) * zp ^ 2 +
        ((g - g') - (2 * r_m / M) * ((g - g') - (f - f'))) * zm ^ 2 -
        2 * (g' - f') * Real.sqrt ((r_p / M) * (1 - 2 * r_p / M)) * x0 * zp +
        2 * (g - f) * Real.sqrt ((r_p / M) * (1 - 2 * r_p / M)) * x1 * zp -
        2 * (g' - f') * Real.sqrt ((r_m / M) * (1 - 2 * r_m / M)) * x0 * zm -
        2 * (g - f) * Real.sqrt ((r_m / M) * (1 - 2 * r_m / M)) * x1 * zm +
        (g - g') * (∑ y ∈ A, u_perp y ^ 2) + (f - f') * (∑ y ∈ Aᶜ, u_perp y ^ 2)) := by
  classical
  dsimp only
  rw [singleSlotPotReal_constructive_4D_reduction A χ_c hχ b f g b' f' g' u]
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  let A_pos := A.filter (fun y => χ_c y = 1)
  let A_neg := A.filter (fun y => χ_c y ≠ 1)
  let Q_pos := Aᶜ.filter (fun y => χ_c y = 1)
  let Q_neg := Aᶜ.filter (fun y => χ_c y ≠ 1)
  set n0 : ℝ := (A_pos.card : ℝ)
  set n1 : ℝ := (A_neg.card : ℝ)
  set n2 : ℝ := (Q_pos.card : ℝ)
  set n3 : ℝ := (Q_neg.card : ℝ)
  have hn0_nn : 0 ≤ n0 := Nat.cast_nonneg _
  have hn1_nn : 0 ≤ n1 := Nat.cast_nonneg _
  have hbal_cards := balanced_piece_cards A χ_c hχ hbal
  have hn02 : n0 + n2 = M / 2 := hbal_cards.1
  have hn13 : n1 + n3 = M / 2 := hbal_cards.2
  have hr_eq : n0 + n1 = (A.card : ℝ) := by
    have hcard : A_pos.card + A_neg.card = A.card :=
      Finset.filter_card_add_filter_neg_card_eq_card (s := A) (fun y => χ_c y = 1)
    simp only [n0, n1]; exact_mod_cast hcard
  have hr_lt : 2 * (n0 + n1) < M := by
    rw [hr_eq]; simp only [M]; exact_mod_cast hr
  have hn2_pos : 0 < n2 := by linarith
  have hn3_pos : 0 < n3 := by linarith
  set m0 : ℝ := pieceMean A_pos u
  set m1 : ℝ := pieceMean A_neg u
  set m2 : ℝ := pieceMean Q_pos u
  set m3 : ℝ := pieceMean Q_neg u
  have hAp : ∀ y ∈ A_pos, activeProj4D A χ_c u y = m0 := fun y hy => by
    unfold activeProj4D; simp [(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2, m0, A_pos]
  have hAn : ∀ y ∈ A_neg, activeProj4D A χ_c u y = m1 := fun y hy => by
    unfold activeProj4D; simp [(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2, m1, A_neg]
  have hQp : ∀ y ∈ Q_pos, activeProj4D A χ_c u y = m2 := fun y hy => by
    have hna : y ∉ A := Finset.mem_compl.mp (Finset.mem_filter.mp hy).1
    unfold activeProj4D; simp [hna, (Finset.mem_filter.mp hy).2, m2, Q_pos]
  have hQn : ∀ y ∈ Q_neg, activeProj4D A χ_c u y = m3 := fun y hy => by
    have hna : y ∉ A := Finset.mem_compl.mp (Finset.mem_filter.mp hy).1
    unfold activeProj4D; simp [hna, (Finset.mem_filter.mp hy).2, m3, Q_neg]
  have hchi_neg : ∀ y, χ_c y ≠ 1 → χ_c y = -1 := fun y hne =>
    (sq_eq_one_iff.mp (hχ y)).resolve_left hne
  have hsplit4 : ∀ h_fn : Y → ℝ,
      ∑ y : Y, h_fn y = (∑ y ∈ A_pos, h_fn y) + (∑ y ∈ A_neg, h_fn y) +
        ((∑ y ∈ Q_pos, h_fn y) + (∑ y ∈ Q_neg, h_fn y)) := fun h_fn => by
    rw [← Finset.sum_add_sum_compl A h_fn,
        Finset.sum_filter_add_sum_filter_not A (fun y => χ_c y = 1),
        Finset.sum_filter_add_sum_filter_not Aᶜ (fun y => χ_c y = 1)]
  have hsum_u : ∑ y : Y, activeProj4D A χ_c u y = n0 * m0 + n1 * m1 + n2 * m2 + n3 * m3 := by
    rw [hsplit4]
    have s1 : ∑ y ∈ A_pos, activeProj4D A χ_c u y = n0 * m0 := by rw [Finset.sum_congr rfl hAp]; simp [n0]
    have s2 : ∑ y ∈ A_neg, activeProj4D A χ_c u y = n1 * m1 := by rw [Finset.sum_congr rfl hAn]; simp [n1]
    have s3 : ∑ y ∈ Q_pos, activeProj4D A χ_c u y = n2 * m2 := by rw [Finset.sum_congr rfl hQp]; simp [n2]
    have s4 : ∑ y ∈ Q_neg, activeProj4D A χ_c u y = n3 * m3 := by rw [Finset.sum_congr rfl hQn]; simp [n3]
    rw [s1, s2, s3, s4]; ring
  have hsum_cu : ∑ y : Y, χ_c y * activeProj4D A χ_c u y = n0 * m0 - n1 * m1 + n2 * m2 - n3 * m3 := by
    rw [hsplit4]
    have s1 : ∑ y ∈ A_pos, χ_c y * activeProj4D A χ_c u y = n0 * m0 := by
      rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2, hAp y hy, one_mul])]; simp [n0]
    have s2 : ∑ y ∈ A_neg, χ_c y * activeProj4D A χ_c u y = -(n1 * m1) := by
      rw [Finset.sum_congr rfl (fun y hy => by rw [hchi_neg y (Finset.mem_filter.mp hy).2, hAn y hy])]; simp [n1]
    have s3 : ∑ y ∈ Q_pos, χ_c y * activeProj4D A χ_c u y = n2 * m2 := by
      rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2, hQp y hy, one_mul])]; simp [n2]
    have s4 : ∑ y ∈ Q_neg, χ_c y * activeProj4D A χ_c u y = -(n3 * m3) := by
      rw [Finset.sum_congr rfl (fun y hy => by rw [hchi_neg y (Finset.mem_filter.mp hy).2, hQn y hy])]; simp [n3]
    rw [s1, s2, s3, s4]; ring
  have hnorm_act : ∑ y : Y, activeProj4D A χ_c u y ^ 2 =
      n0 * m0 ^ 2 + n1 * m1 ^ 2 + n2 * m2 ^ 2 + n3 * m3 ^ 2 := by
    rw [hsplit4]
    have s1 : ∑ y ∈ A_pos, activeProj4D A χ_c u y ^ 2 = n0 * m0 ^ 2 := by
      rw [Finset.sum_congr rfl (fun y hy => by rw [hAp y hy])]; simp [n0]
    have s2 : ∑ y ∈ A_neg, activeProj4D A χ_c u y ^ 2 = n1 * m1 ^ 2 := by
      rw [Finset.sum_congr rfl (fun y hy => by rw [hAn y hy])]; simp [n1]
    have s3 : ∑ y ∈ Q_pos, activeProj4D A χ_c u y ^ 2 = n2 * m2 ^ 2 := by
      rw [Finset.sum_congr rfl (fun y hy => by rw [hQp y hy])]; simp [n2]
    have s4 : ∑ y ∈ Q_neg, activeProj4D A χ_c u y ^ 2 = n3 * m3 ^ 2 := by
      rw [Finset.sum_congr rfl (fun y hy => by rw [hQn y hy])]; simp [n3]
    rw [s1, s2, s3, s4]; ring
  set μ : ℝ := (1 / M) * (n0 * m0 + n1 * m1 + n2 * m2 + n3 * m3)
  set μ_c : ℝ := (1 / M) * (n0 * m0 - n1 * m1 + n2 * m2 - n3 * m3)
  have hQ_curr :
      singleSlotPotReal (fun y => if y ∈ A then g else f) b (activeProj4D A χ_c u) =
      g * (n0 * (m0 - μ) ^ 2 + n1 * (m1 - μ) ^ 2) +
      f * (n2 * (m2 - μ) ^ 2 + n3 * (m3 - μ) ^ 2) + b * (M * μ ^ 2) := by
    unfold singleSlotPotReal; dsimp only
    rw [hsum_u, hsplit4]
    have s1 : ∑ y ∈ A_pos, (if y ∈ A then g else f) * (activeProj4D A χ_c u y - μ) ^ 2 = g * (n0 * (m0 - μ) ^ 2) := by
      rw [Finset.sum_congr rfl (fun y hy => by rw [if_pos (Finset.mem_filter.mp hy).1, hAp y hy])]; simp [n0]; ring
    have s2 : ∑ y ∈ A_neg, (if y ∈ A then g else f) * (activeProj4D A χ_c u y - μ) ^ 2 = g * (n1 * (m1 - μ) ^ 2) := by
      rw [Finset.sum_congr rfl (fun y hy => by rw [if_pos (Finset.mem_filter.mp hy).1, hAn y hy])]; simp [n1]; ring
    have s3 : ∑ y ∈ Q_pos, (if y ∈ A then g else f) * (activeProj4D A χ_c u y - μ) ^ 2 = f * (n2 * (m2 - μ) ^ 2) := by
      rw [Finset.sum_congr rfl (fun y hy => by rw [if_neg (Finset.mem_compl.mp (Finset.mem_filter.mp hy).1), hQp y hy])]; simp [n2]; ring
    have s4 : ∑ y ∈ Q_neg, (if y ∈ A then g else f) * (activeProj4D A χ_c u y - μ) ^ 2 = f * (n3 * (m3 - μ) ^ 2) := by
      rw [Finset.sum_congr rfl (fun y hy => by rw [if_neg (Finset.mem_compl.mp (Finset.mem_filter.mp hy).1), hQn y hy])]; simp [n3]; ring
    change _ = _; rw [s1, s2, s3, s4]; ring
  have hQ_next :
      singleSlotPotReal (fun y => if y ∈ A then g' else f') b' (fun y => χ_c y * activeProj4D A χ_c u y) =
      g' * (n0 * (m0 - μ_c) ^ 2 + n1 * (-m1 - μ_c) ^ 2) +
      f' * (n2 * (m2 - μ_c) ^ 2 + n3 * (-m3 - μ_c) ^ 2) + b' * (M * μ_c ^ 2) := by
    unfold singleSlotPotReal; dsimp only
    rw [hsum_cu, hsplit4]
    have s1 : ∑ y ∈ A_pos, (if y ∈ A then g' else f') * (χ_c y * activeProj4D A χ_c u y - μ_c) ^ 2 = g' * (n0 * (m0 - μ_c) ^ 2) := by
      rw [Finset.sum_congr rfl (fun y hy => by rw [if_pos (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2, hAp y hy, one_mul])]; simp [n0]; ring
    have s2 : ∑ y ∈ A_neg, (if y ∈ A then g' else f') * (χ_c y * activeProj4D A χ_c u y - μ_c) ^ 2 = g' * (n1 * (-m1 - μ_c) ^ 2) := by
      rw [Finset.sum_congr rfl (fun y hy => by rw [if_pos (Finset.mem_filter.mp hy).1, hchi_neg y (Finset.mem_filter.mp hy).2, hAn y hy, neg_one_mul])]; simp [n1]; ring
    have s3 : ∑ y ∈ Q_pos, (if y ∈ A then g' else f') * (χ_c y * activeProj4D A χ_c u y - μ_c) ^ 2 = f' * (n2 * (m2 - μ_c) ^ 2) := by
      rw [Finset.sum_congr rfl (fun y hy => by rw [if_neg (Finset.mem_compl.mp (Finset.mem_filter.mp hy).1), (Finset.mem_filter.mp hy).2, hQp y hy, one_mul])]; simp [n2]; ring
    have s4 : ∑ y ∈ Q_neg, (if y ∈ A then g' else f') * (χ_c y * activeProj4D A χ_c u y - μ_c) ^ 2 = f' * (n3 * (-m3 - μ_c) ^ 2) := by
      rw [Finset.sum_congr rfl (fun y hy => by rw [if_neg (Finset.mem_compl.mp (Finset.mem_filter.mp hy).1), hchi_neg y (Finset.mem_filter.mp hy).2, hQn y hy, neg_one_mul])]; simp [n3]; ring
    change _ = _; rw [s1, s2, s3, s4]; ring
  rcases four_piece_exact_4x4_algebra (b := b) (f := f) (g := g) (b' := b') (f' := f') (g' := g')
      (m0 := m0) (m1 := m1) (m2 := m2) (m3 := m3) hM_pos hn0_nn hn1_nn hn2_pos hn3_pos hn02 hn13
    with ⟨x0, x1, zp, zm, hparseval, hdiff⟩
  refine ⟨x0, x1, zp, zm, by rw [hnorm_act, hparseval], ?_⟩
  rw [hQ_curr, hQ_next]
  simp only [μ, μ_c]
  rw [hdiff]

/-- **EXACT FINITE-`M` 4×4 PHYSICAL BLOCK IDENTITY (ADAPTIVE LAS VEGAS, PURE STANDARD AXIOMS):**
    Directly combines `singleSlotPotReal_exact_4x4_fixed` with the exact orthogonal norm split
    `∑ y, u y ^ 2 = x0^2 + x1^2 + zp^2 + zm^2 + ∑_{A} u_perp^2 + ∑_{Aᶜ} u_perp^2`! -/
theorem singleSlotPotReal_exact_4x4_lv [Nonempty Y]
    (A : Finset Y) (χ_c : Y → ℝ)
    (hχ : ∀ y, χ_c y ^ 2 = 1) (hbal : ∑ y : Y, χ_c y = 0)
    (hr : 2 * A.card < Fintype.card Y)
    (b f g b' f' g' : ℝ) (u : Y → ℝ) :
    letI : DecidablePred (fun y => χ_c y = 1) := Classical.decPred _
    let M : ℝ := (Fintype.card Y : ℝ)
    let r_p : ℝ := ((A.filter (fun y => χ_c y = 1)).card : ℝ)
    let r_m : ℝ := ((A.filter (fun y => χ_c y ≠ 1)).card : ℝ)
    let r : ℝ := r_p + r_m
    let d : Y → ℝ := fun y => if y ∈ A then g else f
    let d' : Y → ℝ := fun y => if y ∈ A then g' else f'
    let u_perp := perpProj4D A χ_c u
    ∃ x0 x1 zp zm : ℝ,
      ((∑ y : Y, u y ^ 2) + singleSlotPotReal d' b' (fun y => χ_c y * u y) - singleSlotPotReal d b u =
        (1 + (f' - b) + (r / M) * (g' - f')) * x0 ^ 2 +
        (1 + (b' - f) - (r / M) * (g - f)) * x1 ^ 2 +
        (1 + (g' - g) + (2 * r_p / M) * ((g - g') - (f - f'))) * zp ^ 2 +
        (1 + (g' - g) + (2 * r_m / M) * ((g - g') - (f - f'))) * zm ^ 2 +
        2 * (g' - f') * Real.sqrt ((r_p / M) * (1 - 2 * r_p / M)) * x0 * zp -
        2 * (g - f) * Real.sqrt ((r_p / M) * (1 - 2 * r_p / M)) * x1 * zp +
        2 * (g' - f') * Real.sqrt ((r_m / M) * (1 - 2 * r_m / M)) * x0 * zm +
        2 * (g - f) * Real.sqrt ((r_m / M) * (1 - 2 * r_m / M)) * x1 * zm +
        (1 + g' - g) * (∑ y ∈ A, u_perp y ^ 2) + (1 + f' - f) * (∑ y ∈ Aᶜ, u_perp y ^ 2)) := by
  classical
  dsimp only
  rcases singleSlotPotReal_exact_4x4_fixed A χ_c hχ hbal hr b f g b' f' g' u with ⟨x0, x1, zp, zm, hnorm, hfixed⟩
  rcases explicit_4D_active_projection A χ_c hχ u with ⟨hsplit, _, _, _, _, horthA, horthQ⟩
  have hu_norm : ∑ y : Y, u y ^ 2 = (x0 ^ 2 + x1 ^ 2 + zp ^ 2 + zm ^ 2) +
      (∑ y ∈ A, perpProj4D A χ_c u y ^ 2) + (∑ y ∈ Aᶜ, perpProj4D A χ_c u y ^ 2) := by
    have hpt : ∀ y : Y, u y ^ 2 = activeProj4D A χ_c u y ^ 2 +
        2 * (activeProj4D A χ_c u y * perpProj4D A χ_c u y) + perpProj4D A χ_c u y ^ 2 := by
      intro y; rw [hsplit y]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcross : ∑ y : Y, activeProj4D A χ_c u y * perpProj4D A χ_c u y = 0 := by
      rw [← Finset.sum_add_sum_compl A, horthA, horthQ, add_zero]
    rw [hcross, mul_zero, add_zero, hnorm, ← Finset.sum_add_sum_compl A (fun y => perpProj4D A χ_c u y ^ 2)]
    ring
  refine ⟨x0, x1, zp, zm, ?_⟩
  linarith

/-! ### Part 3: Direct Bridge from Certified 3×3 PDE Form to Full `M`-Dimensional Physical Inequality -/

private lemma cs_weighted_bound {cp cm R α β zp zm : ℝ} (hR : 0 ≤ R)
    (hc : cp ^ 2 + cm ^ 2 ≤ R) :
    cp * α * zp + cm * β * zm ≤ Real.sqrt R * max |α| |β| * Real.sqrt (zp ^ 2 + zm ^ 2) := by
  set L := max |α| |β|
  set zn := Real.sqrt (zp ^ 2 + zm ^ 2)
  have hL_nn : 0 ≤ L := le_trans (abs_nonneg α) (le_max_left _ _)
  have hzn_sq : zn ^ 2 = zp ^ 2 + zm ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : (cp * α * zp + cm * β * zm) ^ 2 ≤ ((cp * α) ^ 2 + (cm * β) ^ 2) * (zp ^ 2 + zm ^ 2) := by
    nlinarith [sq_nonneg (cp * α * zm - cm * β * zp)]
  have h2 : (cp * α) ^ 2 + (cm * β) ^ 2 ≤ R * L ^ 2 := by
    have ha : α ^ 2 ≤ L ^ 2 := by rw [← _root_.sq_abs α]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have hb : β ^ 2 ≤ L ^ 2 := by rw [← _root_.sq_abs β]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    nlinarith [sq_nonneg cp, sq_nonneg cm, hc, sq_nonneg L]
  have hsq_le : (cp * α * zp + cm * β * zm) ^ 2 ≤ (Real.sqrt R * L * zn) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hR, hzn_sq]
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hrhs_nn : 0 ≤ Real.sqrt R * L * zn := by positivity
  nlinarith [sq_nonneg (cp * α * zp + cm * β * zm - Real.sqrt R * L * zn),
             sq_nonneg (cp * α * zp + cm * β * zm + Real.sqrt R * L * zn)]

private lemma amgm_4d_abs {x0 x1 zp zm : ℝ} :
    (|x0| + |x1|) * Real.sqrt (zp ^ 2 + zm ^ 2) ≤ x0 ^ 2 + x1 ^ 2 + zp ^ 2 + zm ^ 2 := by
  set zn := Real.sqrt (zp ^ 2 + zm ^ 2)
  have hzn_sq : zn ^ 2 = zp ^ 2 + zm ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : (|x0| + |x1|) ^ 2 ≤ 2 * (x0 ^ 2 + x1 ^ 2) := by
    rw [← _root_.sq_abs x0, ← _root_.sq_abs x1]; nlinarith [sq_nonneg (|x0| - |x1|)]
  nlinarith [sq_nonneg ((|x0| + |x1|) - zn), hzn_sq]

private lemma quad4_nonneg_of_3x3_psd
    {M r_p r_m r b f g b' f' g' a0 a1 a2 w_pt δ η Γ_ref x0 x1 zp zm : ℝ}
    (hM_pos : 0 < M) (hrp_nn : 0 ≤ r_p) (hrm_nn : 0 ≤ r_m)
    (hr_eq : r_p + r_m = r) (hr_lt : 2 * r < M)
    (hη : 0 < η) (hδ : 0 < δ)
    (hM3 : ∀ y0 y1 y2 : ℝ,
      δ * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
        a0 * y0 ^ 2 + a1 * y1 ^ 2 + a2 * y2 ^ 2 - 2 * w_pt * y0 * y2 + 2 * w_pt * y1 * y2)
    (hw_ge : Real.sqrt (r / M) * |Γ_ref| ≤ Real.sqrt 2 * η * w_pt)
    (h00 : 2 * η * a0 - (δ * η / 2) ≤ (b - f') - (r / M) * (g' - f'))
    (h11 : 2 * η * a1 - (δ * η / 2) ≤ (f - b') + (r / M) * (g - f))
    (h22 : η * a2 - (δ * η / 2) ≤ (g - g') - (2 * r / M) * |(g - g') - (f - f')|)
    (hgap : Real.sqrt (r / M) * max |(g' - f') - Γ_ref| |(g - f) - Γ_ref| ≤ δ * η / 4) :
    0 ≤
      ((b - f') - ((r_p + r_m) / M) * (g' - f')) * x0 ^ 2 +
      ((f - b') + ((r_p + r_m) / M) * (g - f)) * x1 ^ 2 +
      ((g - g') - (2 * r_p / M) * ((g - g') - (f - f'))) * zp ^ 2 +
      ((g - g') - (2 * r_m / M) * ((g - g') - (f - f'))) * zm ^ 2 -
      2 * (g' - f') * Real.sqrt ((r_p / M) * (1 - 2 * r_p / M)) * x0 * zp +
      2 * (g - f) * Real.sqrt ((r_p / M) * (1 - 2 * r_p / M)) * x1 * zp -
      2 * (g' - f') * Real.sqrt ((r_m / M) * (1 - 2 * r_m / M)) * x0 * zm -
      2 * (g - f) * Real.sqrt ((r_m / M) * (1 - 2 * r_m / M)) * x1 * zm := by
  have hrp_le : r_p ≤ r := by linarith
  have hrm_le : r_m ≤ r := by linarith
  have hr_nn : 0 ≤ r := by linarith
  set cp := Real.sqrt ((r_p / M) * (1 - 2 * r_p / M))
  set cm := Real.sqrt ((r_m / M) * (1 - 2 * r_m / M))
  have h1mpp_nn : 0 ≤ 1 - 2 * r_p / M := by
    rw [sub_nonneg, div_le_one hM_pos]; linarith
  have h1mpm_nn : 0 ≤ 1 - 2 * r_m / M := by
    rw [sub_nonneg, div_le_one hM_pos]; linarith
  have hc_sq_sum : cp ^ 2 + cm ^ 2 ≤ r / M := by
    rw [Real.sq_sqrt (mul_nonneg (div_nonneg hrp_nn (le_of_lt hM_pos)) h1mpp_nn),
        Real.sq_sqrt (mul_nonneg (div_nonneg hrm_nn (le_of_lt hM_pos)) h1mpm_nn)]
    have h1 : (r_p / M) * (1 - 2 * r_p / M) ≤ r_p / M :=
      mul_le_of_le_one_right (div_nonneg hrp_nn (le_of_lt hM_pos)) (by
        have : 0 ≤ 2 * r_p / M := by positivity
        linarith)
    have h2 : (r_m / M) * (1 - 2 * r_m / M) ≤ r_m / M :=
      mul_le_of_le_one_right (div_nonneg hrm_nn (le_of_lt hM_pos)) (by
        have : 0 ≤ 2 * r_m / M := by positivity
        linarith)
    rw [← hr_eq, add_div]; linarith
  set znorm : ℝ := Real.sqrt (zp ^ 2 + zm ^ 2)
  have hzn_nn : 0 ≤ znorm := Real.sqrt_nonneg _
  have hzn_sq : znorm ^ 2 = zp ^ 2 + zm ^ 2 := Real.sq_sqrt (by positivity)
  have hCS : ∀ α β : ℝ, cp * α * zp + cm * β * zm ≤ Real.sqrt (r / M) * max |α| |β| * znorm :=
    fun α β => cs_weighted_bound (by positivity) hc_sq_sum
  have hM3_inst := hM3 (Real.sqrt 2 * |x0|) (-(Real.sqrt 2 * |x1|)) znorm
  have hM3_scaled :
      δ * η * (2 * x0 ^ 2 + 2 * x1 ^ 2 + (zp ^ 2 + zm ^ 2)) ≤
      2 * η * a0 * x0 ^ 2 + 2 * η * a1 * x1 ^ 2 + η * a2 * (zp ^ 2 + zm ^ 2) -
      2 * (Real.sqrt 2 * η * w_pt) * (|x0| + |x1|) * znorm := by
    have hmul := mul_le_mul_of_nonneg_left hM3_inst (le_of_lt hη)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hx0s : (Real.sqrt 2 * |x0|) ^ 2 = 2 * x0 ^ 2 := by rw [mul_pow, hsq2, _root_.sq_abs]
    have hx1s : (-(Real.sqrt 2 * |x1|)) ^ 2 = 2 * x1 ^ 2 := by rw [neg_sq, mul_pow, hsq2, _root_.sq_abs]
    rw [hx0s, hx1s, hzn_sq] at hmul
    clear_value znorm; linarith
  have hmain_cp :
      2 * Γ_ref * (cp * (x0 - x1) * zp + cm * (x0 + x1) * zm) ≤
      2 * (Real.sqrt 2 * η * w_pt) * (|x0| + |x1|) * znorm := by
    have h1 := hCS (Γ_ref * (x0 - x1)) (Γ_ref * (x0 + x1))
    have hmax : max |Γ_ref * (x0 - x1)| |Γ_ref * (x0 + x1)| ≤ |Γ_ref| * (|x0| + |x1|) := by
      rw [abs_mul, abs_mul, max_le_iff]
      exact ⟨mul_le_mul_of_nonneg_left (abs_sub x0 x1) (abs_nonneg _),
             mul_le_mul_of_nonneg_left (abs_add_le x0 x1) (abs_nonneg _)⟩
    have h2 : cp * (Γ_ref * (x0 - x1)) * zp + cm * (Γ_ref * (x0 + x1)) * zm ≤
        Real.sqrt (r / M) * |Γ_ref| * (|x0| + |x1|) * znorm := by
      calc _ ≤ Real.sqrt (r / M) * max |Γ_ref * (x0 - x1)| |Γ_ref * (x0 + x1)| * znorm := h1
        _ ≤ Real.sqrt (r / M) * (|Γ_ref| * (|x0| + |x1|)) * znorm :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (Real.sqrt_nonneg _)) hzn_nn
        _ = Real.sqrt (r / M) * |Γ_ref| * (|x0| + |x1|) * znorm := by ring
    have h3 : Real.sqrt (r / M) * |Γ_ref| * (|x0| + |x1|) * znorm ≤
        (Real.sqrt 2 * η * w_pt) * (|x0| + |x1|) * znorm :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw_ge (by positivity)) hzn_nn
    clear_value cp cm znorm; linarith
  have hdev_cp :
      2 * (cp * (((g' - f') - Γ_ref) * x0 - ((g - f) - Γ_ref) * x1) * zp +
           cm * (((g' - f') - Γ_ref) * x0 + ((g - f) - Γ_ref) * x1) * zm) ≤
      (δ * η / 2) * (x0 ^ 2 + x1 ^ 2 + zp ^ 2 + zm ^ 2) := by
    set d1 := (g' - f') - Γ_ref
    set d2 := (g - f) - Γ_ref
    set D := max |d1| |d2|
    have h1 := hCS (d1 * x0 - d2 * x1) (d1 * x0 + d2 * x1)
    have hmax : max |d1 * x0 - d2 * x1| |d1 * x0 + d2 * x1| ≤ D * (|x0| + |x1|) := by
      rw [max_le_iff]
      have ha : |d1 * x0| ≤ D * |x0| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      have hb : |d2 * x1| ≤ D * |x1| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
      exact ⟨le_trans (abs_sub _ _) (by linarith), le_trans (abs_add_le _ _) (by linarith)⟩
    have h2 : cp * (d1 * x0 - d2 * x1) * zp + cm * (d1 * x0 + d2 * x1) * zm ≤
        (δ * η / 4) * ((|x0| + |x1|) * znorm) := by
      calc _ ≤ Real.sqrt (r / M) * max |d1 * x0 - d2 * x1| |d1 * x0 + d2 * x1| * znorm := h1
        _ ≤ Real.sqrt (r / M) * (D * (|x0| + |x1|)) * znorm :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (Real.sqrt_nonneg _)) hzn_nn
        _ = (Real.sqrt (r / M) * D) * ((|x0| + |x1|) * znorm) := by ring
        _ ≤ (δ * η / 4) * ((|x0| + |x1|) * znorm) :=
            mul_le_mul_of_nonneg_right hgap (mul_nonneg (by positivity) hzn_nn)
    have h3 : (δ * η / 4) * ((|x0| + |x1|) * znorm) ≤ (δ * η / 4) * (x0 ^ 2 + x1 ^ 2 + zp ^ 2 + zm ^ 2) :=
      mul_le_mul_of_nonneg_left amgm_4d_abs (by positivity)
    clear_value cp cm znorm d1 d2 D; linarith
  have h22_p : η * a2 - (δ * η / 2) ≤ (g - g') - (2 * r_p / M) * ((g - g') - (f - f')) := by
    have hle : (2 * r_p / M) * ((g - g') - (f - f')) ≤ (2 * r / M) * |(g - g') - (f - f')| := by
      calc _ ≤ (2 * r_p / M) * |(g - g') - (f - f')| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ (2 * r / M) * |(g - g') - (f - f')| :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrp_le (by norm_num)) (le_of_lt hM_pos)) (abs_nonneg _)
    exact le_trans h22 (sub_le_sub_left hle (g - g'))
  have h22_m : η * a2 - (δ * η / 2) ≤ (g - g') - (2 * r_m / M) * ((g - g') - (f - f')) := by
    have hle : (2 * r_m / M) * ((g - g') - (f - f')) ≤ (2 * r / M) * |(g - g') - (f - f')| := by
      calc _ ≤ (2 * r_m / M) * |(g - g') - (f - f')| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ (2 * r / M) * |(g - g') - (f - f')| :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrm_le (by norm_num)) (le_of_lt hM_pos)) (abs_nonneg _)
    exact le_trans h22 (sub_le_sub_left hle (g - g'))
  rw [hr_eq]
  have hcp_split :
      -2 * (g' - f') * cp * x0 * zp + 2 * (g - f) * cp * x1 * zp -
      2 * (g' - f') * cm * x0 * zm - 2 * (g - f) * cm * x1 * zm =
      -(2 * Γ_ref * (cp * (x0 - x1) * zp + cm * (x0 + x1) * zm)) -
      (2 * (cp * (((g' - f') - Γ_ref) * x0 - ((g - f) - Γ_ref) * x1) * zp +
            cm * (((g' - f') - Γ_ref) * x0 + ((g - f) - Γ_ref) * x1) * zm)) := by ring
  have h00_x := mul_le_mul_of_nonneg_right h00 (sq_nonneg x0)
  have h11_x := mul_le_mul_of_nonneg_right h11 (sq_nonneg x1)
  have h22p_x := mul_le_mul_of_nonneg_right h22_p (sq_nonneg zp)
  have h22m_x := mul_le_mul_of_nonneg_right h22_m (sq_nonneg zm)
  have hδ_x01 : 0 ≤ δ * η * (x0 ^ 2 + x1 ^ 2) := by positivity
  clear_value cp cm znorm
  linarith

/-- **EXACT BRIDGE FROM 3×3 CERTIFIED PSD TO FULL `M`-DIMENSIONAL FIXED-TIME INEQUALITY (Pure Standard Axioms):**
    Given ANY `(a0, a1, a2, w_pt, δ, η)` where the 3×3 PDE form satisfies `M_3(a0, a1, a2, w_pt) ⪰ δ I_3`
    (matching `fixed_time_1805_continuous_domain_psd` verbatim!), if the finite-`M` single-slot entries
    satisfy the explicit diagonal/coupling perturbation budgets, then
      `singleSlotPotReal d' b' (χ_c * u) ≤ singleSlotPotReal d b u`
    holds for **EVERY** real vector `u : Y → ℝ`! -/
theorem physical_one_query_fixed_of_3x3_psd [Nonempty Y]
    (A : Finset Y) (χ_c : Y → ℝ)
    (hχ : ∀ y, χ_c y ^ 2 = 1) (hbal : ∑ y : Y, χ_c y = 0)
    (hr : 2 * A.card < Fintype.card Y)
    {b f g b' f' g' a0 a1 a2 w_pt δ η Γ_ref : ℝ}
    (hη : 0 < η) (hδ : 0 < δ)
    (hgg' : g' ≤ g) (hff' : f' ≤ f)
    (hM3 : ∀ y0 y1 y2 : ℝ,
      δ * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
        a0 * y0 ^ 2 + a1 * y1 ^ 2 + a2 * y2 ^ 2 - 2 * w_pt * y0 * y2 + 2 * w_pt * y1 * y2)
    (hw_ge : Real.sqrt ((A.card : ℝ) / (Fintype.card Y : ℝ)) * |Γ_ref| ≤ Real.sqrt 2 * η * w_pt)
    (h00 : 2 * η * a0 - (δ * η / 2) ≤ (b - f') - ((A.card : ℝ) / (Fintype.card Y : ℝ)) * (g' - f'))
    (h11 : 2 * η * a1 - (δ * η / 2) ≤ (f - b') + ((A.card : ℝ) / (Fintype.card Y : ℝ)) * (g - f))
    (h22 : η * a2 - (δ * η / 2) ≤ (g - g') - (2 * (A.card : ℝ) / (Fintype.card Y : ℝ)) * |(g - g') - (f - f')|)
    (hgap : Real.sqrt ((A.card : ℝ) / (Fintype.card Y : ℝ)) * max |(g' - f') - Γ_ref| |(g - f) - Γ_ref| ≤ δ * η / 4)
    (u : Y → ℝ) :
    let d : Y → ℝ := fun y => if y ∈ A then g else f
    let d' : Y → ℝ := fun y => if y ∈ A then g' else f'
    singleSlotPotReal d' b' (fun y => χ_c y * u y) ≤ singleSlotPotReal d b u := by
  classical
  dsimp only
  rcases singleSlotPotReal_exact_4x4_fixed A χ_c hχ hbal hr b f g b' f' g' u with ⟨x0, x1, zp, zm, _, h4⟩
  rw [← sub_nonneg, h4]
  have hr_eq : ((A.filter (fun y => χ_c y = 1)).card : ℝ) + ((A.filter (fun y => χ_c y ≠ 1)).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast (Finset.filter_card_add_filter_neg_card_eq_card (s := A) (fun y => χ_c y = 1))
  have hmain := quad4_nonneg_of_3x3_psd
    (M := (Fintype.card Y : ℝ))
    (r_p := ((A.filter (fun y => χ_c y = 1)).card : ℝ))
    (r_m := ((A.filter (fun y => χ_c y ≠ 1)).card : ℝ))
    (r := (A.card : ℝ))
    (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hr_eq (by exact_mod_cast hr) hη hδ hM3 hw_ge h00 h11 h22 hgap (x0 := x0) (x1 := x1) (zp := zp) (zm := zm)
  have hperpA : 0 ≤ (g - g') * ∑ y ∈ A, perpProj4D A χ_c u y ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hgg') (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hperpQ : 0 ≤ (f - f') * ∑ y ∈ Aᶜ, perpProj4D A χ_c u y ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hff') (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  linarith

end Exact4x4Block

/-! ### Part 4: Deterministic Compressed-Database Size Support Invariant (`|D| ≤ t`) -/

section SupportInvariant

variable {A X Y : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- Number of non-`none` recorded entries in a compressed database `D : X → Option Y`. -/
def dbSize (D : X → Option Y) : Nat :=
  (Finset.univ.filter (fun x : X => (D x).isSome)).card

/-- Number of non-`none` recorded entries in a context `d : CompCtx X Y x`. -/
def ctxSize {x : X} (d : CompCtx X Y x) : Nat :=
  (Finset.univ.filter (fun k : OtherSlots X x => (d k).isSome)).card

omit [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] [Nonempty Y] in
lemma dbSize_patchOpt_none (x : X) (d : CompCtx X Y x) :
    dbSize (patchOpt x none d) = ctxSize d := by
  unfold dbSize ctxSize
  refine Finset.card_bij (fun k hk => ⟨k, by
      have h1 := (Finset.mem_filter.mp hk).2
      intro hkx; subst hkx; simp [patchOpt] at h1⟩) ?_ ?_ ?_
  · intro k hk
    have h1 := (Finset.mem_filter.mp hk).2
    have hne : k ≠ x := by intro hkx; subst hkx; simp [patchOpt] at h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [patchOpt, hne] using h1
  · intro k1 _ k2 _ h; exact congrArg Subtype.val h
  · intro ⟨k, hk⟩ hmem
    have h1 := (Finset.mem_filter.mp hmem).2
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, by simpa [patchOpt, hk] using h1⟩, rfl⟩

omit [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] [Nonempty Y] in
lemma dbSize_patchOpt_some (x : X) (y : Y) (d : CompCtx X Y x) :
    dbSize (patchOpt x (some y) d) = ctxSize d + 1 := by
  unfold dbSize ctxSize
  have hx_mem : x ∈ Finset.univ.filter (fun k : X => (patchOpt x (some y) d k).isSome) := by
    simp [patchOpt]
  rw [← Finset.card_erase_add_one hx_mem]
  congr 1
  refine Finset.card_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩) ?_ ?_ ?_
  · intro k hk
    have hne : k ≠ x := (Finset.mem_erase.mp hk).1
    have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [patchOpt, hne] using h1
  · intro k1 _ k2 _ h; exact congrArg Subtype.val h
  · intro ⟨k, hk⟩ hmem
    have h1 := (Finset.mem_filter.mp hmem).2
    refine ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_filter.mpr ⟨Finset.mem_univ k, by simpa [patchOpt, hk] using h1⟩⟩, rfl⟩

omit [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] [Nonempty Y] in
lemma dbSize_patchOpt_le (x : X) (i : Option Y) (d : CompCtx X Y x) :
    dbSize (patchOpt x i d) ≤ ctxSize d + 1 := by
  cases i with
  | none => rw [dbSize_patchOpt_none]; omega
  | some y => rw [dbSize_patchOpt_some]

omit [Fintype A] [DecidableEq A] in
/-- If `allSlotsComp φ (patchOpt x i d) = 0` for all `i : Option Y`, then `decompSlice x d φ = 0`! -/
lemma decompSlice_eq_zero_of_allSlotsComp_zero (x : X) (d : CompCtx X Y x) (φ : (X → Y) → ℂ)
    (hzero : ∀ i : Option Y, allSlotsComp φ (patchOpt x i d) = 0) :
    decompSlice x d φ = 0 := by
  funext y
  have h1 : ∑ i : Option Y, (stdDecompIsom Y i y : ℂ) * allSlotsComp φ (patchOpt x i d) = 0 := by
    simp [hzero]
  have h2 : ∑ i : Option Y, (stdDecompIsom Y i y : ℂ) * allSlotsComp φ (patchOpt x i d) = decompSlice x d φ y := by
    simp_rw [allSlotsComp_factor_slot, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcol : ∀ y' : Y,
        ∑ i : Option Y, (stdDecompIsom Y i y : ℂ) * ((stdDecompIsom Y i y' : ℂ) * decompSlice x d φ y') =
        (if y = y' then (1 : ℂ) else 0) * decompSlice x d φ y' := by
      intro y'
      have hmul : ∀ i : Option Y,
          (stdDecompIsom Y i y : ℂ) * ((stdDecompIsom Y i y' : ℂ) * decompSlice x d φ y') =
          ((stdDecompIsom Y i y * stdDecompIsom Y i y' : ℝ) : ℂ) * decompSlice x d φ y' := by
        intro i; rw [Complex.ofReal_mul]; ring
      simp_rw [hmul, ← Finset.sum_mul, ← Complex.ofReal_sum]
      congr 1
      have hV := congrFun (congrFun (stdDecompIsom_transpose_mul_self Y) y) y'
      have hV' : ∑ i : Option Y, stdDecompIsom Y i y * stdDecompIsom Y i y' = if y = y' then 1 else 0 := by
        simpa [Matrix.mul_apply, transpose_apply, one_apply] using hV
      rw [hV']; split_ifs <;> simp
    simp_rw [hcol]
    simp [Finset.sum_ite_eq]
  rw [← h2, h1]; rfl

omit [DecidableEq A] in
/-- **DETERMINISTIC DATABASE-SIZE SUPPORT INVARIANT (`|D| ≤ t`, Pure Standard Axioms):**
    At step `t` of `execFixedQROM`, EVERY compressed database `D` with `t < dbSize D` has ZERO amplitude! -/
theorem execFixedQROM_support_card_le
    (χ : Y → Y → ℝ)
    (U_init : Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ)
    (U : Nat → Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ)
    (v₀ : AlgIdx A X Y → ℂ) :
    ∀ (t : Nat) (a : A) (x : X) (c : Y) (D : X → Option Y),
      t < dbSize D →
      allSlotsComp (fun H => execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) t ⟨a, x, c, H⟩) D = 0 := by
  intro t
  induction t with
  | zero =>
    intro a x c D hD
    simp only [execFixedQROM]
    rw [allSlotsComp_applyAlgUnitary U_init (uniformInitState v₀) (a, x, c) D]
    apply Finset.sum_eq_zero; intro p _
    rw [allSlotsComp_uniformInitState]
    have hne : D ≠ fun _ => none := by
      intro h; subst h; simp [dbSize] at hD
    rw [if_neg hne, mul_zero]
  | succ t ih =>
    intro a x c D hD
    simp only [execFixedQROM]
    rw [allSlotsComp_applyAlgUnitary (U t)
        (xorQuery χ (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) t)) (a, x, c) D]
    apply Finset.sum_eq_zero; intro p _
    rcases p with ⟨a', x', c'⟩
    -- Express `D = patchOpt x' (D x') d'` where `ctxSize d' ≥ dbSize D - 1 > t`!
    let d' : CompCtx X Y x' := fun k => D k.1
    have hD_eq : D = patchOpt x' (D x') d' := by
      funext k; by_cases hk : k = x' <;> simp [patchOpt, d', hk]
    have hctx_gt : t < ctxSize d' := by
      have hle := dbSize_patchOpt_le x' (D x') d'
      rw [← hD_eq] at hle
      omega
    have hzero_slice : decompSlice x' d'
        (fun H => execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) t ⟨a', x', c', H⟩) = 0 := by
      apply decompSlice_eq_zero_of_allSlotsComp_zero
      intro i
      apply ih a' x' c' (patchOpt x' i d')
      cases i with
      | none => rw [dbSize_patchOpt_none]; exact hctx_gt
      | some y => rw [dbSize_patchOpt_some]; omega
    have hslot_zero :
        allSlotsComp (fun H => xorQuery χ
          (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) t) ⟨a', x', c', H⟩) D = 0 := by
      rw [hD_eq, allSlotsComp_factor_slot]
      have hq : (fun H => xorQuery χ (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) t) ⟨a', x', c', H⟩) =
          dbSlotPhase χ x' c' (fun H => execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) t ⟨a', x', c', H⟩) := rfl
      rw [hq, decompSlice_comm_dbSlotPhase, hzero_slice]
      simp [slotPhase]
    rw [hslot_zero, mul_zero]

/-- **SUPPORT-AWARE END-TO-END `T`-QUERY FIXED-TIME BOUND (Pure Standard Axioms):**
    Refines `end_to_end_fixed_time_T_query_bound` so the single-slot REAL inequality `h_step`
    is ONLY required on physically reachable contexts `ctxSize d ≤ t`! -/
theorem end_to_end_fixed_time_T_query_bound_supported
    (χ : Y → Y → ℝ)
    (U_init : Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X Y → ℂ) (hv₀ : ∑ p : AlgIdx A X Y, ‖v₀ p‖ ^ 2 = 1)
    (W : Nat → (X → Option Y) → ℝ)
    (T : Nat)
    (h_step : ∀ t < T, ∀ x : X, ∀ c : Y, ∀ d : CompCtx X Y x, ctxSize d ≤ t → ∀ u : Y → ℝ,
      singleSlotPotReal (fun y => W (t + 1) (patchOpt x (some y) d)) (W (t + 1) (patchOpt x none d))
        (fun y => χ c y * u y) ≤
      singleSlotPotReal (fun y => W t (patchOpt x (some y) d)) (W t (patchOpt x none d)) u) :
    globalExp (globalCompPot (W T))
        (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      W 0 (fun _ => none) := by
  set ψ := execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀))
  have hsingle_zero : ∀ (d_fn : Y → ℝ) (b_v : ℝ), singleSlotPot d_fn b_v (0 : Y → ℂ) = 0 := by
    intro d_fn b_v; unfold singleSlotPot; simp
  have hind : ∀ k ≤ T, globalExp (globalCompPot (W k)) (ψ k) ≤ W 0 (fun _ => none) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [ψ, execFixedQROM]
      rw [globalExp_algUnitary_inv U_init hU_init (W 0), globalCompPot_uniform_init (W 0) v₀ hv₀]
    | succ t ih =>
      intro ht
      simp only [ψ, execFixedQROM]
      rw [globalExp_algUnitary_inv (U t) (hU t) (W (t + 1))]
      have hstep_glob : globalExp (globalCompPot (W (t + 1))) (xorQuery χ (ψ t)) ≤
          globalExp (globalCompPot (W t)) (ψ t) := by
        unfold globalExp
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro x _
        apply Finset.sum_le_sum; intro c _
        have hq : (fun H => xorQuery χ (ψ t) ⟨a, x, c, H⟩) = dbSlotPhase χ x c (fun H => ψ t ⟨a, x, c, H⟩) := rfl
        rw [hq, globalCompPot_eq_sum_singleSlotPot (W (t + 1)) x, globalCompPot_eq_sum_singleSlotPot (W t) x]
        apply Finset.sum_le_sum; intro d _
        rw [decompSlice_comm_dbSlotPhase]
        by_cases hctx : ctxSize d ≤ t
        · exact singleSlotPot_fixed_complex_of_real χ c _ _ _ _ (h_step t (by omega) x c d hctx) _
        · have hzero_sl : decompSlice x d (fun H => ψ t ⟨a, x, c, H⟩) = 0 := by
            apply decompSlice_eq_zero_of_allSlotsComp_zero
            intro i
            apply execFixedQROM_support_card_le χ U_init U v₀ t a x c (patchOpt x i d)
            cases i with
            | none => rw [dbSize_patchOpt_none]; omega
            | some y => rw [dbSize_patchOpt_some]; omega
          have hsp0 : slotPhase χ c (0 : Y → ℂ) = 0 := by funext y; simp [slotPhase]
          rw [hzero_sl, hsp0, hsingle_zero, hsingle_zero]
      exact le_trans hstep_glob (ih (by omega))
  exact hind T (le_refl T)

end SupportInvariant

end QROMExactConstants.ExactPhysical4x4Block
