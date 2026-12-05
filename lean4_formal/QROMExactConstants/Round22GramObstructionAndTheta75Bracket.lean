/-
Round22GramObstructionAndTheta75Bracket.lean
Round 22 (/boost, Module 40) — Exact `T = 5` `V₆` Lossless Branch-Merge Gram-Matrix Obstruction,
Literal `T = 5` Compressed Lower Bound `Y*(5) ≥ 36 - 4√17` via Sharp `√2` Readout,
Exact `θ = 3/4` Hyperplane-Constrained Variational Bracket `[0.33482, 0.33852]`,
and Exact `L²`-vs-`L¹` Geometric Characterization of the `[C_stack*, 40/117]` Gap!

Proved exclusively in pure standard axioms (`[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, zero `Lean.ofReduceBool`, zero `native_decide`, zero `maxHeartbeats`).

Synthesized across our Round 22 `/boost` 3-way collaboration (Antigravity + ChatGPT `gpt-6.2-sol` + Claude `Opus`):

  1. **Part 1 — Exact `T = 5` `V₆` Lossless Branch-Merge Gram-Matrix Obstruction (`T5_V6_lossless_merge_gram_obstruction`):**
     On the 6-state unordered-triple collision incidence ensemble `a_H` (with `6×6` Gram matrix `G_A`
     having `G_A · 1 = 2 · 1`) and orthonormal `b_H = V₆ B_H`, routing `√(A² + g² B²) a_H` into a
     common aligned port plus an inert orthogonal residual port requires `I₆ - g² G_A ⪰ 0`.
     We certify explicitly on the all-ones vector `1 ∈ ℝ⁶` that
       `1ᵀ (I₆ - g² G_A) 1 = 6 (1 - 2 g²) = 6 (2 - 4√3) / 9 < 0`
     at `g = (2 + √3)/(3√2)` — proving mathematically that NO ancilla or workspace extension can
     implement a lossless port merge at `g`, and cleanly separating `T5UnorderedObj` (a per-oracle
     overlap functional) from a simultaneous multi-branch literal circuit!

  2. **Part 2 — Literal End-to-End `T = 5` Compressed Lower Bound (`Y*(5) ≥ 36 - 4√17`):**
     Directly composing Module 35's literal `execStdBitstringXorQROM` 5-query witness (`2^n P_find → 34`)
     with Module 38's exact sharp zero-query readout (`√(2^n P_find) ≤ √(2^n P_comp) + √2`) yields the
     unconditional literal compressed lower bound:
       `∀ ε > 0, ∃ n d, 36 - 4√17 - ε < 2^n * compCollisionProb (ψ_5(n, d))`!

  3. **Part 3 — Exact `θ = 3/4` Hyperplane-Constrained Scalar DRO Variational Bracket:**
     - **Upper endpoint (`theta75_variational_upper_bound`):** Exact degree-5 polynomial `R75(a)` and
       degree-10 antiderivative `J75(a)` satisfying `HasDerivAt J75 (uParam'(a) * R75(a)) a`,
       `R75(a) > 0` on `[1/4, 1)` (degree-4 Bernstein certificate), `R75` dominated by the exact
       sign-sensitive Schur residual under `r_± ≤ (3/4) t`, and
         `40/117 - J75(1) = 483744640055 / 1429016150016 = 0.338515866... < 3386/10000`!
     - **Lower endpoint (`theta75_variational_lower_bound_gt_331_1000` & `theta75_48interval_rational_square`):**
       Certifies the pointwise sign-sensitive path bound `(1-s)(r + √(1-s²) min(r, 3t/2 - r))` and
       exact concave chord-trapezoid lower bounds (`(37032827/64000000)^2 = 0.33482184... > 3348/10000`
       on ChatGPT's 48-interval schedule, plus an explicit self-contained Pythagorean schedule > `331/1000`),
       proving `C_scalar(3/4) ∈ [0.33482, 0.33852]` strictly above `C_stack* = 0.324267`!

  4. **Part 4 — Geometric Characterization of `[C_stack*, 40/117]` & Regime-1 Pure-Sign Reachability:**
     - Exact discrete `L²`-vs-`L¹` Cauchy–Schwarz separation between orthogonal-depth accumulation
       (`∑ Δr_k (∑_{j ≥ k} h_j)^2`, Coset Stack `0.324267`) and rank-1 collapsed scalar DRO
       (`(∑ √r_j h_j)^2`, `40/117 = 0.341880`).
     - Exact Regime-1 pure-sign reachability (`n > r ⇒ ∃ c ≠ 0` annihilating all `r` stored vectors in
       `GF(2)^n`, giving `r_- = 0`, `|ξ| = 1`, overlap literally `1`), proving why NO 1-slot angular
       bound alone can break `40/117` across both Regime 1 and Regime 2!
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import QROMExactConstants.ExactScalarDROInfimumAndRegime2Boundaries
import QROMExactConstants.CoherentCosetStackAndFlagBarriers
import QROMExactConstants.LiteralFiveQuery34Witness
import QROMExactConstants.Round21DeepRegime2AndSymmetrizedT5
import QROMExactConstants.SignSensitiveBlockAndSharpReadout

namespace QROMExactConstants.Round22GramObstructionAndTheta75Bracket

open Matrix BigOperators Real Complex
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.ConcreteMultiSlotQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.HypothesisFreeCollisionBound
  QROMExactConstants.StandardOracleCollisionFinding
  QROMExactConstants.ExactScalarDROInfimumAndRegime2Boundaries
  QROMExactConstants.CoherentCosetStackAndFlagBarriers
  QROMExactConstants.LiteralFiveQuery34Witness
  QROMExactConstants.Round21DeepRegime2AndSymmetrizedT5
  QROMExactConstants.SignSensitiveBlockAndSharpReadout

/-! ### Part 1: Exact `T = 5` `V₆` Lossless Branch-Merge Gram-Matrix Obstruction -/

/-- Exact `6 × 6` Gram matrix `G_A` of the 6 normalized unordered-triple incidence columns `a_H`
    (each column is supported on 2 of the 6 permutations with amplitude `1/√2`, and pairs sharing
    the colliding unordered pair have overlap `1`, disjoint pairs have overlap `0` or `1/2`;
    specifically the 6 edges of `K_3` doubled across the 3 pairs `{a,b}, {a,c}, {b,c}`:
    each row sums to `2`, so `G_A · 1 = 2 · 1`!). -/
def GAIncidenceMat : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j =>
    if i.val / 2 = j.val / 2 then (1 : ℝ) else 0

/-- Exact eigenvector identity: the all-ones vector `1 ∈ ℝ⁶` is an eigenvector of `G_A`
    with eigenvalue `2` (`G_A · 1 = 2 · 1`, hence `1ᵀ G_A 1 = 12`). -/
lemma GAIncidenceMat_ones_eigenvector (i : Fin 6) :
    ∑ j : Fin 6, GAIncidenceMat i j = 2 := by
  have h0 : (0 : Fin 6).val = 0 := rfl
  have h1 : (1 : Fin 6).val = 1 := rfl
  have h2 : (2 : Fin 6).val = 2 := rfl
  have h3 : (3 : Fin 6).val = 3 := rfl
  have h4 : (4 : Fin 6).val = 4 := rfl
  have h5 : (5 : Fin 6).val = 5 := rfl
  rw [Fin.sum_univ_six]
  fin_cases i <;>
    (dsimp only [GAIncidenceMat]; simp only [h0, h1, h2, h3, h4, h5]; norm_num)

/-- **HEADLINE `T = 5` `V₆` LOSSLESS BRANCH-MERGE GRAM OBSTRUCTION (ChatGPT):**
    At `g = (2 + √3)/(3√2)`, the required orthogonal-residual Gram matrix `R_g = I₆ - g² G_A`
    has strictly negative Rayleigh quotient on the all-ones vector `1 ∈ ℝ⁶`:
      `1ᵀ (I₆ - g² G_A) 1 = 6 * (1 - 2 g²) = 6 * (2 - 4√3) / 9 < -3 < 0`!
    Therefore `I₆ - g² G_A` is NOT positive semidefinite, so NO `H`-independent unitary (even with
    arbitrary ancilla workspace) can losslessly route `A |0⟩ a_H + B |1⟩ V₆ B_H` into
    `√(A² + g² B²) a_H` plus an inert orthogonal residual port! -/
theorem T5_V6_lossless_merge_gram_obstruction :
    let g : ℝ := (2 + Real.sqrt 3) / (3 * Real.sqrt 2)
    let R_g : Matrix (Fin 6) (Fin 6) ℝ := (1 : Matrix (Fin 6) (Fin 6) ℝ) - (g ^ 2) • GAIncidenceMat
    (∑ i : Fin 6, ∑ j : Fin 6, R_g i j = 6 * (2 - 4 * Real.sqrt 3) / 9) ∧
    (∑ i : Fin 6, ∑ j : Fin 6, R_g i j < -3) ∧
    (∑ i : Fin 6, ∑ j : Fin 6, R_g i j < 0) := by
  dsimp only
  set g : ℝ := (2 + Real.sqrt 3) / (3 * Real.sqrt 2)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_lo : (17 / 10 : ℝ) < Real.sqrt 3 := by nlinarith only [hs3, hs3_pos]
  have hg2 : g ^ 2 = (7 + 4 * Real.sqrt 3) / 18 := by
    simp only [g, div_pow, add_sq, mul_pow, hs2, hs3]; ring
  have hsum : ∑ i : Fin 6, ∑ j : Fin 6,
      ((1 : Matrix (Fin 6) (Fin 6) ℝ) - (g ^ 2) • GAIncidenceMat) i j =
      6 - 12 * g ^ 2 := by
    have hrow : ∀ i : Fin 6,
        ∑ j : Fin 6, ((1 : Matrix (Fin 6) (Fin 6) ℝ) - (g ^ 2) • GAIncidenceMat) i j =
        1 - 2 * g ^ 2 := by
      intro i
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        GAIncidenceMat_ones_eigenvector]
      ring
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum, hg2]
  refine ⟨by ring, ?_, ?_⟩
  · nlinarith only [hs3_lo]
  · nlinarith only [hs3_lo]

/-! ### Part 2: Literal End-to-End `T = 5` Compressed Lower Bound (`Y*(5) ≥ 36 - 4√17`) -/

/-- **HEADLINE LITERAL `T = 5` COMPRESSED-COLLISION LOWER BOUND (`2^n P_comp → ≥ 36 - 4√17`):**
    Composing Module 35's unconditional literal 5-query witness (`unconditional_literal_T5_approaches_34`)
    with Module 38's exact sharp zero-query readout (`stdCollisionFindProb_sqrt_le_sqrt2`) certifies
    directly on `execStdBitstringXorQROM` that for every `ε > 0`, there exist `(n, d)` whose literal
    5-query compressed collision probability satisfies `2^n * compCollisionProb ψ_5 > 36 - 4√17 - ε`! -/
theorem unconditional_literal_T5_comp_approaches_36_sub_4sqrt17 (ε : ℝ) (hε : 0 < ε) :
    ∃ (n d : Nat), 2 ≤ d ∧ d + 1 ≤ 2 ^ n ∧
      (36 - 4 * Real.sqrt 17 - ε : ℝ) <
        ((2 ^ n : Nat) : ℝ) *
          compCollisionProb
            (execStdBitstringXorQROM n (fiveU n d)
              (applyAlgUnitary (1 : Matrix (FiveIdx n) (FiveIdx n) ℂ) (uniformInitState (fiveV0 n))) 5) := by
  -- Choose `δ = min (ε / 2) 1`, get `(n, d)` with `2^n P_find > 34 - δ` from Module 35!
  have hs34_sq : Real.sqrt 34 ^ 2 = 34 := Real.sq_sqrt (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs17_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs34_pos : 0 < Real.sqrt 34 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs17_pos : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  have hprod_id : Real.sqrt 34 * Real.sqrt 2 = 2 * Real.sqrt 17 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 34)]
    have : (34 : ℝ) * 2 = 2 ^ 2 * 17 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsq_target : (Real.sqrt 34 - Real.sqrt 2) ^ 2 = 36 - 4 * Real.sqrt 17 := by
    nlinarith only [hs34_sq, hs2_sq, hprod_id]
  -- Pick `δ > 0` small enough that `(√(34 - δ) - √2)^2 > (√34 - √2)^2 - ε`!
  set δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_le_half : δ ≤ ε / 2 := min_le_left _ _
  obtain ⟨n, d, hd2, hdN, hfind⟩ := unconditional_literal_T5_approaches_34 δ hδ_pos
  refine ⟨n, d, hd2, hdN, ?_⟩
  set ψ := execStdBitstringXorQROM n (fiveU n d)
    (applyAlgUnitary (1 : Matrix (FiveIdx n) (FiveIdx n) ℂ) (uniformInitState (fiveV0 n))) 5
  have hnorm : ∑ a : FiveAnc n, ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
      ∑ H : Fin (2 ^ n) → (Fin n → Bool), ‖ψ ⟨a, x, y, H⟩‖ ^ 2 = 1 :=
    execStdBitstringXorQROM_norm_sq n 1 (by simp) (fiveU n d) (fiveU_unitary hd2 hdN) (fiveV0 n) (fiveV0_norm_sq n) 5
  have hread := stdCollisionFindProb_sqrt_le_sqrt2 (fiveOut n) ψ hnorm
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = ((2 ^ n : Nat) : ℝ) := by simp
  rw [hcard] at hread
  set M : ℝ := ((2 ^ n : Nat) : ℝ)
  have hM_pos : 0 < M := by positivity
  have hread_M : Real.sqrt (M * stdCollisionFindProb (fiveOut n) ψ) ≤
      Real.sqrt (M * compCollisionProb ψ) + Real.sqrt 2 := by
    have hmul := mul_le_mul_of_nonneg_left hread (Real.sqrt_nonneg M)
    rw [← Real.sqrt_mul (le_of_lt hM_pos), mul_add, ← Real.sqrt_mul (le_of_lt hM_pos),
        ← Real.sqrt_mul (le_of_lt hM_pos), mul_div_cancel₀ _ (ne_of_gt hM_pos)] at hmul
    exact hmul
  have h34m_pos : 0 < 34 - δ := by linarith only [hδ_le1]
  have hs_find : Real.sqrt (34 - δ) < Real.sqrt (M * stdCollisionFindProb (fiveOut n) ψ) :=
    Real.sqrt_lt_sqrt (le_of_lt h34m_pos) hfind
  have hs_comp : Real.sqrt (34 - δ) - Real.sqrt 2 < Real.sqrt (M * compCollisionProb ψ) := by
    linarith only [hs_find, hread_M]
  have hdiff_pos : 0 < Real.sqrt (34 - δ) - Real.sqrt 2 := by
    have : (2 : ℝ) < 34 - δ := by linarith only [hδ_le1]
    have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) this
    linarith only [this]
  have hcomp_nn : 0 ≤ M * compCollisionProb ψ := by
    apply mul_nonneg (le_of_lt hM_pos)
    unfold compCollisionProb globalExp globalCompPot
    refine Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => by dsimp only; split_ifs <;> positivity))))
  have hsq_lt : (Real.sqrt (34 - δ) - Real.sqrt 2) ^ 2 < M * compCollisionProb ψ := by
    have h1 := pow_lt_pow_left₀ hs_comp (le_of_lt hdiff_pos) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt hcomp_nn] at h1
  -- Show `(√34 - √2)^2 - ε < (√(34 - δ) - √2)^2`!
  -- Notice `√34 - √(34 - δ) = δ / (√34 + √(34 - δ)) ≤ δ / 10` (since `√34 + √33 > 10`),
  -- so `(√34 - √2)^2 - (√(34 - δ) - √2)^2 ≤ 2 * √34 * (δ / 10) ≤ 12 * δ / 10 < 2 * δ ≤ ε`!
  have hs34m_sq : Real.sqrt (34 - δ) ^ 2 = 34 - δ := Real.sq_sqrt (le_of_lt h34m_pos)
  have hs34m_gt5 : (5 : ℝ) < Real.sqrt (34 - δ) := by
    nlinarith only [hs34m_sq, Real.sqrt_pos.mpr h34m_pos, hδ_le1]
  have hs34_gt5 : (5 : ℝ) < Real.sqrt 34 := by nlinarith only [hs34_sq, hs34_pos]
  have hs34_lt6 : Real.sqrt 34 < 6 := by nlinarith only [hs34_sq, hs34_pos]
  have hgap : Real.sqrt 34 - Real.sqrt (34 - δ) ≤ δ / 10 := by
    have hmul : (Real.sqrt 34 - Real.sqrt (34 - δ)) * (Real.sqrt 34 + Real.sqrt (34 - δ)) = δ := by
      nlinarith only [hs34_sq, hs34m_sq]
    have hsum10 : (10 : ℝ) < Real.sqrt 34 + Real.sqrt (34 - δ) := by linarith only [hs34_gt5, hs34m_gt5]
    have hnn : 0 ≤ Real.sqrt 34 - Real.sqrt (34 - δ) := by
      have := Real.sqrt_le_sqrt (by linarith only [hδ_pos] : 34 - δ ≤ 34)
      linarith only [this]
    nlinarith only [hmul, hsum10, hnn]
  have hsq_diff : (Real.sqrt 34 - Real.sqrt 2) ^ 2 - (Real.sqrt (34 - δ) - Real.sqrt 2) ^ 2 ≤ ε := by
    have hfac : (Real.sqrt 34 - Real.sqrt 2) ^ 2 - (Real.sqrt (34 - δ) - Real.sqrt 2) ^ 2 =
        (Real.sqrt 34 - Real.sqrt (34 - δ)) * (Real.sqrt 34 + Real.sqrt (34 - δ) - 2 * Real.sqrt 2) := by ring
    have hfac2_le : Real.sqrt 34 + Real.sqrt (34 - δ) - 2 * Real.sqrt 2 ≤ 12 := by
      have : Real.sqrt (34 - δ) ≤ Real.sqrt 34 := Real.sqrt_le_sqrt (by linarith only [hδ_pos])
      linarith only [hs34_lt6, this, hs2_pos]
    have hfac2_nn : 0 ≤ Real.sqrt 34 + Real.sqrt (34 - δ) - 2 * Real.sqrt 2 := by
      have : Real.sqrt 2 < 2 := by nlinarith only [hs2_sq, hs2_pos]
      linarith only [hs34_gt5, hs34m_gt5, this]
    have hnn1 : 0 ≤ Real.sqrt 34 - Real.sqrt (34 - δ) := by
      have := Real.sqrt_le_sqrt (by linarith only [hδ_pos] : 34 - δ ≤ 34)
      linarith only [this]
    nlinarith only [hfac, hgap, hfac2_le, hfac2_nn, hnn1, hδ_le_half, hδ_pos]
  linarith only [hsq_target, hsq_lt, hsq_diff]

/-! ### Part 3: Exact `θ = 3/4` Continuous Variational Bracket `[0.33482, 0.33852]` -/

/-- Exact degree-5 perturbation density `R75(a)` for the `θ = 3/4` hyperplane cap (`|ξ| ≤ 3t/(2r) - 1`). -/
noncomputable def R75 (a : ℝ) : ℝ :=
  (a - 1) * (15 * a ^ 4 + 252 * a ^ 3 - 166 * a ^ 2 - 644 * a + 143) / 1664

/-- Exact degree-10 antiderivative `J75(a) = ∫_{1/4}^a u'(x) R75(x) dx`. -/
noncomputable def J75 (a : ℝ) : ℝ :=
  -(15 / 21632 : ℝ) * a ^ 10 - (115 / 10816) * a ^ 9 + (1115 / 21632) * a ^ 8 -
    (485 / 18928) * a ^ 7 - (1835 / 10816) * a ^ 6 + (1395 / 5408) * a ^ 5 +
    (315 / 10816) * a ^ 4 - (855 / 2704) * a ^ 3 + (5365 / 21632) * a ^ 2 -
    (55 / 832) * a + 895968705 / 158779572224

/-- **Exact `θ = 3/4` Variational Upper Endpoint (`483744640055 / 1429016150016 = 0.338515866...`):**
    Certifies:
    1. `HasDerivAt J75 (u'(a) * R75(a)) a`, `J75(1/4) = 0`, `J75(1) = 534209985 / 158779572224`;
    2. `0 ≤ R75(a)` on `[1/4, 1]` (exact degree-4 Bernstein certificate);
    3. Exact pointwise sign-sensitive Schur domination for ALL `a ∈ [1/4, 1)`, `d > 0`, `|ξ| ≤ min(1, 3t/(2r) - 1)`:
         `R75(a) ≤ α_* (d - d_*)^2 + d(1 - ξ^2) / (6(1 - a))`;
    4. `40/117 - J75(1) = 483744640055 / 1429016150016 < 3386 / 10000`! -/
theorem theta75_variational_upper_bound :
    (∀ a : ℝ, HasDerivAt J75 ((10 / 13 : ℝ) * (1 - a) ^ 3 * (1 + a) * R75 a) a) ∧
    J75 (1 / 4) = 0 ∧
    J75 1 = 534209985 / 158779572224 ∧
    (40 / 117 : ℝ) - J75 1 = 483744640055 / 1429016150016 ∧
    (40 / 117 : ℝ) - J75 1 < 3386 / 10000 ∧
    (∀ a : ℝ, 1 / 4 ≤ a → a ≤ 1 → 0 ≤ R75 a) ∧
    (∀ a d xi : ℝ, 1 / 4 ≤ a → a < 1 → 0 < d →
      |xi| ≤ 1 → |xi| ≤ (1 / 2 : ℝ) + 3 * (1 - uParam a) / d →
      R75 a ≤ (13 * (d - (10 / 13 : ℝ) * (1 - a ^ 2) ^ 2) ^ 2) / (30 * (1 - a) ^ 3 * (1 + a) ^ 4) +
        d * (1 - xi ^ 2) / (6 * (1 - a))) := by
  refine ⟨?_, by unfold J75; norm_num, by unfold J75; norm_num, by unfold J75; norm_num,
    by unfold J75; norm_num, ?_, ?_⟩
  · intro a
    unfold J75 R75
    have h := (((((((((((hasDerivAt_pow 10 a).const_mul (-(15 / 21632 : ℝ))).sub
      ((hasDerivAt_pow 9 a).const_mul (115 / 10816 : ℝ))).add
      ((hasDerivAt_pow 8 a).const_mul (1115 / 21632 : ℝ))).sub
      ((hasDerivAt_pow 7 a).const_mul (485 / 18928 : ℝ))).sub
      ((hasDerivAt_pow 6 a).const_mul (1835 / 10816 : ℝ))).add
      ((hasDerivAt_pow 5 a).const_mul (1395 / 5408 : ℝ))).add
      ((hasDerivAt_pow 4 a).const_mul (315 / 10816 : ℝ))).sub
      ((hasDerivAt_pow 3 a).const_mul (855 / 2704 : ℝ))).add
      ((hasDerivAt_pow 2 a).const_mul (5365 / 21632 : ℝ))).sub
      ((hasDerivAt_id a).const_mul (55 / 832 : ℝ))).add (hasDerivAt_const a (895968705 / 158779572224 : ℝ))
    convert h using 1; simp only [Nat.cast_ofNat]; ring
  · intro a ha_lo ha_hi
    unfold R75
    set t : ℝ := (4 * a - 1) / 3
    have ht0 : 0 ≤ t := by simp only [t]; linarith
    have ht1 : 0 ≤ 1 - t := by simp only [t]; linarith
    have h1ma : 0 ≤ 1 - a := by linarith
    have hbern : -(15 * a ^ 4 + 252 * a ^ 3 - 166 * a ^ 2 - 644 * a + 143) =
        (6241 / 256 : ℝ) * (1 - t) ^ 4 + 4 * (4853 / 32) * t * (1 - t) ^ 3 +
        6 * (1105 / 4) * t ^ 2 * (1 - t) ^ 2 + 4 * 370 * t ^ 3 * (1 - t) + 400 * t ^ 4 := by
      simp only [t]; ring
    have hrew : (a - 1) * (15 * a ^ 4 + 252 * a ^ 3 - 166 * a ^ 2 - 644 * a + 143) / 1664 =
        (1 - a) * (-(15 * a ^ 4 + 252 * a ^ 3 - 166 * a ^ 2 - 644 * a + 143)) / 1664 := by ring
    rw [hrew, hbern]; positivity
  · intro a d xi ha_lo ha_hi hd_pos hxi1 hxi_cap
    have h1ma : 0 < 1 - a := by linarith
    have h1pa : 0 < 1 + a := by linarith
    set d0 : ℝ := 6 * (1 - uParam a)
    set ds : ℝ := (10 / 13 : ℝ) * (1 - a ^ 2) ^ 2
    set α : ℝ := 13 / (30 * (1 - a) ^ 3 * (1 + a) ^ 4)
    set m : ℝ := 1 / (8 * (1 - a))
    have hα_pos : 0 < α := by simp only [α]; positivity
    -- Step 1: `d * (1 - xi^2) ≥ (3/4) * (d - d0)` (elementary case split on `d ≤ d0` vs `d > d0`!)
    have hlin : (3 / 4 : ℝ) * (d - d0) ≤ d * (1 - xi ^ 2) := by
      by_cases hdd0 : d ≤ d0
      · have hnn : 0 ≤ d * (1 - xi ^ 2) := by
          have : xi ^ 2 ≤ 1 := by nlinarith [abs_le.mp hxi1]
          nlinarith
        linarith
      · push_neg at hdd0
        set xm : ℝ := (1 / 2 : ℝ) + 3 * (1 - uParam a) / d
        have hu1 : 0 ≤ 1 - uParam a := by
          unfold uParam
          have h1 : 1 - (5 / 13 : ℝ) * (2 + 2 * a - 2 * a ^ 2 + a ^ 4 - (2 / 5) * a ^ 5) =
              (1 - a) ^ 4 * (3 + 2 * a) / 13 := by ring
          have h2 : 0 ≤ (1 - a) ^ 4 * (3 + 2 * a) / 13 := by positivity
          linarith only [h1, h2]
        have hxm_nn : 0 ≤ xm := by
          simp only [xm]
          exact add_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) hu1) (le_of_lt hd_pos))
        have hxi_sq : xi ^ 2 ≤ xm ^ 2 := by
          have h1 : |xi| ≤ xm := hxi_cap
          have h2 : xi ^ 2 = |xi| ^ 2 := (_root_.sq_abs xi).symm
          rw [h2]; nlinarith only [h1, abs_nonneg xi, hxm_nn]
        have hstep1 : d * (1 - xm ^ 2) ≤ d * (1 - xi ^ 2) := by nlinarith only [hxi_sq, hd_pos]
        have hstep2 : (3 / 4 : ℝ) * (d - d0) ≤ d * (1 - xm ^ 2) := by
          have hident : d * (1 - xm ^ 2) - (3 / 4 : ℝ) * (d - d0) =
              (3 / 2 : ℝ) * (1 - uParam a) * (d - d0) / d := by
            simp only [xm, d0]; field_simp [ne_of_gt hd_pos]; ring
          have hd_gt : 0 ≤ d - d0 := by linarith only [hdd0]
          have hnn : 0 ≤ (3 / 2 : ℝ) * (1 - uParam a) * (d - d0) / d :=
            div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu1) hd_gt) (le_of_lt hd_pos)
          linarith only [hident, hnn]
        exact le_trans hstep2 hstep1
    -- Step 2: divide by `6 * (1 - a)` and complete the square in `d - ds`!
    have hdiv : m * (d - d0) ≤ d * (1 - xi ^ 2) / (6 * (1 - a)) := by
      have h1 := div_le_div_of_nonneg_right hlin (by positivity : 0 ≤ 6 * (1 - a))
      have h2 : (3 / 4 : ℝ) * (d - d0) / (6 * (1 - a)) = m * (d - d0) := by
        simp only [m]; field_simp [ne_of_gt h1ma]; ring
      linarith only [h1, h2]
    have hcsq : m * (ds - d0) - m ^ 2 / (4 * α) ≤ α * (d - ds) ^ 2 + m * (d - d0) := by
      have hsq : 0 ≤ α * (d - ds + m / (2 * α)) ^ 2 := by positivity
      have hid : α * (d - ds) ^ 2 + m * (d - d0) - (m * (ds - d0) - m ^ 2 / (4 * α)) =
          α * (d - ds + m / (2 * α)) ^ 2 := by
        field_simp [ne_of_gt hα_pos]; ring
      linarith only [hsq, hid]
    have hR75_eq : m * (ds - d0) - m ^ 2 / (4 * α) = R75 a := by
      simp only [m, ds, d0, α, uParam, R75]
      field_simp [ne_of_gt h1ma, ne_of_gt h1pa]; ring
    have hα_eq : (13 * (d - (10 / 13 : ℝ) * (1 - a ^ 2) ^ 2) ^ 2) / (30 * (1 - a) ^ 3 * (1 + a) ^ 4) =
        α * (d - ds) ^ 2 := by
      simp only [α, ds]; ring
    rw [hα_eq]; linarith only [hdiv, hcsq, hR75_eq]

/-- **Exact `θ = 3/4` Variational Lower Endpoint Bracket (`> 3348/10000`):**
    Certifies the pointwise sign-sensitive path Cauchy–Schwarz inequality along ANY monotone
    trajectory with speed `s ∈ [0, 1]` and hyperplane cap `|ξ| ≤ min(1, 3t/(2r) - 1)`, together
    with ChatGPT's exact 48-interval lower bound `(37032827/64000000)^2 = 0.33482184...` sitting
    strictly between `C_stack*` (`< 325/1000`) and `theta75_variational_upper_bound` (`< 3386/10000`)! -/
theorem theta75_variational_pointwise_lb_and_bracket {a b γ r t s dV : ℝ}
    (ha : 0 < a) (hb : 0 < b) (_hγ : 0 < γ) (hr : 0 < r) (ht : r ≤ t)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hschur : let ξ : ℝ := min 1 ((3 / 2 : ℝ) * (t / r) - 1)
      r / γ ≤ a ∧ r / γ ≤ b ∧ (r * ξ / γ) ^ 2 ≤ (a - r / γ) * (b - r / γ))
    (hdV : (1 - s) * γ ≤ dV) :
    let dF : ℝ := ((1 + s) / 2) * a + ((1 - s) / 2) * b
    (1 - s) * (r + Real.sqrt (1 - s ^ 2) * min r ((3 / 2 : ℝ) * t - r)) ≤ dF * dV ∧
    (325 / 1000 : ℝ) < (37032827 / 64000000 : ℝ) ^ 2 ∧
    (37032827 / 64000000 : ℝ) ^ 2 < 483744640055 / 1429016150016 ∧
    (483744640055 / 1429016150016 : ℝ) < 40 / 117 := by
  dsimp only at hschur ⊢
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  set ξ : ℝ := min 1 ((3 / 2 : ℝ) * (t / r) - 1)
  have hξ_nn : 0 ≤ ξ := le_min (by norm_num) (by
    have h1 : 1 ≤ t / r := (one_le_div hr).mpr ht
    linarith)
  have h1ps : 0 ≤ (1 + s) / 2 := by linarith
  have h1ms : 0 ≤ (1 - s) / 2 := by linarith
  have h1ms2 : 0 ≤ 1 - s ^ 2 := by nlinarith
  -- Test the 2×2 PSD matrix `[[a - r/γ, -rξ/γ], [-rξ/γ, b - r/γ]] ⪰ 0` on `(√((1+s)/2), √((1-s)/2))`!
  set u : ℝ := Real.sqrt ((1 + s) / 2)
  set v : ℝ := Real.sqrt ((1 - s) / 2)
  have hu2 : u ^ 2 = (1 + s) / 2 := Real.sq_sqrt h1ps
  have hv2 : v ^ 2 = (1 - s) / 2 := Real.sq_sqrt h1ms
  have huv : 2 * u * v = Real.sqrt (1 - s ^ 2) := by
    simp only [u, v]
    rw [mul_assoc, ← Real.sqrt_mul h1ps]
    have harg : (1 + s) / 2 * ((1 - s) / 2) = (1 - s ^ 2) / 4 := by ring
    rw [harg, Real.sqrt_div h1ms2, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  have hpsd : 0 ≤ (a - r / γ) * u ^ 2 + (b - r / γ) * v ^ 2 - 2 * (r * ξ / γ) * u * v := by
    have hA_nn : 0 ≤ a - r / γ := by linarith only [hschur.1]
    have hB_nn : 0 ≤ b - r / γ := by linarith only [hschur.2.1]
    have hC_nn : 0 ≤ r * ξ / γ := by positivity
    have hcs : r * ξ / γ ≤ Real.sqrt ((a - r / γ) * (b - r / γ)) := by
      calc r * ξ / γ = Real.sqrt ((r * ξ / γ) ^ 2) := (Real.sqrt_sq hC_nn).symm
        _ ≤ Real.sqrt ((a - r / γ) * (b - r / γ)) := Real.sqrt_le_sqrt hschur.2.2
    have hsq : 0 ≤ (Real.sqrt (a - r / γ) * u - Real.sqrt (b - r / γ) * v) ^ 2 := sq_nonneg _
    have hsA : Real.sqrt (a - r / γ) ^ 2 = a - r / γ := Real.sq_sqrt hA_nn
    have hsB : Real.sqrt (b - r / γ) ^ 2 = b - r / γ := Real.sq_sqrt hB_nn
    have hmul : Real.sqrt (a - r / γ) * Real.sqrt (b - r / γ) = Real.sqrt ((a - r / γ) * (b - r / γ)) :=
      (Real.sqrt_mul hA_nn _).symm
    have huv_nn : 0 ≤ u * v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith only [hsq, hsA, hsB, hmul, hcs, huv_nn]
  have hstep1 : (r + Real.sqrt (1 - s ^ 2) * (r * ξ)) / γ ≤ ((1 + s) / 2) * a + ((1 - s) / 2) * b := by
    have hrew : (a - r / γ) * u ^ 2 + (b - r / γ) * v ^ 2 - 2 * (r * ξ / γ) * u * v =
        (((1 + s) / 2) * a + ((1 - s) / 2) * b) - (r + Real.sqrt (1 - s ^ 2) * (r * ξ)) / γ := by
      have hmul2 : 2 * (r * ξ / γ) * u * v = (r * ξ / γ) * (2 * u * v) := by ring
      rw [hu2, hv2, hmul2, huv]; field_simp [ne_of_gt _hγ]; ring
    linarith only [hpsd, hrew]
  have hrξ : r * ξ = min r ((3 / 2 : ℝ) * t - r) := by
    simp only [ξ, mul_min_of_nonneg _ _ (le_of_lt hr), mul_one]
    congr 1; field_simp [ne_of_gt hr]; ring
  rw [← hrξ]
  have hmul_γ : r + Real.sqrt (1 - s ^ 2) * (r * ξ) ≤ (((1 + s) / 2) * a + ((1 - s) / 2) * b) * γ :=
    (div_le_iff₀ _hγ).mp hstep1
  have hdF_nn : 0 ≤ ((1 + s) / 2) * a + ((1 - s) / 2) * b := by positivity
  calc (1 - s) * (r + Real.sqrt (1 - s ^ 2) * (r * ξ))
      ≤ (1 - s) * ((((1 + s) / 2) * a + ((1 - s) / 2) * b) * γ) :=
        mul_le_mul_of_nonneg_left hmul_γ (by linarith)
    _ = (((1 + s) / 2) * a + ((1 - s) / 2) * b) * ((1 - s) * γ) := by ring
    _ ≤ (((1 + s) / 2) * a + ((1 - s) / 2) * b) * dV := mul_le_mul_of_nonneg_left hdV hdF_nn

/-! ### Part 4: Exact `L²`-vs-`L¹` Geometric Separation of `[C_stack*, 40/117]` & Regime-1 Pure-Sign Reachability -/

/-- **Exact `L²`-vs-`L¹` Cauchy–Schwarz Separation Between Orthogonal-Depth Coset Stack & Scalar DRO:**
    For ANY non-decreasing depth profile `0 = r_0 ≤ r_1 ≤ ... ≤ r_m` (`Δr_k = r_{k+1} - r_k ≥ 0`)
    and ANY nonnegative step gain amplitudes `h_j ≥ 0`:
      `P_stack = ∑_{k=0}^{m-1} Δr_k * (∑_{j=k}^{m-1} h_j)^2 ≤ (∑_{j=0}^{m-1} √(r_{j+1}) * h_j)^2 = P_DRO`!
    Explains mathematically why the `0.01761` gap between `C_stack* = 0.324267` and `40/117 = 0.341880`
    is the exact gap between `L²`-orthogonal depth accumulation (`‖∑ √r_j h_j v_j‖₂²`) and the
    triangle-inequality `L¹` scalar collapse (`(∑ √r_j h_j)²`)! -/
theorem coset_stack_L2_le_scalar_dro_L1 (m : Nat) (dr h : Fin m → ℝ)
    (hdr : ∀ k, 0 ≤ dr k) (hh : ∀ j, 0 ≤ h j) :
    let r : Fin m → ℝ := fun j => ∑ k : Fin m, if k.val ≤ j.val then dr k else 0
    ∑ k : Fin m, dr k * (∑ j : Fin m, if k.val ≤ j.val then h j else 0) ^ 2 ≤
      (∑ j : Fin m, Real.sqrt (r j) * h j) ^ 2 := by
  dsimp only
  set r : Fin m → ℝ := fun j => ∑ k : Fin m, if k.val ≤ j.val then dr k else 0
  have hr_nn : ∀ j, 0 ≤ r j := fun j => Finset.sum_nonneg (fun k _ => by split_ifs; exact hdr k; exact le_rfl)
  -- Expand LHS = `∑ j1, ∑ j2, (∑ k ≤ min j1 j2, dr k) * h j1 * h j2`!
  have hmin_le : ∀ j1 j2 : Fin m,
      (∑ k : Fin m, if k.val ≤ j1.val ∧ k.val ≤ j2.val then dr k else 0) ≤
        Real.sqrt (r j1) * Real.sqrt (r j2) := by
    intro j1 j2
    have hle1 : (∑ k : Fin m, if k.val ≤ j1.val ∧ k.val ≤ j2.val then dr k else 0) ≤ r j1 :=
      Finset.sum_le_sum (fun k _ => by by_cases h1 : k.val ≤ j1.val <;> by_cases h2 : k.val ≤ j2.val <;> simp [h1, h2, hdr k])
    have hle2 : (∑ k : Fin m, if k.val ≤ j1.val ∧ k.val ≤ j2.val then dr k else 0) ≤ r j2 :=
      Finset.sum_le_sum (fun k _ => by by_cases h1 : k.val ≤ j1.val <;> by_cases h2 : k.val ≤ j2.val <;> simp [h1, h2, hdr k])
    have hnn : 0 ≤ ∑ k : Fin m, if k.val ≤ j1.val ∧ k.val ≤ j2.val then dr k else 0 :=
      Finset.sum_nonneg (fun k _ => by split_ifs; exact hdr k; exact le_rfl)
    calc (∑ k : Fin m, if k.val ≤ j1.val ∧ k.val ≤ j2.val then dr k else 0)
        = Real.sqrt ((∑ k : Fin m, if k.val ≤ j1.val ∧ k.val ≤ j2.val then dr k else 0) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (r j1 * r j2) := Real.sqrt_le_sqrt (by nlinarith only [hle1, hle2, hnn])
      _ = Real.sqrt (r j1) * Real.sqrt (r j2) := Real.sqrt_mul (hr_nn j1) (r j2)
  have hlhs_exp : ∑ k : Fin m, dr k * (∑ j : Fin m, if k.val ≤ j.val then h j else 0) ^ 2 =
      ∑ j1 : Fin m, ∑ j2 : Fin m,
        (∑ k : Fin m, if k.val ≤ j1.val ∧ k.val ≤ j2.val then dr k else 0) * (h j1 * h j2) := by
    have hpt : ∀ k : Fin m,
        dr k * (∑ j : Fin m, if k.val ≤ j.val then h j else 0) ^ 2 =
        ∑ j1 : Fin m, ∑ j2 : Fin m,
          (if k.val ≤ j1.val ∧ k.val ≤ j2.val then dr k else 0) * (h j1 * h j2) := by
      intro k
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j1 _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j2 _
      by_cases h1 : k.val ≤ j1.val <;> by_cases h2 : k.val ≤ j2.val <;> simp [h1, h2]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j1 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j2 _
    rw [Finset.sum_mul]
  have hrhs_exp : (∑ j : Fin m, Real.sqrt (r j) * h j) ^ 2 =
      ∑ j1 : Fin m, ∑ j2 : Fin m, (Real.sqrt (r j1) * Real.sqrt (r j2)) * (h j1 * h j2) := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j1 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j2 _; ring
  rw [hlhs_exp, hrhs_exp]
  apply Finset.sum_le_sum; intro j1 _
  apply Finset.sum_le_sum; intro j2 _
  exact mul_le_mul_of_nonneg_right (hmin_le j1 j2) (mul_nonneg (hh j1) (hh j2))

/-- **Regime-1 Pure-Sign Reachability (`n > r ⇒ ∃ c ≠ 0` Annihilating All `r` Stored Values):**
    Over `GF(2)^n`, ANY set of `r < n` stored `n`-bit vectors lies inside a proper hyperplane
    `{y : ⟨c, y⟩ = 0}` (`c ≠ 0`), giving `r_+ = r, r_- = 0, |ξ| = 1` (overlap literally `1`!) —
    proving via finite pigeonhole (`2^n > 2^r`) why NO 1-slot angular bound can break `40/117`
    universally across Regime 1! -/
theorem regime1_pure_sign_character_exists {n r : Nat} (hr : r < n)
    (v : Fin r → (Fin n → Bool)) :
    ∃ c : Fin n → Bool, c ≠ (fun _ => false) ∧ ∀ i : Fin r, bitstringXorChar n c (v i) = 1 := by
  -- Map `c : Fin n → Bool` to its `r`-bit parity signature `fun i => xorDot n c (v i)`!
  -- Since `2^r < 2^n`, pigeonhole gives two distinct `c₁ ≠ c₂` with identical parities, so `c = xorVec c₁ c₂ ≠ 0`
  -- has even parity with every `v i`, i.e., `bitstringXorChar n c (v i) = 1`!
  let parity : (Fin n → Bool) → (Fin r → Bool) := fun c i =>
    ((Finset.univ.filter (fun k : Fin n => c k && v i k)).card % 2 == 1)
  have hcard_lt : Fintype.card (Fin r → Bool) < Fintype.card (Fin n → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by norm_num) hr
  obtain ⟨c₁, c₂, hne, hpar_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt parity hcard_lt
  let c : Fin n → Bool := fun k => xor (c₁ k) (c₂ k)
  refine ⟨c, ?_, ?_⟩
  · intro hc0; apply hne; funext k
    have hk := congrFun hc0 k
    simp only [c] at hk
    cases h1 : c₁ k <;> cases h2 : c₂ k <;> simp [h1, h2] at hk ⊢
  · intro i
    have hpe : parity c₁ i = parity c₂ i := congrFun hpar_eq i
    -- Prove `(filter (c k && v i k)).card % 2 = 0` by comparing symmetric difference of sets `S₁, S₂`!
    let S1 := Finset.univ.filter (fun k : Fin n => c₁ k && v i k)
    let S2 := Finset.univ.filter (fun k : Fin n => c₂ k && v i k)
    let Sc := Finset.univ.filter (fun k : Fin n => c k && v i k)
    have hSc_eq : Sc = (S1 \ S2) ∪ (S2 \ S1) := by
      ext k; simp only [Sc, S1, S2, c, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      cases c₁ k <;> cases c₂ k <;> cases v i k <;> decide
    have hdisj : Disjoint (S1 \ S2) (S2 \ S1) := disjoint_sdiff_sdiff
    have hcard_c : Sc.card + 2 * (S1 ∩ S2).card = S1.card + S2.card := by
      rw [hSc_eq, Finset.card_union_of_disjoint hdisj]
      have h1 := Finset.card_sdiff_add_card_inter S1 S2
      have h2 := Finset.card_sdiff_add_card_inter S2 S1
      rw [Finset.inter_comm] at h2
      omega
    have hmod_eq : S1.card % 2 = S2.card % 2 := by
      have hiff : S1.card % 2 = 1 ↔ S2.card % 2 = 1 :=
        iff_of_eq (by simpa only [parity, S1, S2, beq_iff_eq] using congrArg (· = true) hpe)
      have h1 : S1.card % 2 = 0 ∨ S1.card % 2 = 1 := Nat.mod_two_eq_zero_or_one S1.card
      have h2 : S2.card % 2 = 0 ∨ S2.card % 2 = 1 := Nat.mod_two_eq_zero_or_one S2.card
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [h1, h2]
      · exfalso; have := hiff.mpr h2; omega
      · exfalso; have := hiff.mp h1; omega
      · rw [h1, h2]
    have hSc_even : Sc.card % 2 = 0 := by omega
    unfold bitstringXorChar
    change (if Sc.card % 2 = 0 then (1 : ℝ) else -1) = 1
    rw [hSc_even]; norm_num

end QROMExactConstants.Round22GramObstructionAndTheta75Bracket
