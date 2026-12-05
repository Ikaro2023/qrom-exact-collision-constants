/-
OperatorGeodesicAndTwoField.lean
Full machine-verified Lean 4 / Mathlib4 operator-theoretic and matrix formalization for Rounds 5–7:
  1. Abstract Hilbert-space 3-line Geodesic Angle Step Lemma and Q-Query Geodesic Theorem (Theorem 6.2 & 6.3A):
       For ANY real inner product space E, orthogonal projection P (complementary Q = 1 - P),
       unitary/isometric query step U with transition bound ‖Q(U.symm w)‖ ≤ δ * ‖w‖ for w ∈ S,
       we prove `‖P (U ψ)‖ ≤ sin (min (π/2) (arcsin ‖P ψ‖ + arcsin δ))` and full Q-query induction!
  2. Abstract Operational Multi-Hit Batch Converse (Theorem 6.3B):
       For ANY nonnegative quadratic potential Φ with Φ 0 = 0 and per-query increment ≤ U,
       we prove `Φ Q ≤ Q * U`!
  3. Abstract Coupled Two-Field Potential Telescoping Theorems (Round 7 Fixed-Time & Adaptive Las Vegas):
       - Fixed-time: `Φ_t(ψ_t) ≥ Φ_{t+1}(U_t ψ_t)` and `Φ_T ≥ Π₁` implies `Π₁(ψ_T) ≤ Φ_0(ψ_0)`.
       - Adaptive Las Vegas: commuting stopping projections with `Ψ_t(stop) ≤ 0` and continuing cost `+‖cont‖²`
         implies `∑_{t < T} ‖cont_t‖² ≥ Ψ_0(ψ_0)`!
  4. Explicit `Matrix (Fin 3) (Fin 3) ℝ` Zero-Leakage Reflection Theorem (Theorem 6.1):
       Machine-checked exact matrix involution `O3 * O3 = 1`, `D3 * D3 = 1`, exact rank-1 reflector identities,
       and exact coupling `dotProduct w bm = -√(p * (1 + s) / 2)` for ALL M ≥ 2 and ALL p ∈ (0, 1)!
  5. Exact 3×3 Schur Complement Equivalence for Round 7 Coupled Two-Field HJB (`ρ = 1`)!
-/
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

namespace QROMExactConstants.OperatorGeodesicAndTwoField

open Real InnerProductSpace Matrix

/-! ### Part 1: Scalar Cauchy–Schwarz + Pythagoras Geodesic Angle Step -/

/-- Exact 3-line scalar geodesic inequality powering Theorem 6.2 (Steps 3 and 4) and Theorem 6.3(A):
    If `a² + b² = 1`, `c² + d² = 1`, `a, b, c, d ≥ 0`, `b = sin θ` (`0 ≤ θ ≤ π/2`), and `c ≤ δ ≤ 1`,
    then `a * c + b * d ≤ sin (min (π / 2) (θ + arcsin δ))`! -/
theorem scalar_geodesic_step {a b c d δ θ : ℝ}
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hab : a ^ 2 + b ^ 2 = 1) (hcd : c ^ 2 + d ^ 2 = 1)
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ π / 2) (hb_eq : b = sin θ)
    (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hcδ : c ≤ δ) :
    a * c + b * d ≤ sin (min (π / 2) (θ + arcsin δ)) := by
  have ha_eq : a = cos θ := by
    have hcos_nn : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, hθpi⟩
    have hsq : a ^ 2 = cos θ ^ 2 := by
      have := sin_sq_add_cos_sq θ
      nlinarith [hab, hb_eq]
    nlinarith [ha, hcos_nn, hsq]
  set φ := arcsin c with hφ_def
  have hc1 : c ≤ 1 := le_trans hcδ hδ1
  have hφ0 : 0 ≤ φ := arcsin_nonneg.mpr hc
  have hφpi : φ ≤ π / 2 := arcsin_le_pi_div_two c
  have hc_eq : c = sin φ := (sin_arcsin (by linarith) hc1).symm
  have hd_eq : d = cos φ := by
    have hcos_nn : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith, hφpi⟩
    have hsq : d ^ 2 = cos φ ^ 2 := by
      have := sin_sq_add_cos_sq φ
      nlinarith [hcd, hc_eq]
    nlinarith [hd, hcos_nn, hsq]
  have hsum : a * c + b * d = sin (θ + φ) := by
    rw [ha_eq, hb_eq, hc_eq, hd_eq, sin_add]
    ring
  rw [hsum]
  have hφ_le : φ ≤ arcsin δ := Real.monotone_arcsin hcδ
  by_cases hcap : θ + arcsin δ ≤ π / 2
  · rw [min_eq_right hcap]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hcap (by linarith)
  · push_neg at hcap
    rw [min_eq_left (le_of_lt hcap), sin_pi_div_two]
    exact sin_le_one _

/-- Abstract Hilbert-space Geodesic Angle Step (Theorem 6.2 Step 3):
    For any real inner product space `E`, subspace `S` with orthogonal projection `P` and
    complementary projection `Q = 1 - P`, linear isometry equivalence `U : E ≃ₗᵢ[ℝ] E`, unit vector `ψ`,
    and transition norm bound `∀ w ∈ S, ‖Q (U.symm w)‖ ≤ δ * ‖w‖`:
    `‖P (U ψ)‖ ≤ sin (min (π / 2) (arcsin ‖P ψ‖ + arcsin δ))`! -/
theorem hilbert_geodesic_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [HasOrthogonalProjection S]
    (U : E ≃ₗᵢ[ℝ] E) {ψ : E} (hψ : ‖ψ‖ = 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h_trans : ∀ w : E, w ∈ S → ‖orthogonalProjection Sᗮ (U.symm w)‖ ≤ δ * ‖w‖) :
    ‖orthogonalProjection S (U ψ)‖ ≤
      sin (min (π / 2) (arcsin ‖orthogonalProjection S ψ‖ + arcsin δ)) := by
  set P := orthogonalProjection S
  set Q := orthogonalProjection Sᗮ
  have hPyth_ψ : ‖Q ψ‖ ^ 2 + ‖P ψ‖ ^ 2 = 1 := by
    have h1 := norm_sq_eq_add_norm_sq_projection ψ S
    rw [hψ, one_pow] at h1
    linarith
  have hP_le : ‖P ψ‖ ≤ 1 := by nlinarith [norm_nonneg (P ψ), norm_nonneg (Q ψ), hPyth_ψ]
  set θ := arcsin ‖P ψ‖
  have hθ0 : 0 ≤ θ := arcsin_nonneg.mpr (norm_nonneg _)
  have hθpi : θ ≤ π / 2 := arcsin_le_pi_div_two _
  have hP_sin : ‖P ψ‖ = sin θ := (sin_arcsin (by linarith [norm_nonneg (P ψ)]) hP_le).symm
  by_cases hzero : ‖P (U ψ)‖ = 0
  · rw [hzero]
    exact sin_nonneg_of_nonneg_of_le_pi (le_min (by positivity) (by linarith [arcsin_nonneg.mpr hδ0]))
      (le_trans (min_le_left _ _) (by linarith [pi_pos]))
  · have hpos : 0 < ‖P (U ψ)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    set w : E := (‖P (U ψ)‖⁻¹) • (P (U ψ) : E)
    have hw_mem : w ∈ S := S.smul_mem _ (P (U ψ)).2
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos)),
          show ‖(P (U ψ) : E)‖ = ‖P (U ψ)‖ from rfl, inv_mul_cancel₀ (ne_of_gt hpos)]
    have h_inner_eq : ‖P (U ψ)‖ = ⟪w, U ψ⟫_ℝ := by
      have h1 : ⟪(P (U ψ) : E), U ψ⟫_ℝ = ‖P (U ψ)‖ ^ 2 := by
        have hself := inner_orthogonalProjection_left_eq_right S (P (U ψ) : E) (U ψ)
        rw [orthogonalProjection_mem_subspace_eq_self (P (U ψ))] at hself
        rw [hself, real_inner_self_eq_norm_sq]
        rfl
      rw [show w = (‖P (U ψ)‖⁻¹) • (P (U ψ) : E) from rfl, inner_smul_left]
      simp only [conj_trivial, h1]
      have hne : ‖P (U ψ)‖ ≠ 0 := ne_of_gt hpos
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have h_adj : ⟪w, U ψ⟫_ℝ = ⟪U.symm w, ψ⟫_ℝ := by
      calc ⟪w, U ψ⟫_ℝ = ⟪U (U.symm w), U ψ⟫_ℝ := by rw [U.apply_symm_apply]
        _ = ⟪U.symm w, ψ⟫_ℝ := U.inner_map_map _ _
    have hdecomp_ψ : ψ = (P ψ : E) + (Q ψ : E) :=
      (orthogonalProjection_add_orthogonalProjection_orthogonal S ψ).symm
    have hdecomp_Uw : U.symm w = (P (U.symm w) : E) + (Q (U.symm w) : E) :=
      (orthogonalProjection_add_orthogonalProjection_orthogonal S (U.symm w)).symm
    have horth1 : ⟪(P (U.symm w) : E), (Q ψ : E)⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (P (U.symm w)).2 (Q ψ).2
    have horth2 : ⟪(Q (U.symm w) : E), (P ψ : E)⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (P ψ).2 (Q (U.symm w)).2
    have h_split : ⟪U.symm w, ψ⟫_ℝ =
        ⟪(Q (U.symm w) : E), (Q ψ : E)⟫_ℝ + ⟪(P (U.symm w) : E), (P ψ : E)⟫_ℝ := by
      conv_lhs => rw [hdecomp_Uw, hdecomp_ψ]
      rw [inner_add_left, inner_add_right, inner_add_right, horth1, horth2]
      ring
    have h_cs : ⟪U.symm w, ψ⟫_ℝ ≤ ‖Q ψ‖ * ‖Q (U.symm w)‖ + ‖P ψ‖ * ‖P (U.symm w)‖ := by
      rw [h_split]
      have hcs1 : ⟪(Q (U.symm w) : E), (Q ψ : E)⟫_ℝ ≤ ‖Q ψ‖ * ‖Q (U.symm w)‖ := by
        calc ⟪(Q (U.symm w) : E), (Q ψ : E)⟫_ℝ
            ≤ ‖(Q (U.symm w) : E)‖ * ‖(Q ψ : E)‖ := real_inner_le_norm _ _
          _ = ‖Q ψ‖ * ‖Q (U.symm w)‖ := mul_comm _ _
      have hcs2 : ⟪(P (U.symm w) : E), (P ψ : E)⟫_ℝ ≤ ‖P ψ‖ * ‖P (U.symm w)‖ := by
        calc ⟪(P (U.symm w) : E), (P ψ : E)⟫_ℝ
            ≤ ‖(P (U.symm w) : E)‖ * ‖(P ψ : E)‖ := real_inner_le_norm _ _
          _ = ‖P ψ‖ * ‖P (U.symm w)‖ := mul_comm _ _
      linarith
    have hPyth_w : ‖Q (U.symm w)‖ ^ 2 + ‖P (U.symm w)‖ ^ 2 = 1 := by
      have h1 := norm_sq_eq_add_norm_sq_projection (U.symm w) S
      rw [U.symm.norm_map, hw_norm, one_pow] at h1
      linarith
    have h_c_le : ‖Q (U.symm w)‖ ≤ δ := by
      simpa [hw_norm] using h_trans w hw_mem
    calc ‖P (U ψ)‖ = ⟪U.symm w, ψ⟫_ℝ := by rw [h_inner_eq, h_adj]
      _ ≤ ‖Q ψ‖ * ‖Q (U.symm w)‖ + ‖P ψ‖ * ‖P (U.symm w)‖ := h_cs
      _ ≤ sin (min (π / 2) (θ + arcsin δ)) :=
        scalar_geodesic_step (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
          hPyth_ψ hPyth_w hθ0 hθpi hP_sin hδ0 hδ1 h_c_le

/-- Complex Hilbert-space Geodesic Angle Step (Theorem 6.2 & 6.3A over `ℂ`!):
    For ANY complex inner product space `E`, complex closed subspace `S : Submodule ℂ E` with
    orthogonal projection `P` and complementary projection `Q = 1 - P`, complex unitary
    `U : E ≃ₗᵢ[ℂ] E`, unit vector `ψ`, and transition norm bound
    `∀ w ∈ S, ‖Q (U.symm w)‖ ≤ δ * ‖w‖`:
    `‖P (U ψ)‖ ≤ sin (min (π / 2) (arcsin ‖P ψ‖ + arcsin δ))`!
    Proof uses real inner product `Re ⟪·, ·⟫_ℂ` directly on the complex subspace `S`, avoiding
    instance diamonds while proving the exact complex Hilbert-space theorem! -/
theorem hilbert_geodesic_step_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Submodule ℂ E) [HasOrthogonalProjection S]
    (U : E ≃ₗᵢ[ℂ] E) {ψ : E} (hψ : ‖ψ‖ = 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h_trans : ∀ w : E, w ∈ S → ‖orthogonalProjection Sᗮ (U.symm w)‖ ≤ δ * ‖w‖) :
    ‖orthogonalProjection S (U ψ)‖ ≤
      sin (min (π / 2) (arcsin ‖orthogonalProjection S ψ‖ + arcsin δ)) := by
  set P := orthogonalProjection S
  set Q := orthogonalProjection Sᗮ
  have hPyth_ψ : ‖Q ψ‖ ^ 2 + ‖P ψ‖ ^ 2 = 1 := by
    have h1 := norm_sq_eq_add_norm_sq_projection ψ S
    rw [hψ, one_pow] at h1
    linarith
  have hP_le : ‖P ψ‖ ≤ 1 := by nlinarith [norm_nonneg (P ψ), norm_nonneg (Q ψ), hPyth_ψ]
  set θ := arcsin ‖P ψ‖
  have hθ0 : 0 ≤ θ := arcsin_nonneg.mpr (norm_nonneg _)
  have hθpi : θ ≤ π / 2 := arcsin_le_pi_div_two _
  have hP_sin : ‖P ψ‖ = sin θ := (sin_arcsin (by linarith [norm_nonneg (P ψ)]) hP_le).symm
  by_cases hzero : ‖P (U ψ)‖ = 0
  · rw [hzero]
    exact sin_nonneg_of_nonneg_of_le_pi (le_min (by positivity) (by linarith [arcsin_nonneg.mpr hδ0]))
      (le_trans (min_le_left _ _) (by linarith [pi_pos]))
  · have hpos : 0 < ‖P (U ψ)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    set w : E := ((‖P (U ψ)‖⁻¹ : ℝ) : ℂ) • (P (U ψ) : E)
    have hw_mem : w ∈ S := S.smul_mem _ (P (U ψ)).2
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos)),
          show ‖(P (U ψ) : E)‖ = ‖P (U ψ)‖ from rfl, inv_mul_cancel₀ (ne_of_gt hpos)]
    have h_inner_eq : (‖P (U ψ)‖ : ℂ) = ⟪w, U ψ⟫_ℂ := by
      have h1 : ⟪(P (U ψ) : E), U ψ⟫_ℂ = ((‖P (U ψ)‖ ^ 2 : ℝ) : ℂ) := by
        have hself := inner_orthogonalProjection_left_eq_right S (P (U ψ) : E) (U ψ)
        rw [orthogonalProjection_mem_subspace_eq_self (P (U ψ))] at hself
        rw [hself, inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      rw [show w = ((‖P (U ψ)‖⁻¹ : ℝ) : ℂ) • (P (U ψ) : E) from rfl, inner_smul_left]
      simp only [Complex.conj_ofReal, h1]
      have hne : (‖P (U ψ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
      push_cast
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have h_re_eq : ‖P (U ψ)‖ = (⟪U.symm w, ψ⟫_ℂ).re := by
      have h_adj : ⟪w, U ψ⟫_ℂ = ⟪U.symm w, ψ⟫_ℂ := by
        calc ⟪w, U ψ⟫_ℂ = ⟪U (U.symm w), U ψ⟫_ℂ := by rw [U.apply_symm_apply]
          _ = ⟪U.symm w, ψ⟫_ℂ := U.inner_map_map _ _
      have := congrArg Complex.re h_inner_eq
      simp only [Complex.ofReal_re, h_adj] at this
      exact this
    have hdecomp_ψ : ψ = (P ψ : E) + (Q ψ : E) :=
      (orthogonalProjection_add_orthogonalProjection_orthogonal S ψ).symm
    have hdecomp_Uw : U.symm w = (P (U.symm w) : E) + (Q (U.symm w) : E) :=
      (orthogonalProjection_add_orthogonalProjection_orthogonal S (U.symm w)).symm
    have horth1 : ⟪(P (U.symm w) : E), (Q ψ : E)⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (P (U.symm w)).2 (Q ψ).2
    have horth2 : ⟪(Q (U.symm w) : E), (P ψ : E)⟫_ℂ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (P ψ).2 (Q (U.symm w)).2
    have h_split : ⟪U.symm w, ψ⟫_ℂ =
        ⟪(Q (U.symm w) : E), (Q ψ : E)⟫_ℂ + ⟪(P (U.symm w) : E), (P ψ : E)⟫_ℂ := by
      conv_lhs => rw [hdecomp_Uw, hdecomp_ψ]
      rw [inner_add_left, inner_add_right, inner_add_right, horth1, horth2]
      ring
    have h_cs : (⟪U.symm w, ψ⟫_ℂ).re ≤ ‖Q ψ‖ * ‖Q (U.symm w)‖ + ‖P ψ‖ * ‖P (U.symm w)‖ := by
      rw [h_split, Complex.add_re]
      have hcs1 : (⟪(Q (U.symm w) : E), (Q ψ : E)⟫_ℂ).re ≤ ‖Q ψ‖ * ‖Q (U.symm w)‖ := by
        calc (⟪(Q (U.symm w) : E), (Q ψ : E)⟫_ℂ).re
            ≤ ‖⟪(Q (U.symm w) : E), (Q ψ : E)⟫_ℂ‖ := by
              simpa using RCLike.re_le_norm (⟪(Q (U.symm w) : E), (Q ψ : E)⟫_ℂ)
          _ ≤ ‖(Q (U.symm w) : E)‖ * ‖(Q ψ : E)‖ := norm_inner_le_norm _ _
          _ = ‖Q ψ‖ * ‖Q (U.symm w)‖ := mul_comm _ _
      have hcs2 : (⟪(P (U.symm w) : E), (P ψ : E)⟫_ℂ).re ≤ ‖P ψ‖ * ‖P (U.symm w)‖ := by
        calc (⟪(P (U.symm w) : E), (P ψ : E)⟫_ℂ).re
            ≤ ‖⟪(P (U.symm w) : E), (P ψ : E)⟫_ℂ‖ := by
              simpa using RCLike.re_le_norm (⟪(P (U.symm w) : E), (P ψ : E)⟫_ℂ)
          _ ≤ ‖(P (U.symm w) : E)‖ * ‖(P ψ : E)‖ := norm_inner_le_norm _ _
          _ = ‖P ψ‖ * ‖P (U.symm w)‖ := mul_comm _ _
      linarith
    have hPyth_w : ‖Q (U.symm w)‖ ^ 2 + ‖P (U.symm w)‖ ^ 2 = 1 := by
      have h1 := norm_sq_eq_add_norm_sq_projection (U.symm w) S
      rw [U.symm.norm_map, hw_norm, one_pow] at h1
      linarith
    have h_c_le : ‖Q (U.symm w)‖ ≤ δ := by
      simpa [hw_norm] using h_trans w hw_mem
    calc ‖P (U ψ)‖ = (⟪U.symm w, ψ⟫_ℂ).re := h_re_eq
      _ ≤ ‖Q ψ‖ * ‖Q (U.symm w)‖ + ‖P ψ‖ * ‖P (U.symm w)‖ := h_cs
      _ ≤ sin (min (π / 2) (θ + arcsin δ)) :=
        scalar_geodesic_step (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
          hPyth_ψ hPyth_w hθ0 hθpi hP_sin hδ0 hδ1 h_c_le

/-- Full Q-query geodesic induction (Theorem 6.2 & 6.3A):
    If `‖P ψ₀‖ = 0` and each query step increases `arcsin ‖P ψ_t‖` by at most `arcsin δ`,
    then after `Q` queries `‖P ψ_Q‖ ≤ sin (min (π / 2) (Q * arcsin δ))`! -/
theorem geodesic_q_query_induction {α : ℕ → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1)
    (h0 : α 0 = 0)
    (h_nonneg : ∀ t, 0 ≤ α t) (_h_le1 : ∀ t, α t ≤ 1)
    (h_step : ∀ t, α (t + 1) ≤ sin (min (π / 2) (arcsin (α t) + arcsin δ))) :
    ∀ Q : ℕ, α Q ≤ sin (min (π / 2) ((Q : ℝ) * arcsin δ)) := by
  have harc_nn : 0 ≤ arcsin δ := arcsin_nonneg.mpr hδ0
  intro Q
  induction Q with
  | zero =>
    rw [h0, Nat.cast_zero, zero_mul, min_eq_right (by positivity), sin_zero]
  | succ k ih =>
    have h_arc_ih : arcsin (α k) ≤ min (π / 2) ((k : ℝ) * arcsin δ) := by
      have hle : arcsin (α k) ≤ arcsin (sin (min (π / 2) ((k : ℝ) * arcsin δ))) :=
        Real.monotone_arcsin ih
      have harg_nn : 0 ≤ min (π / 2) ((k : ℝ) * arcsin δ) := le_min (by positivity) (by positivity)
      have harg_pi : min (π / 2) ((k : ℝ) * arcsin δ) ≤ π / 2 := min_le_left _ _
      rwa [arcsin_sin (by linarith [pi_pos]) harg_pi] at hle
    have hsum_le : min (π / 2) (arcsin (α k) + arcsin δ) ≤
        min (π / 2) (((k + 1 : ℕ) : ℝ) * arcsin δ) := by
      apply le_min (min_le_left _ _)
      calc min (π / 2) (arcsin (α k) + arcsin δ)
          ≤ arcsin (α k) + arcsin δ := min_le_right _ _
        _ ≤ (k : ℝ) * arcsin δ + arcsin δ := by linarith [le_trans h_arc_ih (min_le_right _ _)]
        _ = ((k + 1 : ℕ) : ℝ) * arcsin δ := by push_cast; ring
    have h_l_nn : 0 ≤ min (π / 2) (arcsin (α k) + arcsin δ) :=
      le_min (by positivity) (by linarith [arcsin_nonneg.mpr (h_nonneg k)])
    exact le_trans (h_step k)
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (min_le_left _ _) hsum_le)

/-! ### Part 2: Operational Multi-Hit Batch Converse & Coupled Two-Field Telescoping -/

/-- Abstract Operational Batch Converse (Theorem 6.3B):
    If `Φ 0 = 0` and every query increases `Φ` by at most `U`, then `Φ Q ≤ Q * U`! -/
theorem operational_batch_converse {Φ : ℕ → ℝ} {U : ℝ}
    (h0 : Φ 0 = 0) (h_step : ∀ t, Φ (t + 1) ≤ Φ t + U) :
    ∀ Q : ℕ, Φ Q ≤ (Q : ℝ) * U := by
  intro Q
  induction Q with
  | zero => simp [h0]
  | succ k ih =>
    push_cast
    linarith [h_step k]

/-- Coupled Two-Field Fixed-Time Potential Telescoping (Round 7 Theorem 7.1):
    For any sequence of Hermitian expectations `Φ_t`, if `Φ_t ≥ Φ_{t+1}` at every query step `t < T`
    and `Π₁ ≤ Φ_T` at termination, then `Π₁ ≤ Φ_0`! -/
theorem two_field_fixed_time_telescoping {Φ : ℕ → ℝ} {T : ℕ} {p_coll : ℝ}
    (h_step : ∀ t < T, Φ (t + 1) ≤ Φ t) (h_term : p_coll ≤ Φ T) :
    p_coll ≤ Φ 0 := by
  have h_mono : ∀ k ≤ T, Φ k ≤ Φ 0 := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ m ih =>
      exact le_trans (h_step m (Nat.lt_of_succ_le hk)) (ih (Nat.le_of_succ_le hk))
  exact le_trans h_term (h_mono T le_rfl)

/-- Coupled Two-Field Adaptive Las Vegas Potential Telescoping (Round 7 Theorem 7.2):
    At each step `t < T`, the unstopped state splits (via an algorithm-only stopping projection
    commuting with `Ψ_t`) into `stop_t` (inside `Π₁`, where `Ψ_t(stop_t) ≤ 0`) and `cont_t`
    (with probability mass `surv_t = ‖cont_t‖²` paying `+1` query, satisfying
    `Ψ_t(cont_t) ≤ surv_t + Ψ_{t+1}`). With terminal `Ψ_T ≤ 0`, the expected query count
    `∑_{t < T} surv_t` is unconditionally at least `Ψ_0`! -/
theorem two_field_las_vegas_telescoping {Ψ Ψ_stop Ψ_cont surv : ℕ → ℝ} {T : ℕ}
    (h_comm : ∀ t < T, Ψ t = Ψ_stop t + Ψ_cont t)
    (h_stop : ∀ t < T, Ψ_stop t ≤ 0)
    (h_step : ∀ t < T, Ψ_cont t ≤ surv t + Ψ (t + 1))
    (h_term : Ψ T ≤ 0) :
    Ψ 0 ≤ ∑ t ∈ Finset.range T, surv t := by
  have h_ind : ∀ k ≤ T, Ψ 0 ≤ (∑ t ∈ Finset.range k, surv t) + Ψ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m < T := Nat.lt_of_succ_le hk
      rw [Finset.sum_range_succ]
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := h_comm m hm
      have h3 := h_stop m hm
      have h4 := h_step m hm
      linarith
  linarith [h_ind T le_rfl, h_term]

/-- Exact Finite-Error / Compressed-to-Standard Adaptive Las Vegas Telescoping (Round 7 Theorem 7.2B):
    Accounts explicitly for any nonzero leakage `err_t` on step `t`'s stopped branch (from Zhandry's
    compressed-to-standard conversion error `O(1/√M)` and/or algorithm failure error `ε`):
    `∑_{t < T} surv_t ≥ Ψ_0 - ∑_{t < T} err_t`! -/
theorem two_field_las_vegas_telescoping_with_error {Ψ Ψ_stop Ψ_cont surv err : ℕ → ℝ} {T : ℕ}
    (h_comm : ∀ t < T, Ψ t = Ψ_stop t + Ψ_cont t)
    (h_stop : ∀ t < T, Ψ_stop t ≤ err t)
    (h_step : ∀ t < T, Ψ_cont t ≤ surv t + Ψ (t + 1))
    (h_term : Ψ T ≤ 0) :
    Ψ 0 - ∑ t ∈ Finset.range T, err t ≤ ∑ t ∈ Finset.range T, surv t := by
  have h_ind : ∀ k ≤ T,
      Ψ 0 ≤ (∑ t ∈ Finset.range k, surv t) + (∑ t ∈ Finset.range k, err t) + Ψ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m < T := Nat.lt_of_succ_le hk
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := h_comm m hm
      have h3 := h_stop m hm
      have h4 := h_step m hm
      linarith
  linarith [h_ind T le_rfl, h_term]

/-! ### Part 3: Explicit `Matrix (Fin 3) (Fin 3) ℝ` Zero-Leakage Reflection Theorem (Theorem 6.1) -/

/-- Exact 3×3 oracle reflection `O'` on `span{|G₀⟩, |B₀⟩, |B_⊥⟩}` with `s = 1/(M-1)` and `c = √(1 - s²)`. -/
def O3 (s c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     0, -s, c;
     0, c, s]

/-- Exact 3×3 zero-leakage Codex-A diffuser `D = R_X ⊗ |u_{Y'}⟩⟨u_{Y'}| + I_X ⊗ (I - |u_{Y'}⟩⟨u_{Y'}|)`
    on `span{|G₀⟩, |B₀⟩, |B_⊥⟩}` with marked density `p = K_m / N`. -/
noncomputable def D3 (p : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * p - 1, 2 * Real.sqrt (p * (1 - p)), 0;
     2 * Real.sqrt (p * (1 - p)), 1 - 2 * p, 0;
     0, 0, 1]

/-- Exact 3×3 matrix involution proofs: `O3 s c * O3 s c = 1` and `D3 p * D3 p = 1`! -/
theorem zero_leakage_3x3_involutions {s c p : ℝ}
    (hsc : s ^ 2 + c ^ 2 = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (O3 s c * O3 s c = 1) ∧ (D3 p * D3 p = 1) := by
  have hsq : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt (by nlinarith)
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [O3, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hsc]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [D3, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hsq]

/-- Exact 3×3 rank-1 reflection vectors `|w⟩` and `|B₋⟩` and their exact overlap `-√(p*(1+s)/2)`:
    proves `D3 p *ᵥ w = -w`, `O3 s c *ᵥ bm = -bm`, unit norms, and exact rotation angle! -/
theorem zero_leakage_3x3_reflection_angle {s c p : ℝ}
    (hs1 : -1 < s) (hs2 : s ≤ 1) (hc : c = Real.sqrt (1 - s ^ 2))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let w : Fin 3 → ℝ := ![Real.sqrt (1 - p), -Real.sqrt p, 0]
    let bm : Fin 3 → ℝ := ![0, Real.sqrt ((1 + s) / 2), -Real.sqrt ((1 - s) / 2)]
    (D3 p *ᵥ w = -w) ∧
    (O3 s c *ᵥ bm = -bm) ∧
    (dotProduct w w = 1) ∧
    (dotProduct bm bm = 1) ∧
    (dotProduct w bm = -Real.sqrt (p * ((1 + s) / 2))) := by
  dsimp only
  have h1ps : 0 ≤ 1 + s := by linarith
  have h1ms : 0 ≤ 1 - s := by linarith
  have h1mp : 0 ≤ 1 - p := by linarith
  have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
  have hs1mp : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt h1mp
  have hsp1mp : Real.sqrt (p * (1 - p)) = Real.sqrt p * Real.sqrt (1 - p) := Real.sqrt_mul hp0 _
  have hcb : c * Real.sqrt ((1 - s) / 2) = (1 - s) * Real.sqrt ((1 + s) / 2) := by
    rw [hc, ← Real.sqrt_mul (by nlinarith : 0 ≤ 1 - s ^ 2)]
    have heq : (1 - s ^ 2) * ((1 - s) / 2) = (1 - s) ^ 2 * ((1 + s) / 2) := by ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1ms]
  have hca : c * Real.sqrt ((1 + s) / 2) = (1 + s) * Real.sqrt ((1 - s) / 2) := by
    rw [hc, ← Real.sqrt_mul (by nlinarith : 0 ≤ 1 - s ^ 2)]
    have heq : (1 - s ^ 2) * ((1 + s) / 2) = (1 + s) ^ 2 * ((1 - s) / 2) := by ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1ps]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.neg_apply]
      change (2 * p - 1) * Real.sqrt (1 - p) + 2 * Real.sqrt (p * (1 - p)) * (-Real.sqrt p) + 0 * 0 =
        -Real.sqrt (1 - p)
      rw [hsp1mp]
      calc (2 * p - 1) * Real.sqrt (1 - p) + 2 * (Real.sqrt p * Real.sqrt (1 - p)) * -Real.sqrt p + 0 * 0
          = (2 * p - 1 - 2 * Real.sqrt p ^ 2) * Real.sqrt (1 - p) := by ring
        _ = (2 * p - 1 - 2 * p) * Real.sqrt (1 - p) := by rw [hsp]
        _ = -Real.sqrt (1 - p) := by ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.neg_apply]
      change 2 * Real.sqrt (p * (1 - p)) * Real.sqrt (1 - p) + (1 - 2 * p) * (-Real.sqrt p) + 0 * 0 =
        -(-Real.sqrt p)
      rw [hsp1mp]
      calc 2 * (Real.sqrt p * Real.sqrt (1 - p)) * Real.sqrt (1 - p) + (1 - 2 * p) * -Real.sqrt p + 0 * 0
          = (2 * Real.sqrt (1 - p) ^ 2 - (1 - 2 * p)) * Real.sqrt p := by ring
        _ = (2 * (1 - p) - (1 - 2 * p)) * Real.sqrt p := by rw [hs1mp]
        _ = -(-Real.sqrt p) := by ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.neg_apply]
      change 0 * Real.sqrt (1 - p) + 0 * (-Real.sqrt p) + 1 * 0 = -(0 : ℝ)
      ring
  · ext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.neg_apply]
      change 1 * 0 + 0 * Real.sqrt ((1 + s) / 2) + 0 * (-Real.sqrt ((1 - s) / 2)) = -(0 : ℝ)
      ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.neg_apply]
      change 0 * 0 + (-s) * Real.sqrt ((1 + s) / 2) + c * (-Real.sqrt ((1 - s) / 2)) =
        -Real.sqrt ((1 + s) / 2)
      linarith [hcb]
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.neg_apply]
      change 0 * 0 + c * Real.sqrt ((1 + s) / 2) + s * (-Real.sqrt ((1 - s) / 2)) =
        -(-Real.sqrt ((1 - s) / 2))
      linarith [hca]
  · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons]
    nlinarith [hsp, hs1mp]
  · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons]
    have h1 : Real.sqrt ((1 + s) / 2) ^ 2 = (1 + s) / 2 := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt ((1 - s) / 2) ^ 2 = (1 - s) / 2 := Real.sq_sqrt (by linarith)
    nlinarith [h1, h2]
  · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons]
    rw [Real.sqrt_mul hp0]
    ring

/-! ### Part 4: Exact 3×3 Schur Complement Equivalence for Round 7 Coupled Two-Field HJB (`ρ = 1`) -/

/-- Exact 3×3 Schur complement equivalence (`↔`!) for the Round 7 continuum two-field HJB matrix at `ρ = 1`:
    For `u_up > 0`, `u_down > 0`, `v_g`, `w`:
    the 3×3 quadratic form `x₀² u_up + x₁² u_down + x₂² v_g - 2 w x₀ x₂ + 2 w x₁ x₂` is nonnegative
    for all `(x₀, x₁, x₂) ∈ ℝ³` IF AND ONLY IF `w² * (1 / u_up + 1 / u_down) ≤ v_g`! -/
theorem two_field_rho1_schur_psd_iff {u_up u_down v_g w : ℝ}
    (hup : 0 < u_up) (hdown : 0 < u_down) :
    (∀ x0 x1 x2 : ℝ,
      0 ≤ u_up * x0 ^ 2 + u_down * x1 ^ 2 + v_g * x2 ^ 2 - 2 * w * x0 * x2 + 2 * w * x1 * x2) ↔
    w ^ 2 * (1 / u_up + 1 / u_down) ≤ v_g := by
  constructor
  · intro hpsd
    have hspec := hpsd (w / u_up) (-(w / u_down)) 1
    have hid :
        u_up * (w / u_up) ^ 2 + u_down * (-(w / u_down)) ^ 2 + v_g * 1 ^ 2 -
        2 * w * (w / u_up) * 1 + 2 * w * (-(w / u_down)) * 1 =
        v_g - w ^ 2 * (1 / u_up + 1 / u_down) := by
      field_simp [ne_of_gt hup, ne_of_gt hdown]
      ring
    linarith
  · intro hschur x0 x1 x2
    have h1 : 0 ≤ u_up * (x0 - w / u_up * x2) ^ 2 := mul_nonneg (le_of_lt hup) (sq_nonneg _)
    have h2 : 0 ≤ u_down * (x1 + w / u_down * x2) ^ 2 := mul_nonneg (le_of_lt hdown) (sq_nonneg _)
    have h3 : 0 ≤ (v_g - w ^ 2 * (1 / u_up + 1 / u_down)) * x2 ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hschur) (sq_nonneg _)
    have hid :
        u_up * x0 ^ 2 + u_down * x1 ^ 2 + v_g * x2 ^ 2 - 2 * w * x0 * x2 + 2 * w * x1 * x2 =
        u_up * (x0 - w / u_up * x2) ^ 2 + u_down * (x1 + w / u_down * x2) ^ 2 +
        (v_g - w ^ 2 * (1 / u_up + 1 / u_down)) * x2 ^ 2 := by
      field_simp [ne_of_gt hup, ne_of_gt hdown]
      ring
    linarith

/-- Backward-compatible sufficient direction of `two_field_rho1_schur_psd_iff`. -/
theorem two_field_rho1_schur_psd {u_up u_down v_g w : ℝ}
    (hup : 0 < u_up) (hdown : 0 < u_down)
    (hschur : w ^ 2 * (1 / u_up + 1 / u_down) ≤ v_g) :
    ∀ x0 x1 x2 : ℝ,
      0 ≤ u_up * x0 ^ 2 + u_down * x1 ^ 2 + v_g * x2 ^ 2 - 2 * w * x0 * x2 + 2 * w * x1 * x2 :=
  (two_field_rho1_schur_psd_iff hup hdown).mpr hschur

/-- Exact Off-Diagonal Monotonicity for One-Sided Cone Mollification (Round 7 Lemma 7.3):
    If the 3×3 coupled two-field HJB matrix at off-diagonal coupling `w0 > 0` satisfies a strict spectral
    margin `δ` (`M3(w0) ⪰ δ I`), then for EVERY `w` with `|w| ≤ w0` (as arises when shifting
    `x ↦ x' = x + (α - β)/2 ≥ x` inside the one-sided mollifier cone `0 < β < α < ε`), the matrix
    `M3(w)` preserves the EXACT SAME spectral margin `δ` with ZERO loss!
    Proof: `M3(w) = ((1 + w/w0)/2) · M3(w0) + ((1 - w/w0)/2) · S M3(w0) S` where `S = diag(1, 1, -1)`. -/
theorem two_field_mollification_offdiag_monotone {a0 a1 a2 δ w0 w : ℝ}
    (hw0 : 0 < w0) (hw : |w| ≤ w0)
    (hM0 : ∀ y0 y1 y2 : ℝ,
      δ * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
        a0 * y0 ^ 2 + a1 * y1 ^ 2 + a2 * y2 ^ 2 - 2 * w0 * y0 * y2 + 2 * w0 * y1 * y2) :
    ∀ x0 x1 x2 : ℝ,
      δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) ≤
        a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 - 2 * w * x0 * x2 + 2 * w * x1 * x2 := by
  intro x0 x1 x2
  have hbounds := abs_le.mp hw
  have hlam1 : 0 ≤ (1 + w / w0) / 2 := by
    have : -1 ≤ w / w0 := by
      rw [le_div_iff₀ hw0]; linarith [hbounds.1]
    linarith
  have hlam2 : 0 ≤ (1 - w / w0) / 2 := by
    have : w / w0 ≤ 1 := by
      rw [div_le_iff₀ hw0]; linarith [hbounds.2]
    linarith
  have hpos := hM0 x0 x1 x2
  have hneg := hM0 x0 x1 (-x2)
  have h1 := mul_le_mul_of_nonneg_left hpos hlam1
  have h2 := mul_le_mul_of_nonneg_left hneg hlam2
  have hsum :
      ((1 + w / w0) / 2) * (δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2)) +
      ((1 - w / w0) / 2) * (δ * (x0 ^ 2 + x1 ^ 2 + (-x2) ^ 2)) =
      δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := by ring
  have hrhs :
      ((1 + w / w0) / 2) * (a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 - 2 * w0 * x0 * x2 + 2 * w0 * x1 * x2) +
      ((1 - w / w0) / 2) * (a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * (-x2) ^ 2 - 2 * w0 * x0 * (-x2) + 2 * w0 * x1 * (-x2)) =
      a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 - 2 * w * x0 * x2 + 2 * w * x1 * x2 := by
    field_simp [ne_of_gt hw0]
    ring
  linarith

end QROMExactConstants.OperatorGeodesicAndTwoField
