/-
HypothesisFreeLasVegasBound.lean
Round 12 Pillar 3 — Module 14B (End-to-End Hypothesis-Free Standard-Model Adaptive Las Vegas Bound)

Proves the hypothesis-free standard-model Adaptive Las Vegas collision-finding lower bound in
pure standard axioms (`[propext, Classical.choice, Quot.sound]`, zero `Lean.ofReduceBool`, zero `sorry`):

  For every bit length `n ≥ 113` (including `n = 256`-bit output QROM), every finite ancilla `A`,
  every finite domain `X`, every initial algorithm unitary `U_init`, every sequence of algorithm
  unitaries `U t`, every sequence of mid-circuit stopping predicates `stop t : A → Prop`, every
  normalized initial state `v₀`, and every output map `out : A → X × X`:
    letting `T_max := Nat.floor ((3197 / 1000 : ℝ) * (2 ^ n : ℝ) ^ (1 / 3))`,
    `ψ := execStdAdaptiveBitstringXorQROM n U stop (applyAlgUnitary U_init (uniformInitState v₀))`,
    and `P_coll := ∑ t ∈ Finset.range T_max, stdCollisionFindProb out (stopProj (stop t) (ψ t))`:
      `(1500 / 1000 - (1506 / 1000) * (1 - P_coll)) * (2 ^ n : ℝ) ^ (1 / 3) ≤`
      `  ∑ t ∈ Finset.range T_max, ∑ s, ‖contProj (stop t) (ψ t) s‖ ^ 2`.

  In particular, any adaptive algorithm achieving collision-finding probability `P_coll ≥ 1 - ε`
  within `T_max` queries (non-vacuous for e.g. `ε = 1 / 1000`) satisfies
    `E[min(τ, T_max)] ≥ (1.500 - 1.506 * ε) * 2^{n/3}`.
-/
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import QROMExactConstants.LVMonotonicityAndSeams
import QROMExactConstants.P1MonotonicityAndSeams
import QROMExactConstants.StandardOracleCollisionFinding

namespace QROMExactConstants.HypothesisFreeLasVegasBound

open Matrix BigOperators Real Complex
  QROMExactConstants.P1WitnessData
  QROMExactConstants.VerifiedP1Certificates
  QROMExactConstants.ContinuousDomainP1Cert
  QROMExactConstants.P1MonotonicityAndSeams
  QROMExactConstants.LVMonotonicityAndSeams
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.ConcreteMultiSlotQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.ExactPhysical4x4Block
  QROMExactConstants.HypothesisFreeCollisionBound
  QROMExactConstants.StandardOracleCollisionFinding

/-! ### Part 1: Direct Bridge from Certified 3x3 LV PDE Form to Full `M`-Dimensional Physical Inequality -/

section LVPhysicalBridge

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

private lemma cs_weighted_bound_lv {cp cm R α β zp zm : ℝ} (hR : 0 ≤ R)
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

private lemma amgm_4d_abs_lv {x0 x1 zp zm : ℝ} :
    (|x0| + |x1|) * Real.sqrt (zp ^ 2 + zm ^ 2) ≤ x0 ^ 2 + x1 ^ 2 + zp ^ 2 + zm ^ 2 := by
  set zn := Real.sqrt (zp ^ 2 + zm ^ 2)
  have hzn_sq : zn ^ 2 = zp ^ 2 + zm ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : (|x0| + |x1|) ^ 2 ≤ 2 * (x0 ^ 2 + x1 ^ 2) := by
    rw [← _root_.sq_abs x0, ← _root_.sq_abs x1]; nlinarith [sq_nonneg (|x0| - |x1|)]
  nlinarith [sq_nonneg ((|x0| + |x1|) - zn), hzn_sq]

private lemma quad4_nonneg_of_3x3_psd_lv
    {M r_p r_m r B F G B' F' G' a0 a1 a2 w_pt δ η Γ_ref x0 x1 zp zm : ℝ}
    (hM_pos : 0 < M) (hrp_nn : 0 ≤ r_p) (hrm_nn : 0 ≤ r_m)
    (hr_eq : r_p + r_m = r) (hr_lt : 2 * r < M)
    (hη : 0 < η) (hδ : 0 < δ)
    (hM3 : ∀ y0 y1 y2 : ℝ,
      δ * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
        a0 * y0 ^ 2 + a1 * y1 ^ 2 + a2 * y2 ^ 2 - 2 * w_pt * y0 * y2 + 2 * w_pt * y1 * y2)
    (hw_ge : Real.sqrt (r / M) * |Γ_ref| ≤ Real.sqrt 2 * η * w_pt)
    (h00 : 2 * η * a0 - (δ * η / 2) ≤ η + (F' - B) - (r / M) * (F' - G'))
    (h11 : 2 * η * a1 - (δ * η / 2) ≤ η + (B' - F) + (r / M) * (F - G))
    (h22 : η * a2 - (δ * η / 2) ≤ η + (G' - G) - (2 * r / M) * |(G' - G) - (F' - F)|)
    (hgap : Real.sqrt (r / M) * max |(F' - G') - Γ_ref| |(F - G) - Γ_ref| ≤ δ * η / 4) :
    0 ≤
      (η + (F' - B) + ((r_p + r_m) / M) * (G' - F')) * x0 ^ 2 +
      (η + (B' - F) - ((r_p + r_m) / M) * (G - F)) * x1 ^ 2 +
      (η + (G' - G) + (2 * r_p / M) * ((G - G') - (F - F'))) * zp ^ 2 +
      (η + (G' - G) + (2 * r_m / M) * ((G - G') - (F - F'))) * zm ^ 2 +
      2 * (G' - F') * Real.sqrt ((r_p / M) * (1 - 2 * r_p / M)) * x0 * zp -
      2 * (G - F) * Real.sqrt ((r_p / M) * (1 - 2 * r_p / M)) * x1 * zp +
      2 * (G' - F') * Real.sqrt ((r_m / M) * (1 - 2 * r_m / M)) * x0 * zm +
      2 * (G - F) * Real.sqrt ((r_m / M) * (1 - 2 * r_m / M)) * x1 * zm := by
  have hrp_le : r_p ≤ r := by linarith
  have hrm_le : r_m ≤ r := by linarith
  have hr_nn : 0 ≤ r := by linarith
  set cp := Real.sqrt ((r_p / M) * (1 - 2 * r_p / M))
  set cm := Real.sqrt ((r_m / M) * (1 - 2 * r_m / M))
  have h1mpp_nn : 0 ≤ 1 - 2 * r_p / M := by rw [sub_nonneg, div_le_one hM_pos]; linarith
  have h1mpm_nn : 0 ≤ 1 - 2 * r_m / M := by rw [sub_nonneg, div_le_one hM_pos]; linarith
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
    fun α β => cs_weighted_bound_lv (by positivity) hc_sq_sum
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
      2 * (cp * (((F' - G') - Γ_ref) * x0 - ((F - G) - Γ_ref) * x1) * zp +
           cm * (((F' - G') - Γ_ref) * x0 + ((F - G) - Γ_ref) * x1) * zm) ≤
      (δ * η / 2) * (x0 ^ 2 + x1 ^ 2 + zp ^ 2 + zm ^ 2) := by
    set d1 := (F' - G') - Γ_ref
    set d2 := (F - G) - Γ_ref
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
      mul_le_mul_of_nonneg_left amgm_4d_abs_lv (by positivity)
    clear_value cp cm znorm d1 d2 D; linarith
  have h22_p : η * a2 - (δ * η / 2) ≤ η + (G' - G) + (2 * r_p / M) * ((G - G') - (F - F')) := by
    have hneg : -(2 * r / M) * |(G' - G) - (F' - F)| ≤ (2 * r_p / M) * ((G - G') - (F - F')) := by
      have h1 : -|(G' - G) - (F' - F)| ≤ (G - G') - (F - F') := by
        have := le_abs_self ((G' - G) - (F' - F))
        linarith
      have h2 : (2 * r_p / M) * (-|(G' - G) - (F' - F)|) ≤ (2 * r_p / M) * ((G - G') - (F - F')) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (2 * r_p / M) * |(G' - G) - (F' - F)| ≤ (2 * r / M) * |(G' - G) - (F' - F)| :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrp_le (by norm_num)) (le_of_lt hM_pos)) (abs_nonneg _)
      linarith
    linarith
  have h22_m : η * a2 - (δ * η / 2) ≤ η + (G' - G) + (2 * r_m / M) * ((G - G') - (F - F')) := by
    have hneg : -(2 * r / M) * |(G' - G) - (F' - F)| ≤ (2 * r_m / M) * ((G - G') - (F - F')) := by
      have h1 : -|(G' - G) - (F' - F)| ≤ (G - G') - (F - F') := by
        have := le_abs_self ((G' - G) - (F' - F))
        linarith
      have h2 : (2 * r_m / M) * (-|(G' - G) - (F' - F)|) ≤ (2 * r_m / M) * ((G - G') - (F - F')) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (2 * r_m / M) * |(G' - G) - (F' - F)| ≤ (2 * r / M) * |(G' - G) - (F' - F)| :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrm_le (by norm_num)) (le_of_lt hM_pos)) (abs_nonneg _)
      linarith
    linarith
  rw [hr_eq]
  have hcp_split :
      2 * (G' - F') * cp * x0 * zp - 2 * (G - F) * cp * x1 * zp +
      2 * (G' - F') * cm * x0 * zm + 2 * (G - F) * cm * x1 * zm =
      -(2 * Γ_ref * (cp * (x0 - x1) * zp + cm * (x0 + x1) * zm)) -
      (2 * (cp * (((F' - G') - Γ_ref) * x0 - ((F - G) - Γ_ref) * x1) * zp +
            cm * (((F' - G') - Γ_ref) * x0 + ((F - G) - Γ_ref) * x1) * zm)) := by ring
  have h00' : 2 * η * a0 - (δ * η / 2) ≤ η + (F' - B) + (r / M) * (G' - F') := by linarith
  have h11' : 2 * η * a1 - (δ * η / 2) ≤ η + (B' - F) - (r / M) * (G - F) := by linarith
  have h00_x := mul_le_mul_of_nonneg_right h00' (sq_nonneg x0)
  have h11_x := mul_le_mul_of_nonneg_right h11' (sq_nonneg x1)
  have h22p_x := mul_le_mul_of_nonneg_right h22_p (sq_nonneg zp)
  have h22m_x := mul_le_mul_of_nonneg_right h22_m (sq_nonneg zm)
  have hδ_x01 : 0 ≤ δ * η * (x0 ^ 2 + x1 ^ 2) := by positivity
  clear_value cp cm znorm
  linarith

private lemma scale_4x4_lv_eq {η M rp rm B F G B' F' G' x0 x1 zp zm cp cm pA pQ : ℝ}
    (hη_ne : η ≠ 0) (hM_ne : M ≠ 0) :
    η * ((1 + (F' / η - B / η) + ((rp + rm) / M) * (G' / η - F' / η)) * x0 ^ 2 +
         (1 + (B' / η - F / η) - ((rp + rm) / M) * (G / η - F / η)) * x1 ^ 2 +
         (1 + (G' / η - G / η) + (2 * rp / M) * ((G / η - G' / η) - (F / η - F' / η))) * zp ^ 2 +
         (1 + (G' / η - G / η) + (2 * rm / M) * ((G / η - G' / η) - (F / η - F' / η))) * zm ^ 2 +
         2 * (G' / η - F' / η) * cp * x0 * zp -
         2 * (G / η - F / η) * cp * x1 * zp +
         2 * (G' / η - F' / η) * cm * x0 * zm +
         2 * (G / η - F / η) * cm * x1 * zm +
         (1 + G' / η - G / η) * pA +
         (1 + F' / η - F / η) * pQ) =
    ((η + (F' - B) + ((rp + rm) / M) * (G' - F')) * x0 ^ 2 +
     (η + (B' - F) - ((rp + rm) / M) * (G - F)) * x1 ^ 2 +
     (η + (G' - G) + (2 * rp / M) * ((G - G') - (F - F'))) * zp ^ 2 +
     (η + (G' - G) + (2 * rm / M) * ((G - G') - (F - F'))) * zm ^ 2 +
     2 * (G' - F') * cp * x0 * zp -
     2 * (G - F) * cp * x1 * zp +
     2 * (G' - F') * cm * x0 * zm +
     2 * (G - F) * cm * x1 * zm) +
    (η + (G' - G)) * pA +
    (η + (F' - F)) * pQ := by
  field_simp [hη_ne, hM_ne]; ring

/-- Bridge from certified 3x3 LV PDE form to the full `M`-dimensional physical Las Vegas single-slot inequality
    for scaled potentials `b = B/η, f = F/η, g = G/η, b' = B'/η, f' = F'/η, g' = G'/η`. -/
theorem physical_one_query_lv_of_3x3_psd [Nonempty Y]
    (A : Finset Y) (χ_c : Y → ℝ)
    (hχ : ∀ y, χ_c y ^ 2 = 1) (hbal : ∑ y : Y, χ_c y = 0)
    (hr : 2 * A.card < Fintype.card Y)
    {B F G B' F' G' a0 a1 a2 w_pt δ η Γ_ref : ℝ}
    (hη : 0 < η) (hδ : 0 < δ)
    (hGG' : 0 ≤ η + (G' - G)) (hFF' : 0 ≤ η + (F' - F))
    (hM3 : ∀ y0 y1 y2 : ℝ,
      δ * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
        a0 * y0 ^ 2 + a1 * y1 ^ 2 + a2 * y2 ^ 2 - 2 * w_pt * y0 * y2 + 2 * w_pt * y1 * y2)
    (hw_ge : Real.sqrt ((A.card : ℝ) / (Fintype.card Y : ℝ)) * |Γ_ref| ≤ Real.sqrt 2 * η * w_pt)
    (h00 : 2 * η * a0 - (δ * η / 2) ≤ η + (F' - B) - ((A.card : ℝ) / (Fintype.card Y : ℝ)) * (F' - G'))
    (h11 : 2 * η * a1 - (δ * η / 2) ≤ η + (B' - F) + ((A.card : ℝ) / (Fintype.card Y : ℝ)) * (F - G))
    (h22 : η * a2 - (δ * η / 2) ≤ η + (G' - G) - (2 * (A.card : ℝ) / (Fintype.card Y : ℝ)) * |(G' - G) - (F' - F)|)
    (hgap : Real.sqrt ((A.card : ℝ) / (Fintype.card Y : ℝ)) * max |(F' - G') - Γ_ref| |(F - G) - Γ_ref| ≤ δ * η / 4)
    (u : Y → ℝ) :
    let d : Y → ℝ := fun y => if y ∈ A then G / η else F / η
    let d' : Y → ℝ := fun y => if y ∈ A then G' / η else F' / η
    singleSlotPotReal d (B / η) u ≤ (∑ y : Y, u y ^ 2) + singleSlotPotReal d' (B' / η) (fun y => χ_c y * u y) := by
  classical
  dsimp only
  rcases singleSlotPotReal_exact_4x4_lv A χ_c hχ hbal hr (B / η) (F / η) (G / η) (B' / η) (F' / η) (G' / η) u
    with ⟨x0, x1, zp, zm, h4⟩
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hη, h4]
  have hr_eq : ((A.filter (fun y => χ_c y = 1)).card : ℝ) + ((A.filter (fun y => χ_c y ≠ 1)).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast (Finset.filter_card_add_filter_neg_card_eq_card (s := A) (fun y => χ_c y = 1))
  have hmain := quad4_nonneg_of_3x3_psd_lv
    (M := (Fintype.card Y : ℝ))
    (r_p := ((A.filter (fun y => χ_c y = 1)).card : ℝ))
    (r_m := ((A.filter (fun y => χ_c y ≠ 1)).card : ℝ))
    (r := (A.card : ℝ))
    (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hr_eq (by exact_mod_cast hr) hη hδ hM3 hw_ge h00 h11 h22 hgap (x0 := x0) (x1 := x1) (zp := zp) (zm := zm)
  have hperpA : 0 ≤ (η + (G' - G)) * ∑ y ∈ A, perpProj4D A χ_c u y ^ 2 :=
    mul_nonneg hGG' (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hperpQ : 0 ≤ (η + (F' - F)) * ∑ y ∈ Aᶜ, perpProj4D A χ_c u y ^ 2 :=
    mul_nonneg hFF' (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [scale_4x4_lv_eq (ne_of_gt hη) (ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos))]
  linarith

end LVPhysicalBridge

/-! ### Part 2: Support-Aware Adaptive Las Vegas Induction (`|D| ≤ t`) -/

section AdaptiveSupport

variable {A X Y : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y]

omit [Fintype A] [DecidableEq A] [Nonempty Y] in
lemma allSlotsComp_contProj (stop : A → Prop) [DecidablePred stop]
    (ψ : GlobalState A X Y) (a : A) (x : X) (c : Y) (D : X → Option Y) :
    allSlotsComp (fun H => contProj stop ψ ⟨a, x, c, H⟩) D =
      if stop a then 0 else allSlotsComp (fun H => ψ ⟨a, x, c, H⟩) D := by
  unfold contProj allSlotsComp
  by_cases ha : stop a
  · simp [ha]
  · simp [ha]

omit [DecidableEq A] in
/-- Deterministic database-size support invariant for `execAdaptiveQROM`:
    at step `t`, every compressed database `D` with `t < dbSize D` has zero amplitude. -/
theorem execAdaptiveQROM_support_card_le
    (χ : Y → Y → ℝ)
    (U_init : Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ)
    (U : Nat → Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ)
    (stop : Nat → A → Prop) [∀ t, DecidablePred (stop t)]
    (v₀ : AlgIdx A X Y → ℂ) :
    ∀ (t : Nat) (a : A) (x : X) (c : Y) (D : X → Option Y),
      t < dbSize D →
      allSlotsComp (fun H => execAdaptiveQROM χ U stop (applyAlgUnitary U_init (uniformInitState v₀)) t ⟨a, x, c, H⟩) D = 0 := by
  intro t
  induction t with
  | zero =>
    intro a x c D hD
    simp only [execAdaptiveQROM]
    rw [allSlotsComp_applyAlgUnitary U_init (uniformInitState v₀) (a, x, c) D]
    apply Finset.sum_eq_zero; intro p _
    rw [allSlotsComp_uniformInitState]
    have hne : D ≠ fun _ => none := by
      intro h; subst h; simp [dbSize] at hD
    rw [if_neg hne, mul_zero]
  | succ t ih =>
    intro a x c D hD
    simp only [execAdaptiveQROM]
    rw [allSlotsComp_applyAlgUnitary (U t)
        (xorQuery χ (contProj (stop t) (execAdaptiveQROM χ U stop (applyAlgUnitary U_init (uniformInitState v₀)) t)))
        (a, x, c) D]
    apply Finset.sum_eq_zero; intro p _
    rcases p with ⟨a', x', c'⟩
    let d' : CompCtx X Y x' := fun k => D k.1
    have hD_eq : D = patchOpt x' (D x') d' := by
      funext k; by_cases hk : k = x' <;> simp [patchOpt, d', hk]
    have hctx_gt : t < ctxSize d' := by
      have hle := dbSize_patchOpt_le x' (D x') d'
      rw [← hD_eq] at hle; omega
    have hzero_slice : decompSlice x' d'
        (fun H => contProj (stop t)
          (execAdaptiveQROM χ U stop (applyAlgUnitary U_init (uniformInitState v₀)) t) ⟨a', x', c', H⟩) = 0 := by
      apply decompSlice_eq_zero_of_allSlotsComp_zero
      intro i
      rw [allSlotsComp_contProj]
      split_ifs
      · rfl
      · apply ih a' x' c' (patchOpt x' i d')
        cases i with
        | none => rw [dbSize_patchOpt_none]; exact hctx_gt
        | some y => rw [dbSize_patchOpt_some]; omega
    have hslot_zero :
        allSlotsComp (fun H => xorQuery χ (contProj (stop t)
          (execAdaptiveQROM χ U stop (applyAlgUnitary U_init (uniformInitState v₀)) t)) ⟨a', x', c', H⟩) D = 0 := by
      rw [hD_eq, allSlotsComp_factor_slot]
      have hq : (fun H => xorQuery χ (contProj (stop t)
            (execAdaptiveQROM χ U stop (applyAlgUnitary U_init (uniformInitState v₀)) t)) ⟨a', x', c', H⟩) =
          dbSlotPhase χ x' c' (fun H => contProj (stop t)
            (execAdaptiveQROM χ U stop (applyAlgUnitary U_init (uniformInitState v₀)) t) ⟨a', x', c', H⟩) := rfl
      rw [hq, decompSlice_comm_dbSlotPhase, hzero_slice]
      simp [slotPhase]
    rw [hslot_zero, mul_zero]

/-- Support-aware end-to-end Adaptive Las Vegas telescoping bound:
    `h_step` is only required on physically reachable contexts `ctxSize d ≤ t`. -/
theorem end_to_end_las_vegas_T_query_bound_supported
    (χ : Y → Y → ℝ)
    (U_init : Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (stop : Nat → A → Prop) [∀ t, DecidablePred (stop t)]
    (v₀ : AlgIdx A X Y → ℂ) (hv₀ : ∑ p : AlgIdx A X Y, ‖v₀ p‖ ^ 2 = 1)
    (W : Nat → (X → Option Y) → ℝ)
    (T_max : Nat)
    (h_step : ∀ t < T_max, ∀ x : X, ∀ c : Y, ∀ d : CompCtx X Y x, ctxSize d ≤ t → ∀ u : Y → ℝ,
      singleSlotPotReal (fun y => W t (patchOpt x (some y) d)) (W t (patchOpt x none d)) u ≤
      (∑ y : Y, u y ^ 2) +
      singleSlotPotReal (fun y => W (t + 1) (patchOpt x (some y) d)) (W (t + 1) (patchOpt x none d))
        (fun y => χ c y * u y)) :
    let ψ := execAdaptiveQROM χ U stop (applyAlgUnitary U_init (uniformInitState v₀))
    W 0 (fun _ => none) ≤
      (∑ t ∈ Finset.range T_max, ∑ s : A × X × Y × (X → Y), ‖contProj (stop t) (ψ t) s‖ ^ 2) +
      (∑ t ∈ Finset.range T_max, globalExp (globalCompPot (W t)) (stopProj (stop t) (ψ t))) +
      globalExp (globalCompPot (W T_max)) (ψ T_max) := by
  dsimp only
  set ψ := execAdaptiveQROM χ U stop (applyAlgUnitary U_init (uniformInitState v₀))
  have hsingle_zero : ∀ (d_fn : Y → ℝ) (b_v : ℝ), singleSlotPot d_fn b_v (0 : Y → ℂ) = 0 := by
    intro d_fn b_v; unfold singleSlotPot; simp
  have hind : ∀ k ≤ T_max,
      W 0 (fun _ => none) ≤
        (∑ t ∈ Finset.range k, ∑ s : A × X × Y × (X → Y), ‖contProj (stop t) (ψ t) s‖ ^ 2) +
        (∑ t ∈ Finset.range k, globalExp (globalCompPot (W t)) (stopProj (stop t) (ψ t))) +
        globalExp (globalCompPot (W k)) (ψ k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, ψ, execAdaptiveQROM]
      rw [globalExp_algUnitary_inv U_init hU_init (W 0), globalCompPot_uniform_init (W 0) v₀ hv₀]
    | succ t ih =>
      intro ht
      have hih := ih (by omega)
      have hsplit := commuting_stopping_split (stop t) (globalCompPot (W t)) (globalCompPot_zero (W t)) (ψ t)
      have hstep_glob :
          globalExp (globalCompPot (W t)) (contProj (stop t) (ψ t)) ≤
          (∑ s : A × X × Y × (X → Y), ‖contProj (stop t) (ψ t) s‖ ^ 2) +
          globalExp (globalCompPot (W (t + 1))) (xorQuery χ (contProj (stop t) (ψ t))) := by
        have hnorm_sum :
            ∑ s : A × X × Y × (X → Y), ‖contProj (stop t) (ψ t) s‖ ^ 2 =
            ∑ a : A, ∑ x : X, ∑ c : Y, ∑ d : CompCtx X Y x,
              ∑ y : Y, ‖decompSlice x d (fun H => contProj (stop t) (ψ t) ⟨a, x, c, H⟩) y‖ ^ 2 := by
          rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro a _
          rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro x _
          rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro c _
          exact (decompSlice_unitary x (fun H => contProj (stop t) (ψ t) ⟨a, x, c, H⟩)).symm
        unfold globalExp
        rw [hnorm_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro a _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro x _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro c _
        have hq : (fun H => xorQuery χ (contProj (stop t) (ψ t)) ⟨a, x, c, H⟩) =
            dbSlotPhase χ x c (fun H => contProj (stop t) (ψ t) ⟨a, x, c, H⟩) := rfl
        rw [hq, globalCompPot_eq_sum_singleSlotPot (W t) x,
          globalCompPot_eq_sum_singleSlotPot (W (t + 1)) x, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro d _
        rw [decompSlice_comm_dbSlotPhase]
        by_cases hctx : ctxSize d ≤ t
        · exact singleSlotPot_lv_complex_of_real χ c _ _ _ _ (h_step t (by omega) x c d hctx) _
        · have hzero_sl : decompSlice x d (fun H => contProj (stop t) (ψ t) ⟨a, x, c, H⟩) = 0 := by
            apply decompSlice_eq_zero_of_allSlotsComp_zero
            intro i
            rw [allSlotsComp_contProj]
            split_ifs
            · rfl
            · apply execAdaptiveQROM_support_card_le χ U_init U stop v₀ t a x c (patchOpt x i d)
              cases i with
              | none => rw [dbSize_patchOpt_none]; omega
              | some y => rw [dbSize_patchOpt_some]; omega
          have hsp0 : slotPhase χ c (0 : Y → ℂ) = 0 := by funext y; simp [slotPhase]
          rw [hzero_sl, hsp0, hsingle_zero, hsingle_zero]
          simp
      have hUeq : globalExp (globalCompPot (W (t + 1))) (ψ (t + 1)) =
          globalExp (globalCompPot (W (t + 1))) (xorQuery χ (contProj (stop t) (ψ t))) := by
        change globalExp (globalCompPot (W (t + 1)))
            (applyAlgUnitary (U t) (xorQuery χ (contProj (stop t) (ψ t)))) = _
        exact globalExp_algUnitary_inv (U t) (hU t) (W (t + 1)) _
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  exact hind T_max (le_refl T_max)

end AdaptiveSupport

/-! ### Part 3: Discrete-Box Averaged Las Vegas Potential & Perturbation Budgets -/

/-- Discrete-box averaged non-collision LV potential `F_disc_LV(t, r)`. -/
noncomputable def FDiscLV (η : ℝ) (K t r : Nat) : ℝ :=
  (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K, FLVP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1)

/-- Discrete-box averaged post-collision LV potential `G_disc_LV(t, r)`. -/
noncomputable def GDiscLV (η : ℝ) (K t r : Nat) : ℝ :=
  (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K, GLVP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1)

/-- Concrete time-indexed scaled Las Vegas database potential `W_disc_LV(t, D)`. -/
noncomputable def WDiscLV {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (η : ℝ) (K t : Nat) (D : X → Option Y) : ℝ :=
  letI : Decidable (has2Coll D) := Classical.dec _
  if has2Coll D then
    if dbSize D ≤ t + 1 then GDiscLV η K t (dbSize D) / η else 0
  else
    if dbSize D ≤ t + 1 then FDiscLV η K t (dbSize D) / η else 0

private lemma coord_inTriLV {η : ℝ} {K T_max t r i j : Nat} (hη : 0 < η)
    (hK : 10 ≤ K) (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 1200)
    (hTη : (T_max : ℝ) * η ≤ (3197 : ℝ) / 1000) (ht : t ≤ T_max) (hr : r ≤ t + 1)
    (hi : i < K) (hj : j < K) :
    inTriLV (wCoord η K t r i) (zCoord η K t r j) := by
  unfold inTriLV wCoord zCoord
  have hKr : (10 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have htr : (t : ℝ) ≤ (T_max : ℝ) := by exact_mod_cast ht
  have hrr : (r : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hr
  have hir : (i : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hi
  have hjr : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hj
  have hKη' : ((K : ℝ) + 4) * η ≤ (1 : ℝ) / 1200 := by push_cast at hKη; exact hKη
  refine ⟨?_, ?_, ?_⟩
  · apply mul_nonneg _ (le_of_lt hη); linarith
  · apply mul_le_mul_of_nonneg_right _ (le_of_lt hη); push_cast; linarith
  · have hsum_le : ((t + r + 2 * K + 2 + i : Nat) : ℝ) + ((t : ℝ) - (r : ℝ) + (K : ℝ) + (j : ℝ)) ≤
        2 * (T_max : ℝ) + 5 * (K : ℝ) := by push_cast; linarith
    have hmul : (((t + r + 2 * K + 2 + i : Nat) : ℝ) + ((t : ℝ) - (r : ℝ) + (K : ℝ) + (j : ℝ))) * η ≤
        (2 * (T_max : ℝ) + 5 * (K : ℝ)) * η := mul_le_mul_of_nonneg_right hsum_le (le_of_lt hη)
    push_cast at hmul ⊢
    norm_num [TLV]
    nlinarith only [hmul, hTη, hKη', hη]

private lemma FDiscLV_GDiscLV_bounds {η : ℝ} {K T_max t r : Nat} (hη : 0 < η)
    (hK : 10 ≤ K) (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 1200)
    (hTη : (T_max : ℝ) * η ≤ (3197 : ℝ) / 1000) (ht : t ≤ T_max) (hr : r ≤ t + 1) :
    (-(3 / 20 : ℝ) ≤ FDiscLV η K t r ∧ FDiscLV η K t r ≤ (15056747 : ℝ) / 10000000) ∧
    (-25 ≤ GDiscLV η K t r ∧ GDiscLV η K t r ≤ 0) ∧
    (0 ≤ FDiscLV η K t r - GDiscLV η K t r ∧ FDiscLV η K t r - GDiscLV η K t r ≤ 27) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKsq : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hKpos
  have hcard : ((Finset.univ : Finset (Fin K × Fin K)).card : ℝ) = (K : ℝ) ^ 2 := by simp [sq]
  have hpt : ∀ p : Fin K × Fin K,
      (-(3 / 20 : ℝ) ≤ FLVP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) ∧
       FLVP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) ≤ (15056747 : ℝ) / 10000000) ∧
      (-25 ≤ GLVP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) ∧
       GLVP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) ≤ 0) ∧
      (0 ≤ FLVP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) - GLVP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) ∧
       FLVP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) - GLVP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) ≤ 27) :=
    fun p => flvp1_glvp1_value_bounds (coord_inTriLV hη hK hKη hTη ht hr p.1.2 p.2.2)
  have havg : ∀ (f : Fin K × Fin K → ℝ) (lo hi : ℝ), (∀ p, lo ≤ f p ∧ f p ≤ hi) →
      lo ≤ (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K, f p ∧
      (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K, f p ≤ hi := by
    intro f lo hi hf
    have hlo : ∑ _p : Fin K × Fin K, lo ≤ ∑ p : Fin K × Fin K, f p := Finset.sum_le_sum (fun p _ => (hf p).1)
    have hhi : ∑ p : Fin K × Fin K, f p ≤ ∑ _p : Fin K × Fin K, hi := Finset.sum_le_sum (fun p _ => (hf p).2)
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hlo hhi
    constructor
    · calc lo = (1 / ((K : ℝ) ^ 2)) * ((K : ℝ) ^ 2 * lo) := by field_simp [ne_of_gt hKsq]
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
    · calc _ ≤ (1 / ((K : ℝ) ^ 2)) * ((K : ℝ) ^ 2 * hi) := mul_le_mul_of_nonneg_left hhi (by positivity)
        _ = hi := by field_simp [ne_of_gt hKsq]
  have hF := havg (fun p => FLVP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1)) (-(3 / 20)) (15056747 / 10000000) (fun p => (hpt p).1)
  have hG := havg (fun p => GLVP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1)) (-25) 0 (fun p => (hpt p).2.1)
  have hD := havg (fun p => FLVP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) - GLVP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1)) 0 27 (fun p => (hpt p).2.2)
  have hDeq : FDiscLV η K t r - GDiscLV η K t r =
      (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K,
        (FLVP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) - GLVP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1)) := by
    unfold FDiscLV GDiscLV; rw [Finset.sum_sub_distrib]; ring
  rw [hDeq]; exact ⟨hF, hG, hD⟩

private lemma FDiscLV_origin_ge {η : ℝ} {K T_max : Nat} (hη : 0 < η)
    (hK : 10 ≤ K) (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 1200)
    (hTη : (T_max : ℝ) * η ≤ (3197 : ℝ) / 1000) :
    (15035 : ℝ) / 10000 ≤ FDiscLV η K 0 0 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKsq : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hKpos
  have hcard : ((Finset.univ : Finset (Fin K × Fin K)).card : ℝ) = (K : ℝ) ^ 2 := by simp [sq]
  have hKη' : ((K : ℝ) + 4) * η ≤ (1 : ℝ) / 1200 := by push_cast at hKη; exact hKη
  have hpt : ∀ p : Fin K × Fin K,
      (15035 : ℝ) / 10000 ≤ FLVP1 (wCoord η K 0 0 p.1.1) (zCoord η K 0 0 p.2.1) := by
    intro p
    have hT := coord_inTriLV hη hK hKη hTη (t := 0) (r := 0) (Nat.zero_le T_max) (by omega) p.1.2 p.2.2
    have hir : (p.1.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast p.1.2
    have hjr : (p.2.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast p.2.2
    have hw_le : wCoord η K 0 0 p.1.1 ≤ 3 * (((K : ℝ) + 4) * η) := by
      unfold wCoord; push_cast; nlinarith only [hir, hη]
    have hz_le : zCoord η K 0 0 p.2.1 ≤ 2 * (((K : ℝ) + 4) * η) := by
      unfold zCoord; push_cast; nlinarith only [hjr, hη]
    have hge := flvp1_near_origin_ge hT (by unfold hLV; linarith) (by unfold hLV; linarith)
    linarith
  have hsum : ∑ _p : Fin K × Fin K, ((15035 : ℝ) / 10000) ≤
      ∑ p : Fin K × Fin K, FLVP1 (wCoord η K 0 0 p.1.1) (zCoord η K 0 0 p.2.1) :=
    Finset.sum_le_sum (fun p _ => hpt p)
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
  unfold FDiscLV
  calc (15035 : ℝ) / 10000 = (1 / ((K : ℝ) ^ 2)) * ((K : ℝ) ^ 2 * ((15035 : ℝ) / 10000)) := by
        field_simp [ne_of_gt hKsq]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

private lemma FDiscLV_terminal_le {η : ℝ} {K T_max r : Nat} (hη : 0 < η)
    (hη_le : η ≤ 1 / (2 * (10 ^ 11 : ℝ)))
    (hK : 10 ≤ K) (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 1200)
    (hKη_lo : (1 : ℝ) / 1200 - 5 * η ≤ (K : ℝ) * η)
    (hTη : (T_max : ℝ) * η ≤ (3197 : ℝ) / 1000)
    (hTη_lo : (3197 : ℝ) / 1000 - η ≤ (T_max : ℝ) * η)
    (hr : r ≤ T_max + 1) :
    FDiscLV η K T_max r ≤ (18 : ℝ) / 10000 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKsq : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hKpos
  have hcard : ((Finset.univ : Finset (Fin K × Fin K)).card : ℝ) = (K : ℝ) ^ 2 := by simp [sq]
  have hpt : ∀ p : Fin K × Fin K,
      FLVP1 (wCoord η K T_max r p.1.1) (zCoord η K T_max r p.2.1) ≤ (18 : ℝ) / 10000 := by
    intro p
    have hT := coord_inTriLV hη hK hKη hTη (le_refl T_max) hr p.1.2 p.2.2
    have hsum_ge : (2 * (T_max : ℝ) + 3 * (K : ℝ)) * η ≤
        wCoord η K T_max r p.1.1 + zCoord η K T_max r p.2.1 := by
      unfold wCoord zCoord; push_cast
      have h1 : 0 ≤ ((2 : ℝ) + (p.1.1 : ℝ) + (p.2.1 : ℝ)) * η := by positivity
      linarith
    have hdiff_le : 2 * TLV - (wCoord η K T_max r p.1.1 + zCoord η K T_max r p.2.1) ≤ (36 : ℝ) / 10000 := by
      norm_num [TLV]; linarith
    have hle := flvp1_near_terminal_le hT (by norm_num [hLV]; linarith)
    linarith
  have hsum : ∑ p : Fin K × Fin K, FLVP1 (wCoord η K T_max r p.1.1) (zCoord η K T_max r p.2.1) ≤
      ∑ _p : Fin K × Fin K, ((18 : ℝ) / 10000) :=
    Finset.sum_le_sum (fun p _ => hpt p)
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
  unfold FDiscLV
  calc _ ≤ (1 / ((K : ℝ) ^ 2)) * ((K : ℝ) ^ 2 * ((18 : ℝ) / 10000)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (18 : ℝ) / 10000 := by field_simp [ne_of_gt hKsq]

private lemma disc_step_lv_bounds {η : ℝ} {K T_max t r : Nat} (hη : 0 < η)
    (hK : 10 ≤ K) (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 1200)
    (hTη : (T_max : ℝ) * η ≤ (3197 : ℝ) / 1000) (ht : t < T_max) (hr : r ≤ t) :
    (0 ≤ η + (FDiscLV η K (t + 1) r - FDiscLV η K t r) ∧ |FDiscLV η K (t + 1) r - FDiscLV η K t r| ≤ 2 * η) ∧
    (0 ≤ η + (FDiscLV η K (t + 1) (r + 1) - FDiscLV η K t (r + 1)) ∧ |FDiscLV η K (t + 1) (r + 1) - FDiscLV η K t (r + 1)| ≤ 2 * η) ∧
    (0 ≤ η + (GDiscLV η K (t + 1) r - GDiscLV η K t r) ∧ |GDiscLV η K (t + 1) r - GDiscLV η K t r| ≤ 600 * η) ∧
    (0 ≤ η + (GDiscLV η K (t + 1) (r + 1) - GDiscLV η K t (r + 1)) ∧ |GDiscLV η K (t + 1) (r + 1) - GDiscLV η K t (r + 1)| ≤ 600 * η) ∧
    (0 ≤ η + (GDiscLV η K (t + 1) (r + 1) - GDiscLV η K t r)) ∧
    (0 ≤ η + (GDiscLV η K (t + 1) r - GDiscLV η K t (r + 1))) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKsq : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hKpos
  have hcard : ((Finset.univ : Finset (Fin K × Fin K)).card : ℝ) = (K : ℝ) ^ 2 := by simp [sq]
  have h2η_le : 2 * η ≤ hLV := by
    have hK4 : (14 : ℝ) ≤ ((K + 4 : Nat) : ℝ) := by exact_mod_cast (by omega : 14 ≤ K + 4)
    have hη_le : η ≤ (1 : ℝ) / 1200 := by nlinarith only [hK4, hKη, hη]
    norm_num [hLV]; linarith
  have havg_bnd : ∀ (f : Fin K × Fin K → ℝ) (lo hi : ℝ), (∀ p, lo ≤ f p ∧ f p ≤ hi) →
      lo ≤ (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K, f p ∧
      (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K, f p ≤ hi := by
    intro f lo hi hf
    have hlo : ∑ _p : Fin K × Fin K, lo ≤ ∑ p : Fin K × Fin K, f p := Finset.sum_le_sum (fun p _ => (hf p).1)
    have hhi : ∑ p : Fin K × Fin K, f p ≤ ∑ _p : Fin K × Fin K, hi := Finset.sum_le_sum (fun p _ => (hf p).2)
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hlo hhi
    constructor
    · calc lo = (1 / ((K : ℝ) ^ 2)) * ((K : ℝ) ^ 2 * lo) := by field_simp [ne_of_gt hKsq]
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
    · calc _ ≤ (1 / ((K : ℝ) ^ 2)) * ((K : ℝ) ^ 2 * hi) := mul_le_mul_of_nonneg_left hhi (by positivity)
        _ = hi := by field_simp [ne_of_gt hKsq]
  have hstep_same_r : ∀ r' : Nat, r' ≤ t + 1 →
      (0 ≤ η + (FDiscLV η K (t + 1) r' - FDiscLV η K t r') ∧ |FDiscLV η K (t + 1) r' - FDiscLV η K t r'| ≤ 2 * η) ∧
      (0 ≤ η + (GDiscLV η K (t + 1) r' - GDiscLV η K t r') ∧ |GDiscLV η K (t + 1) r' - GDiscLV η K t r'| ≤ 600 * η) := by
    intro r' hr'
    have hFeq : FDiscLV η K (t + 1) r' - FDiscLV η K t r' =
        (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K,
          (FLVP1 (wCoord η K (t + 1) r' p.1.1) (zCoord η K (t + 1) r' p.2.1) -
           FLVP1 (wCoord η K t r' p.1.1) (zCoord η K t r' p.2.1)) := by
      unfold FDiscLV; rw [Finset.sum_sub_distrib]; ring
    have hGeq : GDiscLV η K (t + 1) r' - GDiscLV η K t r' =
        (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K,
          (GLVP1 (wCoord η K (t + 1) r' p.1.1) (zCoord η K (t + 1) r' p.2.1) -
           GLVP1 (wCoord η K t r' p.1.1) (zCoord η K t r' p.2.1)) := by
      unfold GDiscLV; rw [Finset.sum_sub_distrib]; ring
    have hFpt : ∀ p : Fin K × Fin K,
        -η ≤ FLVP1 (wCoord η K (t + 1) r' p.1.1) (zCoord η K (t + 1) r' p.2.1) -
              FLVP1 (wCoord η K t r' p.1.1) (zCoord η K t r' p.2.1) ∧
        FLVP1 (wCoord η K (t + 1) r' p.1.1) (zCoord η K (t + 1) r' p.2.1) -
          FLVP1 (wCoord η K t r' p.1.1) (zCoord η K t r' p.2.1) ≤ 2 * η := by
      intro p
      have hT1 := coord_inTriLV hη hK hKη hTη (t := t) (r := r') (by omega) hr' p.1.2 p.2.2
      have hT2 := coord_inTriLV hη hK hKη hTη (t := t + 1) (r := r') (by omega) (by omega) p.1.2 p.2.2
      have hdw : wCoord η K (t + 1) r' p.1.1 - wCoord η K t r' p.1.1 = η := by unfold wCoord; push_cast; ring
      have hdz : zCoord η K (t + 1) r' p.2.1 - zCoord η K t r' p.2.1 = η := by unfold zCoord; push_cast; ring
      have hst := flvp1_short_step_bounds hT1 hT2 (by linarith) (by linarith) (by linarith) (by linarith)
      rw [hdw, hdz] at hst; exact ⟨by linarith, by linarith⟩
    have hGpt : ∀ p : Fin K × Fin K,
        -η ≤ GLVP1 (wCoord η K (t + 1) r' p.1.1) (zCoord η K (t + 1) r' p.2.1) -
              GLVP1 (wCoord η K t r' p.1.1) (zCoord η K t r' p.2.1) ∧
        GLVP1 (wCoord η K (t + 1) r' p.1.1) (zCoord η K (t + 1) r' p.2.1) -
          GLVP1 (wCoord η K t r' p.1.1) (zCoord η K t r' p.2.1) ≤ 600 * η := by
      intro p
      have hT1 := coord_inTriLV hη hK hKη hTη (t := t) (r := r') (by omega) hr' p.1.2 p.2.2
      have hT2 := coord_inTriLV hη hK hKη hTη (t := t + 1) (r := r') (by omega) (by omega) p.1.2 p.2.2
      have hdw : wCoord η K (t + 1) r' p.1.1 - wCoord η K t r' p.1.1 = η := by unfold wCoord; push_cast; ring
      have hdz : zCoord η K (t + 1) r' p.2.1 - zCoord η K t r' p.2.1 = η := by unfold zCoord; push_cast; ring
      have hst := glvp1_short_step_bounds hT1 hT2 (by linarith) (by linarith) (by linarith) (by linarith)
      rw [hdw, hdz] at hst; exact ⟨by linarith, by linarith⟩
    have hFb := havg_bnd _ (-η) (2 * η) hFpt
    have hGb := havg_bnd _ (-η) (600 * η) hGpt
    rw [← hFeq] at hFb; rw [← hGeq] at hGb
    exact ⟨⟨by linarith, abs_le.mpr ⟨by linarith, hFb.2⟩⟩, ⟨by linarith, abs_le.mpr ⟨by linarith, hGb.2⟩⟩⟩
  have hGdiag : 0 ≤ η + (GDiscLV η K (t + 1) (r + 1) - GDiscLV η K t r) := by
    have hGeq : GDiscLV η K (t + 1) (r + 1) - GDiscLV η K t r =
        (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K,
          (GLVP1 (wCoord η K (t + 1) (r + 1) p.1.1) (zCoord η K (t + 1) (r + 1) p.2.1) -
           GLVP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1)) := by
      unfold GDiscLV; rw [Finset.sum_sub_distrib]; ring
    have hGpt : ∀ p : Fin K × Fin K,
        -η ≤ GLVP1 (wCoord η K (t + 1) (r + 1) p.1.1) (zCoord η K (t + 1) (r + 1) p.2.1) -
              GLVP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) ∧
        GLVP1 (wCoord η K (t + 1) (r + 1) p.1.1) (zCoord η K (t + 1) (r + 1) p.2.1) -
          GLVP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) ≤ 900 * η := by
      intro p
      have hT1 := coord_inTriLV hη hK hKη hTη (t := t) (r := r) (by omega) (by omega) p.1.2 p.2.2
      have hT2 := coord_inTriLV hη hK hKη hTη (t := t + 1) (r := r + 1) (by omega) (by omega) p.1.2 p.2.2
      have hdw : wCoord η K (t + 1) (r + 1) p.1.1 - wCoord η K t r p.1.1 = 2 * η := by unfold wCoord; push_cast; ring
      have hdz : zCoord η K (t + 1) (r + 1) p.2.1 - zCoord η K t r p.2.1 = 0 := by unfold zCoord; push_cast; ring
      have hst := glvp1_short_step_bounds hT1 hT2 (by linarith) (by linarith) (by linarith) (by unfold hLV; linarith)
      rw [hdw, hdz] at hst; exact ⟨by linarith, by linarith⟩
    have hGb := (havg_bnd _ (-η) (900 * η) hGpt).1
    rw [← hGeq] at hGb; linarith
  have hGanti : 0 ≤ η + (GDiscLV η K (t + 1) r - GDiscLV η K t (r + 1)) := by
    have hGeq : GDiscLV η K (t + 1) r - GDiscLV η K t (r + 1) =
        (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K,
          (GLVP1 (wCoord η K (t + 1) r p.1.1) (zCoord η K (t + 1) r p.2.1) -
           GLVP1 (wCoord η K t (r + 1) p.1.1) (zCoord η K t (r + 1) p.2.1)) := by
      unfold GDiscLV; rw [Finset.sum_sub_distrib]; ring
    have hGpt : ∀ p : Fin K × Fin K,
        -η ≤ GLVP1 (wCoord η K (t + 1) r p.1.1) (zCoord η K (t + 1) r p.2.1) -
              GLVP1 (wCoord η K t (r + 1) p.1.1) (zCoord η K t (r + 1) p.2.1) ∧
        GLVP1 (wCoord η K (t + 1) r p.1.1) (zCoord η K (t + 1) r p.2.1) -
          GLVP1 (wCoord η K t (r + 1) p.1.1) (zCoord η K t (r + 1) p.2.1) ≤ 300 * η := by
      intro p
      have hT1 := coord_inTriLV hη hK hKη hTη (t := t) (r := r + 1) (by omega) (by omega) p.1.2 p.2.2
      have hT2 := coord_inTriLV hη hK hKη hTη (t := t + 1) (r := r) (by omega) (by omega) p.1.2 p.2.2
      have hdw : wCoord η K (t + 1) r p.1.1 - wCoord η K t (r + 1) p.1.1 = 0 := by unfold wCoord; push_cast; ring
      have hdz : zCoord η K (t + 1) r p.2.1 - zCoord η K t (r + 1) p.2.1 = 2 * η := by unfold zCoord; push_cast; ring
      have hst := glvp1_short_step_bounds hT1 hT2 (by linarith) (by linarith) (by unfold hLV; linarith) (by linarith)
      rw [hdw, hdz] at hst; exact ⟨by linarith, by linarith⟩
    have hGb := (havg_bnd _ (-η) (300 * η) hGpt).1
    rw [← hGeq] at hGb; linarith
  exact ⟨(hstep_same_r r (by omega)).1, (hstep_same_r (r + 1) (by omega)).1,
         (hstep_same_r r (by omega)).2, (hstep_same_r (r + 1) (by omega)).2,
         hGdiag, hGanti⟩

/-- Set of non-seam interior box indices on the Las Vegas mesh `hLV = 1 / 25`. -/
private noncomputable def goodBoxLV (η : ℝ) (K t r : Nat) : Finset (Fin K × Fin K) :=
  letI := Classical.decEq (Fin K × Fin K)
  Finset.univ.filter fun p =>
    let wp := wCoord η K t (r + 1) p.1.1
    let zp := zCoord η K t (r + 1) p.2.1
    p.1.1 + 1 < K ∧ 1 ≤ p.2.1 ∧
    Nat.floor (wp / hLV) = Nat.floor ((wp + 2 * η) / hLV) ∧
    Nat.floor (zp / hLV) = Nat.floor ((zp + 2 * η) / hLV) ∧
    Nat.floor ((wp + zp) / hLV) = Nat.floor ((wp + zp + 2 * η) / hLV)

private lemma goodBoxLV_bad_card_le {η : ℝ} {K t r : Nat}
    (hη_pos : 0 < η) (hK10 : 10 ≤ K) (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 1200)
    (hr : r ≤ t) :
    (Finset.univ \ goodBoxLV η K t r).card ≤ 8 * K := by
  classical
  let wp : Fin K × Fin K → ℝ := fun p => wCoord η K t (r + 1) p.1.1
  let zp : Fin K × Fin K → ℝ := fun p => zCoord η K t (r + 1) p.2.1
  let d : ℝ := η / hLV
  have hd_pos : 0 < d := div_pos hη_pos hLV_pos
  have hspan : ((K + 2 : Nat) : ℝ) * d < 1 := by
    have hK2 : ((K + 2 : Nat) : ℝ) * η ≤ (1 : ℝ) / 1200 := by
      have hle : ((K + 2 : Nat) : ℝ) ≤ ((K + 4 : Nat) : ℝ) := by exact_mod_cast (by omega : K + 2 ≤ K + 4)
      exact le_trans (mul_le_mul_of_nonneg_right hle (le_of_lt hη_pos)) hKη
    change ((K + 2 : Nat) : ℝ) * (η / hLV) < 1
    rw [← mul_div_assoc, div_lt_one hLV_pos]; unfold hLV; linarith
  let x0w : ℝ := (((t + (r + 1) + 2 * K + 2 : Nat) : ℝ) * η) / hLV
  let x0z : ℝ := (((t : ℝ) - ((r + 1 : Nat) : ℝ) + (K : ℝ)) * η) / hLV
  let x0s : Fin K → ℝ := fun i => (wCoord η K t (r + 1) i.1 + ((t : ℝ) - ((r + 1 : Nat) : ℝ) + (K : ℝ)) * η) / hLV
  have hx0w_nn : 0 ≤ x0w := by unfold x0w; positivity
  have hx0z_nn : 0 ≤ x0z := by
    apply div_nonneg _ (le_of_lt hLV_pos)
    apply mul_nonneg _ (le_of_lt hη_pos)
    have hrr : ((r + 1 : Nat) : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast (by omega : r + 1 ≤ t + 1)
    have hKr : (10 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK10
    linarith
  let B1 : Finset (Fin K × Fin K) := Finset.univ.filter fun p => ¬ (p.1.1 + 1 < K)
  let B2 : Finset (Fin K × Fin K) := Finset.univ.filter fun p => ¬ (1 ≤ p.2.1)
  let B3 : Finset (Fin K × Fin K) :=
    (Finset.univ.filter fun i : Fin K =>
      Nat.floor (x0w + (i.1 : ℝ) * d) ≠ Nat.floor (x0w + ((i.1 : ℝ) + 2) * d)) ×ˢ (Finset.univ : Finset (Fin K))
  let B4 : Finset (Fin K × Fin K) :=
    (Finset.univ : Finset (Fin K)) ×ˢ (Finset.univ.filter fun j : Fin K =>
      Nat.floor (x0z + (j.1 : ℝ) * d) ≠ Nat.floor (x0z + ((j.1 : ℝ) + 2) * d))
  let B5 : Finset (Fin K × Fin K) :=
    Finset.univ.biUnion fun i : Fin K =>
      ({i} : Finset (Fin K)) ×ˢ (Finset.univ.filter fun j : Fin K =>
        Nat.floor (x0s i + (j.1 : ℝ) * d) ≠ Nat.floor (x0s i + ((j.1 : ℝ) + 2) * d))
  have hsub : Finset.univ \ goodBoxLV η K t r ⊆ (((B1 ∪ B2) ∪ B3) ∪ B4) ∪ B5 := by
    intro p hp
    have hnot : ¬ (p.1.1 + 1 < K ∧ 1 ≤ p.2.1 ∧
        Nat.floor (wp p / hLV) = Nat.floor ((wp p + 2 * η) / hLV) ∧
        Nat.floor (zp p / hLV) = Nat.floor ((zp p + 2 * η) / hLV) ∧
        Nat.floor ((wp p + zp p) / hLV) = Nat.floor ((wp p + zp p + 2 * η) / hLV)) := by
      have hnm := (Finset.mem_sdiff.mp hp).2
      simpa [goodBoxLV, wp, zp] using hnm
    by_cases h1 : p.1.1 + 1 < K
    · by_cases h2 : 1 ≤ p.2.1
      · by_cases h3 : Nat.floor (wp p / hLV) = Nat.floor ((wp p + 2 * η) / hLV)
        · by_cases h4 : Nat.floor (zp p / hLV) = Nat.floor ((zp p + 2 * η) / hLV)
          · have h5 : Nat.floor ((wp p + zp p) / hLV) ≠ Nat.floor ((wp p + zp p + 2 * η) / hLV) :=
              fun h => hnot ⟨h1, h2, h3, h4, h⟩
            apply Finset.mem_union_right
            refine Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
            have he1 : (wp p + zp p) / hLV = x0s p.1 + (p.2.1 : ℝ) * d := by
              simp only [wp, zp, wCoord, zCoord, x0s, d]; push_cast; ring
            have he2 : (wp p + zp p + 2 * η) / hLV = x0s p.1 + ((p.2.1 : ℝ) + 2) * d := by
              simp only [wp, zp, wCoord, zCoord, x0s, d]; push_cast; ring
            rw [← he1, ← he2]; exact h5
          · apply Finset.mem_union_left; apply Finset.mem_union_right
            refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            have he1 : zp p / hLV = x0z + (p.2.1 : ℝ) * d := by
              simp only [zp, zCoord, x0z, d]; push_cast; ring
            have he2 : (zp p + 2 * η) / hLV = x0z + ((p.2.1 : ℝ) + 2) * d := by
              simp only [zp, zCoord, x0z, d]; push_cast; ring
            rw [← he1, ← he2]; exact h4
        · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
          have he1 : wp p / hLV = x0w + (p.1.1 : ℝ) * d := by
            simp only [wp, wCoord, x0w, d]; push_cast; ring
          have he2 : (wp p + 2 * η) / hLV = x0w + ((p.1.1 : ℝ) + 2) * d := by
            simp only [wp, wCoord, x0w, d]; push_cast; ring
          rw [← he1, ← he2]; exact h3
      · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
  have hB1 : B1.card ≤ K := by
    have hsub1 : B1 ⊆ ({⟨K - 1, by omega⟩} : Finset (Fin K)) ×ˢ (Finset.univ : Finset (Fin K)) := by
      intro p hp
      have hge : ¬ p.1.1 + 1 < K := (Finset.mem_filter.mp hp).2
      have heq : p.1 = ⟨K - 1, by omega⟩ := Fin.ext (by dsimp only; have := p.1.2; omega)
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr heq, Finset.mem_univ _⟩
    exact le_trans (Finset.card_le_card hsub1) (by simp)
  have hB2 : B2.card ≤ K := by
    have hsub2 : B2 ⊆ (Finset.univ : Finset (Fin K)) ×ˢ ({⟨0, by omega⟩} : Finset (Fin K)) := by
      intro p hp
      have hge : ¬ 1 ≤ p.2.1 := (Finset.mem_filter.mp hp).2
      have heq : p.2 = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mpr heq⟩
    exact le_trans (Finset.card_le_card hsub2) (by simp)
  have hB3 : B3.card ≤ 2 * K := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right K (fin_floor_jump_card_le_two hx0w_nn hd_pos hspan)
  have hB4 : B4.card ≤ 2 * K := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_right K (fin_floor_jump_card_le_two hx0z_nn hd_pos hspan)
  have hB5 : B5.card ≤ 2 * K := by
    calc B5.card
        ≤ ∑ i : Fin K, (({i} : Finset (Fin K)) ×ˢ (Finset.univ.filter (fun j : Fin K =>
            Nat.floor (x0s i + (j.1 : ℝ) * d) ≠ Nat.floor (x0s i + ((j.1 : ℝ) + 2) * d)))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin K, 2 := by
          apply Finset.sum_le_sum; intro i _
          rw [Finset.card_product, Finset.card_singleton, one_mul]
          have hx0si_nn : 0 ≤ x0s i := by
            apply div_nonneg _ (le_of_lt hLV_pos)
            have hw_nn : 0 ≤ wCoord η K t (r + 1) i.1 := by unfold wCoord; positivity
            have hz_nn : 0 ≤ ((t : ℝ) - ((r + 1 : Nat) : ℝ) + (K : ℝ)) * η := by
              apply mul_nonneg _ (le_of_lt hη_pos)
              have hrr : ((r + 1 : Nat) : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast (by omega : r + 1 ≤ t + 1)
              have hKr : (10 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK10
              linarith
            linarith
          exact fin_floor_jump_card_le_two hx0si_nn hd_pos hspan
      _ = 2 * K := by simp [mul_comm]
  calc (Finset.univ \ goodBoxLV η K t r).card
      ≤ ((((B1 ∪ B2) ∪ B3) ∪ B4) ∪ B5).card := Finset.card_le_card hsub
    _ ≤ (((B1 ∪ B2) ∪ B3) ∪ B4).card + B5.card := Finset.card_union_le _ _
    _ ≤ ((B1 ∪ B2) ∪ B3).card + B4.card + B5.card := by have := Finset.card_union_le ((B1 ∪ B2) ∪ B3) B4; omega
    _ ≤ (B1 ∪ B2).card + B3.card + B4.card + B5.card := by have := Finset.card_union_le (B1 ∪ B2) B3; omega
    _ ≤ B1.card + B2.card + B3.card + B4.card + B5.card := by have := Finset.card_union_le B1 B2; omega
    _ ≤ 8 * K := by omega

private lemma flvp1_step_2w_ge {w z η : ℝ} (h1 : inTriLV w z) (h2 : inTriLV (w + 2 * η) z)
    (hη : 0 < η) (h2η : 2 * η ≤ hLV) : 0 ≤ η + (FLVP1 (w + 2 * η) z - FLVP1 w z) := by
  have hst := (flvp1_short_step_bounds h1 h2 (by linarith) (le_refl z) (by linarith) (by norm_num [hLV])).1
  linarith

private lemma flvp1_step_2z_ge {w z η : ℝ} (h1 : inTriLV w z) (h2 : inTriLV w (z + 2 * η))
    (hη : 0 < η) (h2η : 2 * η ≤ hLV) : 0 ≤ η + (FLVP1 w (z + 2 * η) - FLVP1 w z) := by
  have hst := (flvp1_short_step_bounds h1 h2 (le_refl w) (by linarith) (by norm_num [hLV]) (by linarith)).1
  linarith

private lemma glvp1_step_wz_ge {w z η : ℝ} (h1 : inTriLV w z) (h2 : inTriLV (w + η) (z + η))
    (hη : 0 < η) (h2η : 2 * η ≤ hLV) : 0 ≤ η + (GLVP1 (w + η) (z + η) - GLVP1 w z) := by
  have hst := (glvp1_short_step_bounds h1 h2 (by linarith) (by linarith) (by linarith) (by linarith)).1
  linarith

private lemma avg_psd_3x3_lv {ι : Type*} (S : Finset ι) (hS : 0 < (S.card : ℝ))
    (a0 a1 a2 w : ι → ℝ)
    (hpt : ∀ p ∈ S, ∀ y0 y1 y2 : ℝ, δLV * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
      a0 p * y0 ^ 2 + a1 p * y1 ^ 2 + a2 p * y2 ^ 2 - 2 * w p * y0 * y2 + 2 * w p * y1 * y2) :
    ∀ y0 y1 y2 : ℝ, δLV * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
      ((1 / (S.card : ℝ)) * ∑ p ∈ S, a0 p) * y0 ^ 2 +
      ((1 / (S.card : ℝ)) * ∑ p ∈ S, a1 p) * y1 ^ 2 +
      ((1 / (S.card : ℝ)) * ∑ p ∈ S, a2 p) * y2 ^ 2 -
      2 * ((1 / (S.card : ℝ)) * ∑ p ∈ S, w p) * y0 * y2 +
      2 * ((1 / (S.card : ℝ)) * ∑ p ∈ S, w p) * y1 * y2 := by
  intro y0 y1 y2
  set N : ℝ := (S.card : ℝ)
  have hsum : ∑ _p ∈ S, (δLV * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2)) ≤
      ∑ p ∈ S, (a0 p * y0 ^ 2 + a1 p * y1 ^ 2 + a2 p * y2 ^ 2 - 2 * w p * y0 * y2 + 2 * w p * y1 * y2) :=
    Finset.sum_le_sum (fun p hp => hpt p hp y0 y1 y2)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hinv_nn : 0 ≤ 1 / N := div_nonneg zero_le_one (le_of_lt hS)
  have hmul := mul_le_mul_of_nonneg_left hsum hinv_nn
  have hlhs : (1 / N) * (N * (δLV * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2))) = δLV * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) := by
    field_simp [ne_of_gt hS]
  have hrhs : (1 / N) * ∑ p ∈ S, (a0 p * y0 ^ 2 + a1 p * y1 ^ 2 + a2 p * y2 ^ 2 -
        2 * w p * y0 * y2 + 2 * w p * y1 * y2) =
      ((1 / N) * ∑ p ∈ S, a0 p) * y0 ^ 2 + ((1 / N) * ∑ p ∈ S, a1 p) * y1 ^ 2 +
      ((1 / N) * ∑ p ∈ S, a2 p) * y2 ^ 2 - 2 * ((1 / N) * ∑ p ∈ S, w p) * y0 * y2 +
      2 * ((1 / N) * ∑ p ∈ S, w p) * y1 * y2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma loss_scale_bound_lv {c a NG NK K η B : ℝ}
    (hNK : 0 < NK) (hη : 0 < η) (hK : 0 < K)
    (hc0 : 0 ≤ c) (ha0 : 0 ≤ a) (haB : a ≤ B)
    (hNG_le : NG ≤ NK) (hfrac : (NK - NG) / NK ≤ 8 / K) :
    (c * η * a) - (NG / NK) * (c * η * a) ≤ (8 * c * B / K) * η := by
  have hfac : (c * η * a) - (NG / NK) * (c * η * a) = ((NK - NG) / NK) * (c * η * a) := by
    field_simp [ne_of_gt hNK]; ring
  rw [hfac]
  have hfrac_nn : 0 ≤ (NK - NG) / NK := div_nonneg (by linarith) (le_of_lt hNK)
  have hca_nn : 0 ≤ c * η * a := mul_nonneg (mul_nonneg hc0 (le_of_lt hη)) ha0
  have hca_le : c * η * a ≤ c * η * B := mul_le_mul_of_nonneg_left haB (mul_nonneg hc0 (le_of_lt hη))
  have h8K_nn : 0 ≤ 8 / K := div_nonneg (by norm_num) (le_of_lt hK)
  calc ((NK - NG) / NK) * (c * η * a)
      ≤ (8 / K) * (c * η * B) := mul_le_mul hfrac hca_le hca_nn h8K_nn
    _ = (8 * c * B / K) * η := by ring

private lemma subset_avg_gap_bound_lv {NG NK K SG SB : ℝ}
    (hNG : 0 < NG) (hNK : 0 < NK)
    (hNG_le : NG ≤ NK) (hfrac : (NK - NG) / NK ≤ 8 / K)
    (hSG0 : 0 ≤ SG) (hSG27 : SG ≤ 27 * NG) (hSB0 : 0 ≤ SB) (hSB27 : SB ≤ 27 * (NK - NG)) :
    |(1 / NK) * (SG + SB) - (1 / NG) * SG| ≤ 216 / K := by
  have halg : (1 / NK) * (SG + SB) - (1 / NG) * SG = SB / NK - (SG / NG) * ((NK - NG) / NK) := by
    field_simp [ne_of_gt hNK, ne_of_gt hNG]; ring
  rw [halg]
  have hT1_nn : 0 ≤ SB / NK := div_nonneg hSB0 (le_of_lt hNK)
  have hT1_le : SB / NK ≤ 216 / K := by
    calc SB / NK ≤ (27 * (NK - NG)) / NK := div_le_div_of_nonneg_right hSB27 (le_of_lt hNK)
      _ = 27 * ((NK - NG) / NK) := by ring
      _ ≤ 27 * (8 / K) := mul_le_mul_of_nonneg_left hfrac (by norm_num)
      _ = 216 / K := by ring
  have hfrac_nn : 0 ≤ (NK - NG) / NK := div_nonneg (by linarith) (le_of_lt hNK)
  have hT2_nn : 0 ≤ (SG / NG) * ((NK - NG) / NK) :=
    mul_nonneg (div_nonneg hSG0 (le_of_lt hNG)) hfrac_nn
  have hSG27' : SG / NG ≤ 27 := (div_le_iff₀ hNG).mpr (by linarith)
  have hT2_le : (SG / NG) * ((NK - NG) / NK) ≤ 216 / K := by
    calc (SG / NG) * ((NK - NG) / NK)
        ≤ 27 * (8 / K) := mul_le_mul hSG27' hfrac hfrac_nn (by norm_num)
      _ = 216 / K := by ring
  rw [abs_le]; constructor <;> linarith

private lemma discrete_box_lv_goal_coupling
    {K T_max t r aCard : Nat} {η M : ℝ}
    (hM_pos : 0 < M) (hη_pos : 0 < η) (hη_cube : η ^ 3 * M = 1)
    (hK10 : 10 ≤ K) (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 1200)
    (hTη : (T_max : ℝ) * η ≤ (3197 : ℝ) / 1000)
    (ht : t < T_max) (hr : r ≤ t) (hA : aCard ≤ r)
    (GSet : Finset (Fin K × Fin K)) (hNG_pos : 0 < (GSet.card : ℝ)) :
    let wp : Fin K × Fin K → ℝ := fun p => wCoord η K t (r + 1) p.1.1
    let zp : Fin K × Fin K → ℝ := fun p => zCoord η K t (r + 1) p.2.1
    let Γ_ref : ℝ := (1 / (GSet.card : ℝ)) * ∑ p ∈ GSet, (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p))
    let w_avg : ℝ := (1 / (GSet.card : ℝ)) * ∑ p ∈ GSet,
      (Real.sqrt ((wp p - zp p) / 4) * (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p)))
    Real.sqrt ((aCard : ℝ) / M) * |Γ_ref| ≤ Real.sqrt 2 * η * w_avg := by
  dsimp only
  set wp : Fin K × Fin K → ℝ := fun p => wCoord η K t (r + 1) p.1.1
  set zp : Fin K × Fin K → ℝ := fun p => zCoord η K t (r + 1) p.2.1
  have hinvNG_nn : 0 ≤ 1 / (GSet.card : ℝ) := div_nonneg zero_le_one (le_of_lt hNG_pos)
  have hΓ_nn : 0 ≤ (1 / (GSet.card : ℝ)) * ∑ p ∈ GSet, (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p)) := by
    apply mul_nonneg hinvNG_nn
    apply Finset.sum_nonneg; intro p _
    exact (flvp1_glvp1_value_bounds (coord_inTriLV hη_pos hK10 hKη hTη (t := t) (r := r + 1) (by omega) (by omega) p.1.2 p.2.2)).2.2.1
  rw [_root_.abs_of_nonneg hΓ_nn]
  have hsum_cp :
      ∑ p ∈ GSet, Real.sqrt ((aCard : ℝ) / M) * (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p)) ≤
      ∑ p ∈ GSet, Real.sqrt 2 * η * (Real.sqrt ((wp p - zp p) / 4) * (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p))) := by
    apply Finset.sum_le_sum; intro p _
    have hgap_nn : 0 ≤ FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p) :=
      (flvp1_glvp1_value_bounds (coord_inTriLV hη_pos hK10 hKη hTη (t := t) (r := r + 1) (by omega) (by omega) p.1.2 p.2.2)).2.2.1
    have hrad : Real.sqrt ((aCard : ℝ) / M) ≤ Real.sqrt 2 * η * Real.sqrt ((wp p - zp p) / 4) := by
      have hAr : (aCard : ℝ) ≤ (r : ℝ) := by exact_mod_cast hA
      have hjr : (p.2.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast p.2.2
      have hwz_ge : 2 * (aCard : ℝ) * η ≤ wp p - zp p := by
        simp only [wp, zp, wCoord, zCoord]
        have : 2 * (aCard : ℝ) ≤ ((t + (r + 1) + 2 * K + 2 + p.1.1 : Nat) : ℝ) -
            ((t : ℝ) - ((r + 1 : Nat) : ℝ) + (K : ℝ) + (p.2.1 : ℝ)) := by push_cast; linarith
        nlinarith only [this, hη_pos]
      have h2aη_nn : 0 ≤ 2 * (aCard : ℝ) * η :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg aCard)) (le_of_lt hη_pos)
      have hwz_nn : 0 ≤ (wp p - zp p) / 4 := by linarith
      have hη2_nn : 0 ≤ η ^ 2 / 2 := div_nonneg (sq_nonneg η) (by norm_num)
      have hsq_le : (aCard : ℝ) / M ≤ (Real.sqrt 2 * η * Real.sqrt ((wp p - zp p) / 4)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hwz_nn]
        have hinvM : (1 : ℝ) / M = η ^ 3 := by rw [div_eq_iff (ne_of_gt hM_pos)]; linarith
        calc (aCard : ℝ) / M = (aCard : ℝ) * (1 / M) := by ring
          _ = (aCard : ℝ) * η ^ 3 := by rw [hinvM]
          _ = (2 * (aCard : ℝ) * η) * (η ^ 2 / 2) := by ring
          _ ≤ (wp p - zp p) * (η ^ 2 / 2) := mul_le_mul_of_nonneg_right hwz_ge hη2_nn
          _ = 2 * η ^ 2 * ((wp p - zp p) / 4) := by ring
      have hrhs_nn : 0 ≤ Real.sqrt 2 * η * Real.sqrt ((wp p - zp p) / 4) :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (le_of_lt hη_pos)) (Real.sqrt_nonneg _)
      calc Real.sqrt ((aCard : ℝ) / M)
          ≤ Real.sqrt ((Real.sqrt 2 * η * Real.sqrt ((wp p - zp p) / 4)) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt 2 * η * Real.sqrt ((wp p - zp p) / 4) := Real.sqrt_sq hrhs_nn
    calc Real.sqrt ((aCard : ℝ) / M) * (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p))
        ≤ (Real.sqrt 2 * η * Real.sqrt ((wp p - zp p) / 4)) * (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p)) :=
          mul_le_mul_of_nonneg_right hrad hgap_nn
      _ = Real.sqrt 2 * η * (Real.sqrt ((wp p - zp p) / 4) * (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p))) := by ring
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_cp
  have hmul := mul_le_mul_of_nonneg_left hsum_cp hinvNG_nn
  linarith

private lemma discrete_box_lv_goal_h00
    {K T_max t r : Nat} {η aM : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * (10 ^ 11 : ℝ)))
    (hK10 : 10 ≤ K) (hKr_ge : (16 * 10 ^ 7 : ℝ) ≤ (K : ℝ))
    (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 1200)
    (hTη : (T_max : ℝ) * η ≤ (3197 : ℝ) / 1000)
    (ht : t < T_max) (hr : r ≤ t)
    (haM_le : aM ≤ (32 / 10 : ℝ) * η ^ 2)
    (hNG_pos : 0 < ((goodBoxLV η K t r).card : ℝ))
    (hNG_le_NK : ((goodBoxLV η K t r).card : ℝ) ≤ (K : ℝ) ^ 2)
    (hloss_frac : ((K : ℝ) ^ 2 - ((goodBoxLV η K t r).card : ℝ)) / (K : ℝ) ^ 2 ≤ 8 / (K : ℝ))
    (a0p : Fin K × Fin K → ℝ)
    (ha0_bnd : ∀ p ∈ goodBoxLV η K t r, 0 ≤ a0p p ∧ a0p p ≤ 1)
    (ha0_eq : ∀ p ∈ goodBoxLV η K t r,
      η + (FLVP1 (wCoord η K t (r + 1) p.1.1 + 2 * η) (zCoord η K t (r + 1) p.2.1) -
           FLVP1 (wCoord η K t (r + 1) p.1.1) (zCoord η K t (r + 1) p.2.1)) = 2 * η * a0p p) :
    let GSet := goodBoxLV η K t r
    let a0_avg : ℝ := (1 / (GSet.card : ℝ)) * ∑ p ∈ GSet, a0p p
    2 * η * a0_avg - (δLV * η / 2) ≤
      η + (FDiscLV η K (t + 1) (r + 1) - FDiscLV η K t r) -
        aM * (FDiscLV η K (t + 1) (r + 1) - GDiscLV η K (t + 1) (r + 1)) := by
  dsimp only
  set GSet := goodBoxLV η K t r
  set NG : ℝ := (GSet.card : ℝ)
  set NK : ℝ := (K : ℝ) ^ 2
  set a0_avg : ℝ := (1 / NG) * ∑ p ∈ GSet, a0p p
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKsq_pos : (0 : ℝ) < NK := sq_pos_of_pos hKpos
  have hinvNG_nn : 0 ≤ 1 / NG := div_nonneg zero_le_one (le_of_lt hNG_pos)
  have hinvNK_nn : 0 ≤ 1 / NK := div_nonneg zero_le_one (le_of_lt hKsq_pos)
  have h2η_le : 2 * η ≤ hLV := by norm_num [hLV]; linarith
  have ha0_nn : 0 ≤ a0_avg := mul_nonneg hinvNG_nn (Finset.sum_nonneg (fun p hp => (ha0_bnd p hp).1))
  have ha0_avg_le : a0_avg ≤ 1 := by
    have hsum : ∑ p ∈ GSet, a0p p ≤ ∑ _p ∈ GSet, (1 : ℝ) := Finset.sum_le_sum (fun p hp => (ha0_bnd p hp).2)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    calc a0_avg ≤ (1 / NG) * (NG * 1) := mul_le_mul_of_nonneg_left hsum hinvNG_nn
      _ = 1 := by field_simp [ne_of_gt hNG_pos]
  let sh : Fin K × Fin K → Fin K × Fin K := fun p =>
    (⟨(p.1.1 + 1) % K, Nat.mod_lt _ (by omega)⟩, ⟨p.2.1 - 1, by omega⟩)
  have hshift_inj : Set.InjOn sh (GSet : Set (Fin K × Fin K)) := by
    intro p1 hp1 p2 hp2 heq
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    have he1 := congrArg (fun q : Fin K × Fin K => q.1.1) heq
    have he2 := congrArg (fun q : Fin K × Fin K => q.2.1) heq
    simp only [sh, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at he1 he2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hsh_pt : ∀ p ∈ GSet,
      η + (FLVP1 (wCoord η K (t + 1) (r + 1) (sh p).1.1) (zCoord η K (t + 1) (r + 1) (sh p).2.1) -
           FLVP1 (wCoord η K t r (sh p).1.1) (zCoord η K t r (sh p).2.1)) = 2 * η * a0p p := by
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).2
    have h1 : (sh p).1.1 = p.1.1 + 1 := Nat.mod_eq_of_lt hmem.1
    have h2 : (sh p).2.1 + 1 = p.2.1 := by dsimp only [sh]; omega
    have hw1 : wCoord η K t r (sh p).1.1 = wCoord η K t (r + 1) p.1.1 := by
      unfold wCoord; rw [h1]; push_cast; ring
    have hz1 : zCoord η K t r (sh p).2.1 = zCoord η K t (r + 1) p.2.1 := by
      unfold zCoord
      have h2r : ((sh p).2.1 : ℝ) + 1 = (p.2.1 : ℝ) := by exact_mod_cast h2
      push_cast; rw [← h2r]; ring
    have hw2 : wCoord η K (t + 1) (r + 1) (sh p).1.1 = wCoord η K t (r + 1) p.1.1 + 2 * η := by
      unfold wCoord; rw [h1]; push_cast; ring
    have hz2 : zCoord η K (t + 1) (r + 1) (sh p).2.1 = zCoord η K t (r + 1) p.2.1 := by
      unfold zCoord
      have h2r : ((sh p).2.1 : ℝ) + 1 = (p.2.1 : ℝ) := by exact_mod_cast h2
      push_cast; rw [← h2r]; ring
    rw [hw1, hz1, hw2, hz2]; exact ha0_eq p hp
  have hmain_ge : (NG / NK) * (2 * η * a0_avg) ≤ η + (FDiscLV η K (t + 1) (r + 1) - FDiscLV η K t r) := by
    have hcard : ((Finset.univ : Finset (Fin K × Fin K)).card : ℝ) = NK := by simp [NK, sq]
    have hEq : η + (FDiscLV η K (t + 1) (r + 1) - FDiscLV η K t r) =
        (1 / NK) * ∑ q : Fin K × Fin K,
          (η + (FLVP1 (wCoord η K (t + 1) (r + 1) q.1.1) (zCoord η K (t + 1) (r + 1) q.2.1) -
                FLVP1 (wCoord η K t r q.1.1) (zCoord η K t r q.2.1))) := by
      unfold FDiscLV
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
      field_simp [ne_of_gt hKsq_pos]; ring
    rw [hEq]
    have hnn : ∀ q : Fin K × Fin K,
        0 ≤ η + (FLVP1 (wCoord η K (t + 1) (r + 1) q.1.1) (zCoord η K (t + 1) (r + 1) q.2.1) -
                 FLVP1 (wCoord η K t r q.1.1) (zCoord η K t r q.2.1)) := by
      intro q
      have hT1 := coord_inTriLV hη_pos hK10 hKη hTη (t := t) (r := r) (by omega) (by omega) q.1.2 q.2.2
      have hT2 := coord_inTriLV hη_pos hK10 hKη hTη (t := t + 1) (r := r + 1) (by omega) (by omega) q.1.2 q.2.2
      have hw : wCoord η K (t + 1) (r + 1) q.1.1 = wCoord η K t r q.1.1 + 2 * η := by unfold wCoord; push_cast; ring
      have hz : zCoord η K (t + 1) (r + 1) q.2.1 = zCoord η K t r q.2.1 := by unfold zCoord; push_cast; ring
      rw [hw, hz]; exact flvp1_step_2w_ge hT1 (hw ▸ hz ▸ hT2) hη_pos h2η_le
    have hsum_ge : ∑ p ∈ GSet, (2 * η * a0p p) ≤
        ∑ q : Fin K × Fin K,
          (η + (FLVP1 (wCoord η K (t + 1) (r + 1) q.1.1) (zCoord η K (t + 1) (r + 1) q.2.1) -
                FLVP1 (wCoord η K t r q.1.1) (zCoord η K t r q.2.1))) := by
      calc ∑ p ∈ GSet, (2 * η * a0p p)
          = ∑ p ∈ GSet, (η + (FLVP1 (wCoord η K (t + 1) (r + 1) (sh p).1.1) (zCoord η K (t + 1) (r + 1) (sh p).2.1) -
                              FLVP1 (wCoord η K t r (sh p).1.1) (zCoord η K t r (sh p).2.1))) :=
            Finset.sum_congr rfl (fun p hp => (hsh_pt p hp).symm)
        _ = ∑ q ∈ GSet.image sh,
              (η + (FLVP1 (wCoord η K (t + 1) (r + 1) q.1.1) (zCoord η K (t + 1) (r + 1) q.2.1) -
                    FLVP1 (wCoord η K t r q.1.1) (zCoord η K t r q.2.1))) :=
            (Finset.sum_image (f := fun q : Fin K × Fin K =>
              η + (FLVP1 (wCoord η K (t + 1) (r + 1) q.1.1) (zCoord η K (t + 1) (r + 1) q.2.1) -
                   FLVP1 (wCoord η K t r q.1.1) (zCoord η K t r q.2.1)))
              (fun x hx y hy h => hshift_inj hx hy h)).symm
        _ ≤ ∑ q : Fin K × Fin K,
              (η + (FLVP1 (wCoord η K (t + 1) (r + 1) q.1.1) (zCoord η K (t + 1) (r + 1) q.2.1) -
                    FLVP1 (wCoord η K t r q.1.1) (zCoord η K t r q.2.1))) :=
            Finset.sum_le_univ_sum_of_nonneg hnn
    have hEqL : (NG / NK) * (2 * η * a0_avg) = (1 / NK) * ∑ p ∈ GSet, (2 * η * a0p p) := by
      rw [← Finset.mul_sum]; simp only [a0_avg]; field_simp [ne_of_gt hNG_pos, ne_of_gt hKsq_pos]; ring
    rw [hEqL]; exact mul_le_mul_of_nonneg_left hsum_ge hinvNK_nn
  have hloss := loss_scale_bound_lv hKsq_pos hη_pos hKpos (by norm_num : (0 : ℝ) ≤ 2) ha0_nn ha0_avg_le hNG_le_NK hloss_frac
  have hgap_b := (FDiscLV_GDiscLV_bounds hη_pos hK10 hKη hTη (t := t + 1) (r := r + 1) (by omega) (by omega)).2.2
  have haM_gap : aM * (FDiscLV η K (t + 1) (r + 1) - GDiscLV η K (t + 1) (r + 1)) ≤ 90 * η ^ 2 := by
    have h1 : aM * (FDiscLV η K (t + 1) (r + 1) - GDiscLV η K (t + 1) (r + 1)) ≤ ((32 / 10 : ℝ) * η ^ 2) * 27 :=
      mul_le_mul haM_le hgap_b.2 hgap_b.1 (by positivity)
    nlinarith only [h1, sq_nonneg η]
  have h16K : 8 * 2 * 1 / (K : ℝ) ≤ (1 : ℝ) / 1000000 := by
    rw [div_le_div_iff₀ hKpos (by norm_num)]; linarith
  have h16Kη : (8 * 2 * 1 / (K : ℝ)) * η ≤ ((1 : ℝ) / 1000000) * η :=
    mul_le_mul_of_nonneg_right h16K (le_of_lt hη_pos)
  have h90η2 : 90 * η ^ 2 ≤ ((1 : ℝ) / 1000000) * η := by nlinarith only [hη_pos, hη_le]
  norm_num [δLV] at *
  linarith

private lemma discrete_box_lv_goal_h11
    {K T_max t r : Nat} {η aM : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * (10 ^ 11 : ℝ)))
    (hK10 : 10 ≤ K) (hKr_ge : (16 * 10 ^ 7 : ℝ) ≤ (K : ℝ))
    (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 1200)
    (hTη : (T_max : ℝ) * η ≤ (3197 : ℝ) / 1000)
    (ht : t < T_max) (hr : r ≤ t)
    (haM_nn : 0 ≤ aM)
    (hNG_pos : 0 < ((goodBoxLV η K t r).card : ℝ))
    (hNG_le_NK : ((goodBoxLV η K t r).card : ℝ) ≤ (K : ℝ) ^ 2)
    (hloss_frac : ((K : ℝ) ^ 2 - ((goodBoxLV η K t r).card : ℝ)) / (K : ℝ) ^ 2 ≤ 8 / (K : ℝ))
    (a1p : Fin K × Fin K → ℝ)
    (ha1_bnd : ∀ p ∈ goodBoxLV η K t r, 0 ≤ a1p p ∧ a1p p ≤ 3 / 2)
    (ha1_eq : ∀ p ∈ goodBoxLV η K t r,
      η + (FLVP1 (wCoord η K t (r + 1) p.1.1) (zCoord η K t (r + 1) p.2.1 + 2 * η) -
           FLVP1 (wCoord η K t (r + 1) p.1.1) (zCoord η K t (r + 1) p.2.1)) = 2 * η * a1p p) :
    let GSet := goodBoxLV η K t r
    let a1_avg : ℝ := (1 / (GSet.card : ℝ)) * ∑ p ∈ GSet, a1p p
    2 * η * a1_avg - (δLV * η / 2) ≤
      η + (FDiscLV η K (t + 1) r - FDiscLV η K t (r + 1)) +
        aM * (FDiscLV η K t (r + 1) - GDiscLV η K t (r + 1)) := by
  dsimp only
  set GSet := goodBoxLV η K t r
  set NG : ℝ := (GSet.card : ℝ)
  set NK : ℝ := (K : ℝ) ^ 2
  set a1_avg : ℝ := (1 / NG) * ∑ p ∈ GSet, a1p p
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKsq_pos : (0 : ℝ) < NK := sq_pos_of_pos hKpos
  have hinvNG_nn : 0 ≤ 1 / NG := div_nonneg zero_le_one (le_of_lt hNG_pos)
  have hinvNK_nn : 0 ≤ 1 / NK := div_nonneg zero_le_one (le_of_lt hKsq_pos)
  have h2η_le : 2 * η ≤ hLV := by norm_num [hLV]; linarith
  have ha1_nn : 0 ≤ a1_avg := mul_nonneg hinvNG_nn (Finset.sum_nonneg (fun p hp => (ha1_bnd p hp).1))
  have ha1_avg_le : a1_avg ≤ 3 / 2 := by
    have hsum : ∑ p ∈ GSet, a1p p ≤ ∑ _p ∈ GSet, (3 / 2 : ℝ) := Finset.sum_le_sum (fun p hp => (ha1_bnd p hp).2)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    calc a1_avg ≤ (1 / NG) * (NG * (3 / 2)) := mul_le_mul_of_nonneg_left hsum hinvNG_nn
      _ = 3 / 2 := by field_simp [ne_of_gt hNG_pos]
  have hmain_ge : (NG / NK) * (2 * η * a1_avg) ≤ η + (FDiscLV η K (t + 1) r - FDiscLV η K t (r + 1)) := by
    have hcard : ((Finset.univ : Finset (Fin K × Fin K)).card : ℝ) = NK := by simp [NK, sq]
    have hEq : η + (FDiscLV η K (t + 1) r - FDiscLV η K t (r + 1)) =
        (1 / NK) * ∑ q : Fin K × Fin K,
          (η + (FLVP1 (wCoord η K (t + 1) r q.1.1) (zCoord η K (t + 1) r q.2.1) -
                FLVP1 (wCoord η K t (r + 1) q.1.1) (zCoord η K t (r + 1) q.2.1))) := by
      unfold FDiscLV
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
      field_simp [ne_of_gt hKsq_pos]; ring
    rw [hEq]
    have hnn : ∀ q : Fin K × Fin K,
        0 ≤ η + (FLVP1 (wCoord η K (t + 1) r q.1.1) (zCoord η K (t + 1) r q.2.1) -
                 FLVP1 (wCoord η K t (r + 1) q.1.1) (zCoord η K t (r + 1) q.2.1)) := by
      intro q
      have hT1 := coord_inTriLV hη_pos hK10 hKη hTη (t := t) (r := r + 1) (by omega) (by omega) q.1.2 q.2.2
      have hT2 := coord_inTriLV hη_pos hK10 hKη hTη (t := t + 1) (r := r) (by omega) (by omega) q.1.2 q.2.2
      have hw : wCoord η K (t + 1) r q.1.1 = wCoord η K t (r + 1) q.1.1 := by unfold wCoord; push_cast; ring
      have hz : zCoord η K (t + 1) r q.2.1 = zCoord η K t (r + 1) q.2.1 + 2 * η := by unfold zCoord; push_cast; ring
      rw [hw, hz]; exact flvp1_step_2z_ge hT1 (hw ▸ hz ▸ hT2) hη_pos h2η_le
    have hsum_ge : ∑ p ∈ GSet, (2 * η * a1p p) ≤
        ∑ q : Fin K × Fin K,
          (η + (FLVP1 (wCoord η K (t + 1) r q.1.1) (zCoord η K (t + 1) r q.2.1) -
                FLVP1 (wCoord η K t (r + 1) q.1.1) (zCoord η K t (r + 1) q.2.1))) := by
      calc ∑ p ∈ GSet, (2 * η * a1p p)
          = ∑ p ∈ GSet, (η + (FLVP1 (wCoord η K (t + 1) r p.1.1) (zCoord η K (t + 1) r p.2.1) -
                              FLVP1 (wCoord η K t (r + 1) p.1.1) (zCoord η K t (r + 1) p.2.1))) :=
            Finset.sum_congr rfl (fun p hp => by
              have hw : wCoord η K (t + 1) r p.1.1 = wCoord η K t (r + 1) p.1.1 := by unfold wCoord; push_cast; ring
              have hz : zCoord η K (t + 1) r p.2.1 = zCoord η K t (r + 1) p.2.1 + 2 * η := by unfold zCoord; push_cast; ring
              rw [hw, hz]; exact (ha1_eq p hp).symm)
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg hnn
    have hEqL : (NG / NK) * (2 * η * a1_avg) = (1 / NK) * ∑ p ∈ GSet, (2 * η * a1p p) := by
      rw [← Finset.mul_sum]; simp only [a1_avg]; field_simp [ne_of_gt hNG_pos, ne_of_gt hKsq_pos]; ring
    rw [hEqL]; exact mul_le_mul_of_nonneg_left hsum_ge hinvNK_nn
  have hloss := loss_scale_bound_lv hKsq_pos hη_pos hKpos (by norm_num : (0 : ℝ) ≤ 2) ha1_nn ha1_avg_le hNG_le_NK hloss_frac
  have hgap_nn : 0 ≤ aM * (FDiscLV η K t (r + 1) - GDiscLV η K t (r + 1)) :=
    mul_nonneg haM_nn (FDiscLV_GDiscLV_bounds hη_pos hK10 hKη hTη (by omega) (by omega)).2.2.1
  have h24K : 8 * 2 * (3 / 2 : ℝ) / (K : ℝ) ≤ (1 : ℝ) / 1000000 := by
    rw [div_le_div_iff₀ hKpos (by norm_num)]; linarith
  have h24Kη : (8 * 2 * (3 / 2 : ℝ) / (K : ℝ)) * η ≤ ((1 : ℝ) / 1000000) * η :=
    mul_le_mul_of_nonneg_right h24K (le_of_lt hη_pos)
  norm_num [δLV] at *
  linarith

private lemma discrete_box_lv_goal_h22
    {K T_max t r : Nat} {η aM : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * (10 ^ 11 : ℝ)))
    (hK10 : 10 ≤ K) (hKr_ge : (16 * 10 ^ 7 : ℝ) ≤ (K : ℝ))
    (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 1200)
    (hTη : (T_max : ℝ) * η ≤ (3197 : ℝ) / 1000)
    (ht : t < T_max) (hr : r ≤ t)
    (_haM_nn : 0 ≤ aM) (haM_le : aM ≤ (32 / 10 : ℝ) * η ^ 2)
    (hNG_pos : 0 < ((goodBoxLV η K t r).card : ℝ))
    (hNG_le_NK : ((goodBoxLV η K t r).card : ℝ) ≤ (K : ℝ) ^ 2)
    (hloss_frac : ((K : ℝ) ^ 2 - ((goodBoxLV η K t r).card : ℝ)) / (K : ℝ) ^ 2 ≤ 8 / (K : ℝ))
    (a2p : Fin K × Fin K → ℝ)
    (ha2_bnd : ∀ p ∈ goodBoxLV η K t r, 0 ≤ a2p p ∧ a2p p ≤ 600)
    (ha2_eq : ∀ p ∈ goodBoxLV η K t r,
      η + (GLVP1 (wCoord η K t (r + 1) p.1.1 + η) (zCoord η K t (r + 1) p.2.1 + η) -
           GLVP1 (wCoord η K t (r + 1) p.1.1) (zCoord η K t (r + 1) p.2.1)) = η * a2p p) :
    let GSet := goodBoxLV η K t r
    let a2_avg : ℝ := (1 / (GSet.card : ℝ)) * ∑ p ∈ GSet, a2p p
    η * a2_avg - (δLV * η / 2) ≤
      η + (GDiscLV η K (t + 1) (r + 1) - GDiscLV η K t (r + 1)) -
        (2 * aM) * |(GDiscLV η K (t + 1) (r + 1) - GDiscLV η K t (r + 1)) -
                    (FDiscLV η K (t + 1) (r + 1) - FDiscLV η K t (r + 1))| := by
  dsimp only
  set GSet := goodBoxLV η K t r
  set NG : ℝ := (GSet.card : ℝ)
  set NK : ℝ := (K : ℝ) ^ 2
  set a2_avg : ℝ := (1 / NG) * ∑ p ∈ GSet, a2p p
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKsq_pos : (0 : ℝ) < NK := sq_pos_of_pos hKpos
  have hinvNG_nn : 0 ≤ 1 / NG := div_nonneg zero_le_one (le_of_lt hNG_pos)
  have hinvNK_nn : 0 ≤ 1 / NK := div_nonneg zero_le_one (le_of_lt hKsq_pos)
  have h2η_le : 2 * η ≤ hLV := by norm_num [hLV]; linarith
  have ha2_nn : 0 ≤ a2_avg := mul_nonneg hinvNG_nn (Finset.sum_nonneg (fun p hp => (ha2_bnd p hp).1))
  have ha2_avg_le : a2_avg ≤ 600 := by
    have hsum : ∑ p ∈ GSet, a2p p ≤ ∑ _p ∈ GSet, (600 : ℝ) := Finset.sum_le_sum (fun p hp => (ha2_bnd p hp).2)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    calc a2_avg ≤ (1 / NG) * (NG * 600) := mul_le_mul_of_nonneg_left hsum hinvNG_nn
      _ = 600 := by field_simp [ne_of_gt hNG_pos]
  have hmain_ge : (NG / NK) * (η * a2_avg) ≤ η + (GDiscLV η K (t + 1) (r + 1) - GDiscLV η K t (r + 1)) := by
    have hcard : ((Finset.univ : Finset (Fin K × Fin K)).card : ℝ) = NK := by simp [NK, sq]
    have hEq : η + (GDiscLV η K (t + 1) (r + 1) - GDiscLV η K t (r + 1)) =
        (1 / NK) * ∑ q : Fin K × Fin K,
          (η + (GLVP1 (wCoord η K (t + 1) (r + 1) q.1.1) (zCoord η K (t + 1) (r + 1) q.2.1) -
                GLVP1 (wCoord η K t (r + 1) q.1.1) (zCoord η K t (r + 1) q.2.1))) := by
      unfold GDiscLV
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
      field_simp [ne_of_gt hKsq_pos]; ring
    rw [hEq]
    have hnn : ∀ q : Fin K × Fin K,
        0 ≤ η + (GLVP1 (wCoord η K (t + 1) (r + 1) q.1.1) (zCoord η K (t + 1) (r + 1) q.2.1) -
                 GLVP1 (wCoord η K t (r + 1) q.1.1) (zCoord η K t (r + 1) q.2.1)) := by
      intro q
      have hT1 := coord_inTriLV hη_pos hK10 hKη hTη (t := t) (r := r + 1) (by omega) (by omega) q.1.2 q.2.2
      have hT2 := coord_inTriLV hη_pos hK10 hKη hTη (t := t + 1) (r := r + 1) (by omega) (by omega) q.1.2 q.2.2
      have hw : wCoord η K (t + 1) (r + 1) q.1.1 = wCoord η K t (r + 1) q.1.1 + η := by unfold wCoord; push_cast; ring
      have hz : zCoord η K (t + 1) (r + 1) q.2.1 = zCoord η K t (r + 1) q.2.1 + η := by unfold zCoord; push_cast; ring
      rw [hw, hz]; exact glvp1_step_wz_ge hT1 (hw ▸ hz ▸ hT2) hη_pos h2η_le
    have hsum_ge : ∑ p ∈ GSet, (η * a2p p) ≤
        ∑ q : Fin K × Fin K,
          (η + (GLVP1 (wCoord η K (t + 1) (r + 1) q.1.1) (zCoord η K (t + 1) (r + 1) q.2.1) -
                GLVP1 (wCoord η K t (r + 1) q.1.1) (zCoord η K t (r + 1) q.2.1))) := by
      calc ∑ p ∈ GSet, (η * a2p p)
          = ∑ p ∈ GSet, (η + (GLVP1 (wCoord η K (t + 1) (r + 1) p.1.1) (zCoord η K (t + 1) (r + 1) p.2.1) -
                              GLVP1 (wCoord η K t (r + 1) p.1.1) (zCoord η K t (r + 1) p.2.1))) :=
            Finset.sum_congr rfl (fun p hp => by
              have hw : wCoord η K (t + 1) (r + 1) p.1.1 = wCoord η K t (r + 1) p.1.1 + η := by unfold wCoord; push_cast; ring
              have hz : zCoord η K (t + 1) (r + 1) p.2.1 = zCoord η K t (r + 1) p.2.1 + η := by unfold zCoord; push_cast; ring
              rw [hw, hz]; exact (ha2_eq p hp).symm)
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg hnn
    have hEqL : (NG / NK) * (η * a2_avg) = (1 / NK) * ∑ p ∈ GSet, (η * a2p p) := by
      rw [← Finset.mul_sum]; simp only [a2_avg]; field_simp [ne_of_gt hNG_pos, ne_of_gt hKsq_pos]; ring
    rw [hEqL]; exact mul_le_mul_of_nonneg_left hsum_ge hinvNK_nn
  have hloss := loss_scale_bound_lv hKsq_pos hη_pos hKpos (by norm_num : (0 : ℝ) ≤ 1) ha2_nn ha2_avg_le hNG_le_NK hloss_frac
  rw [one_mul] at hloss
  have hst := disc_step_lv_bounds hη_pos hK10 hKη hTη ht hr
  have habs_le : |(GDiscLV η K (t + 1) (r + 1) - GDiscLV η K t (r + 1)) -
                  (FDiscLV η K (t + 1) (r + 1) - FDiscLV η K t (r + 1))| ≤ 602 * η := by
    have htri := abs_sub (GDiscLV η K (t + 1) (r + 1) - GDiscLV η K t (r + 1))
                         (FDiscLV η K (t + 1) (r + 1) - FDiscLV η K t (r + 1))
    linarith [hst.2.2.2.1.2, hst.2.1.2]
  have hcorr_le : (2 * aM) * |(GDiscLV η K (t + 1) (r + 1) - GDiscLV η K t (r + 1)) -
                              (FDiscLV η K (t + 1) (r + 1) - FDiscLV η K t (r + 1))| ≤ 4000 * η ^ 3 := by
    have h1 := mul_le_mul (by linarith : 2 * aM ≤ (64 / 10 : ℝ) * η ^ 2) habs_le (abs_nonneg _) (by positivity)
    nlinarith only [h1, hη_pos, sq_nonneg η]
  have h4800K : 8 * 1 * 600 / (K : ℝ) ≤ (3 : ℝ) / 100000 := by
    rw [div_le_div_iff₀ hKpos (by norm_num)]; linarith
  have h4800Kη : (8 * 1 * 600 / (K : ℝ)) * η ≤ ((3 : ℝ) / 100000) * η :=
    mul_le_mul_of_nonneg_right h4800K (le_of_lt hη_pos)
  have hη_sq : η ^ 2 ≤ 1 / (4 * (10 ^ 22 : ℝ)) := by nlinarith only [hη_pos, hη_le]
  have h4000η3 : 4000 * η ^ 3 ≤ ((1 : ℝ) / 100000) * η := by nlinarith only [hη_pos, hη_sq]
  norm_num [δLV] at *
  linarith

private lemma discrete_box_lv_goal_hgap
    {K T_max t r : Nat} {η aM : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * (10 ^ 11 : ℝ)))
    (hK10 : 10 ≤ K) (hKr_ge : (16 * 10 ^ 7 : ℝ) ≤ (K : ℝ))
    (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 1200)
    (hTη : (T_max : ℝ) * η ≤ (3197 : ℝ) / 1000)
    (ht : t < T_max) (hr : r ≤ t)
    (haM_le : aM ≤ (32 / 10 : ℝ) * η ^ 2)
    (hNG_pos : 0 < ((goodBoxLV η K t r).card : ℝ))
    (hNG_le_NK : ((goodBoxLV η K t r).card : ℝ) ≤ (K : ℝ) ^ 2)
    (hloss_frac : ((K : ℝ) ^ 2 - ((goodBoxLV η K t r).card : ℝ)) / (K : ℝ) ^ 2 ≤ 8 / (K : ℝ)) :
    let GSet := goodBoxLV η K t r
    let wp : Fin K × Fin K → ℝ := fun p => wCoord η K t (r + 1) p.1.1
    let zp : Fin K × Fin K → ℝ := fun p => zCoord η K t (r + 1) p.2.1
    let Γ_ref : ℝ := (1 / (GSet.card : ℝ)) * ∑ p ∈ GSet, (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p))
    Real.sqrt aM * max |(FDiscLV η K (t + 1) (r + 1) - GDiscLV η K (t + 1) (r + 1)) - Γ_ref|
                       |(FDiscLV η K t (r + 1) - GDiscLV η K t (r + 1)) - Γ_ref| ≤ δLV * η / 4 := by
  dsimp only
  set GSet := goodBoxLV η K t r
  set wp : Fin K × Fin K → ℝ := fun p => wCoord η K t (r + 1) p.1.1
  set zp : Fin K × Fin K → ℝ := fun p => zCoord η K t (r + 1) p.2.1
  set Γ_ref : ℝ := (1 / (GSet.card : ℝ)) * ∑ p ∈ GSet, (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p))
  set NG : ℝ := (GSet.card : ℝ)
  set NK : ℝ := (K : ℝ) ^ 2
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKsq_pos : (0 : ℝ) < NK := sq_pos_of_pos hKpos
  have hgap_pt : ∀ p : Fin K × Fin K,
      0 ≤ FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p) ∧ FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p) ≤ 27 :=
    fun p => (flvp1_glvp1_value_bounds (coord_inTriLV hη_pos hK10 hKη hTη (t := t) (r := r + 1) (by omega) (by omega) p.1.2 p.2.2)).2.2
  have hdev1 : |(FDiscLV η K t (r + 1) - GDiscLV η K t (r + 1)) - Γ_ref| ≤ 216 / (K : ℝ) := by
    let BSet := Finset.univ \ GSet
    have hsplit : FDiscLV η K t (r + 1) - GDiscLV η K t (r + 1) =
        (1 / NK) * ((∑ p ∈ GSet, (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p))) +
                    (∑ p ∈ BSet, (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p)))) := by
      have h1 : FDiscLV η K t (r + 1) - GDiscLV η K t (r + 1) =
          (1 / NK) * ∑ p : Fin K × Fin K, (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p)) := by
        unfold FDiscLV GDiscLV; rw [Finset.sum_sub_distrib]; ring
      rw [h1, ← Finset.sum_sdiff (Finset.subset_univ GSet), add_comm]
    have hSG0 : 0 ≤ ∑ p ∈ GSet, (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p)) :=
      Finset.sum_nonneg (fun p _ => (hgap_pt p).1)
    have hSG27 : ∑ p ∈ GSet, (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p)) ≤ 27 * NG := by
      calc _ ≤ ∑ _p ∈ GSet, (27 : ℝ) := Finset.sum_le_sum (fun p _ => (hgap_pt p).2)
        _ = 27 * NG := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hSB0 : 0 ≤ ∑ p ∈ BSet, (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p)) :=
      Finset.sum_nonneg (fun p _ => (hgap_pt p).1)
    have hBcard : (BSet.card : ℝ) = NK - NG := by
      have hc : BSet.card + GSet.card = K * K := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ GSet)
        simpa [BSet] using this
      have hcr : (BSet.card : ℝ) + NG = NK := by
        have : ((BSet.card + GSet.card : Nat) : ℝ) = ((K * K : Nat) : ℝ) := by exact_mod_cast hc
        push_cast at this; simp only [NG, NK, sq]; linarith
      linarith
    have hSB27 : ∑ p ∈ BSet, (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p)) ≤ 27 * (NK - NG) := by
      calc _ ≤ ∑ _p ∈ BSet, (27 : ℝ) := Finset.sum_le_sum (fun p _ => (hgap_pt p).2)
        _ = 27 * (NK - NG) := by rw [Finset.sum_const, nsmul_eq_mul, hBcard, mul_comm]
    rw [hsplit]
    exact subset_avg_gap_bound_lv hNG_pos hKsq_pos hNG_le_NK hloss_frac hSG0 hSG27 hSB0 hSB27
  have hst := disc_step_lv_bounds hη_pos hK10 hKη hTη ht hr
  have hstep_gap : |(FDiscLV η K (t + 1) (r + 1) - GDiscLV η K (t + 1) (r + 1)) -
                    (FDiscLV η K t (r + 1) - GDiscLV η K t (r + 1))| ≤ 602 * η := by
    have heq : (FDiscLV η K (t + 1) (r + 1) - GDiscLV η K (t + 1) (r + 1)) -
               (FDiscLV η K t (r + 1) - GDiscLV η K t (r + 1)) =
               (FDiscLV η K (t + 1) (r + 1) - FDiscLV η K t (r + 1)) -
               (GDiscLV η K (t + 1) (r + 1) - GDiscLV η K t (r + 1)) := by ring
    rw [heq]
    have htri := abs_sub (FDiscLV η K (t + 1) (r + 1) - FDiscLV η K t (r + 1))
                         (GDiscLV η K (t + 1) (r + 1) - GDiscLV η K t (r + 1))
    linarith [hst.2.1.2, hst.2.2.2.1.2]
  have hdev2 : |(FDiscLV η K (t + 1) (r + 1) - GDiscLV η K (t + 1) (r + 1)) - Γ_ref| ≤
      216 / (K : ℝ) + 602 * η := by
    have heq : (FDiscLV η K (t + 1) (r + 1) - GDiscLV η K (t + 1) (r + 1)) - Γ_ref =
        ((FDiscLV η K (t + 1) (r + 1) - GDiscLV η K (t + 1) (r + 1)) -
         (FDiscLV η K t (r + 1) - GDiscLV η K t (r + 1))) +
        ((FDiscLV η K t (r + 1) - GDiscLV η K t (r + 1)) - Γ_ref) := by ring
    rw [heq]
    exact le_trans (abs_add_le _ _) (by linarith)
  have hmax_le : max |(FDiscLV η K (t + 1) (r + 1) - GDiscLV η K (t + 1) (r + 1)) - Γ_ref|
                     |(FDiscLV η K t (r + 1) - GDiscLV η K t (r + 1)) - Γ_ref| ≤
      216 / (K : ℝ) + 602 * η := max_le hdev2 (by linarith)
  have hsqrt_le : Real.sqrt aM ≤ 2 * η := by
    calc Real.sqrt aM ≤ Real.sqrt ((2 * η) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [haM_le, sq_nonneg η])
      _ = 2 * η := Real.sqrt_sq (by linarith)
  have h216K : 216 / (K : ℝ) ≤ (2 : ℝ) / 1000000 := by
    rw [div_le_div_iff₀ hKpos (by norm_num)]; linarith
  have h602η : 602 * η ≤ (1 : ℝ) / 1000000 := by linarith
  have hsum_le : 216 / (K : ℝ) + 602 * η ≤ (3 : ℝ) / 1000000 := by linarith
  have hmax_nn : 0 ≤ max |(FDiscLV η K (t + 1) (r + 1) - GDiscLV η K (t + 1) (r + 1)) - Γ_ref|
                         |(FDiscLV η K t (r + 1) - GDiscLV η K t (r + 1)) - Γ_ref| :=
    le_trans (abs_nonneg _) (le_max_left _ _)
  have hprod : Real.sqrt aM * max |(FDiscLV η K (t + 1) (r + 1) - GDiscLV η K (t + 1) (r + 1)) - Γ_ref|
                                  |(FDiscLV η K t (r + 1) - GDiscLV η K t (r + 1)) - Γ_ref| ≤
      (2 * η) * ((3 : ℝ) / 1000000) :=
    mul_le_mul hsqrt_le (le_trans hmax_le hsum_le) hmax_nn (by linarith)
  norm_num [δLV] at *; linarith

/-- Master discrete-box perturbation budget theorem for Adaptive Las Vegas (`|Y| ≥ 10^{34}`). -/
private theorem discrete_box_lv_budgets
    {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {K T_max t r : Nat} {η : ℝ}
    (hM_big : (10 ^ 34 : ℝ) ≤ (Fintype.card Y : ℝ))
    (hη_pos : 0 < η) (hη_cube : η ^ 3 * (Fintype.card Y : ℝ) = 1)
    (hη_le : η ≤ 1 / (2 * (10 ^ 11 : ℝ)))
    (hK_ge : 16 * 10 ^ 7 ≤ K)
    (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 1200)
    (hTη : (T_max : ℝ) * η ≤ (3197 : ℝ) / 1000)
    (ht : t < T_max) (hr : r ≤ t) (Aset : Finset Y) (hA : Aset.card ≤ r) :
    let M : ℝ := (Fintype.card Y : ℝ)
    let aM : ℝ := (Aset.card : ℝ) / M
    ∃ a0 a1 a2 w_pt Γ_ref : ℝ,
      (∀ y0 y1 y2 : ℝ, δLV * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
        a0 * y0 ^ 2 + a1 * y1 ^ 2 + a2 * y2 ^ 2 - 2 * w_pt * y0 * y2 + 2 * w_pt * y1 * y2) ∧
      (Real.sqrt aM * |Γ_ref| ≤ Real.sqrt 2 * η * w_pt) ∧
      (2 * η * a0 - (δLV * η / 2) ≤
        η + (FDiscLV η K (t + 1) (r + 1) - FDiscLV η K t r) - aM * (FDiscLV η K (t + 1) (r + 1) - GDiscLV η K (t + 1) (r + 1))) ∧
      (2 * η * a1 - (δLV * η / 2) ≤
        η + (FDiscLV η K (t + 1) r - FDiscLV η K t (r + 1)) + aM * (FDiscLV η K t (r + 1) - GDiscLV η K t (r + 1))) ∧
      (η * a2 - (δLV * η / 2) ≤
        η + (GDiscLV η K (t + 1) (r + 1) - GDiscLV η K t (r + 1)) -
        (2 * aM) * |(GDiscLV η K (t + 1) (r + 1) - GDiscLV η K t (r + 1)) - (FDiscLV η K (t + 1) (r + 1) - FDiscLV η K t (r + 1))|) ∧
      (Real.sqrt aM * max |(FDiscLV η K (t + 1) (r + 1) - GDiscLV η K (t + 1) (r + 1)) - Γ_ref|
                          |(FDiscLV η K t (r + 1) - GDiscLV η K t (r + 1)) - Γ_ref| ≤ δLV * η / 4) := by
  classical
  dsimp only
  set M : ℝ := (Fintype.card Y : ℝ)
  set aM : ℝ := (Aset.card : ℝ) / M
  have hM_pos : 0 < M := by linarith
  have hK10 : 10 ≤ K := by omega
  have hKr_ge : (16 * 10 ^ 7 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKsq_pos : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hKpos
  set GSet := goodBoxLV η K t r
  have hbad_le : (Finset.univ \ GSet).card ≤ 8 * K := goodBoxLV_bad_card_le hη_pos hK10 hKη hr
  have hG_add_B : (Finset.univ \ GSet).card + GSet.card = K * K := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ GSet); simpa using this
  have hNG_pos : 0 < (GSet.card : ℝ) := by
    have hgt : 0 < GSet.card := by nlinarith only [hbad_le, hG_add_B, hK_ge]
    exact_mod_cast hgt
  have hNG_le_NK : (GSet.card : ℝ) ≤ (K : ℝ) ^ 2 := by
    have h1 : ((GSet.card : Nat) : ℝ) ≤ ((K * K : Nat) : ℝ) := by exact_mod_cast (by omega : GSet.card ≤ K * K)
    simpa [sq] using h1
  have hloss_frac : ((K : ℝ) ^ 2 - (GSet.card : ℝ)) / (K : ℝ) ^ 2 ≤ 8 / (K : ℝ) := by
    have hdiff : (K : ℝ) ^ 2 - (GSet.card : ℝ) ≤ 8 * (K : ℝ) := by
      have h1 : ((Finset.univ \ GSet).card : ℝ) + (GSet.card : ℝ) = (K : ℝ) ^ 2 := by
        have h2 : (((Finset.univ \ GSet).card + GSet.card : Nat) : ℝ) = ((K * K : Nat) : ℝ) := by exact_mod_cast hG_add_B
        push_cast at h2; simpa [sq] using h2
      have hbad_r : ((Finset.univ \ GSet).card : ℝ) ≤ 8 * (K : ℝ) := by exact_mod_cast hbad_le
      linarith
    calc ((K : ℝ) ^ 2 - (GSet.card : ℝ)) / (K : ℝ) ^ 2
        ≤ (8 * (K : ℝ)) / (K : ℝ) ^ 2 := div_le_div_of_nonneg_right hdiff (le_of_lt hKsq_pos)
      _ = 8 / (K : ℝ) := by field_simp [ne_of_gt hKpos]; ring
  let wp : Fin K × Fin K → ℝ := fun p => wCoord η K t (r + 1) p.1.1
  let zp : Fin K × Fin K → ℝ := fun p => zCoord η K t (r + 1) p.2.1
  have hex_good : ∀ p ∈ GSet,
      ∃ a : ℝ × ℝ × ℝ,
        let w_pt : ℝ := Real.sqrt ((wp p - zp p) / 4) * (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p))
        (0 ≤ a.1 ∧ a.1 ≤ 1) ∧ (0 ≤ a.2.1 ∧ a.2.1 ≤ 3 / 2) ∧ (0 ≤ a.2.2 ∧ a.2.2 ≤ 600) ∧
        (η + (FLVP1 (wp p + 2 * η) (zp p) - FLVP1 (wp p) (zp p)) = 2 * η * a.1) ∧
        (η + (FLVP1 (wp p) (zp p + 2 * η) - FLVP1 (wp p) (zp p)) = 2 * η * a.2.1) ∧
        (η + (GLVP1 (wp p + η) (zp p + η) - GLVP1 (wp p) (zp p)) = η * a.2.2) ∧
        (∀ y0 y1 y2 : ℝ, δLV * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
          a.1 * y0 ^ 2 + a.2.1 * y1 ^ 2 + a.2.2 * y2 ^ 2 - 2 * w_pt * y0 * y2 + 2 * w_pt * y1 * y2) := by
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).2
    have hT0 := coord_inTriLV hη_pos hK10 hKη hTη (t := t) (r := r + 1) (by omega) (by omega) p.1.2 p.2.2
    have hzw2 : zp p + 2 * η ≤ wp p := by
      simp only [wp, zp, wCoord, zCoord]
      have hjr : (p.2.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast p.2.2
      have : ((t : ℝ) - ((r + 1 : Nat) : ℝ) + (K : ℝ) + (p.2.1 : ℝ)) + 2 ≤
          ((t + (r + 1) + 2 * K + 2 + p.1.1 : Nat) : ℝ) := by push_cast; linarith
      nlinarith only [this, hη_pos]
    have hsum2 : wp p + zp p + 2 * η ≤ 2 * TLV := by
      have hTnext := coord_inTriLV hη_pos hK10 hKη hTη (t := t + 1) (r := r + 1) (by omega) (by omega) p.1.2 p.2.2
      have heq : wp p + zp p + 2 * η = wCoord η K (t + 1) (r + 1) p.1.1 + zCoord η K (t + 1) (r + 1) p.2.1 := by
        simp only [wp, zp, wCoord, zCoord]; push_cast; ring
      rw [heq]; exact hTnext.2.2
    exact nonseam_four_point_real_lv hη_pos hT0.1 hzw2 hsum2 hmem.2.2.1 hmem.2.2.2.1 hmem.2.2.2.2
  let pick : Fin K × Fin K → ℝ × ℝ × ℝ := fun p =>
    if hp : p ∈ GSet then Classical.choose (hex_good p hp) else (0, 0, 0)
  have hpick : ∀ p (hp : p ∈ GSet),
      let a := pick p
      let w_pt : ℝ := Real.sqrt ((wp p - zp p) / 4) * (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p))
      (0 ≤ a.1 ∧ a.1 ≤ 1) ∧ (0 ≤ a.2.1 ∧ a.2.1 ≤ 3 / 2) ∧ (0 ≤ a.2.2 ∧ a.2.2 ≤ 600) ∧
      (η + (FLVP1 (wp p + 2 * η) (zp p) - FLVP1 (wp p) (zp p)) = 2 * η * a.1) ∧
      (η + (FLVP1 (wp p) (zp p + 2 * η) - FLVP1 (wp p) (zp p)) = 2 * η * a.2.1) ∧
      (η + (GLVP1 (wp p + η) (zp p + η) - GLVP1 (wp p) (zp p)) = η * a.2.2) ∧
      (∀ y0 y1 y2 : ℝ, δLV * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
        a.1 * y0 ^ 2 + a.2.1 * y1 ^ 2 + a.2.2 * y2 ^ 2 - 2 * w_pt * y0 * y2 + 2 * w_pt * y1 * y2) := by
    intro p hp; simp only [pick, dif_pos hp]; exact Classical.choose_spec (hex_good p hp)
  have haM_nn : 0 ≤ aM := div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos)
  have haM_le : aM ≤ (32 / 10 : ℝ) * η ^ 2 := by
    have hAT : (Aset.card : ℝ) ≤ (T_max : ℝ) := by exact_mod_cast (by omega : Aset.card ≤ T_max)
    have hinvM : (1 : ℝ) / M = η ^ 3 := by rw [div_eq_iff (ne_of_gt hM_pos)]; linarith
    have hATη : (Aset.card : ℝ) * η ≤ (32 / 10 : ℝ) := by
      have h1 : (Aset.card : ℝ) * η ≤ (T_max : ℝ) * η := mul_le_mul_of_nonneg_right hAT (le_of_lt hη_pos)
      linarith
    calc aM = (Aset.card : ℝ) * (1 / M) := by ring
      _ = (Aset.card : ℝ) * η ^ 3 := by rw [hinvM]
      _ = ((Aset.card : ℝ) * η) * η ^ 2 := by ring
      _ ≤ (32 / 10 : ℝ) * η ^ 2 := mul_le_mul_of_nonneg_right hATη (sq_nonneg η)
  refine ⟨(1 / (GSet.card : ℝ)) * ∑ p ∈ GSet, (pick p).1,
          (1 / (GSet.card : ℝ)) * ∑ p ∈ GSet, (pick p).2.1,
          (1 / (GSet.card : ℝ)) * ∑ p ∈ GSet, (pick p).2.2,
          (1 / (GSet.card : ℝ)) * ∑ p ∈ GSet, (Real.sqrt ((wp p - zp p) / 4) * (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p))),
          (1 / (GSet.card : ℝ)) * ∑ p ∈ GSet, (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p)),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact avg_psd_3x3_lv GSet hNG_pos (fun p => (pick p).1) (fun p => (pick p).2.1) (fun p => (pick p).2.2)
      (fun p => Real.sqrt ((wp p - zp p) / 4) * (FLVP1 (wp p) (zp p) - GLVP1 (wp p) (zp p)))
      (fun p hp => (hpick p hp).2.2.2.2.2.2)
  · exact discrete_box_lv_goal_coupling hM_pos hη_pos hη_cube hK10 hKη hTη ht hr hA GSet hNG_pos
  · exact discrete_box_lv_goal_h00 hη_pos hη_le hK10 hKr_ge hKη hTη ht hr haM_le hNG_pos hNG_le_NK hloss_frac
      (fun p => (pick p).1) (fun p hp => (hpick p hp).1) (fun p hp => (hpick p hp).2.2.2.1)
  · exact discrete_box_lv_goal_h11 hη_pos hη_le hK10 hKr_ge hKη hTη ht hr haM_nn hNG_pos hNG_le_NK hloss_frac
      (fun p => (pick p).2.1) (fun p hp => (hpick p hp).2.1) (fun p hp => (hpick p hp).2.2.2.2.1)
  · exact discrete_box_lv_goal_h22 hη_pos hη_le hK10 hKr_ge hKη hTη ht hr haM_nn haM_le hNG_pos hNG_le_NK hloss_frac
      (fun p => (pick p).2.2) (fun p hp => (hpick p hp).2.2.1) (fun p hp => (hpick p hp).2.2.2.2.2.1)
  · exact discrete_box_lv_goal_hgap hη_pos hη_le hK10 hKr_ge hKη hTη ht hr haM_le hNG_pos hNG_le_NK hloss_frac

/-! ### Part 4: Hypothesis-Free Phase-Oracle Adaptive Las Vegas Bound -/

private lemma global_comp_norm_sq_eq {A X Y : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] (φ : GlobalState A X Y) :
    ∑ a : A, ∑ x : X, ∑ c : Y, ∑ D : X → Option Y, ‖allSlotsComp (fun H => φ ⟨a, x, c, H⟩) D‖ ^ 2 =
      ∑ s : A × X × Y × (X → Y), ‖φ s‖ ^ 2 := by
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro a _
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro x _
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro c _
  have h1 := compMap_norm_sq X (fun H => φ ⟨a, x, c, H⟩)
  simpa only [compMap_eq_allSlotsComp] using h1

/-- Hypothesis-free phase-oracle Adaptive Las Vegas bound for any finite alphabet `|Y| ≥ 10^{34}`
    and any balanced `±1`-character family `χ`. -/
theorem unconditional_las_vegas_1500_phase_qrom
    {A X Y : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (hM_big : (10 ^ 34 : ℝ) ≤ (Fintype.card Y : ℝ))
    (χ : Y → Y → ℝ)
    (hχ_sq : ∀ c y, χ c y ^ 2 = 1)
    (hχ_bal : ∀ c, (∀ y, χ c y = 1) ∨ (∑ y : Y, χ c y = 0))
    (U_init : Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (stop : Nat → A → Prop) [∀ t, DecidablePred (stop t)]
    (v₀ : AlgIdx A X Y → ℂ) (hv₀ : ∑ p : AlgIdx A X Y, ‖v₀ p‖ ^ 2 = 1) :
    let M : ℝ := (Fintype.card Y : ℝ)
    let T_max : Nat := Nat.floor ((3197 / 1000 : ℝ) * M ^ ((1 : ℝ) / 3))
    let ψ := execAdaptiveQROM χ U stop (applyAlgUnitary U_init (uniformInitState v₀))
    (15017 / 10000 : ℝ) * M ^ ((1 : ℝ) / 3) ≤
      (∑ t ∈ Finset.range T_max, ∑ s : A × X × Y × (X → Y), ‖contProj (stop t) (ψ t) s‖ ^ 2) +
      ((15056747 / 10000000 : ℝ) * M ^ ((1 : ℝ) / 3)) *
        ∑ t ∈ Finset.range T_max,
          ((∑ s : A × X × Y × (X → Y), ‖stopProj (stop t) (ψ t) s‖ ^ 2) -
            compCollisionProb (stopProj (stop t) (ψ t))) := by
  classical
  dsimp only
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := by linarith
  set s3 : ℝ := M ^ ((1 : ℝ) / 3)
  have hs3_pos : 0 < s3 := Real.rpow_pos_of_pos hM_pos _
  have hs3_cube : s3 ^ 3 = M := by
    simp only [s3]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hM_pos)]
    norm_num
  have hs3_ge : 2 * (10 ^ 11 : ℝ) ≤ s3 := by
    by_contra hlt; push_neg at hlt
    have hcube : s3 ^ 3 < (2 * (10 ^ 11 : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hlt (le_of_lt hs3_pos) (by norm_num)
    rw [hs3_cube] at hcube
    have hM_big' : (10 ^ 34 : ℝ) ≤ M := hM_big
    norm_num at hM_big' hcube; linarith
  set η : ℝ := 1 / s3
  have hη_pos : 0 < η := one_div_pos.mpr hs3_pos
  have hinv_η : 1 / η = s3 := by simp only [η, one_div_one_div]
  have hη_cube : η ^ 3 * M = 1 := by
    simp only [η, one_div, inv_pow, ← hs3_cube]
    field_simp [ne_of_gt hs3_pos]
  have hη_le : η ≤ 1 / (2 * (10 ^ 11 : ℝ)) := one_div_le_one_div_of_le (by positivity) hs3_ge
  set K : Nat := Nat.floor (((1 : ℝ) / 1200) / η) - 4
  have hfl_ge : 16 * 10 ^ 7 + 4 ≤ Nat.floor (((1 : ℝ) / 1200) / η) := by
    rw [Nat.le_floor_iff (by positivity)]
    have h1 : ((1 : ℝ) / 1200) / η = s3 / 1200 := by simp only [η]; field_simp [ne_of_gt hs3_pos]
    rw [h1]; push_cast; linarith
  have hK_ge : 16 * 10 ^ 7 ≤ K := by omega
  have hK10 : 10 ≤ K := by omega
  have hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 1200 := by
    have hK4_eq : K + 4 = Nat.floor (((1 : ℝ) / 1200) / η) := by omega
    rw [hK4_eq]
    exact (le_div_iff₀ hη_pos).mp (Nat.floor_le (by positivity))
  have hKη_lo : (1 : ℝ) / 1200 - 5 * η ≤ (K : ℝ) * η := by
    have hlt := Nat.lt_floor_add_one (((1 : ℝ) / 1200) / η)
    have hK5 : ((Nat.floor (((1 : ℝ) / 1200) / η) : ℝ) + 1) = (K : ℝ) + 5 := by
      have h4 : K + 4 = Nat.floor (((1 : ℝ) / 1200) / η) := by omega
      rw [← h4]; push_cast; ring
    rw [hK5, div_lt_iff₀ hη_pos] at hlt
    linarith
  set T_max : Nat := Nat.floor ((3197 / 1000 : ℝ) * s3)
  have hTη : (T_max : ℝ) * η ≤ (3197 : ℝ) / 1000 := by
    have h1 : (T_max : ℝ) ≤ (3197 / 1000 : ℝ) * s3 := Nat.floor_le (by positivity)
    have h2 : (T_max : ℝ) * η = (T_max : ℝ) / s3 := by simp only [η]; ring
    rw [h2, div_le_iff₀ hs3_pos]; exact h1
  have hTη_lo : (3197 : ℝ) / 1000 - η ≤ (T_max : ℝ) * η := by
    have hlt := Nat.lt_floor_add_one ((3197 / 1000 : ℝ) * s3)
    have hmul := mul_lt_mul_of_pos_right hlt hη_pos
    have hr : (3197 / 1000 : ℝ) * s3 * η = (3197 : ℝ) / 1000 := by
      simp only [η]; field_simp [ne_of_gt hs3_pos]; ring
    linarith
  -- Step 1: Discharge `h_step` of `end_to_end_las_vegas_T_query_bound_supported` on all reachable contexts `ctxSize d ≤ t`
  have hstep_all : ∀ t < T_max, ∀ x : X, ∀ c : Y, ∀ d : CompCtx X Y x, ctxSize d ≤ t → ∀ u : Y → ℝ,
      singleSlotPotReal (fun y => WDiscLV η K t (patchOpt x (some y) d))
        (WDiscLV η K t (patchOpt x none d)) u ≤
      (∑ y : Y, u y ^ 2) +
      singleSlotPotReal (fun y => WDiscLV η K (t + 1) (patchOpt x (some y) d))
        (WDiscLV η K (t + 1) (patchOpt x none d)) (fun y => χ c y * u y) := by
    intro t ht x c d hctx u
    set r := ctxSize d
    have hstep_d := disc_step_lv_bounds hη_pos hK10 hKη hTη ht hctx
    have hdb_none : dbSize (patchOpt x none d) = r := dbSize_patchOpt_none x d
    have hdb_some : ∀ y : Y, dbSize (patchOpt x (some y) d) = r + 1 := fun y => dbSize_patchOpt_some x y d
    have hη_ne : η ≠ 0 := ne_of_gt hη_pos
    by_cases hcoll_ctx : has2CollCtx d
    · -- Case 0: context `d` already contains a 2-collision (`A = ∅`, constant `GDiscLV / η`)
      have hb_eq : WDiscLV η K t (patchOpt x none d) = GDiscLV η K t r / η := by
        unfold WDiscLV; rw [if_pos ((has2Coll_patchOpt_none x d).mpr hcoll_ctx), hdb_none, if_pos (by omega)]
      have hb'_eq : WDiscLV η K (t + 1) (patchOpt x none d) = GDiscLV η K (t + 1) r / η := by
        unfold WDiscLV; rw [if_pos ((has2Coll_patchOpt_none x d).mpr hcoll_ctx), hdb_none, if_pos (by omega)]
      have hd_eq : (fun y => WDiscLV η K t (patchOpt x (some y) d)) = fun _ => GDiscLV η K t (r + 1) / η := by
        funext y; unfold WDiscLV
        rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inl hcoll_ctx)), hdb_some y, if_pos (by omega)]
      have hd'_eq : (fun y => WDiscLV η K (t + 1) (patchOpt x (some y) d)) = fun _ => GDiscLV η K (t + 1) (r + 1) / η := by
        funext y; unfold WDiscLV
        rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inl hcoll_ctx)), hdb_some y, if_pos (by omega)]
      rw [hb_eq, hb'_eq, hd_eq, hd'_eq]
      rcases hχ_bal c with htriv | hbal
      · have hcu : (fun y => χ c y * u y) = (fun y => 1 * u y) := by funext y; rw [htriv y]
        rw [hcu]
        have h1 : GDiscLV η K t r / η ≤ 1 + GDiscLV η K (t + 1) r / η := by
          rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hη_pos]
          have : η * (1 + GDiscLV η K (t + 1) r / η - GDiscLV η K t r / η) =
              η + (GDiscLV η K (t + 1) r - GDiscLV η K t r) := by field_simp [hη_ne]; ring
          rw [this]; exact hstep_d.2.2.1.1
        have h2 : GDiscLV η K t (r + 1) / η ≤ 1 + GDiscLV η K (t + 1) (r + 1) / η := by
          rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hη_pos]
          have : η * (1 + GDiscLV η K (t + 1) (r + 1) / η - GDiscLV η K t (r + 1) / η) =
              η + (GDiscLV η K (t + 1) (r + 1) - GDiscLV η K t (r + 1)) := by field_simp [hη_ne]; ring
          rw [this]; exact hstep_d.2.2.2.1.1
        simpa using singleSlotPotReal_c0_lv (∅ : Finset Y)
          (GDiscLV η K t r / η) (GDiscLV η K t (r + 1) / η) (GDiscLV η K t (r + 1) / η)
          (GDiscLV η K (t + 1) r / η) (GDiscLV η K (t + 1) (r + 1) / η) (GDiscLV η K (t + 1) (r + 1) / η)
          h1 h2 h2 u
      · have hcard0 : 2 * (∅ : Finset Y).card < Fintype.card Y := by simp [Fintype.card_pos]
        rcases singleSlotPotReal_exact_4x4_lv (∅ : Finset Y) (χ c) (hχ_sq c) hbal hcard0
            (GDiscLV η K t r / η) (GDiscLV η K t (r + 1) / η) (GDiscLV η K t (r + 1) / η)
            (GDiscLV η K (t + 1) r / η) (GDiscLV η K (t + 1) (r + 1) / η) (GDiscLV η K (t + 1) (r + 1) / η) u
          with ⟨x0, x1, zp, zm, h4⟩
        have hfn : (fun y : Y => if y ∈ (∅ : Finset Y) then GDiscLV η K t (r + 1) / η else GDiscLV η K t (r + 1) / η) =
            (fun _ : Y => GDiscLV η K t (r + 1) / η) := by funext y; simp
        have hfn' : (fun y : Y => if y ∈ (∅ : Finset Y) then GDiscLV η K (t + 1) (r + 1) / η else GDiscLV η K (t + 1) (r + 1) / η) =
            (fun _ : Y => GDiscLV η K (t + 1) (r + 1) / η) := by funext y; simp
        simp only [hfn, hfn', Finset.filter_empty, Finset.card_empty, Nat.cast_zero, add_zero, zero_div,
          zero_mul, sub_zero, sub_self, mul_zero, Real.sqrt_zero, Finset.sum_empty] at h4
        rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hη_pos, h4]
        have h1 : 0 ≤ 1 + (GDiscLV η K (t + 1) (r + 1) / η - GDiscLV η K t r / η) := by
          rw [← mul_nonneg_iff_of_pos_left hη_pos]
          have : η * (1 + (GDiscLV η K (t + 1) (r + 1) / η - GDiscLV η K t r / η)) =
              η + (GDiscLV η K (t + 1) (r + 1) - GDiscLV η K t r) := by field_simp [hη_ne]
          rw [this]; exact hstep_d.2.2.2.2.1
        have h2 : 0 ≤ 1 + (GDiscLV η K (t + 1) r / η - GDiscLV η K t (r + 1) / η) := by
          rw [← mul_nonneg_iff_of_pos_left hη_pos]
          have : η * (1 + (GDiscLV η K (t + 1) r / η - GDiscLV η K t (r + 1) / η)) =
              η + (GDiscLV η K (t + 1) r - GDiscLV η K t (r + 1)) := by field_simp [hη_ne]
          rw [this]; exact hstep_d.2.2.2.2.2
        have h3 : 0 ≤ 1 + (GDiscLV η K (t + 1) (r + 1) / η - GDiscLV η K t (r + 1) / η) := by
          rw [← mul_nonneg_iff_of_pos_left hη_pos]
          have : η * (1 + (GDiscLV η K (t + 1) (r + 1) / η - GDiscLV η K t (r + 1) / η)) =
              η + (GDiscLV η K (t + 1) (r + 1) - GDiscLV η K t (r + 1)) := by field_simp [hη_ne]
          rw [this]; exact hstep_d.2.2.2.1.1
        have hperp : 0 ≤ (1 + GDiscLV η K (t + 1) (r + 1) / η - GDiscLV η K t (r + 1) / η) *
            ∑ y ∈ (∅ : Finset Y)ᶜ, perpProj4D ∅ (χ c) u y ^ 2 :=
          mul_nonneg (by linarith) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        have hinner : 0 ≤
            (1 + (GDiscLV η K (t + 1) (r + 1) / η - GDiscLV η K t r / η)) * x0 ^ 2 +
            (1 + (GDiscLV η K (t + 1) r / η - GDiscLV η K t (r + 1) / η)) * x1 ^ 2 +
            (1 + (GDiscLV η K (t + 1) (r + 1) / η - GDiscLV η K t (r + 1) / η)) * zp ^ 2 +
            (1 + (GDiscLV η K (t + 1) (r + 1) / η - GDiscLV η K t (r + 1) / η)) * zm ^ 2 +
            (1 + GDiscLV η K (t + 1) (r + 1) / η - GDiscLV η K t (r + 1) / η) *
              ∑ y ∈ (∅ : Finset Y)ᶜ, perpProj4D ∅ (χ c) u y ^ 2 := by
          nlinarith only [h1, h2, h3, hperp, sq_nonneg x0, sq_nonneg x1, sq_nonneg zp, sq_nonneg zm]
        exact mul_nonneg (le_of_lt hη_pos) hinner
    · -- Case A: context `d` has no 2-collision yet (`A = ctxValues d`, `A.card ≤ r ≤ t < T_max`)
      let Aset : Finset Y := ctxValues d
      have hA_le_r : Aset.card ≤ r := ctxValues_card_le d
      have hb_eq : WDiscLV η K t (patchOpt x none d) = FDiscLV η K t r / η := by
        unfold WDiscLV; rw [if_neg (mt (has2Coll_patchOpt_none x d).mp hcoll_ctx), hdb_none, if_pos (by omega)]
      have hb'_eq : WDiscLV η K (t + 1) (patchOpt x none d) = FDiscLV η K (t + 1) r / η := by
        unfold WDiscLV; rw [if_neg (mt (has2Coll_patchOpt_none x d).mp hcoll_ctx), hdb_none, if_pos (by omega)]
      have hd_eq : (fun y => WDiscLV η K t (patchOpt x (some y) d)) =
          fun y => if y ∈ Aset then GDiscLV η K t (r + 1) / η else FDiscLV η K t (r + 1) / η := by
        funext y; unfold WDiscLV
        by_cases hy : y ∈ Aset
        · rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inr hy)), hdb_some y, if_pos (by omega), if_pos hy]
        · have hnot : ¬ has2Coll (patchOpt x (some y) d) := by rw [has2Coll_patchOpt_some]; tauto
          rw [if_neg hnot, hdb_some y, if_pos (by omega), if_neg hy]
      have hd'_eq : (fun y => WDiscLV η K (t + 1) (patchOpt x (some y) d)) =
          fun y => if y ∈ Aset then GDiscLV η K (t + 1) (r + 1) / η else FDiscLV η K (t + 1) (r + 1) / η := by
        funext y; unfold WDiscLV
        by_cases hy : y ∈ Aset
        · rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inr hy)), hdb_some y, if_pos (by omega), if_pos hy]
        · have hnot : ¬ has2Coll (patchOpt x (some y) d) := by rw [has2Coll_patchOpt_some]; tauto
          rw [if_neg hnot, hdb_some y, if_pos (by omega), if_neg hy]
      rw [hb_eq, hb'_eq, hd_eq, hd'_eq]
      rcases hχ_bal c with htriv | hbal
      · have hcu : (fun y => χ c y * u y) = (fun y => 1 * u y) := by funext y; rw [htriv y]
        rw [hcu]
        have h1 : FDiscLV η K t r / η ≤ 1 + FDiscLV η K (t + 1) r / η := by
          rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hη_pos]
          have : η * (1 + FDiscLV η K (t + 1) r / η - FDiscLV η K t r / η) =
              η + (FDiscLV η K (t + 1) r - FDiscLV η K t r) := by field_simp [hη_ne]; ring
          rw [this]; exact hstep_d.1.1
        have h2 : FDiscLV η K t (r + 1) / η ≤ 1 + FDiscLV η K (t + 1) (r + 1) / η := by
          rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hη_pos]
          have : η * (1 + FDiscLV η K (t + 1) (r + 1) / η - FDiscLV η K t (r + 1) / η) =
              η + (FDiscLV η K (t + 1) (r + 1) - FDiscLV η K t (r + 1)) := by field_simp [hη_ne]; ring
          rw [this]; exact hstep_d.2.1.1
        have h3 : GDiscLV η K t (r + 1) / η ≤ 1 + GDiscLV η K (t + 1) (r + 1) / η := by
          rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hη_pos]
          have : η * (1 + GDiscLV η K (t + 1) (r + 1) / η - GDiscLV η K t (r + 1) / η) =
              η + (GDiscLV η K (t + 1) (r + 1) - GDiscLV η K t (r + 1)) := by field_simp [hη_ne]; ring
          rw [this]; exact hstep_d.2.2.2.1.1
        exact singleSlotPotReal_c0_lv Aset
          (FDiscLV η K t r / η) (FDiscLV η K t (r + 1) / η) (GDiscLV η K t (r + 1) / η)
          (FDiscLV η K (t + 1) r / η) (FDiscLV η K (t + 1) (r + 1) / η) (GDiscLV η K (t + 1) (r + 1) / η)
          h1 h2 h3 u
      · have h2A_lt : 2 * Aset.card < Fintype.card Y := by
          have h1 : ((2 * Aset.card : Nat) : ℝ) < (Fintype.card Y : ℝ) := by
            have hAT : (Aset.card : ℝ) ≤ (T_max : ℝ) := by exact_mod_cast (by omega : Aset.card ≤ T_max)
            have hT_le : (T_max : ℝ) ≤ (3197 / 1000 : ℝ) * s3 := Nat.floor_le (by positivity)
            have hs2 : (8 : ℝ) ≤ s3 ^ 2 := by nlinarith only [hs3_ge]
            have h2s : 2 * ((3197 / 1000 : ℝ) * s3) < s3 ^ 3 := by nlinarith only [hs2, hs3_pos]
            rw [hs3_cube] at h2s
            have hM_eq : M = (Fintype.card Y : ℝ) := rfl
            push_cast; linarith
          exact_mod_cast h1
        rcases discrete_box_lv_budgets hM_big hη_pos hη_cube hη_le hK_ge hKη hTη ht hctx Aset hA_le_r
          with ⟨a0, a1, a2, w_pt, Γ_ref, hM3, hw_ge, h00, h11, h22, hgap⟩
        rw [← mul_div_assoc (2 : ℝ) (Aset.card : ℝ) (Fintype.card Y : ℝ)] at h22
        exact physical_one_query_lv_of_3x3_psd Aset (χ c) (hχ_sq c) hbal h2A_lt
          hη_pos (by norm_num [δLV]) hstep_d.2.2.2.1.1 hstep_d.2.1.1
          hM3 hw_ge h00 h11 h22 hgap u
  -- Step 2: Apply support-aware telescoping bound
  set ψ := execAdaptiveQROM χ U stop (applyAlgUnitary U_init (uniformInitState v₀))
  have htel := end_to_end_las_vegas_T_query_bound_supported χ U_init hU_init U hU stop v₀ hv₀ (WDiscLV η K) T_max hstep_all
  dsimp only at htel
  -- Step 3: Bound initial potential from below (`≥ (15035 / 10000) * s3`)
  have hinit_ge : (15035 / 10000 : ℝ) * s3 ≤ WDiscLV η K 0 (fun _ : X => (none : Option Y)) := by
    have hno_coll : ¬ has2Coll (fun _ : X => (none : Option Y)) := by
      rintro ⟨_, _, _, _, h1, _⟩; simp at h1
    have hdb0 : dbSize (fun _ : X => (none : Option Y)) = 0 := by simp [dbSize]
    unfold WDiscLV
    rw [if_neg hno_coll, hdb0, if_pos (by omega)]
    have hF0 := FDiscLV_origin_ge hη_pos hK10 hKη hTη
    rw [div_eq_mul_inv (FDiscLV η K 0 0), show η⁻¹ = s3 by simp only [η, one_div, inv_inv]]
    exact mul_le_mul_of_nonneg_right hF0 (le_of_lt hs3_pos)
  -- Step 4: Bound terminal potential from above (`≤ (18 / 10000) * s3`)
  have hterm_pt : ∀ D : X → Option Y, WDiscLV η K T_max D ≤ (18 / 10000 : ℝ) * s3 := by
    intro D
    unfold WDiscLV
    rw [div_eq_mul_inv, div_eq_mul_inv, show η⁻¹ = s3 by simp only [η, one_div, inv_inv]]
    split_ifs with hcoll hsz1 hsz2
    · have hG := (FDiscLV_GDiscLV_bounds hη_pos hK10 hKη hTη (le_refl T_max) hsz1).2.1.2
      nlinarith only [hG, hs3_pos]
    · positivity
    · have hF := FDiscLV_terminal_le hη_pos hη_le hK10 hKη hKη_lo hTη hTη_lo hsz2
      exact mul_le_mul_of_nonneg_right hF (le_of_lt hs3_pos)
    · positivity
  have hterm_le : globalExp (globalCompPot (WDiscLV η K T_max)) (ψ T_max) ≤ (18 / 10000 : ℝ) * s3 := by
    have h1 : globalExp (globalCompPot (WDiscLV η K T_max)) (ψ T_max) ≤
        ((18 / 10000 : ℝ) * s3) * ∑ s : A × X × Y × (X → Y), ‖ψ T_max s‖ ^ 2 := by
      rw [← global_comp_norm_sq_eq (ψ T_max), Finset.mul_sum]
      unfold globalExp globalCompPot
      apply Finset.sum_le_sum; intro a _; rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro x _; rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro c _; rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro D _
      exact mul_le_mul_of_nonneg_right (hterm_pt D) (sq_nonneg _)
    -- Norm of `ψ T_max` is at most 1 by induction (`‖ψ_{t+1}‖² = ‖contProj (ψ t)‖² ≤ ‖ψ t‖²`)
    have hnorm_le_one : ∀ k : Nat, ∑ s : A × X × Y × (X → Y), ‖ψ k s‖ ^ 2 ≤ 1 := by
      intro k
      induction k with
      | zero =>
        change ∑ s : A × X × Y × (X → Y), ‖applyAlgUnitary U_init (uniformInitState v₀) s‖ ^ 2 ≤ 1
        rw [applyAlgUnitary_norm_sq U_init hU_init, uniformInitState_norm_sq v₀, hv₀]
      | succ k ih =>
        change ∑ s : A × X × Y × (X → Y), ‖applyAlgUnitary (U k) (xorQuery χ (contProj (stop k) (ψ k))) s‖ ^ 2 ≤ 1
        rw [applyAlgUnitary_norm_sq (U k) (hU k), xorQuery_norm_sq hχ_sq]
        have hcont_le : ∑ s : A × X × Y × (X → Y), ‖contProj (stop k) (ψ k) s‖ ^ 2 ≤
            ∑ s : A × X × Y × (X → Y), ‖ψ k s‖ ^ 2 := by
          apply Finset.sum_le_sum; intro ⟨a, x, c, H⟩ _
          unfold contProj; dsimp only; split_ifs <;> simp [sq_nonneg]
        linarith
    have hle1 := hnorm_le_one T_max
    have hpos_c : 0 ≤ (18 / 10000 : ℝ) * s3 := by positivity
    nlinarith only [h1, hle1, hpos_c]
  -- Step 5: Bound stopped branches from above (`≤ (15056747 / 10^7) * s3 * (‖φ_t‖² - compProb φ_t)`)
  have hstop_le : ∀ t ∈ Finset.range T_max,
      globalExp (globalCompPot (WDiscLV η K t)) (stopProj (stop t) (ψ t)) ≤
      ((15056747 / 10000000 : ℝ) * s3) *
        ((∑ s : A × X × Y × (X → Y), ‖stopProj (stop t) (ψ t) s‖ ^ 2) -
          compCollisionProb (stopProj (stop t) (ψ t))) := by
    intro t ht_mem
    have ht : t < T_max := Finset.mem_range.mp ht_mem
    set φ := stopProj (stop t) (ψ t)
    have hD_le : ∀ D : X → Option Y,
        WDiscLV η K t D ≤
          (if has2Coll D then (0 : ℝ) else (15056747 / 10000000 : ℝ) * s3) := by
      intro D
      unfold WDiscLV
      rw [div_eq_mul_inv, div_eq_mul_inv, show η⁻¹ = s3 by simp only [η, one_div, inv_inv]]
      split_ifs with hcoll hsz1 hsz2
      · have hG := (FDiscLV_GDiscLV_bounds hη_pos hK10 hKη hTη (by omega) hsz1).2.1.2
        exact mul_nonpos_of_nonpos_of_nonneg hG (le_of_lt hs3_pos)
      · exact le_refl 0
      · have hF := (FDiscLV_GDiscLV_bounds hη_pos hK10 hKη hTη (by omega) hsz2).1.2
        exact mul_le_mul_of_nonneg_right hF (le_of_lt hs3_pos)
      · positivity
    have hdiff_eq :
        ((15056747 / 10000000 : ℝ) * s3) *
          ((∑ s : A × X × Y × (X → Y), ‖φ s‖ ^ 2) - compCollisionProb φ) =
        ∑ a : A, ∑ x : X, ∑ c : Y, ∑ D : X → Option Y,
          (if has2Coll D then (0 : ℝ) else (15056747 / 10000000 : ℝ) * s3) *
            ‖allSlotsComp (fun H => φ ⟨a, x, c, H⟩) D‖ ^ 2 := by
      rw [← global_comp_norm_sq_eq φ]
      unfold compCollisionProb globalExp globalCompPot
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c _
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro D _
      dsimp only; split_ifs <;> ring
    rw [hdiff_eq]
    unfold globalExp globalCompPot
    apply Finset.sum_le_sum; intro a _
    apply Finset.sum_le_sum; intro x _
    apply Finset.sum_le_sum; intro c _
    apply Finset.sum_le_sum; intro D _
    exact mul_le_mul_of_nonneg_right (hD_le D) (sq_nonneg _)
  have hstop_sum :
      ∑ t ∈ Finset.range T_max, globalExp (globalCompPot (WDiscLV η K t)) (stopProj (stop t) (ψ t)) ≤
      ((15056747 / 10000000 : ℝ) * s3) *
        ∑ t ∈ Finset.range T_max,
          ((∑ s : A × X × Y × (X → Y), ‖stopProj (stop t) (ψ t) s‖ ^ 2) -
            compCollisionProb (stopProj (stop t) (ψ t))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hstop_le
  linarith

/-! ### Part 5: Unnormalized Zhandry Readout Lemma (Zero Duplication!) -/

section UnnormalizedReadout

variable {A X Y : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y]

omit [DecidableEq A] [DecidableEq Y] [Nonempty Y] in
private lemma global_norm_nested_eq_lv (φ : GlobalState A X Y) :
    ∑ a : A, ∑ x : X, ∑ y : Y, ∑ H : X → Y, ‖φ ⟨a, x, y, H⟩‖ ^ 2 =
      ∑ s : A × X × Y × (X → Y), ‖φ s‖ ^ 2 := by
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro a _
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro x _
  rw [Fintype.sum_prod_type]

omit [DecidableEq A] in
/-- Unnormalized Zhandry readout inequality: for EVERY (possibly unnormalized) global state `φ`,
    `stdCollisionFindProb out φ ≤ compCollisionProb φ + (2 * √(12 / M) + 12 / M) * ‖φ‖²`.
    Summing over stopping times `t < T_max` yields a total readout error independent of `T_max`. -/
theorem stdCollisionFindProb_le_comp_add_err (out : A → X × X) (φ : GlobalState A X Y) :
    stdCollisionFindProb out φ ≤
      compCollisionProb φ +
        (2 * Real.sqrt (12 / (Fintype.card Y : ℝ)) + 12 / (Fintype.card Y : ℝ)) *
          (∑ s : A × X × Y × (X → Y), ‖φ s‖ ^ 2) := by
  classical
  set Nφ : ℝ := ∑ s : A × X × Y × (X → Y), ‖φ s‖ ^ 2
  have hNφ_nn : 0 ≤ Nφ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcomp_nn : 0 ≤ compCollisionProb φ := by
    unfold compCollisionProb globalExp globalCompPot
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => mul_nonneg (by dsimp only; split_ifs <;> norm_num) (sq_nonneg _)))))
  by_cases hN0 : Nφ = 0
  · have hφ0 : ∀ s, φ s = 0 := by
      intro s
      have hsq0 : ‖φ s‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg ‖φ p‖)).mp hN0 s (Finset.mem_univ s)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hstd0 : stdCollisionFindProb out φ = 0 := by
      unfold stdCollisionFindProb
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro y _
      apply Finset.sum_eq_zero; intro H _
      rw [hφ0 ⟨a, x, y, H⟩]; simp
    rw [hstd0, hN0, mul_zero, add_zero]; exact hcomp_nn
  · have hN_pos : 0 < Nφ := lt_of_le_of_ne hNφ_nn (Ne.symm hN0)
    set α : ℝ := 1 / Real.sqrt Nφ
    have hα_pos : 0 < α := one_div_pos.mpr (Real.sqrt_pos.mpr hN_pos)
    have hα_sq : α ^ 2 = 1 / Nφ := by
      simp only [α, one_div, inv_pow, Real.sq_sqrt hNφ_nn]
    let φu : GlobalState A X Y := fun s => (α : ℂ) * φ s
    have hnorm_u : ∑ a : A, ∑ x : X, ∑ y : Y, ∑ H : X → Y, ‖φu ⟨a, x, y, H⟩‖ ^ 2 = 1 := by
      rw [global_norm_nested_eq_lv]
      have hpt : ∀ s, ‖φu s‖ ^ 2 = α ^ 2 * ‖φ s‖ ^ 2 := fun s => by
        simp only [φu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hα_pos), mul_pow]
      simp_rw [hpt, ← Finset.mul_sum, hα_sq]
      change (1 / Nφ) * Nφ = 1
      field_simp [ne_of_gt hN_pos]
    have hstd_u : stdCollisionFindProb out φu = α ^ 2 * stdCollisionFindProb out φ := by
      unfold stdCollisionFindProb
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro H _
      split_ifs
      · simp only [φu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hα_pos), mul_pow]
      · rw [mul_zero]
    have hcomp_u : compCollisionProb φu = α ^ 2 * compCollisionProb φ := by
      have hall_u : ∀ a x y D,
          allSlotsComp (fun H => φu ⟨a, x, y, H⟩) D = (α : ℂ) * allSlotsComp (fun H => φ ⟨a, x, y, H⟩) D := by
        intro a x y D; unfold allSlotsComp; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro H _; simp only [φu]; ring
      unfold compCollisionProb globalExp globalCompPot
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro D _
      rw [hall_u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hα_pos), mul_pow]; ring
    have hcomp_u_le1 : compCollisionProb φu ≤ 1 := by
      have h1 : compCollisionProb φu ≤
          ∑ a : A, ∑ x : X, ∑ y : Y, ∑ D : X → Option Y, ‖allSlotsComp (fun H => φu ⟨a, x, y, H⟩) D‖ ^ 2 := by
        unfold compCollisionProb globalExp globalCompPot
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro x _
        apply Finset.sum_le_sum; intro y _
        apply Finset.sum_le_sum; intro D _
        dsimp only; split_ifs <;> simp [sq_nonneg]
      rw [global_comp_norm_sq_eq φu, ← global_norm_nested_eq_lv φu, hnorm_u] at h1
      exact h1
    have hread := stdCollisionFindProb_sqrt_le out φu hnorm_u
    have hstd_u_nn : 0 ≤ stdCollisionFindProb out φu := by
      unfold stdCollisionFindProb
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> simp [sq_nonneg]))))
    have hcomp_u_nn : 0 ≤ compCollisionProb φu := by rw [hcomp_u]; exact mul_nonneg (sq_nonneg _) hcomp_nn
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hread 2
    rw [Real.sq_sqrt hstd_u_nn] at hsq
    have hsqrt_c_le1 : Real.sqrt (compCollisionProb φu) ≤ 1 := by
      calc Real.sqrt (compCollisionProb φu) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hcomp_u_le1
        _ = 1 := Real.sqrt_one
    have hsq_c : Real.sqrt (compCollisionProb φu) ^ 2 = compCollisionProb φu := Real.sq_sqrt hcomp_u_nn
    have hsq_12 : Real.sqrt (12 / (Fintype.card Y : ℝ)) ^ 2 = 12 / (Fintype.card Y : ℝ) :=
      Real.sq_sqrt (div_nonneg (by norm_num) (Nat.cast_nonneg _))
    have hu_bound : stdCollisionFindProb out φu ≤
        compCollisionProb φu + (2 * Real.sqrt (12 / (Fintype.card Y : ℝ)) + 12 / (Fintype.card Y : ℝ)) := by
      nlinarith only [hsq, hsqrt_c_le1, hsq_c, hsq_12, Real.sqrt_nonneg (12 / (Fintype.card Y : ℝ))]
    rw [hstd_u, hcomp_u, hα_sq] at hu_bound
    have hmul := mul_le_mul_of_nonneg_right hu_bound (le_of_lt hN_pos)
    have hcancel : ∀ r : ℝ, (1 / Nφ) * r * Nφ = r := fun r => by field_simp [ne_of_gt hN_pos]
    rw [add_mul, hcancel, hcancel] at hmul
    exact hmul

end UnnormalizedReadout

/-! ### Part 6: Literal Standard-Model Adaptive Bitstring XOR-QROM & Headline Theorems -/

section StandardAdaptiveBitstringXorQROM

variable {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]

/-- Literal standard-model adaptive bitstring XOR-QROM execution with mid-circuit stopping
    predicates `stop t : A → Prop` and arbitrary algorithm-side unitaries `U t`.
    Zero compressed databases or phase-character tables in its definition. -/
noncomputable def execStdAdaptiveBitstringXorQROM (n : Nat)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ)
    (stop : Nat → A → Prop) [∀ t, DecidablePred (stop t)]
    (ψ₀ : GlobalState A X (Fin n → Bool)) : Nat → GlobalState A X (Fin n → Bool)
  | 0 => ψ₀
  | t + 1 =>
      applyAlgUnitary (U t)
        (stdBitstringXorOracle n (contProj (stop t) (execStdAdaptiveBitstringXorQROM n U stop ψ₀ t)))

/-- Response-register Hadamard commutes with `contProj (stop)`. -/
lemma hadamardAlg_comm_contProj (n : Nat) (stop : A → Prop) [DecidablePred stop]
    (ψ : GlobalState A X (Fin n → Bool)) :
    applyAlgUnitary (hadamardAlg n) (contProj stop ψ) =
      contProj stop (applyAlgUnitary (hadamardAlg n) ψ) := by
  funext ⟨a, x, c, H⟩
  rw [applyAlgUnitary_hadamardAlg]
  unfold contProj
  by_cases ha : stop a
  · simp [ha]
  · simp only [ha, ↓reduceIte, applyAlgUnitary_hadamardAlg]

/-- Response-register Hadamard commutes with `stopProj (stop)`. -/
lemma hadamardAlg_comm_stopProj (n : Nat) (stop : A → Prop) [DecidablePred stop]
    (ψ : GlobalState A X (Fin n → Bool)) :
    applyAlgUnitary (hadamardAlg n) (stopProj stop ψ) =
      stopProj stop (applyAlgUnitary (hadamardAlg n) ψ) := by
  funext ⟨a, x, c, H⟩
  rw [applyAlgUnitary_hadamardAlg]
  unfold stopProj
  by_cases ha : stop a
  · simp only [ha, ↓reduceIte, applyAlgUnitary_hadamardAlg]
  · simp [ha]

/-- Exact multi-query execution equivalence between standard adaptive bitstring XOR-QROM
    and adaptive phase-oracle QROM under response-register Hadamard conjugation. -/
theorem hadamardAlg_conj_execStdAdaptiveBitstringXorQROM (n : Nat)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ)
    (stop : Nat → A → Prop) [∀ t, DecidablePred (stop t)]
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (t : Nat) :
    applyAlgUnitary (hadamardAlg n)
        (execStdAdaptiveBitstringXorQROM n U stop (applyAlgUnitary U_init (uniformInitState v₀)) t) =
      execAdaptiveQROM (bitstringXorChar n)
        (fun k => hadamardAlg n * U k * hadamardAlg n) stop
        (applyAlgUnitary (hadamardAlg n * U_init) (uniformInitState v₀)) t := by
  induction t with
  | zero =>
    simp only [execStdAdaptiveBitstringXorQROM, execAdaptiveQROM, applyAlgUnitary_mul]
  | succ k ih =>
    simp only [execStdAdaptiveBitstringXorQROM, execAdaptiveQROM]
    rw [← ih, ← hadamardAlg_comm_contProj, ← hadamardAlg_conj_stdBitstringXorOracle,
      applyAlgUnitary_mul, applyAlgUnitary_mul,
      Matrix.mul_assoc (hadamardAlg n * U k), hadamardAlg_mul_self, Matrix.mul_one]

/-- Exact total probability balance for adaptive bitstring XOR-QROM:
    `∑_{t < T_max} ‖stopProj (stop t) (ψ t)‖² + ‖ψ T_max‖² = 1`. -/
theorem execStdAdaptiveBitstringXorQROM_norm_balance (n : Nat)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (stop : Nat → A → Prop) [∀ t, DecidablePred (stop t)]
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1)
    (T_max : Nat) :
    let ψ := execStdAdaptiveBitstringXorQROM n U stop (applyAlgUnitary U_init (uniformInitState v₀))
    (∑ t ∈ Finset.range T_max, ∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖stopProj (stop t) (ψ t) s‖ ^ 2) +
      (∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖ψ T_max s‖ ^ 2) = 1 := by
  dsimp only
  set ψ := execStdAdaptiveBitstringXorQROM n U stop (applyAlgUnitary U_init (uniformInitState v₀))
  induction T_max with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, ψ, execStdAdaptiveBitstringXorQROM]
    rw [applyAlgUnitary_norm_sq U_init hU_init, uniformInitState_norm_sq v₀, hv₀]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsplit :
        (∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖stopProj (stop k) (ψ k) s‖ ^ 2) +
        (∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖contProj (stop k) (ψ k) s‖ ^ 2) =
        ∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖ψ k s‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ⟨a, x, y, H⟩ _
      unfold stopProj contProj
      by_cases ha : stop k a <;> simp [ha]
    have hnext :
        ∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖ψ (k + 1) s‖ ^ 2 =
        ∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖contProj (stop k) (ψ k) s‖ ^ 2 := by
      change ∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)),
          ‖applyAlgUnitary (U k) (stdBitstringXorOracle n (contProj (stop k) (ψ k))) s‖ ^ 2 = _
      rw [applyAlgUnitary_norm_sq (U k) (hU k), ← global_norm_nested_eq_lv,
        stdBitstringXorOracle_norm_sq, global_norm_nested_eq_lv]
    rw [hnext]; linarith

/-- **HEADLINE HYPOTHESIS-FREE STANDARD-MODEL ADAPTIVE LAS VEGAS THEOREM (`n ≥ 113`):**
    For EVERY bit length `n ≥ 113` (including `n = 256`-bit output QROM), EVERY finite ancilla `A`,
    EVERY finite domain `X`, EVERY initial algorithm unitary `U_init`, EVERY sequence of algorithm
    unitaries `U t`, EVERY sequence of mid-circuit stopping predicates `stop t : A → Prop`,
    EVERY normalized initial algorithm state `v₀`, and EVERY output map `out : A → X × X`:
    letting `T_max := Nat.floor ((3197 / 1000 : ℝ) * (2 ^ n : ℝ) ^ (1 / 3))`,
    `ψ := execStdAdaptiveBitstringXorQROM n U stop (applyAlgUnitary U_init (uniformInitState v₀))`,
    and `P_coll := ∑ t ∈ Finset.range T_max, stdCollisionFindProb out (stopProj (stop t) (ψ t))`:
      `(1500 / 1000 - (1506 / 1000) * (1 - P_coll)) * (2 ^ n : ℝ) ^ (1 / 3) ≤`
      `  ∑ t ∈ Finset.range T_max, ∑ s, ‖contProj (stop t) (ψ t) s‖ ^ 2`.
    Proved in 100% pure standard axioms (`[propext, Classical.choice, Quot.sound]`, zero `Lean.ofReduceBool`). -/
theorem unconditional_std_bitstring_xor_qrom_las_vegas_1500
    (n : Nat) (hn : 113 ≤ n)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (stop : Nat → A → Prop) [∀ t, DecidablePred (stop t)]
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1)
    (out : A → X × X) :
    let T_max : Nat := Nat.floor ((3197 / 1000 : ℝ) * ((2 ^ n : Nat) : ℝ) ^ ((1 : ℝ) / 3))
    let ψ := execStdAdaptiveBitstringXorQROM n U stop (applyAlgUnitary U_init (uniformInitState v₀))
    let P_coll : ℝ := ∑ t ∈ Finset.range T_max, stdCollisionFindProb out (stopProj (stop t) (ψ t))
    (1500 / 1000 - (1506 / 1000 : ℝ) * (1 - P_coll)) * ((2 ^ n : Nat) : ℝ) ^ ((1 : ℝ) / 3) ≤
      ∑ t ∈ Finset.range T_max,
        ∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖contProj (stop t) (ψ t) s‖ ^ 2 := by
  dsimp only
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hcard_r : (Fintype.card (Fin n → Bool) : ℝ) = ((2 ^ n : Nat) : ℝ) := by exact_mod_cast hcard
  have hM_big : (10 ^ 34 : ℝ) ≤ (Fintype.card (Fin n → Bool) : ℝ) := by
    rw [hcard_r]
    have hpow : 10 ^ 34 ≤ 2 ^ n := le_trans (by norm_num : 10 ^ 34 ≤ 2 ^ 113) (Nat.pow_le_pow_right (by omega) hn)
    exact_mod_cast hpow
  set s3 : ℝ := ((2 ^ n : Nat) : ℝ) ^ ((1 : ℝ) / 3)
  have hs3_pos : 0 < s3 := Real.rpow_pos_of_pos (by positivity) _
  set T_max : Nat := Nat.floor ((3197 / 1000 : ℝ) * s3)
  set ψ_std := execStdAdaptiveBitstringXorQROM n U stop (applyAlgUnitary U_init (uniformInitState v₀))
  let Hmat := hadamardAlg (A := A) (X := X) n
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
  set ψ_ph := execAdaptiveQROM (bitstringXorChar n) (fun t => Hmat * U t * Hmat) stop
    (applyAlgUnitary (Hmat * U_init) (uniformInitState v₀))
  have hconj : ∀ t, applyAlgUnitary Hmat (ψ_std t) = ψ_ph t :=
    hadamardAlg_conj_execStdAdaptiveBitstringXorQROM n U_init U stop v₀
  have hcont_norm : ∀ t,
      ∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖contProj (stop t) (ψ_ph t) s‖ ^ 2 =
      ∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖contProj (stop t) (ψ_std t) s‖ ^ 2 := by
    intro t
    rw [← hconj t, ← hadamardAlg_comm_contProj n (stop t) (ψ_std t), applyAlgUnitary_norm_sq Hmat hH_unit]
  have hstop_norm : ∀ t,
      ∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖stopProj (stop t) (ψ_ph t) s‖ ^ 2 =
      ∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖stopProj (stop t) (ψ_std t) s‖ ^ 2 := by
    intro t
    rw [← hconj t, ← hadamardAlg_comm_stopProj n (stop t) (ψ_std t), applyAlgUnitary_norm_sq Hmat hH_unit]
  have hstop_prob : ∀ t,
      stdCollisionFindProb out (stopProj (stop t) (ψ_ph t)) =
      stdCollisionFindProb out (stopProj (stop t) (ψ_std t)) := by
    intro t
    rw [← hconj t, ← hadamardAlg_comm_stopProj n (stop t) (ψ_std t), stdCollisionFindProb_hadamardAlg_inv]
  have hphase := unconditional_las_vegas_1500_phase_qrom hM_big (bitstringXorChar n)
    (bitstringXorChar_sq n) (bitstringXorChar_balanced n)
    (Hmat * U_init) hU_init' (fun t => Hmat * U t * Hmat) hU' stop v₀ hv₀
  dsimp only at hphase
  rw [hcard_r] at hphase
  change (15017 / 10000 : ℝ) * s3 ≤
      (∑ t ∈ Finset.range T_max, ∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖contProj (stop t) (ψ_ph t) s‖ ^ 2) +
      ((15056747 / 10000000 : ℝ) * s3) *
        ∑ t ∈ Finset.range T_max,
          ((∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖stopProj (stop t) (ψ_ph t) s‖ ^ 2) -
            compCollisionProb (stopProj (stop t) (ψ_ph t))) at hphase
  simp_rw [hcont_norm, hstop_norm] at hphase
  -- Apply unnormalized readout bound per stopping time `t < T_max` and sum!
  set err : ℝ := 2 * Real.sqrt (12 / (Fintype.card (Fin n → Bool) : ℝ)) + 12 / (Fintype.card (Fin n → Bool) : ℝ)
  have herr_le : err ≤ 1 / (10 ^ 16 : ℝ) := by
    have h12M : 12 / (Fintype.card (Fin n → Bool) : ℝ) ≤ 16 / (10 ^ 34 : ℝ) := by
      have hMpos : (0 : ℝ) < (Fintype.card (Fin n → Bool) : ℝ) := by linarith
      rw [div_le_div_iff₀ hMpos (by positivity)]
      nlinarith only [hM_big]
    have hsqrt12 : Real.sqrt (12 / (Fintype.card (Fin n → Bool) : ℝ)) ≤ 4 / (10 ^ 17 : ℝ) := by
      calc Real.sqrt (12 / (Fintype.card (Fin n → Bool) : ℝ))
          ≤ Real.sqrt ((4 / (10 ^ 17 : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by norm_num at h12M ⊢; linarith)
        _ = 4 / (10 ^ 17 : ℝ) := Real.sqrt_sq (by norm_num)
    simp only [err]; norm_num at h12M hsqrt12 ⊢; linarith
  have hper_t : ∀ t ∈ Finset.range T_max,
      (∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖stopProj (stop t) (ψ_std t) s‖ ^ 2) -
        compCollisionProb (stopProj (stop t) (ψ_ph t)) ≤
      (∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖stopProj (stop t) (ψ_std t) s‖ ^ 2) -
        stdCollisionFindProb out (stopProj (stop t) (ψ_std t)) +
        err * (∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖stopProj (stop t) (ψ_std t) s‖ ^ 2) := by
    intro t _
    have hr := stdCollisionFindProb_le_comp_add_err out (stopProj (stop t) (ψ_ph t))
    rw [hstop_prob t, hstop_norm t] at hr
    change stdCollisionFindProb out (stopProj (stop t) (ψ_std t)) ≤
        compCollisionProb (stopProj (stop t) (ψ_ph t)) +
        err * (∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖stopProj (stop t) (ψ_std t) s‖ ^ 2) at hr
    linarith only [hr]
  have hsum_err :
      ∑ t ∈ Finset.range T_max,
        ((∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖stopProj (stop t) (ψ_std t) s‖ ^ 2) -
          compCollisionProb (stopProj (stop t) (ψ_ph t))) ≤
      (∑ t ∈ Finset.range T_max,
        ∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖stopProj (stop t) (ψ_std t) s‖ ^ 2) -
      (∑ t ∈ Finset.range T_max, stdCollisionFindProb out (stopProj (stop t) (ψ_std t))) +
      err * (∑ t ∈ Finset.range T_max,
        ∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖stopProj (stop t) (ψ_std t) s‖ ^ 2) := by
    calc ∑ t ∈ Finset.range T_max,
          ((∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖stopProj (stop t) (ψ_std t) s‖ ^ 2) -
            compCollisionProb (stopProj (stop t) (ψ_ph t)))
        ≤ ∑ t ∈ Finset.range T_max,
          ((∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖stopProj (stop t) (ψ_std t) s‖ ^ 2) -
            stdCollisionFindProb out (stopProj (stop t) (ψ_std t)) +
            err * (∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖stopProj (stop t) (ψ_std t) s‖ ^ 2)) :=
          Finset.sum_le_sum hper_t
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hbal := execStdAdaptiveBitstringXorQROM_norm_balance n U_init hU_init U hU stop v₀ hv₀ T_max
  dsimp only at hbal
  have hS_stop_le1 :
      ∑ t ∈ Finset.range T_max,
        ∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖stopProj (stop t) (ψ_std t) s‖ ^ 2 ≤ 1 := by
    have hrem_nn : 0 ≤ ∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖ψ_std T_max s‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  have hS_stop_nn :
      0 ≤ ∑ t ∈ Finset.range T_max,
        ∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖stopProj (stop t) (ψ_std t) s‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have herr_nn : 0 ≤ err := by
    simp only [err]
    exact add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (div_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hP_le_1 :
      ∑ t ∈ Finset.range T_max, stdCollisionFindProb out (stopProj (stop t) (ψ_std t)) ≤ 1 := by
    have hpt : ∀ t ∈ Finset.range T_max,
        stdCollisionFindProb out (stopProj (stop t) (ψ_std t)) ≤
        ∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖stopProj (stop t) (ψ_std t) s‖ ^ 2 := by
      intro t _
      rw [← global_norm_nested_eq_lv]
      unfold stdCollisionFindProb
      apply Finset.sum_le_sum; intro a _
      apply Finset.sum_le_sum; intro x _
      apply Finset.sum_le_sum; intro y _
      apply Finset.sum_le_sum; intro H _
      split_ifs <;> simp [sq_nonneg]
    exact le_trans (Finset.sum_le_sum hpt) hS_stop_le1
  have hgap_bound :
      ∑ t ∈ Finset.range T_max,
        ((∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖stopProj (stop t) (ψ_std t) s‖ ^ 2) -
          compCollisionProb (stopProj (stop t) (ψ_ph t))) ≤
      (1 - ∑ t ∈ Finset.range T_max, stdCollisionFindProb out (stopProj (stop t) (ψ_std t))) +
        1 / (10 ^ 16 : ℝ) := by
    have hmul_err : err * (∑ t ∈ Finset.range T_max,
        ∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖stopProj (stop t) (ψ_std t) s‖ ^ 2) ≤
        1 / (10 ^ 16 : ℝ) := by
      calc _ ≤ err * 1 := mul_le_mul_of_nonneg_left hS_stop_le1 herr_nn
        _ = err := mul_one err
        _ ≤ 1 / (10 ^ 16 : ℝ) := herr_le
    exact le_trans hsum_err (add_le_add (sub_le_sub_right hS_stop_le1 _) hmul_err)
  set P_coll : ℝ := ∑ t ∈ Finset.range T_max, stdCollisionFindProb out (stopProj (stop t) (ψ_std t))
  set EQ : ℝ := ∑ t ∈ Finset.range T_max,
      ∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)), ‖contProj (stop t) (ψ_std t) s‖ ^ 2
  have h1 : (15017 / 10000 : ℝ) * s3 ≤ EQ + ((15056747 / 10000000 : ℝ) * s3) * ((1 - P_coll) + 1 / (10 ^ 16 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hgap_bound (by positivity : (0 : ℝ) ≤ (15056747 / 10000000 : ℝ) * s3)
    linarith
  have h1mP_nn : 0 ≤ 1 - P_coll := sub_nonneg.mpr hP_le_1
  have hcoeff : ((15056747 / 10000000 : ℝ) * s3) * (1 - P_coll) ≤ ((1506 / 1000 : ℝ) * s3) * (1 - P_coll) := by
    exact mul_le_mul_of_nonneg_right (by linarith) h1mP_nn
  have htiny : ((15056747 / 10000000 : ℝ) * s3) * (1 / (10 ^ 16 : ℝ)) ≤ (1 / 10000 : ℝ) * s3 := by
    nlinarith only [hs3_pos]
  nlinarith only [h1, hcoeff, htiny, hs3_pos]

/-- Near-certain Adaptive Las Vegas corollary (`1 - ε ≤ P_coll ⇒ (1.500 - 1.506 * ε) * 2^{n/3} ≤ E[min(τ, T_max)]`):
    stated for arbitrary failure probability `ε : ℝ` (non-vacuous e.g. for `ε = 1 / 1000` where
    BHT-style algorithms succeed well before `T_max`; requiring exact `P_coll = 1` within `T_max`
    queries would be vacuous whenever `|X| ≤ 2^n` because injective `H` have positive probability). -/
theorem unconditional_std_bitstring_xor_qrom_las_vegas_1500_near_certain
    (n : Nat) (hn : 113 ≤ n)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (stop : Nat → A → Prop) [∀ t, DecidablePred (stop t)]
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1)
    (out : A → X × X)
    (ε : ℝ)
    (h_prob :
      1 - ε ≤
        ∑ t ∈ Finset.range (Nat.floor ((3197 / 1000 : ℝ) * ((2 ^ n : Nat) : ℝ) ^ ((1 : ℝ) / 3))),
          stdCollisionFindProb out
            (stopProj (stop t)
              (execStdAdaptiveBitstringXorQROM n U stop (applyAlgUnitary U_init (uniformInitState v₀)) t))) :
    (1500 / 1000 - (1506 / 1000 : ℝ) * ε) * ((2 ^ n : Nat) : ℝ) ^ ((1 : ℝ) / 3) ≤
      ∑ t ∈ Finset.range (Nat.floor ((3197 / 1000 : ℝ) * ((2 ^ n : Nat) : ℝ) ^ ((1 : ℝ) / 3))),
        ∑ s : A × X × (Fin n → Bool) × (X → (Fin n → Bool)),
          ‖contProj (stop t)
            (execStdAdaptiveBitstringXorQROM n U stop (applyAlgUnitary U_init (uniformInitState v₀)) t) s‖ ^ 2 := by
  have h := unconditional_std_bitstring_xor_qrom_las_vegas_1500 n hn U_init hU_init U hU stop v₀ hv₀ out
  dsimp only at h
  have hs3_nn : (0 : ℝ) ≤ ((2 ^ n : Nat) : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hmul :
      (1500 / 1000 - (1506 / 1000 : ℝ) * ε) * ((2 ^ n : Nat) : ℝ) ^ ((1 : ℝ) / 3) ≤
      (1500 / 1000 - (1506 / 1000 : ℝ) *
        (1 - ∑ t ∈ Finset.range (Nat.floor ((3197 / 1000 : ℝ) * ((2 ^ n : Nat) : ℝ) ^ ((1 : ℝ) / 3))),
          stdCollisionFindProb out
            (stopProj (stop t)
              (execStdAdaptiveBitstringXorQROM n U stop (applyAlgUnitary U_init (uniformInitState v₀)) t)))) *
        ((2 ^ n : Nat) : ℝ) ^ ((1 : ℝ) / 3) :=
    mul_le_mul_of_nonneg_right (by linarith) hs3_nn
  exact le_trans hmul h

end StandardAdaptiveBitstringXorQROM

end QROMExactConstants.HypothesisFreeLasVegasBound
