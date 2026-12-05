/-
P1MonotonicityAndSeams.lean
Round 11 Track 2 — Module 11A (Global P1 Value/Slope Bounds, Short-Step Monotonicity/Lipschitz,
Same-Simplex 4-Point Identification, and Elementary Fin-K Floor-Jump Seam Counting)

Pure standard axioms `[propext, Classical.choice, Quot.sound]` (zero `Lean.ofReduceBool`, zero `sorry`)
via pure-kernel `decide` row certificates in `P1WitnessData`.
-/
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
import QROMExactConstants.ContinuousDomainP1Cert

namespace QROMExactConstants.P1MonotonicityAndSeams

open BigOperators Real
  QROMExactConstants.P1WitnessData
  QROMExactConstants.P1KernelChecker
  QROMExactConstants.P1WitnessFixedF
  QROMExactConstants.P1WitnessFixedG
  QROMExactConstants.VerifiedP1Certificates
  QROMExactConstants.ContinuousDomainP1Cert

/-! ### Part 1: Verified Global Value & Slope Bounds on the 12,800 Fixed-Time Simplices -/

def checkFixedGlobalBounds (F G : Array Int) (Ng : Nat) : Bool :=
  (gridSimplices Ng).all fun s =>
    let iv0 := nodeIdx Ng s.v0a s.v0b
    let iv1 := nodeIdx Ng s.v1a s.v1b
    let iv2 := nodeIdx Ng s.v2a s.v2b
    let ifw0 := nodeIdx Ng s.fw0a s.fw0b
    let ifw1 := nodeIdx Ng s.fw1a s.fw1b
    let ifz0 := nodeIdx Ng s.fz0a s.fz0b
    let ifz1 := nodeIdx Ng s.fz1a s.fz1b
    decide (
      0 ≤ F[iv0]! ∧ F[iv0]! ≤ 9994154 ∧
      0 ≤ F[iv1]! ∧ F[iv1]! ≤ 9994154 ∧
      0 ≤ F[iv2]! ∧ F[iv2]! ≤ 9994154 ∧
      10000000 ≤ G[iv0]! ∧ G[iv0]! ≤ 50000000 ∧
      10000000 ≤ G[iv1]! ∧ G[iv1]! ≤ 50000000 ∧
      10000000 ≤ G[iv2]! ∧ G[iv2]! ≤ 50000000 ∧
      0 ≤ F[ifw0]! - F[ifw1]! ∧ F[ifw0]! - F[ifw1]! ≤ 3100000 ∧
      0 ≤ F[ifz0]! - F[ifz1]! ∧ F[ifz0]! - F[ifz1]! ≤ 3100000 ∧
      0 ≤ G[ifw0]! - G[ifw1]! ∧ G[ifw0]! - G[ifw1]! ≤ 22000000 ∧
      0 ≤ G[ifz0]! - G[ifz1]! ∧ G[ifz0]! - G[ifz1]! ≤ 22000000)

private lemma checkFixedDiag_slopes (f00 f01 f10 g00 g01 g10 : Int)
    (h : checkFixedDiag f00 f01 f10 g00 g01 g10 = true) :
    (0 ≤ f00 - f01 ∧ f00 - f01 ≤ 3100000) ∧
    (0 ≤ f01 - f10 ∧ f01 - f10 ≤ 3100000) ∧
    (0 ≤ g00 - g01 ∧ g00 - g01 ≤ 22000000) ∧
    (0 ≤ g01 - g10 ∧ g01 - g10 ≤ 22000000) := by
  unfold checkFixedDiag at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨_, hfw0⟩, hfw1⟩, hfz0⟩, hfz1⟩, hgw0⟩, hgw1⟩, hgz0⟩, hgz1⟩
  exact ⟨⟨hfw0, hfw1⟩, ⟨hfz0, hfz1⟩, ⟨hgw0, hgw1⟩, ⟨hgz0, hgz1⟩⟩

private lemma checkFixedS1_slopes (xmax_u f00 f01 f10 g00 g01 g10 : Int)
    (h : checkFixedS1 xmax_u f00 f01 f10 g00 g01 g10 = true) :
    (0 ≤ f00 - f01 ∧ f00 - f01 ≤ 3100000) ∧
    (0 ≤ f00 - f10 ∧ f00 - f10 ≤ 3100000) ∧
    (0 ≤ g00 - g01 ∧ g00 - g01 ≤ 22000000) ∧
    (0 ≤ g00 - g10 ∧ g00 - g10 ≤ 22000000) := by
  unfold checkFixedS1 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨_, hfw0⟩, hfw1⟩, hfz0⟩, hfz1⟩, hgw0⟩, hgw1⟩, hgz0⟩, hgz1⟩
  exact ⟨⟨hfw0, hfw1⟩, ⟨hfz0, hfz1⟩, ⟨hgw0, hgw1⟩, ⟨hgz0, hgz1⟩⟩

private lemma checkFixedS2_slopes (xmax_u f01 f10 f11 g01 g10 g11 : Int)
    (h : checkFixedS2 xmax_u f01 f10 f11 g01 g10 g11 = true) :
    (0 ≤ f10 - f11 ∧ f10 - f11 ≤ 3100000) ∧
    (0 ≤ f01 - f11 ∧ f01 - f11 ≤ 3100000) ∧
    (0 ≤ g10 - g11 ∧ g10 - g11 ≤ 22000000) ∧
    (0 ≤ g01 - g11 ∧ g01 - g11 ≤ 22000000) := by
  unfold checkFixedS2 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨_, hfw0⟩, hfw1⟩, hfz0⟩, hfz1⟩, hgw0⟩, hgw1⟩, hgz0⟩, hgz1⟩
  exact ⟨⟨hfw0, hfw1⟩, ⟨hfz0, hfz1⟩, ⟨hgw0, hgw1⟩, ⟨hgz0, hgz1⟩⟩

theorem fixed_time_1805_global_bounds_verified :
    checkFixedGlobalBounds fixedF_arr fixedG_arr 80 = true := by
  unfold checkFixedGlobalBounds
  rw [List.all_eq_true]
  intro s hs
  simp only [decide_eq_true_eq]
  rcases mem_gridSimplices_80_cases hs with ⟨b, hb, rfl | ⟨d, hd1, hd_lt, rfl⟩ | ⟨d, hd1, hd_lt, rfl⟩⟩
  · dsimp only
    have hrow := checkFixedRow_sound _ _ _ _ (fixed_all_rows_ok b hb)
    rcases checkFixedDiag_slopes _ _ _ _ _ _ hrow.1 with ⟨⟨hfw0, hfw1⟩, ⟨hfz0, hfz1⟩, ⟨hgw0, hgw1⟩, ⟨hgz0, hgz1⟩⟩
    have hn0 := fixed_node_bounds b 0 (by omega) (by omega)
    have hn1 := fixed_node_bounds b 1 (by omega) (by omega)
    have hn2 := fixed_node_bounds (b + 1) 0 (by omega) (by omega)
    simp only [Nat.add_zero] at hn0 hn2
    have h00f : fixedF_arr[nodeIdx 80 b b]! = (fixedF_rows[b]!)[0]! := by
      simpa only [Nat.add_zero] using fixedF_nodeIdx b 0 (by omega) (by omega)
    have h01f : fixedF_arr[nodeIdx 80 (b + 1) b]! = (fixedF_rows[b]!)[1]! := fixedF_nodeIdx b 1 (by omega) (by omega)
    have h10f : fixedF_arr[nodeIdx 80 (b + 1) (b + 1)]! = (fixedF_rows[b + 1]!)[0]! := by
      simpa only [Nat.add_zero] using fixedF_nodeIdx (b + 1) 0 (by omega) (by omega)
    have h00g : fixedG_arr[nodeIdx 80 b b]! = (fixedG_rows[b]!)[0]! := by
      simpa only [Nat.add_zero] using fixedG_nodeIdx b 0 (by omega) (by omega)
    have h01g : fixedG_arr[nodeIdx 80 (b + 1) b]! = (fixedG_rows[b]!)[1]! := fixedG_nodeIdx b 1 (by omega) (by omega)
    have h10g : fixedG_arr[nodeIdx 80 (b + 1) (b + 1)]! = (fixedG_rows[b + 1]!)[0]! := by
      simpa only [Nat.add_zero] using fixedG_nodeIdx (b + 1) 0 (by omega) (by omega)
    exact ⟨hn0.1, hn0.2.1, hn1.1, hn1.2.1, hn2.1, hn2.2.1,
           hn0.2.2.1, hn0.2.2.2, hn1.2.2.1, hn1.2.2.2, hn2.2.2.1, hn2.2.2.2,
           by rw [h00f, h01f]; exact hfw0, by rw [h00f, h01f]; exact hfw1,
           by rw [h01f, h10f]; exact hfz0, by rw [h01f, h10f]; exact hfz1,
           by rw [h00g, h01g]; exact hgw0, by rw [h00g, h01g]; exact hgw1,
           by rw [h01g, h10g]; exact hgz0, by rw [h01g, h10g]; exact hgz1⟩
  · dsimp only
    have hrow := checkFixedRow_sound _ _ _ _ (fixed_all_rows_ok b hb)
    have hlen1 : (fixedF_rows[b + 1]!).length = 159 - 2 * b := by have := fixedF_row_len (b + 1) (by omega); omega
    rcases checkFixedS1_slopes _ _ _ _ _ _ _ (hrow.2 d hd1 (by omega)).1 with
      ⟨⟨hfw0, hfw1⟩, ⟨hfz0, hfz1⟩, ⟨hgw0, hgw1⟩, ⟨hgz0, hgz1⟩⟩
    have hn0 := fixed_node_bounds b d (by omega) (by omega)
    have hn1 := fixed_node_bounds b (d + 1) (by omega) (by omega)
    have hn2 := fixed_node_bounds (b + 1) (d - 1) (by omega) (by omega)
    have h00f : fixedF_arr[nodeIdx 80 (b + d) b]! = (fixedF_rows[b]!)[d]! := fixedF_nodeIdx b d (by omega) (by omega)
    have h01f : fixedF_arr[nodeIdx 80 (b + d + 1) b]! = (fixedF_rows[b]!)[d + 1]! := by
      have h : b + d + 1 = b + (d + 1) := by omega
      rw [h]; exact fixedF_nodeIdx b (d + 1) (by omega) (by omega)
    have h10f : fixedF_arr[nodeIdx 80 (b + d) (b + 1)]! = (fixedF_rows[b + 1]!)[d - 1]! := by
      have h : b + d = (b + 1) + (d - 1) := by omega
      rw [h]; exact fixedF_nodeIdx (b + 1) (d - 1) (by omega) (by omega)
    have h00g : fixedG_arr[nodeIdx 80 (b + d) b]! = (fixedG_rows[b]!)[d]! := fixedG_nodeIdx b d (by omega) (by omega)
    have h01g : fixedG_arr[nodeIdx 80 (b + d + 1) b]! = (fixedG_rows[b]!)[d + 1]! := by
      have h : b + d + 1 = b + (d + 1) := by omega
      rw [h]; exact fixedG_nodeIdx b (d + 1) (by omega) (by omega)
    have h10g : fixedG_arr[nodeIdx 80 (b + d) (b + 1)]! = (fixedG_rows[b + 1]!)[d - 1]! := by
      have h : b + d = (b + 1) + (d - 1) := by omega
      rw [h]; exact fixedG_nodeIdx (b + 1) (d - 1) (by omega) (by omega)
    have heq1 : b + d + 1 = b + (d + 1) := by omega
    have heq2 : b + d = (b + 1) + (d - 1) := by omega
    exact ⟨hn0.1, hn0.2.1,
           by rw [heq1]; exact hn1.1, by rw [heq1]; exact hn1.2.1,
           by rw [heq2]; exact hn2.1, by rw [heq2]; exact hn2.2.1,
           hn0.2.2.1, hn0.2.2.2,
           by rw [heq1]; exact hn1.2.2.1, by rw [heq1]; exact hn1.2.2.2,
           by rw [heq2]; exact hn2.2.2.1, by rw [heq2]; exact hn2.2.2.2,
           by rw [h00f, h01f]; exact hfw0, by rw [h00f, h01f]; exact hfw1,
           by rw [h00f, h10f]; exact hfz0, by rw [h00f, h10f]; exact hfz1,
           by rw [h00g, h01g]; exact hgw0, by rw [h00g, h01g]; exact hgw1,
           by rw [h00g, h10g]; exact hgz0, by rw [h00g, h10g]; exact hgz1⟩
  · dsimp only
    have hrow := checkFixedRow_sound _ _ _ _ (fixed_all_rows_ok b hb)
    have hlen1 : (fixedF_rows[b + 1]!).length = 159 - 2 * b := by have := fixedF_row_len (b + 1) (by omega); omega
    rcases checkFixedS2_slopes _ _ _ _ _ _ _ ((hrow.2 d hd1 (by omega)).2 (by omega)) with
      ⟨⟨hfw0, hfw1⟩, ⟨hfz0, hfz1⟩, ⟨hgw0, hgw1⟩, ⟨hgz0, hgz1⟩⟩
    have hn0 := fixed_node_bounds b (d + 1) (by omega) (by omega)
    have hn1 := fixed_node_bounds (b + 1) (d - 1) (by omega) (by omega)
    have hn2 := fixed_node_bounds (b + 1) d (by omega) (by omega)
    have h01f : fixedF_arr[nodeIdx 80 (b + d + 1) b]! = (fixedF_rows[b]!)[d + 1]! := by
      have h : b + d + 1 = b + (d + 1) := by omega
      rw [h]; exact fixedF_nodeIdx b (d + 1) (by omega) (by omega)
    have h10f : fixedF_arr[nodeIdx 80 (b + d) (b + 1)]! = (fixedF_rows[b + 1]!)[d - 1]! := by
      have h : b + d = (b + 1) + (d - 1) := by omega
      rw [h]; exact fixedF_nodeIdx (b + 1) (d - 1) (by omega) (by omega)
    have h11f : fixedF_arr[nodeIdx 80 (b + d + 1) (b + 1)]! = (fixedF_rows[b + 1]!)[d]! := by
      have h : b + d + 1 = (b + 1) + d := by omega
      rw [h]; exact fixedF_nodeIdx (b + 1) d (by omega) (by omega)
    have h01g : fixedG_arr[nodeIdx 80 (b + d + 1) b]! = (fixedG_rows[b]!)[d + 1]! := by
      have h : b + d + 1 = b + (d + 1) := by omega
      rw [h]; exact fixedG_nodeIdx b (d + 1) (by omega) (by omega)
    have h10g : fixedG_arr[nodeIdx 80 (b + d) (b + 1)]! = (fixedG_rows[b + 1]!)[d - 1]! := by
      have h : b + d = (b + 1) + (d - 1) := by omega
      rw [h]; exact fixedG_nodeIdx (b + 1) (d - 1) (by omega) (by omega)
    have h11g : fixedG_arr[nodeIdx 80 (b + d + 1) (b + 1)]! = (fixedG_rows[b + 1]!)[d]! := by
      have h : b + d + 1 = (b + 1) + d := by omega
      rw [h]; exact fixedG_nodeIdx (b + 1) d (by omega) (by omega)
    have heq0 : b + d + 1 = b + (d + 1) := by omega
    have heq1 : b + d = (b + 1) + (d - 1) := by omega
    have heq2 : b + d + 1 = (b + 1) + d := by omega
    exact ⟨by rw [heq0]; exact hn0.1, by rw [heq0]; exact hn0.2.1,
           by rw [heq1]; exact hn1.1, by rw [heq1]; exact hn1.2.1,
           by rw [heq2]; exact hn2.1, by rw [heq2]; exact hn2.2.1,
           by rw [heq0]; exact hn0.2.2.1, by rw [heq0]; exact hn0.2.2.2,
           by rw [heq1]; exact hn1.2.2.1, by rw [heq1]; exact hn1.2.2.2,
           by rw [heq2]; exact hn2.2.2.1, by rw [heq2]; exact hn2.2.2.2,
           by rw [h10f, h11f]; exact hfw0, by rw [h10f, h11f]; exact hfw1,
           by rw [h01f, h11f]; exact hfz0, by rw [h01f, h11f]; exact hfz1,
           by rw [h10g, h11g]; exact hgw0, by rw [h10g, h11g]; exact hgw1,
           by rw [h01g, h11g]; exact hgz0, by rw [h01g, h11g]; exact hgz1⟩

/-- Certified characteristic-triangle mesh step `h = 361 / 16000`. -/
noncomputable abbrev hFix : ℝ := (361 : ℝ) / 16000

/-- Certified fixed-time horizon `T_cert = 361 / 200 = 1.805`. -/
noncomputable abbrev TFix : ℝ := (361 : ℝ) / 200

/-- Scaling factor `SCALE = 10^7`. -/
noncomputable abbrev SFix : ℝ := (10000000 : ℝ)

/-- Certified spectral margin `δ = 1 / 10000`. -/
noncomputable abbrev δFix : ℝ := (1 : ℝ) / 10000

/-- Global single-valued fixed-time P1 field `F_P1(w, z)`. -/
noncomputable def FP1 (w z : ℝ) : ℝ := p1CellEval fixedF_arr 80 SFix (w / hFix) (z / hFix)

/-- Global single-valued fixed-time P1 field `G_P1(w, z)`. -/
noncomputable def GP1 (w z : ℝ) : ℝ := p1CellEval fixedG_arr 80 SFix (w / hFix) (z / hFix)

/-- Membership in the closed certified characteristic triangle `{0 ≤ z ≤ w, w + z ≤ 2 * TFix}`. -/
def inTri (w z : ℝ) : Prop := 0 ≤ z ∧ z ≤ w ∧ w + z ≤ 2 * TFix

lemma hFix_pos : (0 : ℝ) < hFix := by norm_num [hFix]
lemma SFix_pos : (0 : ℝ) < SFix := by norm_num [SFix]

/-- Extract real slope bounds on every simplex `s ∈ gridSimplices 80` from `fixed_time_1805_global_bounds_verified`. -/
lemma simplex_slope_bounds {s : SimplexSpec} (hs : s ∈ gridSimplices 80) :
    let fw := ((fixedF_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
    let fz := ((fixedF_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
    let gw := ((fixedG_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
    let gz := ((fixedG_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
    (0 ≤ fw ∧ fw ≤ 15) ∧ (0 ≤ fz ∧ fz ≤ 15) ∧ (0 ≤ gw ∧ gw ≤ 100) ∧ (0 ≤ gz ∧ gz ≤ 100) := by
  have hb := List.all_eq_true.mp fixed_time_1805_global_bounds_verified s hs
  simp only [decide_eq_true_eq] at hb
  rcases hb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hfw0, hfw1, hfz0, hfz1, hgw0, hgw1, hgz0, hgz1⟩
  have hden : (0 : ℝ) < SFix * hFix := mul_pos SFix_pos hFix_pos
  have hfw0r : (0 : ℝ) ≤ (fixedF_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) := by exact_mod_cast hfw0
  have hfw1r : (fixedF_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) ≤ 3100000 := by exact_mod_cast hfw1
  have hfz0r : (0 : ℝ) ≤ (fixedF_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) := by exact_mod_cast hfz0
  have hfz1r : (fixedF_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) ≤ 3100000 := by exact_mod_cast hfz1
  have hgw0r : (0 : ℝ) ≤ (fixedG_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) := by exact_mod_cast hgw0
  have hgw1r : (fixedG_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) ≤ 22000000 := by exact_mod_cast hgw1
  have hgz0r : (0 : ℝ) ≤ (fixedG_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) := by exact_mod_cast hgz0
  have hgz1r : (fixedG_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) ≤ 22000000 := by exact_mod_cast hgz1
  have h15 : (3100000 : ℝ) ≤ 15 * (SFix * hFix) := by norm_num [SFix, hFix]
  have h100 : (22000000 : ℝ) ≤ 100 * (SFix * hFix) := by norm_num [SFix, hFix]
  exact ⟨⟨div_nonneg hfw0r (le_of_lt hden), (div_le_iff₀ hden).mpr (le_trans hfw1r h15)⟩,
         ⟨div_nonneg hfz0r (le_of_lt hden), (div_le_iff₀ hden).mpr (le_trans hfz1r h15)⟩,
         ⟨div_nonneg hgw0r (le_of_lt hden), (div_le_iff₀ hden).mpr (le_trans hgw1r h100)⟩,
         ⟨div_nonneg hgz0r (le_of_lt hden), (div_le_iff₀ hden).mpr (le_trans hgz1r h100)⟩⟩

private lemma convex_comb_value_bounds {f0 f1 f2 g0 g1 g2 l0 l1 l2 : ℝ}
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hlsum : l0 + l1 + l2 = 1)
    (hf0l : 0 ≤ f0) (hf0u : f0 ≤ 9994154)
    (hf1l : 0 ≤ f1) (hf1u : f1 ≤ 9994154)
    (hf2l : 0 ≤ f2) (hf2u : f2 ≤ 9994154)
    (hg0l : 10000000 ≤ g0) (hg0u : g0 ≤ 50000000)
    (hg1l : 10000000 ≤ g1) (hg1u : g1 ≤ 50000000)
    (hg2l : 10000000 ≤ g2) (hg2u : g2 ≤ 50000000) :
    (0 ≤ (l0 * f0 + l1 * f1 + l2 * f2) / SFix ∧ (l0 * f0 + l1 * f1 + l2 * f2) / SFix ≤ 9994154 / 10000000) ∧
    (1 ≤ (l0 * g0 + l1 * g1 + l2 * g2) / SFix ∧ (l0 * g0 + l1 * g1 + l2 * g2) / SFix ≤ 5) ∧
    (0 ≤ (l0 * g0 + l1 * g1 + l2 * g2) / SFix - (l0 * f0 + l1 * f1 + l2 * f2) / SFix ∧
     (l0 * g0 + l1 * g1 + l2 * g2) / SFix - (l0 * f0 + l1 * f1 + l2 * f2) / SFix ≤ 5) := by
  have hFl : 0 ≤ (l0 * f0 + l1 * f1 + l2 * f2) / SFix := by positivity
  have hFu : (l0 * f0 + l1 * f1 + l2 * f2) / SFix ≤ 9994154 / 10000000 := by
    rw [div_le_div_iff_of_pos_right SFix_pos]
    have h0 := mul_le_mul_of_nonneg_left hf0u hl0
    have h1 := mul_le_mul_of_nonneg_left hf1u hl1
    have h2 := mul_le_mul_of_nonneg_left hf2u hl2
    have hsum : l0 * 9994154 + l1 * 9994154 + l2 * 9994154 = 9994154 := by
      rw [← add_mul, ← add_mul, hlsum, one_mul]
    linarith
  have hGl : 1 ≤ (l0 * g0 + l1 * g1 + l2 * g2) / SFix := by
    rw [le_div_iff₀ SFix_pos]; norm_num [SFix]
    have h0 := mul_le_mul_of_nonneg_left hg0l hl0
    have h1 := mul_le_mul_of_nonneg_left hg1l hl1
    have h2 := mul_le_mul_of_nonneg_left hg2l hl2
    have hsum : l0 * 10000000 + l1 * 10000000 + l2 * 10000000 = 10000000 := by
      rw [← add_mul, ← add_mul, hlsum, one_mul]
    linarith
  have hGu : (l0 * g0 + l1 * g1 + l2 * g2) / SFix ≤ 5 := by
    rw [div_le_iff₀ SFix_pos]; norm_num [SFix]
    have h0 := mul_le_mul_of_nonneg_left hg0u hl0
    have h1 := mul_le_mul_of_nonneg_left hg1u hl1
    have h2 := mul_le_mul_of_nonneg_left hg2u hl2
    have hsum : l0 * 50000000 + l1 * 50000000 + l2 * 50000000 = 50000000 := by
      rw [← add_mul, ← add_mul, hlsum, one_mul]
    linarith
  exact ⟨⟨hFl, hFu⟩, ⟨hGl, hGu⟩, ⟨by linarith, by linarith⟩⟩

/-- Pointwise value bounds on `FP1` and `GP1` over the ENTIRE closed characteristic triangle! -/
theorem fp1_gp1_value_bounds {w z : ℝ} (hT : inTri w z) :
    (0 ≤ FP1 w z ∧ FP1 w z ≤ (9994154 : ℝ) / 10000000) ∧
    (1 ≤ GP1 w z ∧ GP1 w z ≤ 5) ∧
    (0 ≤ GP1 w z - FP1 w z ∧ GP1 w z - FP1 w z ≤ 5) := by
  have hsum' : w + z ≤ 2 * (80 : Nat) * hFix := by
    have h2 := hT.2.2; push_cast; norm_num [hFix, TFix] at h2 ⊢; linarith
  rcases locate_point_in_gridSimplices (Ng := 80) (by omega) hFix_pos hT.1 hT.2.1 hsum'
    with ⟨s, hs, l0, l1, l2, hl0, hl1, hl2, hlsum, hw, hz, _⟩
  have hF_eq : FP1 w z = evalOnSimplex fixedF_arr 80 SFix s l0 l1 l2 :=
    (evalOnSimplex_eq_p1CellEval fixedF_arr SFix hFix_pos hs hl0 hl1 hl2 hlsum hw hz).symm
  have hG_eq : GP1 w z = evalOnSimplex fixedG_arr 80 SFix s l0 l1 l2 :=
    (evalOnSimplex_eq_p1CellEval fixedG_arr SFix hFix_pos hs hl0 hl1 hl2 hlsum hw hz).symm
  have hb := List.all_eq_true.mp fixed_time_1805_global_bounds_verified s hs
  simp only [decide_eq_true_eq] at hb
  rcases hb with ⟨hf0l, hf0u, hf1l, hf1u, hf2l, hf2u, hg0l, hg0u, hg1l, hg1u, hg2l, hg2u, _⟩
  rw [hF_eq, hG_eq]; unfold evalOnSimplex
  exact convex_comb_value_bounds hl0 hl1 hl2 hlsum
    (by exact_mod_cast hf0l) (by exact_mod_cast hf0u)
    (by exact_mod_cast hf1l) (by exact_mod_cast hf1u)
    (by exact_mod_cast hf2l) (by exact_mod_cast hf2u)
    (by exact_mod_cast hg0l) (by exact_mod_cast hg0u)
    (by exact_mod_cast hg1l) (by exact_mod_cast hg1u)
    (by exact_mod_cast hg2l) (by exact_mod_cast hg2u)

/-! ### Part 2: Reusable Simplex Constructors, Exact Differences, Short-Step Bounds & 4-Point Identification -/

private def diagSimp (a : Nat) : SimplexSpec :=
  { v0a := a, v0b := a, v1a := a + 1, v1b := a, v2a := a + 1, v2b := a + 1,
    fw0a := a, fw0b := a, fw1a := a + 1, fw1b := a,
    fz0a := a + 1, fz0b := a, fz1a := a + 1, fz1b := a + 1,
    xmax_u := 1, isDiag := true }

private def lowerSimp (a b : Nat) : SimplexSpec :=
  { v0a := a, v0b := b, v1a := a + 1, v1b := b, v2a := a, v2b := b + 1,
    fw0a := a, fw0b := b, fw1a := a + 1, fw1b := b,
    fz0a := a, fz0b := b, fz1a := a, fz1b := b + 1,
    xmax_u := Int.ofNat (a - b + 1), isDiag := false }

private def upperSimp (a b : Nat) : SimplexSpec :=
  { v0a := a + 1, v0b := b, v1a := a, v1b := b + 1, v2a := a + 1, v2b := b + 1,
    fw0a := a, fw0b := b + 1, fw1a := a + 1, fw1b := b + 1,
    fz0a := a + 1, fz0b := b, fz1a := a + 1, fz1b := b + 1,
    xmax_u := Int.ofNat (a - b + 1), isDiag := false }

private lemma mem_diagSimp {a : Nat} (ha : a < 80) : diagSimp a ∈ gridSimplices 80 := by
  unfold gridSimplices diagSimp
  rw [List.mem_flatMap]; refine ⟨a, List.mem_range.mpr ha, ?_⟩
  rw [List.mem_flatMap]; refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
  simp

private lemma mem_lowerSimp {a b : Nat} (hba : b < a) (hab : a + b < 160) : lowerSimp a b ∈ gridSimplices 80 := by
  unfold gridSimplices lowerSimp
  rw [List.mem_flatMap]; refine ⟨b, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]; refine ⟨a - b, List.mem_range.mpr (by omega), ?_⟩
  have hne : (a - b == 0) = false := beq_false_of_ne (by omega)
  have hadd : b + (a - b) = a := by omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hadd]
  split_ifs <;> simp

private lemma mem_upperSimp {a b : Nat} (hba : b < a) (hup : a + b + 2 ≤ 160) : upperSimp a b ∈ gridSimplices 80 := by
  unfold gridSimplices upperSimp
  rw [List.mem_flatMap]; refine ⟨b, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]; refine ⟨a - b, List.mem_range.mpr (by omega), ?_⟩
  have hne : (a - b == 0) = false := beq_false_of_ne (by omega)
  have hadd : b + (a - b) = a := by omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hadd, hup]
  simp

/-- Reusable exact evaluation & affine difference on `diagSimp a` (ONE `ring` call for all callers!). -/
private lemma diagSimp_eval {a : Nat} (ha : a < 80) (F : Array Int) {w z : ℝ}
    (hl0 : w ≤ ((a : ℝ) + 1) * hFix) (hl1 : z ≤ w) (hl2 : (a : ℝ) * hFix ≤ z) :
    p1CellEval F 80 SFix (w / hFix) (z / hFix) =
      evalOnSimplex F 80 SFix (diagSimp a) ((a : ℝ) + 1 - w / hFix) (w / hFix - z / hFix) (z / hFix - a) ∧
    w = (((a : ℝ) + 1 - w / hFix) * ((diagSimp a).v0a : ℝ) + (w / hFix - z / hFix) * ((diagSimp a).v1a : ℝ) +
         (z / hFix - a) * ((diagSimp a).v2a : ℝ)) * hFix ∧
    z = (((a : ℝ) + 1 - w / hFix) * ((diagSimp a).v0b : ℝ) + (w / hFix - z / hFix) * ((diagSimp a).v1b : ℝ) +
         (z / hFix - a) * ((diagSimp a).v2b : ℝ)) * hFix := by
  have hh_ne : hFix ≠ 0 := ne_of_gt hFix_pos
  have hw_eq : w = (w / hFix) * hFix := (div_mul_cancel₀ w hh_ne).symm
  have hz_eq : z = (z / hFix) * hFix := (div_mul_cancel₀ z hh_ne).symm
  have h1 : 0 ≤ (a : ℝ) + 1 - w / hFix := sub_nonneg.mpr ((div_le_iff₀ hFix_pos).mpr hl0)
  have h2 : 0 ≤ w / hFix - z / hFix := sub_nonneg.mpr (div_le_div_of_nonneg_right hl1 (le_of_lt hFix_pos))
  have h3 : 0 ≤ z / hFix - a := sub_nonneg.mpr ((le_div_iff₀ hFix_pos).mpr hl2)
  have hcw : w = (((a : ℝ) + 1 - w / hFix) * ((diagSimp a).v0a : ℝ) + (w / hFix - z / hFix) * ((diagSimp a).v1a : ℝ) +
       (z / hFix - a) * ((diagSimp a).v2a : ℝ)) * hFix := by
    dsimp only [diagSimp]; push_cast; calc w = (w / hFix) * hFix := hw_eq
      _ = _ := by ring
  have hcz : z = (((a : ℝ) + 1 - w / hFix) * ((diagSimp a).v0b : ℝ) + (w / hFix - z / hFix) * ((diagSimp a).v1b : ℝ) +
       (z / hFix - a) * ((diagSimp a).v2b : ℝ)) * hFix := by
    dsimp only [diagSimp]; push_cast; calc z = (z / hFix) * hFix := hz_eq
      _ = _ := by ring
  exact ⟨(evalOnSimplex_eq_p1CellEval F SFix hFix_pos (mem_diagSimp ha) h1 h2 h3 (by ring) hcw hcz).symm, hcw, hcz⟩

/-- Reusable exact evaluation on `lowerSimp a b` (ONE `ring` call for all callers!). -/
private lemma lowerSimp_eval {a b : Nat} (hba : b < a) (hab : a + b < 160) (F : Array Int) {w z : ℝ}
    (hwl : (a : ℝ) * hFix ≤ w) (hzl : (b : ℝ) * hFix ≤ z)
    (hsum : (w / hFix - a) + (z / hFix - b) ≤ 1) :
    p1CellEval F 80 SFix (w / hFix) (z / hFix) =
      evalOnSimplex F 80 SFix (lowerSimp a b) (1 - (w / hFix - a) - (z / hFix - b)) (w / hFix - a) (z / hFix - b) ∧
    w = ((1 - (w / hFix - a) - (z / hFix - b)) * ((lowerSimp a b).v0a : ℝ) + (w / hFix - a) * ((lowerSimp a b).v1a : ℝ) +
         (z / hFix - b) * ((lowerSimp a b).v2a : ℝ)) * hFix ∧
    z = ((1 - (w / hFix - a) - (z / hFix - b)) * ((lowerSimp a b).v0b : ℝ) + (w / hFix - a) * ((lowerSimp a b).v1b : ℝ) +
         (z / hFix - b) * ((lowerSimp a b).v2b : ℝ)) * hFix := by
  have hh_ne : hFix ≠ 0 := ne_of_gt hFix_pos
  have hw_eq : w = (w / hFix) * hFix := (div_mul_cancel₀ w hh_ne).symm
  have hz_eq : z = (z / hFix) * hFix := (div_mul_cancel₀ z hh_ne).symm
  have h1 : 0 ≤ 1 - (w / hFix - a) - (z / hFix - b) := by linarith
  have h2 : 0 ≤ w / hFix - a := sub_nonneg.mpr ((le_div_iff₀ hFix_pos).mpr hwl)
  have h3 : 0 ≤ z / hFix - b := sub_nonneg.mpr ((le_div_iff₀ hFix_pos).mpr hzl)
  have hcw : w = ((1 - (w / hFix - a) - (z / hFix - b)) * ((lowerSimp a b).v0a : ℝ) + (w / hFix - a) * ((lowerSimp a b).v1a : ℝ) +
       (z / hFix - b) * ((lowerSimp a b).v2a : ℝ)) * hFix := by
    dsimp only [lowerSimp]; push_cast; calc w = (w / hFix) * hFix := hw_eq
      _ = _ := by ring
  have hcz : z = ((1 - (w / hFix - a) - (z / hFix - b)) * ((lowerSimp a b).v0b : ℝ) + (w / hFix - a) * ((lowerSimp a b).v1b : ℝ) +
       (z / hFix - b) * ((lowerSimp a b).v2b : ℝ)) * hFix := by
    dsimp only [lowerSimp]; push_cast; calc z = (z / hFix) * hFix := hz_eq
      _ = _ := by ring
  exact ⟨(evalOnSimplex_eq_p1CellEval F SFix hFix_pos (mem_lowerSimp hba hab) h1 h2 h3 (by ring) hcw hcz).symm, hcw, hcz⟩

/-- Reusable exact evaluation on `upperSimp a b` (ONE `ring` call for all callers!). -/
private lemma upperSimp_eval {a b : Nat} (hba : b < a) (hup : a + b + 2 ≤ 160) (F : Array Int) {w z : ℝ}
    (hwu : w ≤ ((a : ℝ) + 1) * hFix) (hzu : z ≤ ((b : ℝ) + 1) * hFix)
    (hsum : 1 ≤ (w / hFix - a) + (z / hFix - b)) :
    p1CellEval F 80 SFix (w / hFix) (z / hFix) =
      evalOnSimplex F 80 SFix (upperSimp a b) (1 - (z / hFix - b)) (1 - (w / hFix - a)) ((w / hFix - a) + (z / hFix - b) - 1) ∧
    w = ((1 - (z / hFix - b)) * ((upperSimp a b).v0a : ℝ) + (1 - (w / hFix - a)) * ((upperSimp a b).v1a : ℝ) +
         ((w / hFix - a) + (z / hFix - b) - 1) * ((upperSimp a b).v2a : ℝ)) * hFix ∧
    z = ((1 - (z / hFix - b)) * ((upperSimp a b).v0b : ℝ) + (1 - (w / hFix - a)) * ((upperSimp a b).v1b : ℝ) +
         ((w / hFix - a) + (z / hFix - b) - 1) * ((upperSimp a b).v2b : ℝ)) * hFix := by
  have hh_ne : hFix ≠ 0 := ne_of_gt hFix_pos
  have hw_eq : w = (w / hFix) * hFix := (div_mul_cancel₀ w hh_ne).symm
  have hz_eq : z = (z / hFix) * hFix := (div_mul_cancel₀ z hh_ne).symm
  have h1 : 0 ≤ 1 - (z / hFix - b) := by have := (div_le_iff₀ hFix_pos).mpr hzu; linarith
  have h2 : 0 ≤ 1 - (w / hFix - a) := by have := (div_le_iff₀ hFix_pos).mpr hwu; linarith
  have h3 : 0 ≤ (w / hFix - a) + (z / hFix - b) - 1 := sub_nonneg.mpr hsum
  have hcw : w = ((1 - (z / hFix - b)) * ((upperSimp a b).v0a : ℝ) + (1 - (w / hFix - a)) * ((upperSimp a b).v1a : ℝ) +
       ((w / hFix - a) + (z / hFix - b) - 1) * ((upperSimp a b).v2a : ℝ)) * hFix := by
    dsimp only [upperSimp]; push_cast; calc w = (w / hFix) * hFix := hw_eq
      _ = _ := by ring
  have hcz : z = ((1 - (z / hFix - b)) * ((upperSimp a b).v0b : ℝ) + (1 - (w / hFix - a)) * ((upperSimp a b).v1b : ℝ) +
       ((w / hFix - a) + (z / hFix - b) - 1) * ((upperSimp a b).v2b : ℝ)) * hFix := by
    dsimp only [upperSimp]; push_cast; calc z = (z / hFix) * hFix := hz_eq
      _ = _ := by ring
  exact ⟨(evalOnSimplex_eq_p1CellEval F SFix hFix_pos (mem_upperSimp hba hup) h1 h2 h3 (by ring) hcw hcz).symm, hcw, hcz⟩

/-- Helper: exact difference & slope bounds for any two points represented on the same simplex `s`. -/
private lemma same_simplex_diff_bounds (F : Array Int) {L : ℝ}
    (hslope : ∀ s ∈ gridSimplices 80,
      let fw := ((F[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (F[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
      let fz := ((F[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (F[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
      (0 ≤ fw ∧ fw ≤ L) ∧ (0 ≤ fz ∧ fz ≤ L))
    {s : SimplexSpec} (hs : s ∈ gridSimplices 80)
    {w1 z1 w2 z2 l0 l1 l2 l0' l1' l2' : ℝ}
    (he1 : p1CellEval F 80 SFix (w1 / hFix) (z1 / hFix) = evalOnSimplex F 80 SFix s l0 l1 l2)
    (he2 : p1CellEval F 80 SFix (w2 / hFix) (z2 / hFix) = evalOnSimplex F 80 SFix s l0' l1' l2')
    (hsum1 : l0 + l1 + l2 = 1) (hsum2 : l0' + l1' + l2' = 1)
    (hw1 : w1 = (l0 * s.v0a + l1 * s.v1a + l2 * s.v2a) * hFix)
    (hz1 : z1 = (l0 * s.v0b + l1 * s.v1b + l2 * s.v2b) * hFix)
    (hw2 : w2 = (l0' * s.v0a + l1' * s.v1a + l2' * s.v2a) * hFix)
    (hz2 : z2 = (l0' * s.v0b + l1' * s.v1b + l2' * s.v2b) * hFix)
    (hwle : w1 ≤ w2) (hzle : z1 ≤ z2) :
    0 ≤ p1CellEval F 80 SFix (w1 / hFix) (z1 / hFix) - p1CellEval F 80 SFix (w2 / hFix) (z2 / hFix) ∧
    p1CellEval F 80 SFix (w1 / hFix) (z1 / hFix) - p1CellEval F 80 SFix (w2 / hFix) (z2 / hFix) ≤
      L * ((w2 - w1) + (z2 - z1)) := by
  have hgrad := simplex_affine_gradient F (ne_of_gt SFix_pos) (ne_of_gt hFix_pos) hs hsum1 hsum2 hw1 hz1 hw2 hz2
  rw [he1, he2]
  have hdiff : evalOnSimplex F 80 SFix s l0 l1 l2 - evalOnSimplex F 80 SFix s l0' l1' l2' =
      (((F[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (F[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)) * (w2 - w1) +
      (((F[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (F[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)) * (z2 - z1) := by
    have hneg : evalOnSimplex F 80 SFix s l0 l1 l2 - evalOnSimplex F 80 SFix s l0' l1' l2' =
        -(evalOnSimplex F 80 SFix s l0' l1' l2' - evalOnSimplex F 80 SFix s l0 l1 l2) := by ring
    rw [hneg, hgrad]; ring
  rw [hdiff]
  rcases hslope s hs with ⟨⟨hfw0, hfwL⟩, ⟨hfz0, hfzL⟩⟩
  have hdw : 0 ≤ w2 - w1 := sub_nonneg.mpr hwle
  have hdz : 0 ≤ z2 - z1 := sub_nonneg.mpr hzle
  refine ⟨add_nonneg (mul_nonneg hfw0 hdw) (mul_nonneg hfz0 hdz), ?_⟩
  calc _ ≤ L * (w2 - w1) + L * (z2 - z1) := add_le_add (mul_le_mul_of_nonneg_right hfwL hdw) (mul_le_mul_of_nonneg_right hfzL hdz)
    _ = L * ((w2 - w1) + (z2 - z1)) := by ring

private lemma horiz_cell_bounds (F : Array Int) {L : ℝ}
    (hslope : ∀ s ∈ gridSimplices 80,
      let fw := ((F[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (F[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
      let fz := ((F[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (F[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
      (0 ≤ fw ∧ fw ≤ L) ∧ (0 ≤ fz ∧ fz ≤ L))
    {a b : Nat} {w1 w2 z : ℝ} (hba : b ≤ a) (hab : a + b < 160)
    (hw1l : (a : ℝ) * hFix ≤ w1) (hwle : w1 ≤ w2) (hw2u : w2 ≤ ((a : ℝ) + 1) * hFix)
    (hzl : (b : ℝ) * hFix ≤ z) (hzu : z ≤ ((b : ℝ) + 1) * hFix)
    (hzw1 : z ≤ w1) (hsum2 : w2 + z ≤ 2 * TFix) :
    0 ≤ p1CellEval F 80 SFix (w1 / hFix) (z / hFix) - p1CellEval F 80 SFix (w2 / hFix) (z / hFix) ∧
    p1CellEval F 80 SFix (w1 / hFix) (z / hFix) - p1CellEval F 80 SFix (w2 / hFix) (z / hFix) ≤ L * (w2 - w1) := by
  by_cases heq : b = a
  · subst heq
    have ha80 : b < 80 := by omega
    have e1 := diagSimp_eval ha80 F (le_trans hwle hw2u) hzw1 hzl
    have e2 := diagSimp_eval ha80 F hw2u (le_trans hzw1 hwle) hzl
    simpa only [sub_self, add_zero] using
      same_simplex_diff_bounds F hslope (mem_diagSimp ha80) e1.1 e2.1 (by ring) (by ring) e1.2.1 e1.2.2 e2.2.1 e2.2.2 hwle (le_refl z)
  · have hba_lt : b < a := lt_of_le_of_ne hba heq
    have huwle : w1 / hFix ≤ w2 / hFix := div_le_div_of_nonneg_right hwle (le_of_lt hFix_pos)
    by_cases h1 : (w2 / hFix - a) + (z / hFix - b) ≤ 1
    · have e1 := lowerSimp_eval hba_lt hab F hw1l hzl (by linarith)
      have e2 := lowerSimp_eval hba_lt hab F (le_trans hw1l hwle) hzl h1
      simpa only [sub_self, add_zero] using
        same_simplex_diff_bounds F hslope (mem_lowerSimp hba_lt hab) e1.1 e2.1 (by ring) (by ring) e1.2.1 e1.2.2 e2.2.1 e2.2.2 hwle (le_refl z)
    · have hup : a + b + 2 ≤ 160 := by
        have hsum2u : w2 / hFix + z / hFix ≤ 160 := by
          rw [← add_div, div_le_iff₀ hFix_pos]; norm_num [hFix, TFix] at hsum2 ⊢; linarith
        have hlt : ((a + b + 1 : Nat) : ℝ) < (160 : Nat) := by push_cast; linarith
        have : a + b + 1 < 160 := by exact_mod_cast hlt
        omega
      by_cases h2 : 1 ≤ (w1 / hFix - a) + (z / hFix - b)
      · have e1 := upperSimp_eval hba_lt hup F (le_trans hwle hw2u) hzu h2
        have e2 := upperSimp_eval hba_lt hup F hw2u hzu (by linarith)
        simpa only [sub_self, add_zero] using
          same_simplex_diff_bounds F hslope (mem_upperSimp hba_lt hup) e1.1 e2.1 (by ring) (by ring) e1.2.1 e1.2.2 e2.2.1 e2.2.2 hwle (le_refl z)
      · set wm : ℝ := ((a : ℝ) + (1 - (z / hFix - b))) * hFix
        have hwm_div : wm / hFix = (a : ℝ) + (1 - (z / hFix - b)) := mul_div_cancel_right₀ _ (ne_of_gt hFix_pos)
        have hwm_ge : w1 ≤ wm := by rw [← div_le_iff₀ hFix_pos]; linarith
        have hwm_le : wm ≤ w2 := by rw [← le_div_iff₀ hFix_pos]; linarith
        have e1 := lowerSimp_eval hba_lt hab F hw1l hzl (by linarith)
        have em1 := lowerSimp_eval hba_lt hab F (le_trans hw1l hwm_ge) hzl (by rw [hwm_div]; linarith)
        have hlow := same_simplex_diff_bounds F hslope (mem_lowerSimp hba_lt hab) e1.1 em1.1 (by ring) (by ring) e1.2.1 e1.2.2 em1.2.1 em1.2.2 hwm_ge (le_refl z)
        have em2 := upperSimp_eval hba_lt hup F (le_trans hwm_le hw2u) hzu (by rw [hwm_div]; linarith)
        have e2 := upperSimp_eval hba_lt hup F hw2u hzu (by linarith)
        have hupp := same_simplex_diff_bounds F hslope (mem_upperSimp hba_lt hup) em2.1 e2.1 (by ring) (by ring) em2.2.1 em2.2.2 e2.2.1 e2.2.2 hwm_le (le_refl z)
        simp only [sub_self, add_zero] at hlow hupp
        exact ⟨by simpa [sub_add_sub_cancel] using add_nonneg hlow.1 hupp.1,
               by have h := add_le_add hlow.2 hupp.2; rw [sub_add_sub_cancel, ← mul_add, add_comm (wm - w1), sub_add_sub_cancel] at h; exact h⟩

private lemma vert_cell_bounds (F : Array Int) {L : ℝ}
    (hslope : ∀ s ∈ gridSimplices 80,
      let fw := ((F[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (F[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
      let fz := ((F[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (F[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
      (0 ≤ fw ∧ fw ≤ L) ∧ (0 ≤ fz ∧ fz ≤ L))
    {a b : Nat} {w z1 z2 : ℝ} (hba : b ≤ a) (hab : a + b < 160)
    (hwl : (a : ℝ) * hFix ≤ w) (hwu : w ≤ ((a : ℝ) + 1) * hFix)
    (hz1l : (b : ℝ) * hFix ≤ z1) (hzle : z1 ≤ z2) (hz2u : z2 ≤ ((b : ℝ) + 1) * hFix)
    (hzw2 : z2 ≤ w) (hsum2 : w + z2 ≤ 2 * TFix) :
    0 ≤ p1CellEval F 80 SFix (w / hFix) (z1 / hFix) - p1CellEval F 80 SFix (w / hFix) (z2 / hFix) ∧
    p1CellEval F 80 SFix (w / hFix) (z1 / hFix) - p1CellEval F 80 SFix (w / hFix) (z2 / hFix) ≤ L * (z2 - z1) := by
  by_cases heq : b = a
  · subst heq
    have ha80 : b < 80 := by omega
    have e1 := diagSimp_eval ha80 F hwu (le_trans hzle hzw2) hz1l
    have e2 := diagSimp_eval ha80 F hwu hzw2 (le_trans hz1l hzle)
    simpa only [sub_self, zero_add] using
      same_simplex_diff_bounds F hslope (mem_diagSimp ha80) e1.1 e2.1 (by ring) (by ring) e1.2.1 e1.2.2 e2.2.1 e2.2.2 (le_refl w) hzle
  · have hba_lt : b < a := lt_of_le_of_ne hba heq
    have huzle : z1 / hFix ≤ z2 / hFix := div_le_div_of_nonneg_right hzle (le_of_lt hFix_pos)
    by_cases h1 : (w / hFix - a) + (z2 / hFix - b) ≤ 1
    · have e1 := lowerSimp_eval hba_lt hab F hwl hz1l (by linarith)
      have e2 := lowerSimp_eval hba_lt hab F hwl (le_trans hz1l hzle) h1
      simpa only [sub_self, zero_add] using
        same_simplex_diff_bounds F hslope (mem_lowerSimp hba_lt hab) e1.1 e2.1 (by ring) (by ring) e1.2.1 e1.2.2 e2.2.1 e2.2.2 (le_refl w) hzle
    · have hup : a + b + 2 ≤ 160 := by
        have hsum2u : w / hFix + z2 / hFix ≤ 160 := by
          rw [← add_div, div_le_iff₀ hFix_pos]; norm_num [hFix, TFix] at hsum2 ⊢; linarith
        have hlt : ((a + b + 1 : Nat) : ℝ) < (160 : Nat) := by push_cast; linarith
        have : a + b + 1 < 160 := by exact_mod_cast hlt
        omega
      by_cases h2 : 1 ≤ (w / hFix - a) + (z1 / hFix - b)
      · have e1 := upperSimp_eval hba_lt hup F hwu (le_trans hzle hz2u) h2
        have e2 := upperSimp_eval hba_lt hup F hwu hz2u (by linarith)
        simpa only [sub_self, zero_add] using
          same_simplex_diff_bounds F hslope (mem_upperSimp hba_lt hup) e1.1 e2.1 (by ring) (by ring) e1.2.1 e1.2.2 e2.2.1 e2.2.2 (le_refl w) hzle
      · set zm : ℝ := ((b : ℝ) + (1 - (w / hFix - a))) * hFix
        have hzm_div : zm / hFix = (b : ℝ) + (1 - (w / hFix - a)) := mul_div_cancel_right₀ _ (ne_of_gt hFix_pos)
        have hzm_ge : z1 ≤ zm := by rw [← div_le_iff₀ hFix_pos]; linarith
        have hzm_le : zm ≤ z2 := by rw [← le_div_iff₀ hFix_pos]; linarith
        have e1 := lowerSimp_eval hba_lt hab F hwl hz1l (by linarith)
        have em1 := lowerSimp_eval hba_lt hab F hwl (le_trans hz1l hzm_ge) (by rw [hzm_div]; linarith)
        have hlow := same_simplex_diff_bounds F hslope (mem_lowerSimp hba_lt hab) e1.1 em1.1 (by ring) (by ring) e1.2.1 e1.2.2 em1.2.1 em1.2.2 (le_refl w) hzm_ge
        have em2 := upperSimp_eval hba_lt hup F hwu (le_trans hzm_le hz2u) (by rw [hzm_div]; linarith)
        have e2 := upperSimp_eval hba_lt hup F hwu hz2u (by linarith)
        have hupp := same_simplex_diff_bounds F hslope (mem_upperSimp hba_lt hup) em2.1 e2.1 (by ring) (by ring) em2.2.1 em2.2.2 e2.2.1 e2.2.2 (le_refl w) hzm_le
        simp only [sub_self, zero_add] at hlow hupp
        exact ⟨by simpa [sub_add_sub_cancel] using add_nonneg hlow.1 hupp.1,
               by have h := add_le_add hlow.2 hupp.2; rw [sub_add_sub_cancel, ← mul_add, add_comm (zm - z1), sub_add_sub_cancel] at h; exact h⟩

/-- **SHORT-STEP MONOTONICITY & LIPSCHITZ BOUND ON `FP1` / `GP1`** (for ANY step `0 ≤ Δw ≤ hFix`, `0 ≤ Δz ≤ hFix`):
    handles up to 1 cell boundary crossing in `w` and 1 in `z` cleanly! -/
theorem p1_short_step_bounds (F : Array Int) {L : ℝ}
    (hslope : ∀ s ∈ gridSimplices 80,
      let fw := ((F[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (F[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
      let fz := ((F[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (F[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
      (0 ≤ fw ∧ fw ≤ L) ∧ (0 ≤ fz ∧ fz ≤ L))
    {w1 z1 w2 z2 : ℝ} (hT1 : inTri w1 z1) (hT2 : inTri w2 z2)
    (hwle : w1 ≤ w2) (hzle : z1 ≤ z2) (hw_sm : w2 - w1 ≤ hFix) (hz_sm : z2 - z1 ≤ hFix) :
    0 ≤ p1CellEval F 80 SFix (w1 / hFix) (z1 / hFix) - p1CellEval F 80 SFix (w2 / hFix) (z2 / hFix) ∧
    p1CellEval F 80 SFix (w1 / hFix) (z1 / hFix) - p1CellEval F 80 SFix (w2 / hFix) (z2 / hFix) ≤
      L * ((w2 - w1) + (z2 - z1)) := by
  have h2T_eq : 2 * TFix = 160 * hFix := by norm_num [hFix, TFix]
  have hH : 0 ≤ p1CellEval F 80 SFix (w1 / hFix) (z1 / hFix) - p1CellEval F 80 SFix (w2 / hFix) (z1 / hFix) ∧
      p1CellEval F 80 SFix (w1 / hFix) (z1 / hFix) - p1CellEval F 80 SFix (w2 / hFix) (z1 / hFix) ≤ L * (w2 - w1) := by
    by_cases hweq : w1 = w2
    · subst hweq; simp
    · have hwlt : w1 < w2 := lt_of_le_of_ne hwle hweq
      have hsum_mid : w2 + z1 ≤ 2 * TFix := by linarith [hT2.2.2]
      set a := Nat.floor (w1 / hFix); set b := Nat.floor (z1 / hFix)
      have ha_le : (a : ℝ) * hFix ≤ w1 := (le_div_iff₀ hFix_pos).mp (Nat.floor_le (div_nonneg (le_trans hT1.1 hT1.2.1) (le_of_lt hFix_pos)))
      have ha_lt : w1 < ((a : ℝ) + 1) * hFix := (div_lt_iff₀ hFix_pos).mp (Nat.lt_floor_add_one (w1 / hFix))
      have hb_le : (b : ℝ) * hFix ≤ z1 := (le_div_iff₀ hFix_pos).mp (Nat.floor_le (div_nonneg hT1.1 (le_of_lt hFix_pos)))
      have hb_lt : z1 < ((b : ℝ) + 1) * hFix := (div_lt_iff₀ hFix_pos).mp (Nat.lt_floor_add_one (z1 / hFix))
      have hba : b ≤ a := Nat.floor_mono (div_le_div_of_nonneg_right hT1.2.1 (le_of_lt hFix_pos))
      have hab : a + b < 160 := by
        have h1 : ((a + b : Nat) : ℝ) * hFix < 160 * hFix := by push_cast; linarith
        exact_mod_cast (lt_of_mul_lt_mul_right h1 (le_of_lt hFix_pos))
      by_cases hsame : w2 ≤ ((a : ℝ) + 1) * hFix
      · exact horiz_cell_bounds F hslope hba hab ha_le hwle hsame hb_le (le_of_lt hb_lt) hT1.2.1 hsum_mid
      · push_neg at hsame
        set wm := ((a : ℝ) + 1) * hFix
        have hwm_def : wm = ((a : ℝ) + 1) * hFix := rfl
        have h1 := horiz_cell_bounds F hslope hba hab ha_le (le_of_lt ha_lt) (le_refl wm) hb_le (le_of_lt hb_lt) hT1.2.1 (by linarith)
        have hba1 : b ≤ a + 1 := by omega
        have hab1 : (a + 1) + b < 160 := by
          have h1' : (((a + 1) + b : Nat) : ℝ) * hFix < 160 * hFix := by push_cast; linarith [hwm_def]
          exact_mod_cast (lt_of_mul_lt_mul_right h1' (le_of_lt hFix_pos))
        have h2 := horiz_cell_bounds F hslope hba1 hab1 (by push_cast; exact le_refl wm) (le_of_lt hsame)
          (by push_cast; linarith [hwm_def]) hb_le (le_of_lt hb_lt) (by linarith [hT1.2.1, ha_lt]) hsum_mid
        exact ⟨by simpa [sub_add_sub_cancel] using add_nonneg h1.1 h2.1,
               by have h := add_le_add h1.2 h2.2; rw [sub_add_sub_cancel, ← mul_add, add_comm (wm - w1), sub_add_sub_cancel] at h; exact h⟩
  have hV : 0 ≤ p1CellEval F 80 SFix (w2 / hFix) (z1 / hFix) - p1CellEval F 80 SFix (w2 / hFix) (z2 / hFix) ∧
      p1CellEval F 80 SFix (w2 / hFix) (z1 / hFix) - p1CellEval F 80 SFix (w2 / hFix) (z2 / hFix) ≤ L * (z2 - z1) := by
    by_cases hzeq : z1 = z2
    · subst hzeq; simp
    · have hzlt : z1 < z2 := lt_of_le_of_ne hzle hzeq
      set a := Nat.floor (w2 / hFix); set b := Nat.floor (z1 / hFix)
      have ha_le : (a : ℝ) * hFix ≤ w2 := (le_div_iff₀ hFix_pos).mp (Nat.floor_le (div_nonneg (le_trans hT2.1 hT2.2.1) (le_of_lt hFix_pos)))
      have ha_lt : w2 < ((a : ℝ) + 1) * hFix := (div_lt_iff₀ hFix_pos).mp (Nat.lt_floor_add_one (w2 / hFix))
      have hb_le : (b : ℝ) * hFix ≤ z1 := (le_div_iff₀ hFix_pos).mp (Nat.floor_le (div_nonneg hT1.1 (le_of_lt hFix_pos)))
      have hb_lt : z1 < ((b : ℝ) + 1) * hFix := (div_lt_iff₀ hFix_pos).mp (Nat.lt_floor_add_one (z1 / hFix))
      have hba : b ≤ a := Nat.floor_mono (div_le_div_of_nonneg_right (le_trans hzle hT2.2.1) (le_of_lt hFix_pos))
      have hab : a + b < 160 := by
        have h1' : ((a + b : Nat) : ℝ) * hFix < 160 * hFix := by push_cast; linarith [hT2.2.2]
        exact_mod_cast (lt_of_mul_lt_mul_right h1' (le_of_lt hFix_pos))
      by_cases hsame : z2 ≤ ((b : ℝ) + 1) * hFix
      · exact vert_cell_bounds F hslope hba hab ha_le (le_of_lt ha_lt) hb_le hzle hsame hT2.2.1 hT2.2.2
      · push_neg at hsame
        set zm := ((b : ℝ) + 1) * hFix
        have hzm_def : zm = ((b : ℝ) + 1) * hFix := rfl
        have h1 := vert_cell_bounds F hslope hba hab ha_le (le_of_lt ha_lt) hb_le (le_of_lt hb_lt) (le_refl zm) (by linarith [hT2.2.1]) (by linarith [hT2.2.2])
        have hba1 : b + 1 ≤ a := by
          have : ((b + 1 : Nat) : ℝ) < ((a + 1 : Nat) : ℝ) := by
            have hlt' : zm < ((a : ℝ) + 1) * hFix := by linarith [hT2.2.1]
            push_cast; exact lt_of_mul_lt_mul_right hlt' (le_of_lt hFix_pos)
          have : b + 1 < a + 1 := by exact_mod_cast this
          omega
        have hab1 : a + (b + 1) < 160 := by
          have h1' : ((a + (b + 1) : Nat) : ℝ) * hFix < 160 * hFix := by push_cast; linarith [hT2.2.2, hzm_def]
          exact_mod_cast (lt_of_mul_lt_mul_right h1' (le_of_lt hFix_pos))
        have h2 := vert_cell_bounds F hslope hba1 hab1 ha_le (le_of_lt ha_lt) (by push_cast; exact le_refl zm)
          (le_of_lt hsame) (by push_cast; linarith [hzm_def]) hT2.2.1 hT2.2.2
        exact ⟨by simpa [sub_add_sub_cancel] using add_nonneg h1.1 h2.1,
               by have h := add_le_add h1.2 h2.2; rw [sub_add_sub_cancel, ← mul_add, add_comm (zm - z1), sub_add_sub_cancel] at h; exact h⟩
  exact ⟨by simpa [sub_add_sub_cancel] using add_nonneg hH.1 hV.1,
         by have h := add_le_add hH.2 hV.2; rw [sub_add_sub_cancel, ← mul_add] at h; exact h⟩

private lemma simplex_step_exact (F : Array Int) {s : SimplexSpec} (hs : s ∈ gridSimplices 80)
    {w1 z1 w2 z2 l0 l1 l2 l0' l1' l2' : ℝ}
    (he1 : p1CellEval F 80 SFix (w1 / hFix) (z1 / hFix) = evalOnSimplex F 80 SFix s l0 l1 l2)
    (he2 : p1CellEval F 80 SFix (w2 / hFix) (z2 / hFix) = evalOnSimplex F 80 SFix s l0' l1' l2')
    (hsum1 : l0 + l1 + l2 = 1) (hsum2 : l0' + l1' + l2' = 1)
    (hw1 : w1 = (l0 * s.v0a + l1 * s.v1a + l2 * s.v2a) * hFix)
    (hz1 : z1 = (l0 * s.v0b + l1 * s.v1b + l2 * s.v2b) * hFix)
    (hw2 : w2 = (l0' * s.v0a + l1' * s.v1a + l2' * s.v2a) * hFix)
    (hz2 : z2 = (l0' * s.v0b + l1' * s.v1b + l2' * s.v2b) * hFix) :
    p1CellEval F 80 SFix (w1 / hFix) (z1 / hFix) - p1CellEval F 80 SFix (w2 / hFix) (z2 / hFix) =
      (((F[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (F[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)) * (w2 - w1) +
      (((F[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (F[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)) * (z2 - z1) := by
  have hg := simplex_affine_gradient F (ne_of_gt SFix_pos) (ne_of_gt hFix_pos) hs hsum1 hsum2 hw1 hz1 hw2 hz2
  rw [he1, he2]
  have hneg : evalOnSimplex F 80 SFix s l0 l1 l2 - evalOnSimplex F 80 SFix s l0' l1' l2' =
      -(evalOnSimplex F 80 SFix s l0' l1' l2' - evalOnSimplex F 80 SFix s l0 l1 l2) := by ring
  rw [hneg, hg]; ring

private lemma simplex_gap_eq (F G : Array Int) (s : SimplexSpec) (l0 l1 l2 : ℝ) :
    evalOnSimplex G 80 SFix s l0 l1 l2 - evalOnSimplex F 80 SFix s l0 l1 l2 =
      (l0 * ((G[nodeIdx 80 s.v0a s.v0b]! - F[nodeIdx 80 s.v0a s.v0b]! : ℤ) : ℝ) +
       l1 * ((G[nodeIdx 80 s.v1a s.v1b]! - F[nodeIdx 80 s.v1a s.v1b]! : ℤ) : ℝ) +
       l2 * ((G[nodeIdx 80 s.v2a s.v2b]! - F[nodeIdx 80 s.v2a s.v2b]! : ℤ) : ℝ)) / SFix := by
  unfold evalOnSimplex; push_cast; ring

private lemma build_four_point_res {w z η : ℝ} (hη : 0 < η) (hzw : z + 2 * η ≤ w)
    (s : SimplexSpec) (hs : s ∈ gridSimplices 80)
    {l0 l1 l2 lw0 lw1 lw2 lz0 lz1 lz2 lu0 lu1 lu2 : ℝ}
    (hL : 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ l0 + l1 + l2 = 1)
    (hLw : lw0 + lw1 + lw2 = 1) (hLz : lz0 + lz1 + lz2 = 1) (hLu : lu0 + lu1 + lu2 = 1)
    (hF0 : FP1 w z = evalOnSimplex fixedF_arr 80 SFix s l0 l1 l2)
    (hFw : FP1 (w + 2 * η) z = evalOnSimplex fixedF_arr 80 SFix s lw0 lw1 lw2)
    (hFz : FP1 w (z + 2 * η) = evalOnSimplex fixedF_arr 80 SFix s lz0 lz1 lz2)
    (hG0 : GP1 w z = evalOnSimplex fixedG_arr 80 SFix s l0 l1 l2)
    (hGu : GP1 (w + η) (z + η) = evalOnSimplex fixedG_arr 80 SFix s lu0 lu1 lu2)
    (hw0 : w = (l0 * s.v0a + l1 * s.v1a + l2 * s.v2a) * hFix)
    (hz0_e : z = (l0 * s.v0b + l1 * s.v1b + l2 * s.v2b) * hFix)
    (hww : w + 2 * η = (lw0 * s.v0a + lw1 * s.v1a + lw2 * s.v2a) * hFix)
    (hzw_e : z = (lw0 * s.v0b + lw1 * s.v1b + lw2 * s.v2b) * hFix)
    (hwz : w = (lz0 * s.v0a + lz1 * s.v1a + lz2 * s.v2a) * hFix)
    (hzz : z + 2 * η = (lz0 * s.v0b + lz1 * s.v1b + lz2 * s.v2b) * hFix)
    (hwu : w + η = (lu0 * s.v0a + lu1 * s.v1a + lu2 * s.v2a) * hFix)
    (hzu : z + η = (lu0 * s.v0b + lu1 * s.v1b + lu2 * s.v2b) * hFix)
    (hgeom : if s.isDiag = true then w - z = l1 * hFix ∧ s.xmax_u = 1 else w - z ≤ (s.xmax_u : ℝ) * hFix) :
    ∃ s ∈ gridSimplices 80,
      let a0 : ℝ := ((fixedF_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
      let a1 : ℝ := ((fixedF_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
      let gw : ℝ := ((fixedG_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
      let gz : ℝ := ((fixedG_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
      let a2 : ℝ := gw + gz
      let w_pt : ℝ := Real.sqrt ((w - z) / 4) * (GP1 w z - FP1 w z)
      (FP1 w z - FP1 (w + 2 * η) z = 2 * η * a0) ∧
      (FP1 w z - FP1 w (z + 2 * η) = 2 * η * a1) ∧
      (GP1 w z - GP1 (w + η) (z + η) = η * a2) ∧
      (∀ y0 y1 y2 : ℝ, δFix * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
        a0 * y0 ^ 2 + a1 * y1 ^ 2 + a2 * y2 ^ 2 - 2 * w_pt * y0 * y2 + 2 * w_pt * y1 * y2) := by
  refine ⟨s, hs, ?_, ?_, ?_, ?_⟩
  · have h := simplex_step_exact fixedF_arr hs hF0 hFw hL.2.2.2 hLw hw0 hz0_e hww hzw_e
    rw [add_sub_cancel_left, sub_self, mul_zero, add_zero] at h
    exact h.trans (mul_comm _ _)
  · have h := simplex_step_exact fixedF_arr hs hF0 hFz hL.2.2.2 hLz hw0 hz0_e hwz hzz
    rw [sub_self, mul_zero, zero_add, add_sub_cancel_left] at h
    exact h.trans (mul_comm _ _)
  · have h := simplex_step_exact fixedG_arr hs hG0 hGu hL.2.2.2 hLu hw0 hz0_e hwu hzu
    rw [add_sub_cancel_left, add_sub_cancel_left, ← add_mul] at h
    exact h.trans (mul_comm _ _)
  · have hpsd := fixed_time_1805_every_simplex_real_psd s hs
    have hgaps := List.all_eq_true.mp fixed_time_1805_all_simplex_gaps_nonneg s hs
    unfold checkFixedSimplexGaps at hgaps; simp only [decide_eq_true_eq] at hgaps
    have hcp := p1_barycentric_coupling_sq_le
      (S := 10000000) (Nh := 361) (Dh := 16000) (xmax_u := s.xmax_u)
      (g0 := fixedG_arr[nodeIdx 80 s.v0a s.v0b]! - fixedF_arr[nodeIdx 80 s.v0a s.v0b]!)
      (g1 := fixedG_arr[nodeIdx 80 s.v1a s.v1b]! - fixedF_arr[nodeIdx 80 s.v1a s.v1b]!)
      (g2 := fixedG_arr[nodeIdx 80 s.v2a s.v2b]! - fixedF_arr[nodeIdx 80 s.v2a s.v2b]!)
      (isDiag := s.isDiag) (w := w) (z := z) (l0 := l0) (l1 := l1) (l2 := l2)
      (by norm_num) (by norm_num) (by norm_num)
      (sub_nonneg.mpr hgaps.1) (sub_nonneg.mpr hgaps.2.1) (sub_nonneg.mpr hgaps.2.2)
      hL.1 hL.2.1 hL.2.2.1 hL.2.2.2 (by linarith) (by simpa [hFix] using hgeom)
    have hgap_eq : GP1 w z - FP1 w z =
        (l0 * ((fixedG_arr[nodeIdx 80 s.v0a s.v0b]! - fixedF_arr[nodeIdx 80 s.v0a s.v0b]! : ℤ) : ℝ) +
         l1 * ((fixedG_arr[nodeIdx 80 s.v1a s.v1b]! - fixedF_arr[nodeIdx 80 s.v1a s.v1b]! : ℤ) : ℝ) +
         l2 * ((fixedG_arr[nodeIdx 80 s.v2a s.v2b]! - fixedF_arr[nodeIdx 80 s.v2a s.v2b]! : ℤ) : ℝ)) / SFix := by
      rw [hG0, hF0]; exact simplex_gap_eq fixedF_arr fixedG_arr s l0 l1 l2
    rw [hgap_eq]; apply hpsd.2.2; simpa [fixedDmax, SFix] using hcp

private lemma nonseam_diag_branch {w z η : ℝ} {b : Nat} (hη : 0 < η) (hzw : z + 2 * η ≤ w)
    (hb80 : b < 80) (hb_le : (b : ℝ) * hFix ≤ z) (hw2_lt : w + 2 * η < ((b : ℝ) + 1) * hFix) :
    ∃ s ∈ gridSimplices 80,
      let a0 : ℝ := ((fixedF_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
      let a1 : ℝ := ((fixedF_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
      let gw : ℝ := ((fixedG_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
      let gz : ℝ := ((fixedG_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
      let a2 : ℝ := gw + gz
      let w_pt : ℝ := Real.sqrt ((w - z) / 4) * (GP1 w z - FP1 w z)
      (FP1 w z - FP1 (w + 2 * η) z = 2 * η * a0) ∧
      (FP1 w z - FP1 w (z + 2 * η) = 2 * η * a1) ∧
      (GP1 w z - GP1 (w + η) (z + η) = η * a2) ∧
      (∀ y0 y1 y2 : ℝ, δFix * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
        a0 * y0 ^ 2 + a1 * y1 ^ 2 + a2 * y2 ^ 2 - 2 * w_pt * y0 * y2 + 2 * w_pt * y1 * y2) := by
  have hh_ne : hFix ≠ 0 := ne_of_gt hFix_pos
  have eF0 := diagSimp_eval hb80 fixedF_arr (w := w) (z := z) (by linarith) (by linarith) hb_le
  have eFw := diagSimp_eval hb80 fixedF_arr (w := w + 2 * η) (z := z) (le_of_lt hw2_lt) (by linarith) hb_le
  have eFz := diagSimp_eval hb80 fixedF_arr (w := w) (z := z + 2 * η) (by linarith) hzw (by linarith)
  have eG0 := diagSimp_eval hb80 fixedG_arr (w := w) (z := z) (by linarith) (by linarith) hb_le
  have eGu := diagSimp_eval hb80 fixedG_arr (w := w + η) (z := z + η) (by linarith) (by linarith) (by linarith)
  exact build_four_point_res hη hzw (diagSimp b) (mem_diagSimp hb80)
    ⟨sub_nonneg.mpr ((div_le_iff₀ hFix_pos).mpr (by linarith)),
     sub_nonneg.mpr (div_le_div_of_nonneg_right (by linarith) (le_of_lt hFix_pos)),
     sub_nonneg.mpr ((le_div_iff₀ hFix_pos).mpr hb_le), by ring⟩
    (by ring) (by ring) (by ring) eF0.1 eFw.1 eFz.1 eG0.1 eGu.1
    eF0.2.1 eF0.2.2 eFw.2.1 eFw.2.2 eFz.2.1 eFz.2.2 eGu.2.1 eGu.2.2
    (by simp only [diagSimp, ↓reduceIte]; exact ⟨by rw [← sub_div, div_mul_cancel₀ _ hh_ne], trivial⟩)

private lemma nonseam_lower_branch {w z η : ℝ} {a b : Nat} (hη : 0 < η) (hzw : z + 2 * η ≤ w)
    (hba_lt : b < a) (hab : a + b < 160)
    (ha_le : (a : ℝ) * hFix ≤ w) (hb_le : (b : ℝ) * hFix ≤ z)
    (hwz_bound : w - z ≤ ((a : ℝ) - b + 1) * hFix)
    (hlow : ((w + 2 * η) / hFix - a) + (z / hFix - b) ≤ 1) :
    ∃ s ∈ gridSimplices 80,
      let a0 : ℝ := ((fixedF_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
      let a1 : ℝ := ((fixedF_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
      let gw : ℝ := ((fixedG_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
      let gz : ℝ := ((fixedG_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
      let a2 : ℝ := gw + gz
      let w_pt : ℝ := Real.sqrt ((w - z) / 4) * (GP1 w z - FP1 w z)
      (FP1 w z - FP1 (w + 2 * η) z = 2 * η * a0) ∧
      (FP1 w z - FP1 w (z + 2 * η) = 2 * η * a1) ∧
      (GP1 w z - GP1 (w + η) (z + η) = η * a2) ∧
      (∀ y0 y1 y2 : ℝ, δFix * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
        a0 * y0 ^ 2 + a1 * y1 ^ 2 + a2 * y2 ^ 2 - 2 * w_pt * y0 * y2 + 2 * w_pt * y1 * y2) := by
  have hd_cast : ((Int.ofNat (a - b + 1) : ℤ) : ℝ) = (a : ℝ) - b + 1 := by
    have h1 : ((a - b : Nat) : ℝ) + b = a := by exact_mod_cast (by omega : a - b + b = a)
    change (((a - b + 1 : Nat) : ℤ) : ℝ) = (a : ℝ) - b + 1; push_cast; linarith
  have hshift_z : (w / hFix - a) + ((z + 2 * η) / hFix - b) = ((w + 2 * η) / hFix - a) + (z / hFix - b) := by ring
  have hshift_u : ((w + η) / hFix - a) + ((z + η) / hFix - b) = ((w + 2 * η) / hFix - a) + (z / hFix - b) := by ring
  have hlow0 : (w / hFix - a) + (z / hFix - b) ≤ 1 := by
    have : w / hFix ≤ (w + 2 * η) / hFix := div_le_div_of_nonneg_right (by linarith) (le_of_lt hFix_pos)
    linarith
  have hlowz : (w / hFix - a) + ((z + 2 * η) / hFix - b) ≤ 1 := hshift_z.symm ▸ hlow
  have hlowu : ((w + η) / hFix - a) + ((z + η) / hFix - b) ≤ 1 := hshift_u.symm ▸ hlow
  have eF0 := lowerSimp_eval hba_lt hab fixedF_arr (w := w) (z := z) ha_le hb_le hlow0
  have eFw := lowerSimp_eval hba_lt hab fixedF_arr (w := w + 2 * η) (z := z) (by linarith) hb_le hlow
  have eFz := lowerSimp_eval hba_lt hab fixedF_arr (w := w) (z := z + 2 * η) ha_le (by linarith) hlowz
  have eG0 := lowerSimp_eval hba_lt hab fixedG_arr (w := w) (z := z) ha_le hb_le hlow0
  have eGu := lowerSimp_eval hba_lt hab fixedG_arr (w := w + η) (z := z + η) (by linarith) (by linarith) hlowu
  exact build_four_point_res hη hzw (lowerSimp a b) (mem_lowerSimp hba_lt hab)
    ⟨by linarith, sub_nonneg.mpr ((le_div_iff₀ hFix_pos).mpr ha_le),
     sub_nonneg.mpr ((le_div_iff₀ hFix_pos).mpr hb_le), by ring⟩
    (by ring) (by ring) (by ring) eF0.1 eFw.1 eFz.1 eG0.1 eGu.1
    eF0.2.1 eF0.2.2 eFw.2.1 eFw.2.2 eFz.2.1 eFz.2.2 eGu.2.1 eGu.2.2
    (by simp only [lowerSimp, Bool.false_eq_true, ↓reduceIte, hd_cast]; exact hwz_bound)

private lemma nonseam_upper_branch {w z η : ℝ} {a b : Nat} (hη : 0 < η) (hzw : z + 2 * η ≤ w)
    (hba_lt : b < a) (hup : a + b + 2 ≤ 160)
    (hw2_lt : w + 2 * η < ((a : ℝ) + 1) * hFix) (hz2_lt : z + 2 * η < ((b : ℝ) + 1) * hFix)
    (hwz_bound : w - z ≤ ((a : ℝ) - b + 1) * hFix)
    (hge1 : 1 ≤ (w / hFix - a) + (z / hFix - b))
    (hge1w : 1 ≤ ((w + 2 * η) / hFix - a) + (z / hFix - b)) :
    ∃ s ∈ gridSimplices 80,
      let a0 : ℝ := ((fixedF_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
      let a1 : ℝ := ((fixedF_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
      let gw : ℝ := ((fixedG_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
      let gz : ℝ := ((fixedG_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
      let a2 : ℝ := gw + gz
      let w_pt : ℝ := Real.sqrt ((w - z) / 4) * (GP1 w z - FP1 w z)
      (FP1 w z - FP1 (w + 2 * η) z = 2 * η * a0) ∧
      (FP1 w z - FP1 w (z + 2 * η) = 2 * η * a1) ∧
      (GP1 w z - GP1 (w + η) (z + η) = η * a2) ∧
      (∀ y0 y1 y2 : ℝ, δFix * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
        a0 * y0 ^ 2 + a1 * y1 ^ 2 + a2 * y2 ^ 2 - 2 * w_pt * y0 * y2 + 2 * w_pt * y1 * y2) := by
  have hd_cast : ((Int.ofNat (a - b + 1) : ℤ) : ℝ) = (a : ℝ) - b + 1 := by
    have h1 : ((a - b : Nat) : ℝ) + b = a := by exact_mod_cast (by omega : a - b + b = a)
    change (((a - b + 1 : Nat) : ℤ) : ℝ) = (a : ℝ) - b + 1; push_cast; linarith
  have hshift_z : (w / hFix - a) + ((z + 2 * η) / hFix - b) = ((w + 2 * η) / hFix - a) + (z / hFix - b) := by ring
  have hshift_u : ((w + η) / hFix - a) + ((z + η) / hFix - b) = ((w + 2 * η) / hFix - a) + (z / hFix - b) := by ring
  have hge1z : 1 ≤ (w / hFix - a) + ((z + 2 * η) / hFix - b) := hshift_z.symm ▸ hge1w
  have hge1u : 1 ≤ ((w + η) / hFix - a) + ((z + η) / hFix - b) := hshift_u.symm ▸ hge1w
  have hw_le : w ≤ ((a : ℝ) + 1) * hFix := by linarith
  have hz_le : z ≤ ((b : ℝ) + 1) * hFix := by linarith
  have hwu_le : w + η ≤ ((a : ℝ) + 1) * hFix := by linarith
  have hzu_le : z + η ≤ ((b : ℝ) + 1) * hFix := by linarith
  have hl0 : 0 ≤ 1 - (z / hFix - b) := by have := (div_le_iff₀ hFix_pos).mpr hz_le; linarith
  have hl1 : 0 ≤ 1 - (w / hFix - a) := by have := (div_le_iff₀ hFix_pos).mpr hw_le; linarith
  have hl2 : 0 ≤ (w / hFix - a) + (z / hFix - b) - 1 := sub_nonneg.mpr hge1
  have eF0 := upperSimp_eval hba_lt hup fixedF_arr (w := w) (z := z) hw_le hz_le hge1
  have eFw := upperSimp_eval hba_lt hup fixedF_arr (w := w + 2 * η) (z := z) (le_of_lt hw2_lt) hz_le hge1w
  have eFz := upperSimp_eval hba_lt hup fixedF_arr (w := w) (z := z + 2 * η) hw_le (le_of_lt hz2_lt) hge1z
  have eG0 := upperSimp_eval hba_lt hup fixedG_arr (w := w) (z := z) hw_le hz_le hge1
  have eGu := upperSimp_eval hba_lt hup fixedG_arr (w := w + η) (z := z + η) hwu_le hzu_le hge1u
  exact build_four_point_res hη hzw (upperSimp a b) (mem_upperSimp hba_lt hup)
    (l0 := 1 - (z / hFix - b)) (l1 := 1 - (w / hFix - a)) (l2 := (w / hFix - a) + (z / hFix - b) - 1)
    ⟨hl0, hl1, hl2, by ring⟩
    (by ring) (by ring) (by ring) eF0.1 eFw.1 eFz.1 eG0.1 eGu.1
    eF0.2.1 eF0.2.2 eFw.2.1 eFw.2.2 eFz.2.1 eFz.2.2 eGu.2.1 eGu.2.2
    (by simp only [upperSimp, Bool.false_eq_true, ↓reduceIte, hd_cast]; exact hwz_bound)

/-- **SAME-SIMPLEX IDENTIFICATION THEOREM (Pure Standard Axioms + `P1WitnessData`):**
    If `(w, z)` satisfies the 3 floor-non-jump conditions for step `Δ = 2 * η > 0`,
    then ALL FOUR points `(w, z), (w + 2η, z), (w, z + 2η), (w + η, z + η)` lie in ONE SINGLE
    simplex `s ∈ gridSimplices 80` with exact affine increments AND `M_3(s, w_pt(w, z)) ⪰ δFix I_3`! -/
theorem nonseam_four_point_simplex {w z η : ℝ} (hη : 0 < η)
    (hz0 : 0 ≤ z) (hzw : z + 2 * η ≤ w) (hsum : w + z + 2 * η ≤ 2 * TFix)
    (hfw : Nat.floor (w / hFix) = Nat.floor ((w + 2 * η) / hFix))
    (hfz : Nat.floor (z / hFix) = Nat.floor ((z + 2 * η) / hFix))
    (hfs : Nat.floor ((w + z) / hFix) = Nat.floor ((w + z + 2 * η) / hFix)) :
    ∃ s ∈ gridSimplices 80,
      let a0 : ℝ := ((fixedF_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
      let a1 : ℝ := ((fixedF_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
      let gw : ℝ := ((fixedG_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
      let gz : ℝ := ((fixedG_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
      let a2 : ℝ := gw + gz
      let w_pt : ℝ := Real.sqrt ((w - z) / 4) * (GP1 w z - FP1 w z)
      (FP1 w z - FP1 (w + 2 * η) z = 2 * η * a0) ∧
      (FP1 w z - FP1 w (z + 2 * η) = 2 * η * a1) ∧
      (GP1 w z - GP1 (w + η) (z + η) = η * a2) ∧
      (∀ y0 y1 y2 : ℝ, δFix * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
        a0 * y0 ^ 2 + a1 * y1 ^ 2 + a2 * y2 ^ 2 - 2 * w_pt * y0 * y2 + 2 * w_pt * y1 * y2) := by
  have h2T_eq : 2 * TFix = 160 * hFix := by norm_num [hFix, TFix]
  set a := Nat.floor (w / hFix); set b := Nat.floor (z / hFix)
  have ha_le : (a : ℝ) * hFix ≤ w := (le_div_iff₀ hFix_pos).mp (Nat.floor_le (div_nonneg (by linarith) (le_of_lt hFix_pos)))
  have hb_le : (b : ℝ) * hFix ≤ z := (le_div_iff₀ hFix_pos).mp (Nat.floor_le (div_nonneg hz0 (le_of_lt hFix_pos)))
  have hw2_lt : w + 2 * η < ((a : ℝ) + 1) * hFix := by
    have h1 := (div_lt_iff₀ hFix_pos).mp (Nat.lt_floor_add_one ((w + 2 * η) / hFix))
    rw [← hfw] at h1; exact h1
  have hz2_lt : z + 2 * η < ((b : ℝ) + 1) * hFix := by
    have h1 := (div_lt_iff₀ hFix_pos).mp (Nat.lt_floor_add_one ((z + 2 * η) / hFix))
    rw [← hfz] at h1; exact h1
  have hba : b ≤ a := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) (le_of_lt hFix_pos))
  have hab : a + b < 160 := by
    have h1 : ((a + b : Nat) : ℝ) * hFix < 160 * hFix := by push_cast; linarith
    exact_mod_cast (lt_of_mul_lt_mul_right h1 (le_of_lt hFix_pos))
  by_cases heq : b = a
  · rw [← heq] at hw2_lt hab
    exact nonseam_diag_branch hη hzw (by omega) hb_le hw2_lt
  · have hba_lt : b < a := lt_of_le_of_ne hba heq
    have hwz_bound : w - z ≤ ((a : ℝ) - b + 1) * hFix := by linarith
    by_cases hlow : ((w + 2 * η) / hFix - a) + (z / hFix - b) ≤ 1
    · exact nonseam_lower_branch hη hzw hba_lt hab ha_le hb_le hwz_bound hlow
    · have hge1 : 1 ≤ (w / hFix - a) + (z / hFix - b) := by
        by_contra hlt1; push_neg at hlt1
        have hfl1 : Nat.floor ((w + z) / hFix) = a + b := by
          rw [Nat.floor_eq_iff (div_nonneg (by linarith) (le_of_lt hFix_pos))]
          have h1 : (w + z) / hFix = (a : ℝ) + b + ((w / hFix - a) + (z / hFix - b)) := by ring
          have ha0 : 0 ≤ w / hFix - a := sub_nonneg.mpr ((le_div_iff₀ hFix_pos).mpr ha_le)
          have hb0 : 0 ≤ z / hFix - b := sub_nonneg.mpr ((le_div_iff₀ hFix_pos).mpr hb_le)
          push_cast; constructor <;> linarith
        have hfl2 : a + b + 1 ≤ Nat.floor ((w + z + 2 * η) / hFix) := by
          rw [Nat.le_floor_iff (div_nonneg (by linarith) (le_of_lt hFix_pos))]
          have h1 : (w + z + 2 * η) / hFix = (a : ℝ) + b + (((w + 2 * η) / hFix - a) + (z / hFix - b)) := by ring
          push_cast; linarith
        omega
      have hup : a + b + 2 ≤ 160 := by
        have hsumu : (w + z + 2 * η) / hFix ≤ 160 := by rw [div_le_iff₀ hFix_pos]; linarith
        have hlt : ((a + b + 1 : Nat) : ℝ) < (160 : Nat) := by
          have : (w + z + 2 * η) / hFix = (a : ℝ) + b + (((w + 2 * η) / hFix - a) + (z / hFix - b)) := by ring
          push_cast; linarith
        have : a + b + 1 < 160 := by exact_mod_cast hlt
        omega
      exact nonseam_upper_branch hη hzw hba_lt hup hw2_lt hz2_lt hwz_bound hge1 (le_of_lt (lt_of_not_ge hlow))

/-! ### Part 3: Elementary `Fin K` Floor-Jump Seam Counting (At Most 2 Jumps per 1D Scan!) -/

/-- **ELEMENTARY FLOOR-JUMP COUNTING LEMMA (Pure Standard Axioms):**
    If `0 ≤ x0`, `0 < d`, and `((K + 2 : Nat) : ℝ) * d < 1`, then at most **2** indices `i : Fin K`
    satisfy `Nat.floor (x0 + i * d) ≠ Nat.floor (x0 + (i + 2) * d)`! -/
theorem fin_floor_jump_card_le_two {K : Nat} {x0 d : ℝ} (hx0 : 0 ≤ x0) (hd : 0 < d)
    (hspan : ((K + 2 : Nat) : ℝ) * d < 1) :
    (Finset.univ.filter (fun i : Fin K =>
      Nat.floor (x0 + (i.1 : ℝ) * d) ≠ Nat.floor (x0 + ((i.1 : ℝ) + 2) * d))).card ≤ 2 := by
  classical
  set n0 := Nat.floor x0
  have hn0_le : (n0 : ℝ) ≤ x0 := Nat.floor_le hx0
  have hx0_lt : x0 < (n0 : ℝ) + 1 := Nat.lt_floor_add_one x0
  have hval : ∀ m : Nat, m ≤ K + 2 →
      Nat.floor (x0 + (m : ℝ) * d) = n0 ∨ Nat.floor (x0 + (m : ℝ) * d) = n0 + 1 := by
    intro m hm
    have hge : n0 ≤ Nat.floor (x0 + (m : ℝ) * d) :=
      Nat.floor_mono (by linarith [mul_nonneg (Nat.cast_nonneg m) (le_of_lt hd)])
    have hlt : x0 + (m : ℝ) * d < ((n0 + 2 : Nat) : ℝ) := by
      have hm_le : (m : ℝ) ≤ ((K + 2 : Nat) : ℝ) := by exact_mod_cast hm
      have hmd : (m : ℝ) * d < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm_le (le_of_lt hd)) hspan
      push_cast; linarith
    have hle1 : Nat.floor (x0 + (m : ℝ) * d) < n0 + 2 :=
      (Nat.floor_lt (by linarith [mul_nonneg (Nat.cast_nonneg m) (le_of_lt hd)])).mpr hlt
    omega
  set S := Finset.univ.filter (fun i : Fin K =>
    Nat.floor (x0 + (i.1 : ℝ) * d) ≠ Nat.floor (x0 + ((i.1 : ℝ) + 2) * d))
  by_cases hne : S.Nonempty
  · set im := S.min' hne
    have him_mem : im ∈ S := Finset.min'_mem S hne
    have hsub : S ⊆ {im} ∪ (Finset.univ.filter (fun i : Fin K => i.1 = im.1 + 1)) := by
      intro i hi
      have hi_ge : im.1 ≤ i.1 := Finset.min'_le S i hi
      by_cases h0 : i.1 = im.1
      · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (Fin.ext h0))
      · by_cases h1 : i.1 = im.1 + 1
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · exfalso
          have hi2 : im.1 + 2 ≤ i.1 := by omega
          have him_fl := (Finset.mem_filter.mp him_mem).2
          have hi_fl := (Finset.mem_filter.mp hi).2
          have hmon1 : Nat.floor (x0 + (im.1 : ℝ) * d) ≤ Nat.floor (x0 + ((im.1 : ℝ) + 2) * d) :=
            Nat.floor_mono (by linarith)
          have hmon2 : Nat.floor (x0 + ((im.1 : ℝ) + 2) * d) ≤ Nat.floor (x0 + (i.1 : ℝ) * d) :=
            Nat.floor_mono (by
              have hle : ((im.1 : ℝ) + 2) ≤ (i.1 : ℝ) := by exact_mod_cast hi2
              have := mul_le_mul_of_nonneg_right hle (le_of_lt hd)
              linarith)
          have hmon3 : Nat.floor (x0 + (i.1 : ℝ) * d) ≤ Nat.floor (x0 + ((i.1 : ℝ) + 2) * d) :=
            Nat.floor_mono (by linarith)
          have hv1 := hval im.1 (by omega)
          have hv2 : Nat.floor (x0 + ((im.1 : ℝ) + 2) * d) = n0 ∨ Nat.floor (x0 + ((im.1 : ℝ) + 2) * d) = n0 + 1 := by
            simpa [Nat.cast_add] using hval (im.1 + 2) (by omega)
          have hv4 : Nat.floor (x0 + ((i.1 : ℝ) + 2) * d) = n0 ∨ Nat.floor (x0 + ((i.1 : ℝ) + 2) * d) = n0 + 1 := by
            simpa [Nat.cast_add] using hval (i.1 + 2) (by omega)
          omega
    have hcard_one : (Finset.univ.filter (fun i : Fin K => i.1 = im.1 + 1)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      exact Fin.ext (by rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2])
    calc S.card ≤ ({im} ∪ Finset.univ.filter (fun i : Fin K => i.1 = im.1 + 1)).card := Finset.card_le_card hsub
      _ ≤ ({im} : Finset (Fin K)).card + (Finset.univ.filter (fun i : Fin K => i.1 = im.1 + 1)).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := add_le_add (by simp) hcard_one
      _ = 2 := by norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

end QROMExactConstants.P1MonotonicityAndSeams
