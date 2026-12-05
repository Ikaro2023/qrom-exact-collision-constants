/-
LVMonotonicityAndSeams.lean
Round 12 Pillar 3 — Module 14A (Adaptive Las Vegas Global P1 Value/Slope Bounds,
Signed Short-Step Bounds, Origin & Terminal Boundary Bounds, and Same-Simplex 4-Point Identification)

Pure standard axioms `[propext, Classical.choice, Quot.sound]` (zero `Lean.ofReduceBool`, zero `sorry`).
-/
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
import QROMExactConstants.ContinuousDomainP1Cert

namespace QROMExactConstants.LVMonotonicityAndSeams

open BigOperators Real
  QROMExactConstants.P1WitnessData
  QROMExactConstants.P1KernelChecker
  QROMExactConstants.P1WitnessLVF
  QROMExactConstants.P1WitnessLVG
  QROMExactConstants.VerifiedP1Certificates
  QROMExactConstants.ContinuousDomainP1Cert

/-! ### Part 1: Verified Global Value & Slope Bounds on the 12,800 Adaptive Las Vegas Simplices -/

/-- Certified Las Vegas characteristic-triangle mesh step `h = 1 / 25`. -/
noncomputable abbrev hLV : ℝ := (1 : ℝ) / 25

/-- Certified Las Vegas horizon `T_max = 16 / 5 = 3.2`. -/
noncomputable abbrev TLV : ℝ := (16 : ℝ) / 5

/-- Scaling factor `SCALE = 10^7`. -/
noncomputable abbrev SLV : ℝ := (10000000 : ℝ)

/-- Certified spectral margin `δ = 1 / 10000`. -/
noncomputable abbrev δLV : ℝ := (1 : ℝ) / 10000

/-- Global single-valued Adaptive Las Vegas P1 field `F_LV(w, z)`. -/
noncomputable def FLVP1 (w z : ℝ) : ℝ := p1CellEval lvF_arr 80 SLV (w / hLV) (z / hLV)

/-- Global single-valued Adaptive Las Vegas P1 field `G_LV(w, z)`. -/
noncomputable def GLVP1 (w z : ℝ) : ℝ := p1CellEval lvG_arr 80 SLV (w / hLV) (z / hLV)

/-- Membership in the closed certified Las Vegas characteristic triangle `{0 ≤ z ≤ w, w + z ≤ 2 * TLV}`. -/
def inTriLV (w z : ℝ) : Prop := 0 ≤ z ∧ z ≤ w ∧ w + z ≤ 2 * TLV

lemma hLV_pos : (0 : ℝ) < hLV := by norm_num [hLV]
lemma SLV_pos : (0 : ℝ) < SLV := by norm_num [SLV]

private lemma checkLVDiag_slopes (f00 f01 f10 g00 g01 g10 : Int)
    (h : checkLVDiag f00 f01 f10 g00 g01 g10 = true) :
    (-200000 ≤ f01 - f00 ∧ f01 - f00 ≤ 200000) ∧
    (-200000 ≤ f10 - f01 ∧ f10 - f01 ≤ 400000) ∧
    (-200000 ≤ g01 - g00 ∧ g01 - g00 ≤ 180000000) ∧
    (-200000 ≤ g10 - g01 ∧ g10 - g01 ≤ 56000000) := by
  unfold checkLVDiag at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨_, hfw0⟩, hfw1⟩, hfz0⟩, hfz1⟩, hgw0⟩, hgw1⟩, hgz0⟩, hgz1⟩
  exact ⟨⟨hfw0, hfw1⟩, ⟨hfz0, hfz1⟩, ⟨hgw0, hgw1⟩, ⟨hgz0, hgz1⟩⟩

private lemma checkLVS1_slopes (xmax_u f00 f01 f10 g00 g01 g10 : Int)
    (h : checkLVS1 xmax_u f00 f01 f10 g00 g01 g10 = true) :
    (-200000 ≤ f01 - f00 ∧ f01 - f00 ≤ 200000) ∧
    (-200000 ≤ f10 - f00 ∧ f10 - f00 ≤ 400000) ∧
    (-200000 ≤ g01 - g00 ∧ g01 - g00 ≤ 180000000) ∧
    (-200000 ≤ g10 - g00 ∧ g10 - g00 ≤ 56000000) := by
  unfold checkLVS1 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨_, hfw0⟩, hfw1⟩, hfz0⟩, hfz1⟩, hgw0⟩, hgw1⟩, hgz0⟩, hgz1⟩
  exact ⟨⟨hfw0, hfw1⟩, ⟨hfz0, hfz1⟩, ⟨hgw0, hgw1⟩, ⟨hgz0, hgz1⟩⟩

private lemma checkLVS2_slopes (xmax_u f01 f10 f11 g01 g10 g11 : Int)
    (h : checkLVS2 xmax_u f01 f10 f11 g01 g10 g11 = true) :
    (-200000 ≤ f11 - f10 ∧ f11 - f10 ≤ 200000) ∧
    (-200000 ≤ f11 - f01 ∧ f11 - f01 ≤ 400000) ∧
    (-200000 ≤ g11 - g10 ∧ g11 - g10 ≤ 180000000) ∧
    (-200000 ≤ g11 - g01 ∧ g11 - g01 ≤ 56000000) := by
  unfold checkLVS2 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨_, hfw0⟩, hfw1⟩, hfz0⟩, hfz1⟩, hgw0⟩, hgw1⟩, hgz0⟩, hgz1⟩
  exact ⟨⟨hfw0, hfw1⟩, ⟨hfz0, hfz1⟩, ⟨hgw0, hgw1⟩, ⟨hgz0, hgz1⟩⟩

/-- Exact verified integer bounds on every simplex `s ∈ gridSimplices 80` for the Adaptive Las Vegas witness,
    derived directly from the pure-kernel `decide` row certificates in `P1WitnessData` (zero `native_decide`). -/
theorem lv_simplex_int_bounds {s : SimplexSpec} (hs : s ∈ gridSimplices 80) :
    let iv0 := nodeIdx 80 s.v0a s.v0b
    let iv1 := nodeIdx 80 s.v1a s.v1b
    let iv2 := nodeIdx 80 s.v2a s.v2b
    let ifw0 := nodeIdx 80 s.fw0a s.fw0b
    let ifw1 := nodeIdx 80 s.fw1a s.fw1b
    let ifz0 := nodeIdx 80 s.fz0a s.fz0b
    let ifz1 := nodeIdx 80 s.fz1a s.fz1b
    (-1500000 ≤ lvF_arr[iv0]! ∧ lvF_arr[iv0]! ≤ 15056747) ∧
    (-1500000 ≤ lvF_arr[iv1]! ∧ lvF_arr[iv1]! ≤ 15056747) ∧
    (-1500000 ≤ lvF_arr[iv2]! ∧ lvF_arr[iv2]! ≤ 15056747) ∧
    (-250000000 ≤ lvG_arr[iv0]! ∧ lvG_arr[iv0]! ≤ 0 ∧ lvG_arr[iv0]! ≤ lvF_arr[iv0]!) ∧
    (-250000000 ≤ lvG_arr[iv1]! ∧ lvG_arr[iv1]! ≤ 0 ∧ lvG_arr[iv1]! ≤ lvF_arr[iv1]!) ∧
    (-250000000 ≤ lvG_arr[iv2]! ∧ lvG_arr[iv2]! ≤ 0 ∧ lvG_arr[iv2]! ≤ lvF_arr[iv2]!) ∧
    (-200000 ≤ lvF_arr[ifw1]! - lvF_arr[ifw0]! ∧ lvF_arr[ifw1]! - lvF_arr[ifw0]! ≤ 200000) ∧
    (-200000 ≤ lvF_arr[ifz1]! - lvF_arr[ifz0]! ∧ lvF_arr[ifz1]! - lvF_arr[ifz0]! ≤ 400000) ∧
    (-200000 ≤ lvG_arr[ifw1]! - lvG_arr[ifw0]! ∧ lvG_arr[ifw1]! - lvG_arr[ifw0]! ≤ 180000000) ∧
    (-200000 ≤ lvG_arr[ifz1]! - lvG_arr[ifz0]! ∧ lvG_arr[ifz1]! - lvG_arr[ifz0]! ≤ 56000000) := by
  rcases mem_gridSimplices_80_cases hs with ⟨b, hb, rfl | ⟨d, hd1, hd_lt, rfl⟩ | ⟨d, hd1, hd_lt, rfl⟩⟩
  · dsimp only
    have hrow := checkLVRow_sound _ _ _ _ (lv_all_rows_ok b hb)
    rcases checkLVDiag_slopes _ _ _ _ _ _ hrow.1 with ⟨⟨hfw0, hfw1⟩, ⟨hfz0, hfz1⟩, ⟨hgw0, hgw1⟩, ⟨hgz0, hgz1⟩⟩
    have hn0 := lv_node_bounds b 0 (by omega) (by omega)
    have hn1 := lv_node_bounds b 1 (by omega) (by omega)
    have hn2 := lv_node_bounds (b + 1) 0 (by omega) (by omega)
    simp only [Nat.add_zero] at hn0 hn2
    have h00f : lvF_arr[nodeIdx 80 b b]! = (lvF_rows[b]!)[0]! := by
      simpa only [Nat.add_zero] using lvF_nodeIdx b 0 (by omega) (by omega)
    have h01f : lvF_arr[nodeIdx 80 (b + 1) b]! = (lvF_rows[b]!)[1]! := lvF_nodeIdx b 1 (by omega) (by omega)
    have h10f : lvF_arr[nodeIdx 80 (b + 1) (b + 1)]! = (lvF_rows[b + 1]!)[0]! := by
      simpa only [Nat.add_zero] using lvF_nodeIdx (b + 1) 0 (by omega) (by omega)
    have h00g : lvG_arr[nodeIdx 80 b b]! = (lvG_rows[b]!)[0]! := by
      simpa only [Nat.add_zero] using lvG_nodeIdx b 0 (by omega) (by omega)
    have h01g : lvG_arr[nodeIdx 80 (b + 1) b]! = (lvG_rows[b]!)[1]! := lvG_nodeIdx b 1 (by omega) (by omega)
    have h10g : lvG_arr[nodeIdx 80 (b + 1) (b + 1)]! = (lvG_rows[b + 1]!)[0]! := by
      simpa only [Nat.add_zero] using lvG_nodeIdx (b + 1) 0 (by omega) (by omega)
    exact ⟨⟨hn0.2.2.1, hn0.2.2.2.1⟩, ⟨hn1.2.2.1, hn1.2.2.2.1⟩, ⟨hn2.2.2.1, hn2.2.2.2.1⟩,
           ⟨hn0.2.2.2.2.1, hn0.1, hn0.2.1⟩, ⟨hn1.2.2.2.2.1, hn1.1, hn1.2.1⟩, ⟨hn2.2.2.2.2.1, hn2.1, hn2.2.1⟩,
           ⟨by rw [h01f, h00f]; exact hfw0, by rw [h01f, h00f]; exact hfw1⟩,
           ⟨by rw [h10f, h01f]; exact hfz0, by rw [h10f, h01f]; exact hfz1⟩,
           ⟨by rw [h01g, h00g]; exact hgw0, by rw [h01g, h00g]; exact hgw1⟩,
           ⟨by rw [h10g, h01g]; exact hgz0, by rw [h10g, h01g]; exact hgz1⟩⟩
  · dsimp only
    have hrow := checkLVRow_sound _ _ _ _ (lv_all_rows_ok b hb)
    have hlen1 : (lvF_rows[b + 1]!).length = 159 - 2 * b := by have := lvF_row_len (b + 1) (by omega); omega
    rcases checkLVS1_slopes _ _ _ _ _ _ _ (hrow.2 d hd1 (by omega)).1 with
      ⟨⟨hfw0, hfw1⟩, ⟨hfz0, hfz1⟩, ⟨hgw0, hgw1⟩, ⟨hgz0, hgz1⟩⟩
    have hn0 := lv_node_bounds b d (by omega) (by omega)
    have hn1 := lv_node_bounds b (d + 1) (by omega) (by omega)
    have hn2 := lv_node_bounds (b + 1) (d - 1) (by omega) (by omega)
    have heq1 : b + d + 1 = b + (d + 1) := by omega
    have heq2 : b + d = (b + 1) + (d - 1) := by omega
    have h00f : lvF_arr[nodeIdx 80 (b + d) b]! = (lvF_rows[b]!)[d]! := lvF_nodeIdx b d (by omega) (by omega)
    have h01f : lvF_arr[nodeIdx 80 (b + d + 1) b]! = (lvF_rows[b]!)[d + 1]! := by
      rw [heq1]; exact lvF_nodeIdx b (d + 1) (by omega) (by omega)
    have h10f : lvF_arr[nodeIdx 80 (b + d) (b + 1)]! = (lvF_rows[b + 1]!)[d - 1]! := by
      rw [heq2]; exact lvF_nodeIdx (b + 1) (d - 1) (by omega) (by omega)
    have h00g : lvG_arr[nodeIdx 80 (b + d) b]! = (lvG_rows[b]!)[d]! := lvG_nodeIdx b d (by omega) (by omega)
    have h01g : lvG_arr[nodeIdx 80 (b + d + 1) b]! = (lvG_rows[b]!)[d + 1]! := by
      rw [heq1]; exact lvG_nodeIdx b (d + 1) (by omega) (by omega)
    have h10g : lvG_arr[nodeIdx 80 (b + d) (b + 1)]! = (lvG_rows[b + 1]!)[d - 1]! := by
      rw [heq2]; exact lvG_nodeIdx (b + 1) (d - 1) (by omega) (by omega)
    exact ⟨⟨hn0.2.2.1, hn0.2.2.2.1⟩,
           ⟨by rw [heq1]; exact hn1.2.2.1, by rw [heq1]; exact hn1.2.2.2.1⟩,
           ⟨by rw [heq2]; exact hn2.2.2.1, by rw [heq2]; exact hn2.2.2.2.1⟩,
           ⟨hn0.2.2.2.2.1, hn0.1, hn0.2.1⟩,
           ⟨by rw [heq1]; exact hn1.2.2.2.2.1, by rw [heq1]; exact hn1.1, by rw [heq1]; exact hn1.2.1⟩,
           ⟨by rw [heq2]; exact hn2.2.2.2.2.1, by rw [heq2]; exact hn2.1, by rw [heq2]; exact hn2.2.1⟩,
           ⟨by rw [h01f, h00f]; exact hfw0, by rw [h01f, h00f]; exact hfw1⟩,
           ⟨by rw [h10f, h00f]; exact hfz0, by rw [h10f, h00f]; exact hfz1⟩,
           ⟨by rw [h01g, h00g]; exact hgw0, by rw [h01g, h00g]; exact hgw1⟩,
           ⟨by rw [h10g, h00g]; exact hgz0, by rw [h10g, h00g]; exact hgz1⟩⟩
  · dsimp only
    have hrow := checkLVRow_sound _ _ _ _ (lv_all_rows_ok b hb)
    have hlen1 : (lvF_rows[b + 1]!).length = 159 - 2 * b := by have := lvF_row_len (b + 1) (by omega); omega
    rcases checkLVS2_slopes _ _ _ _ _ _ _ ((hrow.2 d hd1 (by omega)).2 (by omega)) with
      ⟨⟨hfw0, hfw1⟩, ⟨hfz0, hfz1⟩, ⟨hgw0, hgw1⟩, ⟨hgz0, hgz1⟩⟩
    have hn0 := lv_node_bounds b (d + 1) (by omega) (by omega)
    have hn1 := lv_node_bounds (b + 1) (d - 1) (by omega) (by omega)
    have hn2 := lv_node_bounds (b + 1) d (by omega) (by omega)
    have heq0 : b + d + 1 = b + (d + 1) := by omega
    have heq1 : b + d = (b + 1) + (d - 1) := by omega
    have heq2 : b + d + 1 = (b + 1) + d := by omega
    have h01f : lvF_arr[nodeIdx 80 (b + d + 1) b]! = (lvF_rows[b]!)[d + 1]! := by
      rw [heq0]; exact lvF_nodeIdx b (d + 1) (by omega) (by omega)
    have h10f : lvF_arr[nodeIdx 80 (b + d) (b + 1)]! = (lvF_rows[b + 1]!)[d - 1]! := by
      rw [heq1]; exact lvF_nodeIdx (b + 1) (d - 1) (by omega) (by omega)
    have h11f : lvF_arr[nodeIdx 80 (b + d + 1) (b + 1)]! = (lvF_rows[b + 1]!)[d]! := by
      rw [heq2]; exact lvF_nodeIdx (b + 1) d (by omega) (by omega)
    have h01g : lvG_arr[nodeIdx 80 (b + d + 1) b]! = (lvG_rows[b]!)[d + 1]! := by
      rw [heq0]; exact lvG_nodeIdx b (d + 1) (by omega) (by omega)
    have h10g : lvG_arr[nodeIdx 80 (b + d) (b + 1)]! = (lvG_rows[b + 1]!)[d - 1]! := by
      rw [heq1]; exact lvG_nodeIdx (b + 1) (d - 1) (by omega) (by omega)
    have h11g : lvG_arr[nodeIdx 80 (b + d + 1) (b + 1)]! = (lvG_rows[b + 1]!)[d]! := by
      rw [heq2]; exact lvG_nodeIdx (b + 1) d (by omega) (by omega)
    exact ⟨⟨by rw [heq0]; exact hn0.2.2.1, by rw [heq0]; exact hn0.2.2.2.1⟩,
           ⟨by rw [heq1]; exact hn1.2.2.1, by rw [heq1]; exact hn1.2.2.2.1⟩,
           ⟨by rw [heq2]; exact hn2.2.2.1, by rw [heq2]; exact hn2.2.2.2.1⟩,
           ⟨by rw [heq0]; exact hn0.2.2.2.2.1, by rw [heq0]; exact hn0.1, by rw [heq0]; exact hn0.2.1⟩,
           ⟨by rw [heq1]; exact hn1.2.2.2.2.1, by rw [heq1]; exact hn1.1, by rw [heq1]; exact hn1.2.1⟩,
           ⟨by rw [heq2]; exact hn2.2.2.2.2.1, by rw [heq2]; exact hn2.1, by rw [heq2]; exact hn2.2.1⟩,
           ⟨by rw [h11f, h10f]; exact hfw0, by rw [h11f, h10f]; exact hfw1⟩,
           ⟨by rw [h11f, h01f]; exact hfz0, by rw [h11f, h01f]; exact hfz1⟩,
           ⟨by rw [h11g, h10g]; exact hgw0, by rw [h11g, h10g]; exact hgw1⟩,
           ⟨by rw [h11g, h01g]; exact hgz0, by rw [h11g, h01g]; exact hgz1⟩⟩

/-- Real slope bounds on every simplex `s ∈ gridSimplices 80` for the Adaptive Las Vegas witness. -/
lemma lv_simplex_slope_bounds {s : SimplexSpec} (hs : s ∈ gridSimplices 80) :
    let fw := ((lvF_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) - (lvF_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ)) / (SLV * hLV)
    let fz := ((lvF_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) - (lvF_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ)) / (SLV * hLV)
    let gw := ((lvG_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) - (lvG_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ)) / (SLV * hLV)
    let gz := ((lvG_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) - (lvG_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ)) / (SLV * hLV)
    (-(1 / 2 : ℝ) ≤ fw ∧ fw ≤ 1 / 2) ∧ (-(1 / 2 : ℝ) ≤ fz ∧ fz ≤ 1) ∧
    (-(1 / 2 : ℝ) ≤ gw ∧ gw ≤ 450) ∧ (-(1 / 2 : ℝ) ≤ gz ∧ gz ≤ 140) := by
  rcases lv_simplex_int_bounds hs with ⟨_, _, _, _, _, _, ⟨hfw0, hfw1⟩, ⟨hfz0, hfz1⟩, ⟨hgw0, hgw1⟩, ⟨hgz0, hgz1⟩⟩
  have hden : SLV * hLV = 400000 := by norm_num [SLV, hLV]
  have hfw0r : (-200000 : ℝ) ≤ (lvF_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) - (lvF_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) := by exact_mod_cast hfw0
  have hfw1r : (lvF_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) - (lvF_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) ≤ 200000 := by exact_mod_cast hfw1
  have hfz0r : (-200000 : ℝ) ≤ (lvF_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) - (lvF_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) := by exact_mod_cast hfz0
  have hfz1r : (lvF_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) - (lvF_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) ≤ 400000 := by exact_mod_cast hfz1
  have hgw0r : (-200000 : ℝ) ≤ (lvG_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) - (lvG_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) := by exact_mod_cast hgw0
  have hgw1r : (lvG_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) - (lvG_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) ≤ 180000000 := by exact_mod_cast hgw1
  have hgz0r : (-200000 : ℝ) ≤ (lvG_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) - (lvG_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) := by exact_mod_cast hgz0
  have hgz1r : (lvG_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) - (lvG_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) ≤ 56000000 := by exact_mod_cast hgz1
  dsimp only
  rw [hden]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
         ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma lv_convex_comb_value_bounds {f0 f1 f2 g0 g1 g2 l0 l1 l2 : ℝ}
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hlsum : l0 + l1 + l2 = 1)
    (hf0l : -1500000 ≤ f0) (hf0u : f0 ≤ 15056747)
    (hf1l : -1500000 ≤ f1) (hf1u : f1 ≤ 15056747)
    (hf2l : -1500000 ≤ f2) (hf2u : f2 ≤ 15056747)
    (hg0l : -250000000 ≤ g0) (hg0u : g0 ≤ 0) (hg0f : g0 ≤ f0)
    (hg1l : -250000000 ≤ g1) (hg1u : g1 ≤ 0) (hg1f : g1 ≤ f1)
    (hg2l : -250000000 ≤ g2) (hg2u : g2 ≤ 0) (hg2f : g2 ≤ f2) :
    (-(3 / 20 : ℝ) ≤ (l0 * f0 + l1 * f1 + l2 * f2) / SLV ∧
      (l0 * f0 + l1 * f1 + l2 * f2) / SLV ≤ (15056747 : ℝ) / 10000000) ∧
    (-25 ≤ (l0 * g0 + l1 * g1 + l2 * g2) / SLV ∧ (l0 * g0 + l1 * g1 + l2 * g2) / SLV ≤ 0) ∧
    (0 ≤ (l0 * f0 + l1 * f1 + l2 * f2) / SLV - (l0 * g0 + l1 * g1 + l2 * g2) / SLV ∧
     (l0 * f0 + l1 * f1 + l2 * f2) / SLV - (l0 * g0 + l1 * g1 + l2 * g2) / SLV ≤ 27) := by
  have hFl : -(3 / 20 : ℝ) ≤ (l0 * f0 + l1 * f1 + l2 * f2) / SLV := by
    rw [le_div_iff₀ SLV_pos]
    have h0 := mul_le_mul_of_nonneg_left hf0l hl0
    have h1 := mul_le_mul_of_nonneg_left hf1l hl1
    have h2 := mul_le_mul_of_nonneg_left hf2l hl2
    have hs : l0 * (-1500000 : ℝ) + l1 * (-1500000) + l2 * (-1500000) = -1500000 := by
      rw [← add_mul, ← add_mul, hlsum, one_mul]
    norm_num [SLV]; linarith
  have hFu : (l0 * f0 + l1 * f1 + l2 * f2) / SLV ≤ (15056747 : ℝ) / 10000000 := by
    rw [div_le_div_iff_of_pos_right SLV_pos]
    have h0 := mul_le_mul_of_nonneg_left hf0u hl0
    have h1 := mul_le_mul_of_nonneg_left hf1u hl1
    have h2 := mul_le_mul_of_nonneg_left hf2u hl2
    have hs : l0 * (15056747 : ℝ) + l1 * 15056747 + l2 * 15056747 = 15056747 := by
      rw [← add_mul, ← add_mul, hlsum, one_mul]
    linarith
  have hGl : (-25 : ℝ) ≤ (l0 * g0 + l1 * g1 + l2 * g2) / SLV := by
    rw [le_div_iff₀ SLV_pos]
    have h0 := mul_le_mul_of_nonneg_left hg0l hl0
    have h1 := mul_le_mul_of_nonneg_left hg1l hl1
    have h2 := mul_le_mul_of_nonneg_left hg2l hl2
    have hs : l0 * (-250000000 : ℝ) + l1 * (-250000000) + l2 * (-250000000) = -250000000 := by
      rw [← add_mul, ← add_mul, hlsum, one_mul]
    norm_num [SLV]; linarith
  have hGu : (l0 * g0 + l1 * g1 + l2 * g2) / SLV ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt SLV_pos)
    have h0 : l0 * g0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl0 hg0u
    have h1 : l1 * g1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl1 hg1u
    have h2 : l2 * g2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl2 hg2u
    linarith
  have hGF : (l0 * g0 + l1 * g1 + l2 * g2) / SLV ≤ (l0 * f0 + l1 * f1 + l2 * f2) / SLV := by
    apply div_le_div_of_nonneg_right _ (le_of_lt SLV_pos)
    have h0 := mul_le_mul_of_nonneg_left hg0f hl0
    have h1 := mul_le_mul_of_nonneg_left hg1f hl1
    have h2 := mul_le_mul_of_nonneg_left hg2f hl2
    linarith
  exact ⟨⟨hFl, hFu⟩, ⟨hGl, hGu⟩, ⟨by linarith, by linarith⟩⟩

/-- Pointwise value bounds on `FLVP1` and `GLVP1` over the entire closed Las Vegas triangle. -/
theorem flvp1_glvp1_value_bounds {w z : ℝ} (hT : inTriLV w z) :
    (-(3 / 20 : ℝ) ≤ FLVP1 w z ∧ FLVP1 w z ≤ (15056747 : ℝ) / 10000000) ∧
    (-25 ≤ GLVP1 w z ∧ GLVP1 w z ≤ 0) ∧
    (0 ≤ FLVP1 w z - GLVP1 w z ∧ FLVP1 w z - GLVP1 w z ≤ 27) := by
  have hsum' : w + z ≤ 2 * (80 : Nat) * hLV := by
    have h2 := hT.2.2; push_cast; norm_num [hLV, TLV] at h2 ⊢; linarith
  rcases locate_point_in_gridSimplices (Ng := 80) (by omega) hLV_pos hT.1 hT.2.1 hsum'
    with ⟨s, hs, l0, l1, l2, hl0, hl1, hl2, hlsum, hw, hz, _⟩
  have hF_eq : FLVP1 w z = evalOnSimplex lvF_arr 80 SLV s l0 l1 l2 :=
    (evalOnSimplex_eq_p1CellEval lvF_arr SLV hLV_pos hs hl0 hl1 hl2 hlsum hw hz).symm
  have hG_eq : GLVP1 w z = evalOnSimplex lvG_arr 80 SLV s l0 l1 l2 :=
    (evalOnSimplex_eq_p1CellEval lvG_arr SLV hLV_pos hs hl0 hl1 hl2 hlsum hw hz).symm
  rcases lv_simplex_int_bounds hs with
    ⟨⟨hf0l, hf0u⟩, ⟨hf1l, hf1u⟩, ⟨hf2l, hf2u⟩, ⟨hg0l, hg0u, hg0f⟩, ⟨hg1l, hg1u, hg1f⟩, ⟨hg2l, hg2u, hg2f⟩, _⟩
  rw [hF_eq, hG_eq]; unfold evalOnSimplex
  exact lv_convex_comb_value_bounds hl0 hl1 hl2 hlsum
    (by exact_mod_cast hf0l) (by exact_mod_cast hf0u)
    (by exact_mod_cast hf1l) (by exact_mod_cast hf1u)
    (by exact_mod_cast hf2l) (by exact_mod_cast hf2u)
    (by exact_mod_cast hg0l) (by exact_mod_cast hg0u) (by exact_mod_cast hg0f)
    (by exact_mod_cast hg1l) (by exact_mod_cast hg1u) (by exact_mod_cast hg1f)
    (by exact_mod_cast hg2l) (by exact_mod_cast hg2u) (by exact_mod_cast hg2f)

/-- Exact origin value `FLVP1 0 0 = 15056747 / 10000000`. -/
theorem flvp1_origin : FLVP1 0 0 = (15056747 : ℝ) / 10000000 := by
  unfold FLVP1 p1CellEval
  have hzero : (0 : ℝ) / hLV = 0 := zero_div _
  rw [hzero, Nat.floor_zero]
  simp only [Nat.cast_zero, sub_self, and_self, ↓reduceIte, nodeIdx, Nat.zero_mul, Nat.sub_self, Nat.add_zero]
  rw [lvF_arr_zero]
  norm_num [SLV]

/-- Exact terminal boundary bound: for EVERY `(w, z)` on the hypotenuse `w + z = 2 * TLV`,
    `FLVP1 w z ≤ 0`. -/
theorem flvp1_terminal_nonpos {w z : ℝ} (hT : inTriLV w z) (hbd : w + z = 2 * TLV) :
    FLVP1 w z ≤ 0 := by
  have hsum' : w + z ≤ 2 * (80 : Nat) * hLV := by
    push_cast; norm_num [hLV, TLV] at hbd ⊢; linarith
  rcases locate_point_in_gridSimplices (Ng := 80) (by omega) hLV_pos hT.1 hT.2.1 hsum'
    with ⟨s, hs, l0, l1, l2, hl0, hl1, hl2, hlsum, hw, hz, _⟩
  have hF_eq : FLVP1 w z = evalOnSimplex lvF_arr 80 SLV s l0 l1 l2 :=
    (evalOnSimplex_eq_p1CellEval lvF_arr SLV hLV_pos hs hl0 hl1 hl2 hlsum hw hz).symm
  rw [hF_eq]; unfold evalOnSimplex
  apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt SLV_pos)
  have hsum_v : l0 * ((s.v0a + s.v0b : Nat) : ℝ) + l1 * ((s.v1a + s.v1b : Nat) : ℝ) +
      l2 * ((s.v2a + s.v2b : Nat) : ℝ) = 160 := by
    have h1 : (l0 * ((s.v0a + s.v0b : Nat) : ℝ) + l1 * ((s.v1a + s.v1b : Nat) : ℝ) +
        l2 * ((s.v2a + s.v2b : Nat) : ℝ)) * hLV = 160 * hLV := by
      have h160 : 2 * TLV = 160 * hLV := by norm_num [TLV, hLV]
      push_cast; linarith
    exact mul_right_cancel₀ (ne_of_gt hLV_pos) h1
  -- Every vertex `(va, vb)` of any `s ∈ gridSimplices 80` satisfies `vb ≤ va ∧ va + vb ≤ 160`
  have hv_valid : ∀ (va vb : Nat), vb ≤ va → va + vb ≤ 160 →
      va + vb = 160 → (lvF_arr[nodeIdx 80 va vb]! : ℝ) ≤ 0 := by
    intro va vb hba hle heq
    have hnb := lv_node_bounds vb (va - vb) (by omega) (by omega)
    have hadd : vb + (va - vb) = va := by omega
    rw [hadd] at hnb
    have hle0 := hnb.2.2.2.2.2 (by omega)
    exact_mod_cast hle0
  have hv_geom : (s.v0b ≤ s.v0a ∧ s.v0a + s.v0b ≤ 160) ∧
      (s.v1b ≤ s.v1a ∧ s.v1a + s.v1b ≤ 160) ∧
      (s.v2b ≤ s.v2a ∧ s.v2a + s.v2b ≤ 160) := by
    rcases mem_gridSimplices_80_cases hs with ⟨b, hb, rfl | ⟨d, hd1, hd_lt, rfl⟩ | ⟨d, hd1, hd_lt, rfl⟩⟩
    · dsimp only; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · dsimp only; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · dsimp only; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hle0r : ((s.v0a + s.v0b : Nat) : ℝ) ≤ 160 := by exact_mod_cast hv_geom.1.2
  have hle1r : ((s.v1a + s.v1b : Nat) : ℝ) ≤ 160 := by exact_mod_cast hv_geom.2.1.2
  have hle2r : ((s.v2a + s.v2b : Nat) : ℝ) ≤ 160 := by exact_mod_cast hv_geom.2.2.2
  have hterm : ∀ (l : ℝ) (va vb : Nat), 0 ≤ l → vb ≤ va → va + vb ≤ 160 →
      (l > 0 → va + vb = 160) → l * (lvF_arr[nodeIdx 80 va vb]! : ℝ) ≤ 0 := by
    intro l va vb hl hba hle hpos
    by_cases hlz : l = 0
    · rw [hlz, zero_mul]
    · have hlp : 0 < l := lt_of_le_of_ne hl (Ne.symm hlz)
      exact mul_nonpos_of_nonneg_of_nonpos hl (hv_valid va vb hba hle (hpos hlp))
  have ht0 := hterm l0 s.v0a s.v0b hl0 hv_geom.1.1 hv_geom.1.2 (fun hpos => by
    by_contra hne
    have hlt : ((s.v0a + s.v0b : Nat) : ℝ) < 160 := by exact_mod_cast (by omega : s.v0a + s.v0b < 160)
    have h0 := mul_lt_mul_of_pos_left hlt hpos
    have h1 := mul_le_mul_of_nonneg_left hle1r hl1
    have h2 := mul_le_mul_of_nonneg_left hle2r hl2
    have hsum160 : l0 * 160 + l1 * 160 + l2 * 160 = 160 := by rw [← add_mul, ← add_mul, hlsum, one_mul]
    linarith)
  have ht1 := hterm l1 s.v1a s.v1b hl1 hv_geom.2.1.1 hv_geom.2.1.2 (fun hpos => by
    by_contra hne
    have hlt : ((s.v1a + s.v1b : Nat) : ℝ) < 160 := by exact_mod_cast (by omega : s.v1a + s.v1b < 160)
    have h0 := mul_le_mul_of_nonneg_left hle0r hl0
    have h1 := mul_lt_mul_of_pos_left hlt hpos
    have h2 := mul_le_mul_of_nonneg_left hle2r hl2
    have hsum160 : l0 * 160 + l1 * 160 + l2 * 160 = 160 := by rw [← add_mul, ← add_mul, hlsum, one_mul]
    linarith)
  have ht2 := hterm l2 s.v2a s.v2b hl2 hv_geom.2.2.1 hv_geom.2.2.2 (fun hpos => by
    by_contra hne
    have hlt : ((s.v2a + s.v2b : Nat) : ℝ) < 160 := by exact_mod_cast (by omega : s.v2a + s.v2b < 160)
    have h0 := mul_le_mul_of_nonneg_left hle0r hl0
    have h1 := mul_le_mul_of_nonneg_left hle1r hl1
    have h2 := mul_lt_mul_of_pos_left hlt hpos
    have hsum160 : l0 * 160 + l1 * 160 + l2 * 160 = 160 := by rw [← add_mul, ← add_mul, hlsum, one_mul]
    linarith)
  linarith

/-! ### Part 2: Signed Short-Step Bounds & Same-Simplex 4-Point Identification on the LV Mesh -/

private def diagSimpLV (a : Nat) : SimplexSpec :=
  { v0a := a, v0b := a, v1a := a + 1, v1b := a, v2a := a + 1, v2b := a + 1,
    fw0a := a, fw0b := a, fw1a := a + 1, fw1b := a,
    fz0a := a + 1, fz0b := a, fz1a := a + 1, fz1b := a + 1,
    xmax_u := 1, isDiag := true }

private def lowerSimpLV (a b : Nat) : SimplexSpec :=
  { v0a := a, v0b := b, v1a := a + 1, v1b := b, v2a := a, v2b := b + 1,
    fw0a := a, fw0b := b, fw1a := a + 1, fw1b := b,
    fz0a := a, fz0b := b, fz1a := a, fz1b := b + 1,
    xmax_u := Int.ofNat (a - b + 1), isDiag := false }

private def upperSimpLV (a b : Nat) : SimplexSpec :=
  { v0a := a + 1, v0b := b, v1a := a, v1b := b + 1, v2a := a + 1, v2b := b + 1,
    fw0a := a, fw0b := b + 1, fw1a := a + 1, fw1b := b + 1,
    fz0a := a + 1, fz0b := b, fz1a := a + 1, fz1b := b + 1,
    xmax_u := Int.ofNat (a - b + 1), isDiag := false }

private lemma mem_diagSimpLV {a : Nat} (ha : a < 80) : diagSimpLV a ∈ gridSimplices 80 := by
  unfold gridSimplices diagSimpLV
  rw [List.mem_flatMap]; refine ⟨a, List.mem_range.mpr ha, ?_⟩
  rw [List.mem_flatMap]; refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
  simp

private lemma mem_lowerSimpLV {a b : Nat} (hba : b < a) (hab : a + b < 160) : lowerSimpLV a b ∈ gridSimplices 80 := by
  unfold gridSimplices lowerSimpLV
  rw [List.mem_flatMap]; refine ⟨b, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]; refine ⟨a - b, List.mem_range.mpr (by omega), ?_⟩
  have hne : (a - b == 0) = false := beq_false_of_ne (by omega)
  have hadd : b + (a - b) = a := by omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hadd]
  split_ifs <;> simp

private lemma mem_upperSimpLV {a b : Nat} (hba : b < a) (hup : a + b + 2 ≤ 160) : upperSimpLV a b ∈ gridSimplices 80 := by
  unfold gridSimplices upperSimpLV
  rw [List.mem_flatMap]; refine ⟨b, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]; refine ⟨a - b, List.mem_range.mpr (by omega), ?_⟩
  have hne : (a - b == 0) = false := beq_false_of_ne (by omega)
  have hadd : b + (a - b) = a := by omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hadd, hup]
  simp

private lemma diagSimpLV_eval {a : Nat} (ha : a < 80) (F : Array Int) {w z : ℝ}
    (hl0 : w ≤ ((a : ℝ) + 1) * hLV) (hl1 : z ≤ w) (hl2 : (a : ℝ) * hLV ≤ z) :
    p1CellEval F 80 SLV (w / hLV) (z / hLV) =
      evalOnSimplex F 80 SLV (diagSimpLV a) ((a : ℝ) + 1 - w / hLV) (w / hLV - z / hLV) (z / hLV - a) ∧
    w = (((a : ℝ) + 1 - w / hLV) * ((diagSimpLV a).v0a : ℝ) + (w / hLV - z / hLV) * ((diagSimpLV a).v1a : ℝ) +
         (z / hLV - a) * ((diagSimpLV a).v2a : ℝ)) * hLV ∧
    z = (((a : ℝ) + 1 - w / hLV) * ((diagSimpLV a).v0b : ℝ) + (w / hLV - z / hLV) * ((diagSimpLV a).v1b : ℝ) +
         (z / hLV - a) * ((diagSimpLV a).v2b : ℝ)) * hLV := by
  have hh_ne : hLV ≠ 0 := ne_of_gt hLV_pos
  have hw_eq : w = (w / hLV) * hLV := (div_mul_cancel₀ w hh_ne).symm
  have hz_eq : z = (z / hLV) * hLV := (div_mul_cancel₀ z hh_ne).symm
  have h1 : 0 ≤ (a : ℝ) + 1 - w / hLV := sub_nonneg.mpr ((div_le_iff₀ hLV_pos).mpr hl0)
  have h2 : 0 ≤ w / hLV - z / hLV := sub_nonneg.mpr (div_le_div_of_nonneg_right hl1 (le_of_lt hLV_pos))
  have h3 : 0 ≤ z / hLV - a := sub_nonneg.mpr ((le_div_iff₀ hLV_pos).mpr hl2)
  have hcw : w = (((a : ℝ) + 1 - w / hLV) * ((diagSimpLV a).v0a : ℝ) + (w / hLV - z / hLV) * ((diagSimpLV a).v1a : ℝ) +
       (z / hLV - a) * ((diagSimpLV a).v2a : ℝ)) * hLV := by
    dsimp only [diagSimpLV]; push_cast; calc w = (w / hLV) * hLV := hw_eq
      _ = _ := by ring
  have hcz : z = (((a : ℝ) + 1 - w / hLV) * ((diagSimpLV a).v0b : ℝ) + (w / hLV - z / hLV) * ((diagSimpLV a).v1b : ℝ) +
       (z / hLV - a) * ((diagSimpLV a).v2b : ℝ)) * hLV := by
    dsimp only [diagSimpLV]; push_cast; calc z = (z / hLV) * hLV := hz_eq
      _ = _ := by ring
  exact ⟨(evalOnSimplex_eq_p1CellEval F SLV hLV_pos (mem_diagSimpLV ha) h1 h2 h3 (by ring) hcw hcz).symm, hcw, hcz⟩

private lemma lowerSimpLV_eval {a b : Nat} (hba : b < a) (hab : a + b < 160) (F : Array Int) {w z : ℝ}
    (hwl : (a : ℝ) * hLV ≤ w) (hzl : (b : ℝ) * hLV ≤ z)
    (hsum : (w / hLV - a) + (z / hLV - b) ≤ 1) :
    p1CellEval F 80 SLV (w / hLV) (z / hLV) =
      evalOnSimplex F 80 SLV (lowerSimpLV a b) (1 - (w / hLV - a) - (z / hLV - b)) (w / hLV - a) (z / hLV - b) ∧
    w = ((1 - (w / hLV - a) - (z / hLV - b)) * ((lowerSimpLV a b).v0a : ℝ) + (w / hLV - a) * ((lowerSimpLV a b).v1a : ℝ) +
         (z / hLV - b) * ((lowerSimpLV a b).v2a : ℝ)) * hLV ∧
    z = ((1 - (w / hLV - a) - (z / hLV - b)) * ((lowerSimpLV a b).v0b : ℝ) + (w / hLV - a) * ((lowerSimpLV a b).v1b : ℝ) +
         (z / hLV - b) * ((lowerSimpLV a b).v2b : ℝ)) * hLV := by
  have hh_ne : hLV ≠ 0 := ne_of_gt hLV_pos
  have hw_eq : w = (w / hLV) * hLV := (div_mul_cancel₀ w hh_ne).symm
  have hz_eq : z = (z / hLV) * hLV := (div_mul_cancel₀ z hh_ne).symm
  have h1 : 0 ≤ 1 - (w / hLV - a) - (z / hLV - b) := by linarith
  have h2 : 0 ≤ w / hLV - a := sub_nonneg.mpr ((le_div_iff₀ hLV_pos).mpr hwl)
  have h3 : 0 ≤ z / hLV - b := sub_nonneg.mpr ((le_div_iff₀ hLV_pos).mpr hzl)
  have hcw : w = ((1 - (w / hLV - a) - (z / hLV - b)) * ((lowerSimpLV a b).v0a : ℝ) + (w / hLV - a) * ((lowerSimpLV a b).v1a : ℝ) +
       (z / hLV - b) * ((lowerSimpLV a b).v2a : ℝ)) * hLV := by
    dsimp only [lowerSimpLV]; push_cast; calc w = (w / hLV) * hLV := hw_eq
      _ = _ := by ring
  have hcz : z = ((1 - (w / hLV - a) - (z / hLV - b)) * ((lowerSimpLV a b).v0b : ℝ) + (w / hLV - a) * ((lowerSimpLV a b).v1b : ℝ) +
       (z / hLV - b) * ((lowerSimpLV a b).v2b : ℝ)) * hLV := by
    dsimp only [lowerSimpLV]; push_cast; calc z = (z / hLV) * hLV := hz_eq
      _ = _ := by ring
  exact ⟨(evalOnSimplex_eq_p1CellEval F SLV hLV_pos (mem_lowerSimpLV hba hab) h1 h2 h3 (by ring) hcw hcz).symm, hcw, hcz⟩

private lemma upperSimpLV_eval {a b : Nat} (hba : b < a) (hup : a + b + 2 ≤ 160) (F : Array Int) {w z : ℝ}
    (hwu : w ≤ ((a : ℝ) + 1) * hLV) (hzu : z ≤ ((b : ℝ) + 1) * hLV)
    (hsum : 1 ≤ (w / hLV - a) + (z / hLV - b)) :
    p1CellEval F 80 SLV (w / hLV) (z / hLV) =
      evalOnSimplex F 80 SLV (upperSimpLV a b) (1 - (z / hLV - b)) (1 - (w / hLV - a)) ((w / hLV - a) + (z / hLV - b) - 1) ∧
    w = ((1 - (z / hLV - b)) * ((upperSimpLV a b).v0a : ℝ) + (1 - (w / hLV - a)) * ((upperSimpLV a b).v1a : ℝ) +
         ((w / hLV - a) + (z / hLV - b) - 1) * ((upperSimpLV a b).v2a : ℝ)) * hLV ∧
    z = ((1 - (z / hLV - b)) * ((upperSimpLV a b).v0b : ℝ) + (1 - (w / hLV - a)) * ((upperSimpLV a b).v1b : ℝ) +
         ((w / hLV - a) + (z / hLV - b) - 1) * ((upperSimpLV a b).v2b : ℝ)) * hLV := by
  have hh_ne : hLV ≠ 0 := ne_of_gt hLV_pos
  have hw_eq : w = (w / hLV) * hLV := (div_mul_cancel₀ w hh_ne).symm
  have hz_eq : z = (z / hLV) * hLV := (div_mul_cancel₀ z hh_ne).symm
  have h1 : 0 ≤ 1 - (z / hLV - b) := by have := (div_le_iff₀ hLV_pos).mpr hzu; linarith
  have h2 : 0 ≤ 1 - (w / hLV - a) := by have := (div_le_iff₀ hLV_pos).mpr hwu; linarith
  have h3 : 0 ≤ (w / hLV - a) + (z / hLV - b) - 1 := sub_nonneg.mpr hsum
  have hcw : w = ((1 - (z / hLV - b)) * ((upperSimpLV a b).v0a : ℝ) + (1 - (w / hLV - a)) * ((upperSimpLV a b).v1a : ℝ) +
       ((w / hLV - a) + (z / hLV - b) - 1) * ((upperSimpLV a b).v2a : ℝ)) * hLV := by
    dsimp only [upperSimpLV]; push_cast; calc w = (w / hLV) * hLV := hw_eq
      _ = _ := by ring
  have hcz : z = ((1 - (z / hLV - b)) * ((upperSimpLV a b).v0b : ℝ) + (1 - (w / hLV - a)) * ((upperSimpLV a b).v1b : ℝ) +
       ((w / hLV - a) + (z / hLV - b) - 1) * ((upperSimpLV a b).v2b : ℝ)) * hLV := by
    dsimp only [upperSimpLV]; push_cast; calc z = (z / hLV) * hLV := hz_eq
      _ = _ := by ring
  exact ⟨(evalOnSimplex_eq_p1CellEval F SLV hLV_pos (mem_upperSimpLV hba hup) h1 h2 h3 (by ring) hcw hcz).symm, hcw, hcz⟩

private lemma same_simplex_signed_diff_bounds (F : Array Int) {lo hiw hiz : ℝ}
    (hslope : ∀ s ∈ gridSimplices 80,
      let fw := ((F[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) - (F[nodeIdx 80 s.fw0a s.fw0b]! : ℝ)) / (SLV * hLV)
      let fz := ((F[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) - (F[nodeIdx 80 s.fz0a s.fz0b]! : ℝ)) / (SLV * hLV)
      (lo ≤ fw ∧ fw ≤ hiw) ∧ (lo ≤ fz ∧ fz ≤ hiz))
    {s : SimplexSpec} (hs : s ∈ gridSimplices 80)
    {w1 z1 w2 z2 l0 l1 l2 l0' l1' l2' : ℝ}
    (he1 : p1CellEval F 80 SLV (w1 / hLV) (z1 / hLV) = evalOnSimplex F 80 SLV s l0 l1 l2)
    (he2 : p1CellEval F 80 SLV (w2 / hLV) (z2 / hLV) = evalOnSimplex F 80 SLV s l0' l1' l2')
    (hsum1 : l0 + l1 + l2 = 1) (hsum2 : l0' + l1' + l2' = 1)
    (hw1 : w1 = (l0 * s.v0a + l1 * s.v1a + l2 * s.v2a) * hLV)
    (hz1 : z1 = (l0 * s.v0b + l1 * s.v1b + l2 * s.v2b) * hLV)
    (hw2 : w2 = (l0' * s.v0a + l1' * s.v1a + l2' * s.v2a) * hLV)
    (hz2 : z2 = (l0' * s.v0b + l1' * s.v1b + l2' * s.v2b) * hLV)
    (hwle : w1 ≤ w2) (hzle : z1 ≤ z2) :
    lo * ((w2 - w1) + (z2 - z1)) ≤
      p1CellEval F 80 SLV (w2 / hLV) (z2 / hLV) - p1CellEval F 80 SLV (w1 / hLV) (z1 / hLV) ∧
    p1CellEval F 80 SLV (w2 / hLV) (z2 / hLV) - p1CellEval F 80 SLV (w1 / hLV) (z1 / hLV) ≤
      hiw * (w2 - w1) + hiz * (z2 - z1) := by
  have hgrad := simplex_affine_gradient F (ne_of_gt SLV_pos) (ne_of_gt hLV_pos) hs hsum1 hsum2 hw1 hz1 hw2 hz2
  rw [he1, he2, hgrad]
  rcases hslope s hs with ⟨⟨hfw0, hfw1⟩, ⟨hfz0, hfz1⟩⟩
  have hdw : 0 ≤ w2 - w1 := sub_nonneg.mpr hwle
  have hdz : 0 ≤ z2 - z1 := sub_nonneg.mpr hzle
  constructor
  · calc lo * ((w2 - w1) + (z2 - z1)) = lo * (w2 - w1) + lo * (z2 - z1) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hfw0 hdw) (mul_le_mul_of_nonneg_right hfz0 hdz)
  · exact add_le_add (mul_le_mul_of_nonneg_right hfw1 hdw) (mul_le_mul_of_nonneg_right hfz1 hdz)

private lemma horiz_cell_signed_bounds (F : Array Int) {lo hiw hiz : ℝ}
    (hslope : ∀ s ∈ gridSimplices 80,
      let fw := ((F[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) - (F[nodeIdx 80 s.fw0a s.fw0b]! : ℝ)) / (SLV * hLV)
      let fz := ((F[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) - (F[nodeIdx 80 s.fz0a s.fz0b]! : ℝ)) / (SLV * hLV)
      (lo ≤ fw ∧ fw ≤ hiw) ∧ (lo ≤ fz ∧ fz ≤ hiz))
    {a b : Nat} {w1 w2 z : ℝ} (hba : b ≤ a) (hab : a + b < 160)
    (hw1l : (a : ℝ) * hLV ≤ w1) (hwle : w1 ≤ w2) (hw2u : w2 ≤ ((a : ℝ) + 1) * hLV)
    (hzl : (b : ℝ) * hLV ≤ z) (hzu : z ≤ ((b : ℝ) + 1) * hLV)
    (hzw1 : z ≤ w1) (hsum2 : w2 + z ≤ 2 * TLV) :
    lo * (w2 - w1) ≤ p1CellEval F 80 SLV (w2 / hLV) (z / hLV) - p1CellEval F 80 SLV (w1 / hLV) (z / hLV) ∧
    p1CellEval F 80 SLV (w2 / hLV) (z / hLV) - p1CellEval F 80 SLV (w1 / hLV) (z / hLV) ≤ hiw * (w2 - w1) := by
  by_cases heq : b = a
  · subst heq
    have ha80 : b < 80 := by omega
    have e1 := diagSimpLV_eval ha80 F (le_trans hwle hw2u) hzw1 hzl
    have e2 := diagSimpLV_eval ha80 F hw2u (le_trans hzw1 hwle) hzl
    simpa only [sub_self, mul_zero, add_zero] using
      same_simplex_signed_diff_bounds F hslope (mem_diagSimpLV ha80) e1.1 e2.1 (by ring) (by ring) e1.2.1 e1.2.2 e2.2.1 e2.2.2 hwle (le_refl z)
  · have hba_lt : b < a := lt_of_le_of_ne hba heq
    have huwle : w1 / hLV ≤ w2 / hLV := div_le_div_of_nonneg_right hwle (le_of_lt hLV_pos)
    by_cases h1 : (w2 / hLV - a) + (z / hLV - b) ≤ 1
    · have e1 := lowerSimpLV_eval hba_lt hab F hw1l hzl (by linarith)
      have e2 := lowerSimpLV_eval hba_lt hab F (le_trans hw1l hwle) hzl h1
      simpa only [sub_self, mul_zero, add_zero] using
        same_simplex_signed_diff_bounds F hslope (mem_lowerSimpLV hba_lt hab) e1.1 e2.1 (by ring) (by ring) e1.2.1 e1.2.2 e2.2.1 e2.2.2 hwle (le_refl z)
    · have hup : a + b + 2 ≤ 160 := by
        have hsum2u : w2 / hLV + z / hLV ≤ 160 := by
          rw [← add_div, div_le_iff₀ hLV_pos]; norm_num [hLV, TLV] at hsum2 ⊢; linarith
        have hlt : ((a + b + 1 : Nat) : ℝ) < (160 : Nat) := by push_cast; linarith
        have : a + b + 1 < 160 := by exact_mod_cast hlt
        omega
      by_cases h2 : 1 ≤ (w1 / hLV - a) + (z / hLV - b)
      · have e1 := upperSimpLV_eval hba_lt hup F (le_trans hwle hw2u) hzu h2
        have e2 := upperSimpLV_eval hba_lt hup F hw2u hzu (by linarith)
        simpa only [sub_self, mul_zero, add_zero] using
          same_simplex_signed_diff_bounds F hslope (mem_upperSimpLV hba_lt hup) e1.1 e2.1 (by ring) (by ring) e1.2.1 e1.2.2 e2.2.1 e2.2.2 hwle (le_refl z)
      · set wm : ℝ := ((a : ℝ) + (1 - (z / hLV - b))) * hLV
        have hwm_div : wm / hLV = (a : ℝ) + (1 - (z / hLV - b)) := mul_div_cancel_right₀ _ (ne_of_gt hLV_pos)
        have hwm_ge : w1 ≤ wm := by rw [← div_le_iff₀ hLV_pos]; linarith
        have hwm_le : wm ≤ w2 := by rw [← le_div_iff₀ hLV_pos]; linarith
        have e1 := lowerSimpLV_eval hba_lt hab F hw1l hzl (by linarith)
        have em1 := lowerSimpLV_eval hba_lt hab F (le_trans hw1l hwm_ge) hzl (by rw [hwm_div]; linarith)
        have hlow := same_simplex_signed_diff_bounds F hslope (mem_lowerSimpLV hba_lt hab) e1.1 em1.1 (by ring) (by ring) e1.2.1 e1.2.2 em1.2.1 em1.2.2 hwm_ge (le_refl z)
        have em2 := upperSimpLV_eval hba_lt hup F (le_trans hwm_le hw2u) hzu (by rw [hwm_div]; linarith)
        have e2 := upperSimpLV_eval hba_lt hup F hw2u hzu (by linarith)
        have hupp := same_simplex_signed_diff_bounds F hslope (mem_upperSimpLV hba_lt hup) em2.1 e2.1 (by ring) (by ring) em2.2.1 em2.2.2 e2.2.1 e2.2.2 hwm_le (le_refl z)
        simp only [sub_self, mul_zero, add_zero] at hlow hupp
        exact ⟨by linarith, by linarith⟩

private lemma vert_cell_signed_bounds (F : Array Int) {lo hiw hiz : ℝ}
    (hslope : ∀ s ∈ gridSimplices 80,
      let fw := ((F[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) - (F[nodeIdx 80 s.fw0a s.fw0b]! : ℝ)) / (SLV * hLV)
      let fz := ((F[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) - (F[nodeIdx 80 s.fz0a s.fz0b]! : ℝ)) / (SLV * hLV)
      (lo ≤ fw ∧ fw ≤ hiw) ∧ (lo ≤ fz ∧ fz ≤ hiz))
    {a b : Nat} {w z1 z2 : ℝ} (hba : b ≤ a) (hab : a + b < 160)
    (hwl : (a : ℝ) * hLV ≤ w) (hwu : w ≤ ((a : ℝ) + 1) * hLV)
    (hz1l : (b : ℝ) * hLV ≤ z1) (hzle : z1 ≤ z2) (hz2u : z2 ≤ ((b : ℝ) + 1) * hLV)
    (hzw2 : z2 ≤ w) (hsum2 : w + z2 ≤ 2 * TLV) :
    lo * (z2 - z1) ≤ p1CellEval F 80 SLV (w / hLV) (z2 / hLV) - p1CellEval F 80 SLV (w / hLV) (z1 / hLV) ∧
    p1CellEval F 80 SLV (w / hLV) (z2 / hLV) - p1CellEval F 80 SLV (w / hLV) (z1 / hLV) ≤ hiz * (z2 - z1) := by
  by_cases heq : b = a
  · subst heq
    have ha80 : b < 80 := by omega
    have e1 := diagSimpLV_eval ha80 F hwu (le_trans hzle hzw2) hz1l
    have e2 := diagSimpLV_eval ha80 F hwu hzw2 (le_trans hz1l hzle)
    simpa only [sub_self, mul_zero, zero_add] using
      same_simplex_signed_diff_bounds F hslope (mem_diagSimpLV ha80) e1.1 e2.1 (by ring) (by ring) e1.2.1 e1.2.2 e2.2.1 e2.2.2 (le_refl w) hzle
  · have hba_lt : b < a := lt_of_le_of_ne hba heq
    have huzle : z1 / hLV ≤ z2 / hLV := div_le_div_of_nonneg_right hzle (le_of_lt hLV_pos)
    by_cases h1 : (w / hLV - a) + (z2 / hLV - b) ≤ 1
    · have e1 := lowerSimpLV_eval hba_lt hab F hwl hz1l (by linarith)
      have e2 := lowerSimpLV_eval hba_lt hab F hwl (le_trans hz1l hzle) h1
      simpa only [sub_self, mul_zero, zero_add] using
        same_simplex_signed_diff_bounds F hslope (mem_lowerSimpLV hba_lt hab) e1.1 e2.1 (by ring) (by ring) e1.2.1 e1.2.2 e2.2.1 e2.2.2 (le_refl w) hzle
    · have hup : a + b + 2 ≤ 160 := by
        have hsum2u : w / hLV + z2 / hLV ≤ 160 := by
          rw [← add_div, div_le_iff₀ hLV_pos]; norm_num [hLV, TLV] at hsum2 ⊢; linarith
        have hlt : ((a + b + 1 : Nat) : ℝ) < (160 : Nat) := by push_cast; linarith
        have : a + b + 1 < 160 := by exact_mod_cast hlt
        omega
      by_cases h2 : 1 ≤ (w / hLV - a) + (z1 / hLV - b)
      · have e1 := upperSimpLV_eval hba_lt hup F hwu (le_trans hzle hz2u) h2
        have e2 := upperSimpLV_eval hba_lt hup F hwu hz2u (by linarith)
        simpa only [sub_self, mul_zero, zero_add] using
          same_simplex_signed_diff_bounds F hslope (mem_upperSimpLV hba_lt hup) e1.1 e2.1 (by ring) (by ring) e1.2.1 e1.2.2 e2.2.1 e2.2.2 (le_refl w) hzle
      · set zm : ℝ := ((b : ℝ) + (1 - (w / hLV - a))) * hLV
        have hzm_div : zm / hLV = (b : ℝ) + (1 - (w / hLV - a)) := mul_div_cancel_right₀ _ (ne_of_gt hLV_pos)
        have hzm_ge : z1 ≤ zm := by rw [← div_le_iff₀ hLV_pos]; linarith
        have hzm_le : zm ≤ z2 := by rw [← le_div_iff₀ hLV_pos]; linarith
        have e1 := lowerSimpLV_eval hba_lt hab F hwl hz1l (by linarith)
        have em1 := lowerSimpLV_eval hba_lt hab F hwl (le_trans hz1l hzm_ge) (by rw [hzm_div]; linarith)
        have hlow := same_simplex_signed_diff_bounds F hslope (mem_lowerSimpLV hba_lt hab) e1.1 em1.1 (by ring) (by ring) e1.2.1 e1.2.2 em1.2.1 em1.2.2 (le_refl w) hzm_ge
        have em2 := upperSimpLV_eval hba_lt hup F hwu (le_trans hzm_le hz2u) (by rw [hzm_div]; linarith)
        have e2 := upperSimpLV_eval hba_lt hup F hwu hz2u (by linarith)
        have hupp := same_simplex_signed_diff_bounds F hslope (mem_upperSimpLV hba_lt hup) em2.1 e2.1 (by ring) (by ring) em2.2.1 em2.2.2 e2.2.1 e2.2.2 (le_refl w) hzm_le
        simp only [sub_self, mul_zero, zero_add] at hlow hupp
        exact ⟨by linarith, by linarith⟩

/-- Signed short-step difference bounds on `FLVP1` / `GLVP1` for ANY step `0 ≤ Δw ≤ hLV`, `0 ≤ Δz ≤ hLV`. -/
theorem p1_short_step_signed_bounds (F : Array Int) {lo hiw hiz : ℝ}
    (hslope : ∀ s ∈ gridSimplices 80,
      let fw := ((F[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) - (F[nodeIdx 80 s.fw0a s.fw0b]! : ℝ)) / (SLV * hLV)
      let fz := ((F[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) - (F[nodeIdx 80 s.fz0a s.fz0b]! : ℝ)) / (SLV * hLV)
      (lo ≤ fw ∧ fw ≤ hiw) ∧ (lo ≤ fz ∧ fz ≤ hiz))
    {w1 z1 w2 z2 : ℝ} (hT1 : inTriLV w1 z1) (hT2 : inTriLV w2 z2)
    (hwle : w1 ≤ w2) (hzle : z1 ≤ z2) (hw_sm : w2 - w1 ≤ hLV) (hz_sm : z2 - z1 ≤ hLV) :
    lo * ((w2 - w1) + (z2 - z1)) ≤
      p1CellEval F 80 SLV (w2 / hLV) (z2 / hLV) - p1CellEval F 80 SLV (w1 / hLV) (z1 / hLV) ∧
    p1CellEval F 80 SLV (w2 / hLV) (z2 / hLV) - p1CellEval F 80 SLV (w1 / hLV) (z1 / hLV) ≤
      hiw * (w2 - w1) + hiz * (z2 - z1) := by
  have h2T_eq : 2 * TLV = 160 * hLV := by norm_num [hLV, TLV]
  have hH : lo * (w2 - w1) ≤ p1CellEval F 80 SLV (w2 / hLV) (z1 / hLV) - p1CellEval F 80 SLV (w1 / hLV) (z1 / hLV) ∧
      p1CellEval F 80 SLV (w2 / hLV) (z1 / hLV) - p1CellEval F 80 SLV (w1 / hLV) (z1 / hLV) ≤ hiw * (w2 - w1) := by
    by_cases hweq : w1 = w2
    · subst hweq; simp
    · have hwlt : w1 < w2 := lt_of_le_of_ne hwle hweq
      have hsum_mid : w2 + z1 ≤ 2 * TLV := by linarith [hT2.2.2]
      set a := Nat.floor (w1 / hLV); set b := Nat.floor (z1 / hLV)
      have ha_le : (a : ℝ) * hLV ≤ w1 := (le_div_iff₀ hLV_pos).mp (Nat.floor_le (div_nonneg (le_trans hT1.1 hT1.2.1) (le_of_lt hLV_pos)))
      have ha_lt : w1 < ((a : ℝ) + 1) * hLV := (div_lt_iff₀ hLV_pos).mp (Nat.lt_floor_add_one (w1 / hLV))
      have hb_le : (b : ℝ) * hLV ≤ z1 := (le_div_iff₀ hLV_pos).mp (Nat.floor_le (div_nonneg hT1.1 (le_of_lt hLV_pos)))
      have hb_lt : z1 < ((b : ℝ) + 1) * hLV := (div_lt_iff₀ hLV_pos).mp (Nat.lt_floor_add_one (z1 / hLV))
      have hba : b ≤ a := Nat.floor_mono (div_le_div_of_nonneg_right hT1.2.1 (le_of_lt hLV_pos))
      have hab : a + b < 160 := by
        have h1 : ((a + b : Nat) : ℝ) * hLV < 160 * hLV := by push_cast; linarith
        exact_mod_cast (lt_of_mul_lt_mul_right h1 (le_of_lt hLV_pos))
      by_cases hsame : w2 ≤ ((a : ℝ) + 1) * hLV
      · exact horiz_cell_signed_bounds F hslope hba hab ha_le hwle hsame hb_le (le_of_lt hb_lt) hT1.2.1 hsum_mid
      · push_neg at hsame
        set wm := ((a : ℝ) + 1) * hLV
        have hwm_def : wm = ((a : ℝ) + 1) * hLV := rfl
        have h1 := horiz_cell_signed_bounds F hslope hba hab ha_le (le_of_lt ha_lt) (le_refl wm) hb_le (le_of_lt hb_lt) hT1.2.1 (by linarith)
        have hba1 : b ≤ a + 1 := by omega
        have hab1 : (a + 1) + b < 160 := by
          have h1' : (((a + 1) + b : Nat) : ℝ) * hLV < 160 * hLV := by push_cast; linarith [hwm_def]
          exact_mod_cast (lt_of_mul_lt_mul_right h1' (le_of_lt hLV_pos))
        have h2 := horiz_cell_signed_bounds F hslope hba1 hab1 (by push_cast; exact le_refl wm) (le_of_lt hsame)
          (by push_cast; linarith [hwm_def]) hb_le (le_of_lt hb_lt) (by linarith [hT1.2.1, ha_lt]) hsum_mid
        exact ⟨by linarith, by linarith⟩
  have hV : lo * (z2 - z1) ≤ p1CellEval F 80 SLV (w2 / hLV) (z2 / hLV) - p1CellEval F 80 SLV (w2 / hLV) (z1 / hLV) ∧
      p1CellEval F 80 SLV (w2 / hLV) (z2 / hLV) - p1CellEval F 80 SLV (w2 / hLV) (z1 / hLV) ≤ hiz * (z2 - z1) := by
    by_cases hzeq : z1 = z2
    · subst hzeq; simp
    · have hzlt : z1 < z2 := lt_of_le_of_ne hzle hzeq
      set a := Nat.floor (w2 / hLV); set b := Nat.floor (z1 / hLV)
      have ha_le : (a : ℝ) * hLV ≤ w2 := (le_div_iff₀ hLV_pos).mp (Nat.floor_le (div_nonneg (le_trans hT2.1 hT2.2.1) (le_of_lt hLV_pos)))
      have ha_lt : w2 < ((a : ℝ) + 1) * hLV := (div_lt_iff₀ hLV_pos).mp (Nat.lt_floor_add_one (w2 / hLV))
      have hb_le : (b : ℝ) * hLV ≤ z1 := (le_div_iff₀ hLV_pos).mp (Nat.floor_le (div_nonneg hT1.1 (le_of_lt hLV_pos)))
      have hb_lt : z1 < ((b : ℝ) + 1) * hLV := (div_lt_iff₀ hLV_pos).mp (Nat.lt_floor_add_one (z1 / hLV))
      have hba : b ≤ a := Nat.floor_mono (div_le_div_of_nonneg_right (le_trans hzle hT2.2.1) (le_of_lt hLV_pos))
      have hab : a + b < 160 := by
        have h1' : ((a + b : Nat) : ℝ) * hLV < 160 * hLV := by push_cast; linarith [hT2.2.2]
        exact_mod_cast (lt_of_mul_lt_mul_right h1' (le_of_lt hLV_pos))
      by_cases hsame : z2 ≤ ((b : ℝ) + 1) * hLV
      · exact vert_cell_signed_bounds F hslope hba hab ha_le (le_of_lt ha_lt) hb_le hzle hsame hT2.2.1 hT2.2.2
      · push_neg at hsame
        set zm := ((b : ℝ) + 1) * hLV
        have hzm_def : zm = ((b : ℝ) + 1) * hLV := rfl
        have h1 := vert_cell_signed_bounds F hslope hba hab ha_le (le_of_lt ha_lt) hb_le (le_of_lt hb_lt) (le_refl zm) (by linarith [hT2.2.1]) (by linarith [hT2.2.2])
        have hba1 : b + 1 ≤ a := by
          have : ((b + 1 : Nat) : ℝ) < ((a + 1 : Nat) : ℝ) := by
            have hlt' : zm < ((a : ℝ) + 1) * hLV := by linarith [hT2.2.1]
            push_cast; exact lt_of_mul_lt_mul_right hlt' (le_of_lt hLV_pos)
          have : b + 1 < a + 1 := by exact_mod_cast this
          omega
        have hab1 : a + (b + 1) < 160 := by
          have h1' : ((a + (b + 1) : Nat) : ℝ) * hLV < 160 * hLV := by push_cast; linarith [hT2.2.2, hzm_def]
          exact_mod_cast (lt_of_mul_lt_mul_right h1' (le_of_lt hLV_pos))
        have h2 := vert_cell_signed_bounds F hslope hba1 hab1 ha_le (le_of_lt ha_lt) (by push_cast; exact le_refl zm)
          (le_of_lt hsame) (by push_cast; linarith [hzm_def]) hT2.2.1 hT2.2.2
        exact ⟨by linarith, by linarith⟩
  exact ⟨by linarith, by linarith⟩

/-- Short-step bounds specialized to `FLVP1`. -/
theorem flvp1_short_step_bounds {w1 z1 w2 z2 : ℝ} (hT1 : inTriLV w1 z1) (hT2 : inTriLV w2 z2)
    (hwle : w1 ≤ w2) (hzle : z1 ≤ z2) (hw_sm : w2 - w1 ≤ hLV) (hz_sm : z2 - z1 ≤ hLV) :
    -(1 / 2 : ℝ) * ((w2 - w1) + (z2 - z1)) ≤ FLVP1 w2 z2 - FLVP1 w1 z1 ∧
    FLVP1 w2 z2 - FLVP1 w1 z1 ≤ (1 / 2 : ℝ) * (w2 - w1) + 1 * (z2 - z1) :=
  p1_short_step_signed_bounds lvF_arr (fun _ hs => ⟨(lv_simplex_slope_bounds hs).1, (lv_simplex_slope_bounds hs).2.1⟩)
    hT1 hT2 hwle hzle hw_sm hz_sm

/-- Short-step bounds specialized to `GLVP1`. -/
theorem glvp1_short_step_bounds {w1 z1 w2 z2 : ℝ} (hT1 : inTriLV w1 z1) (hT2 : inTriLV w2 z2)
    (hwle : w1 ≤ w2) (hzle : z1 ≤ z2) (hw_sm : w2 - w1 ≤ hLV) (hz_sm : z2 - z1 ≤ hLV) :
    -(1 / 2 : ℝ) * ((w2 - w1) + (z2 - z1)) ≤ GLVP1 w2 z2 - GLVP1 w1 z1 ∧
    GLVP1 w2 z2 - GLVP1 w1 z1 ≤ 450 * (w2 - w1) + 140 * (z2 - z1) :=
  p1_short_step_signed_bounds lvG_arr (fun _ hs => ⟨(lv_simplex_slope_bounds hs).2.2.1, (lv_simplex_slope_bounds hs).2.2.2⟩)
    hT1 hT2 hwle hzle hw_sm hz_sm

/-- Near-origin lower bound on `FLVP1`: for `0 ≤ z ≤ w ≤ hLV`, `FLVP1 w z ≥ 15056747 / 10^7 - (w + z) / 2`. -/
theorem flvp1_near_origin_ge {w z : ℝ} (hT : inTriLV w z) (hw_sm : w ≤ hLV) (hz_sm : z ≤ hLV) :
    (15056747 : ℝ) / 10000000 - (1 / 2 : ℝ) * (w + z) ≤ FLVP1 w z := by
  have h0 : inTriLV 0 0 := by unfold inTriLV; norm_num [TLV]
  have hst := (flvp1_short_step_bounds h0 hT (le_trans hT.1 hT.2.1) hT.1 (by linarith) (by linarith)).1
  rw [flvp1_origin] at hst
  linarith

/-- Near-terminal upper bound on `FLVP1`: for any `(w, z)` within `2 * hLV` of `w + z = 2 * TLV`,
    `FLVP1 w z ≤ (2 * TLV - (w + z)) / 2`. -/
theorem flvp1_near_terminal_le {w z : ℝ} (hT : inTriLV w z) (hnear : 2 * TLV - (w + z) ≤ 2 * hLV) :
    FLVP1 w z ≤ (2 * TLV - (w + z)) / 2 := by
  set Δ : ℝ := (2 * TLV - (w + z)) / 2
  have hΔ_nn : 0 ≤ Δ := div_nonneg (sub_nonneg.mpr hT.2.2) (by norm_num)
  have hΔ_le : Δ ≤ hLV := by simp only [Δ]; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]; linarith
  have hT' : inTriLV (w + Δ) (z + Δ) := by
    unfold inTriLV; refine ⟨by linarith [hT.1], by linarith [hT.2.1], ?_⟩
    simp only [Δ]; linarith
  have hbd : (w + Δ) + (z + Δ) = 2 * TLV := by simp only [Δ]; ring
  have hterm : FLVP1 (w + Δ) (z + Δ) ≤ 0 := flvp1_terminal_nonpos hT' hbd
  have hst := (flvp1_short_step_bounds hT hT' (by linarith) (by linarith) (by linarith) (by linarith)).1
  linarith

private lemma lv_simplex_step_exact (F : Array Int) {s : SimplexSpec} (hs : s ∈ gridSimplices 80)
    {w1 z1 w2 z2 l0 l1 l2 l0' l1' l2' : ℝ}
    (he1 : p1CellEval F 80 SLV (w1 / hLV) (z1 / hLV) = evalOnSimplex F 80 SLV s l0 l1 l2)
    (he2 : p1CellEval F 80 SLV (w2 / hLV) (z2 / hLV) = evalOnSimplex F 80 SLV s l0' l1' l2')
    (hsum1 : l0 + l1 + l2 = 1) (hsum2 : l0' + l1' + l2' = 1)
    (hw1 : w1 = (l0 * s.v0a + l1 * s.v1a + l2 * s.v2a) * hLV)
    (hz1 : z1 = (l0 * s.v0b + l1 * s.v1b + l2 * s.v2b) * hLV)
    (hw2 : w2 = (l0' * s.v0a + l1' * s.v1a + l2' * s.v2a) * hLV)
    (hz2 : z2 = (l0' * s.v0b + l1' * s.v1b + l2' * s.v2b) * hLV) :
    p1CellEval F 80 SLV (w2 / hLV) (z2 / hLV) - p1CellEval F 80 SLV (w1 / hLV) (z1 / hLV) =
      (((F[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) - (F[nodeIdx 80 s.fw0a s.fw0b]! : ℝ)) / (SLV * hLV)) * (w2 - w1) +
      (((F[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) - (F[nodeIdx 80 s.fz0a s.fz0b]! : ℝ)) / (SLV * hLV)) * (z2 - z1) := by
  have hg := simplex_affine_gradient F (ne_of_gt SLV_pos) (ne_of_gt hLV_pos) hs hsum1 hsum2 hw1 hz1 hw2 hz2
  rw [he1, he2, hg]

private lemma lv_simplex_gap_eq (F G : Array Int) (s : SimplexSpec) (l0 l1 l2 : ℝ) :
    evalOnSimplex F 80 SLV s l0 l1 l2 - evalOnSimplex G 80 SLV s l0 l1 l2 =
      (l0 * ((F[nodeIdx 80 s.v0a s.v0b]! - G[nodeIdx 80 s.v0a s.v0b]! : ℤ) : ℝ) +
       l1 * ((F[nodeIdx 80 s.v1a s.v1b]! - G[nodeIdx 80 s.v1a s.v1b]! : ℤ) : ℝ) +
       l2 * ((F[nodeIdx 80 s.v2a s.v2b]! - G[nodeIdx 80 s.v2a s.v2b]! : ℤ) : ℝ)) / SLV := by
  unfold evalOnSimplex; push_cast; ring

private lemma build_four_point_lv {w z η : ℝ} (hη : 0 < η) (hzw : z + 2 * η ≤ w)
    (s : SimplexSpec) (hs : s ∈ gridSimplices 80)
    {l0 l1 l2 lw0 lw1 lw2 lz0 lz1 lz2 lu0 lu1 lu2 : ℝ}
    (hL : 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ l0 + l1 + l2 = 1)
    (hLw : lw0 + lw1 + lw2 = 1) (hLz : lz0 + lz1 + lz2 = 1) (hLu : lu0 + lu1 + lu2 = 1)
    (hF0 : FLVP1 w z = evalOnSimplex lvF_arr 80 SLV s l0 l1 l2)
    (hFw : FLVP1 (w + 2 * η) z = evalOnSimplex lvF_arr 80 SLV s lw0 lw1 lw2)
    (hFz : FLVP1 w (z + 2 * η) = evalOnSimplex lvF_arr 80 SLV s lz0 lz1 lz2)
    (hG0 : GLVP1 w z = evalOnSimplex lvG_arr 80 SLV s l0 l1 l2)
    (hGu : GLVP1 (w + η) (z + η) = evalOnSimplex lvG_arr 80 SLV s lu0 lu1 lu2)
    (hw0 : w = (l0 * s.v0a + l1 * s.v1a + l2 * s.v2a) * hLV)
    (hz0_e : z = (l0 * s.v0b + l1 * s.v1b + l2 * s.v2b) * hLV)
    (hww : w + 2 * η = (lw0 * s.v0a + lw1 * s.v1a + lw2 * s.v2a) * hLV)
    (hzw_e : z = (lw0 * s.v0b + lw1 * s.v1b + lw2 * s.v2b) * hLV)
    (hwz : w = (lz0 * s.v0a + lz1 * s.v1a + lz2 * s.v2a) * hLV)
    (hzz : z + 2 * η = (lz0 * s.v0b + lz1 * s.v1b + lz2 * s.v2b) * hLV)
    (hwu : w + η = (lu0 * s.v0a + lu1 * s.v1a + lu2 * s.v2a) * hLV)
    (hzu : z + η = (lu0 * s.v0b + lu1 * s.v1b + lu2 * s.v2b) * hLV)
    (hgeom : if s.isDiag = true then w - z = l1 * hLV ∧ s.xmax_u = 1 else w - z ≤ (s.xmax_u : ℝ) * hLV) :
    ∃ a : ℝ × ℝ × ℝ,
      let w_pt : ℝ := Real.sqrt ((w - z) / 4) * (FLVP1 w z - GLVP1 w z)
      (0 ≤ a.1 ∧ a.1 ≤ 1) ∧ (0 ≤ a.2.1 ∧ a.2.1 ≤ 3 / 2) ∧ (0 ≤ a.2.2 ∧ a.2.2 ≤ 600) ∧
      (η + (FLVP1 (w + 2 * η) z - FLVP1 w z) = 2 * η * a.1) ∧
      (η + (FLVP1 w (z + 2 * η) - FLVP1 w z) = 2 * η * a.2.1) ∧
      (η + (GLVP1 (w + η) (z + η) - GLVP1 w z) = η * a.2.2) ∧
      (∀ y0 y1 y2 : ℝ, δLV * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
        a.1 * y0 ^ 2 + a.2.1 * y1 ^ 2 + a.2.2 * y2 ^ 2 - 2 * w_pt * y0 * y2 + 2 * w_pt * y1 * y2) := by
  let fw : ℝ := ((lvF_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) - (lvF_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ)) / (SLV * hLV)
  let fz : ℝ := ((lvF_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) - (lvF_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ)) / (SLV * hLV)
  let gw : ℝ := ((lvG_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) - (lvG_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ)) / (SLV * hLV)
  let gz : ℝ := ((lvG_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) - (lvG_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ)) / (SLV * hLV)
  have hsb := lv_simplex_slope_bounds hs
  dsimp only at hsb
  refine ⟨(1 / 2 + fw, 1 / 2 + fz, (1 / 2 + gw) + (1 / 2 + gz)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [fw]; exact ⟨by linarith [hsb.1.1], by linarith [hsb.1.2]⟩
  · dsimp only [fz]; exact ⟨by linarith [hsb.2.1.1], by linarith [hsb.2.1.2]⟩
  · dsimp only [gw, gz]; exact ⟨by linarith [hsb.2.2.1.1, hsb.2.2.2.1], by linarith [hsb.2.2.1.2, hsb.2.2.2.2]⟩
  · have h := lv_simplex_step_exact lvF_arr hs hF0 hFw hL.2.2.2 hLw hw0 hz0_e hww hzw_e
    rw [add_sub_cancel_left, sub_self, mul_zero, add_zero] at h
    dsimp only; unfold FLVP1; rw [h]; ring
  · have h := lv_simplex_step_exact lvF_arr hs hF0 hFz hL.2.2.2 hLz hw0 hz0_e hwz hzz
    rw [sub_self, mul_zero, zero_add, add_sub_cancel_left] at h
    dsimp only; unfold FLVP1; rw [h]; ring
  · have h := lv_simplex_step_exact lvG_arr hs hG0 hGu hL.2.2.2 hLu hw0 hz0_e hwu hzu
    rw [add_sub_cancel_left, add_sub_cancel_left] at h
    dsimp only; unfold GLVP1; rw [h]; ring
  · have hpsd := las_vegas_1505_every_simplex_real_psd s hs
    have hgaps := List.all_eq_true.mp las_vegas_1505_all_simplex_gaps_nonneg s hs
    unfold checkLVSimplexGaps at hgaps; simp only [decide_eq_true_eq] at hgaps
    have hcp := p1_barycentric_coupling_sq_le
      (S := 10000000) (Nh := 1) (Dh := 25) (xmax_u := s.xmax_u)
      (g0 := lvF_arr[nodeIdx 80 s.v0a s.v0b]! - lvG_arr[nodeIdx 80 s.v0a s.v0b]!)
      (g1 := lvF_arr[nodeIdx 80 s.v1a s.v1b]! - lvG_arr[nodeIdx 80 s.v1a s.v1b]!)
      (g2 := lvF_arr[nodeIdx 80 s.v2a s.v2b]! - lvG_arr[nodeIdx 80 s.v2a s.v2b]!)
      (isDiag := s.isDiag) (w := w) (z := z) (l0 := l0) (l1 := l1) (l2 := l2)
      (by norm_num) (by norm_num) (by norm_num)
      (sub_nonneg.mpr hgaps.1) (sub_nonneg.mpr hgaps.2.1) (sub_nonneg.mpr hgaps.2.2)
      hL.1 hL.2.1 hL.2.2.1 hL.2.2.2 (by linarith) (by simpa [hLV] using hgeom)
    have hgap_eq : FLVP1 w z - GLVP1 w z =
        (l0 * ((lvF_arr[nodeIdx 80 s.v0a s.v0b]! - lvG_arr[nodeIdx 80 s.v0a s.v0b]! : ℤ) : ℝ) +
         l1 * ((lvF_arr[nodeIdx 80 s.v1a s.v1b]! - lvG_arr[nodeIdx 80 s.v1a s.v1b]! : ℤ) : ℝ) +
         l2 * ((lvF_arr[nodeIdx 80 s.v2a s.v2b]! - lvG_arr[nodeIdx 80 s.v2a s.v2b]! : ℤ) : ℝ)) / SLV := by
      rw [hF0, hG0]; exact lv_simplex_gap_eq lvF_arr lvG_arr s l0 l1 l2
    dsimp only; rw [hgap_eq]
    apply hpsd.2.2
    simpa [lvDmax, SLV] using hcp

private lemma nonseam_diag_lv {w z η : ℝ} {b : Nat} (hη : 0 < η) (hzw : z + 2 * η ≤ w)
    (hb80 : b < 80) (hb_le : (b : ℝ) * hLV ≤ z) (hw2_lt : w + 2 * η < ((b : ℝ) + 1) * hLV) :
    ∃ a : ℝ × ℝ × ℝ,
      let w_pt : ℝ := Real.sqrt ((w - z) / 4) * (FLVP1 w z - GLVP1 w z)
      (0 ≤ a.1 ∧ a.1 ≤ 1) ∧ (0 ≤ a.2.1 ∧ a.2.1 ≤ 3 / 2) ∧ (0 ≤ a.2.2 ∧ a.2.2 ≤ 600) ∧
      (η + (FLVP1 (w + 2 * η) z - FLVP1 w z) = 2 * η * a.1) ∧
      (η + (FLVP1 w (z + 2 * η) - FLVP1 w z) = 2 * η * a.2.1) ∧
      (η + (GLVP1 (w + η) (z + η) - GLVP1 w z) = η * a.2.2) ∧
      (∀ y0 y1 y2 : ℝ, δLV * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
        a.1 * y0 ^ 2 + a.2.1 * y1 ^ 2 + a.2.2 * y2 ^ 2 - 2 * w_pt * y0 * y2 + 2 * w_pt * y1 * y2) := by
  have hh_ne : hLV ≠ 0 := ne_of_gt hLV_pos
  have eF0 := diagSimpLV_eval hb80 lvF_arr (w := w) (z := z) (by linarith) (by linarith) hb_le
  have eFw := diagSimpLV_eval hb80 lvF_arr (w := w + 2 * η) (z := z) (le_of_lt hw2_lt) (by linarith) hb_le
  have eFz := diagSimpLV_eval hb80 lvF_arr (w := w) (z := z + 2 * η) (by linarith) hzw (by linarith)
  have eG0 := diagSimpLV_eval hb80 lvG_arr (w := w) (z := z) (by linarith) (by linarith) hb_le
  have eGu := diagSimpLV_eval hb80 lvG_arr (w := w + η) (z := z + η) (by linarith) (by linarith) (by linarith)
  exact build_four_point_lv hη hzw (diagSimpLV b) (mem_diagSimpLV hb80)
    ⟨sub_nonneg.mpr ((div_le_iff₀ hLV_pos).mpr (by linarith)),
     sub_nonneg.mpr (div_le_div_of_nonneg_right (by linarith) (le_of_lt hLV_pos)),
     sub_nonneg.mpr ((le_div_iff₀ hLV_pos).mpr hb_le), by ring⟩
    (by ring) (by ring) (by ring) eF0.1 eFw.1 eFz.1 eG0.1 eGu.1
    eF0.2.1 eF0.2.2 eFw.2.1 eFw.2.2 eFz.2.1 eFz.2.2 eGu.2.1 eGu.2.2
    (by simp only [diagSimpLV, ↓reduceIte]; exact ⟨by rw [← sub_div, div_mul_cancel₀ _ hh_ne], trivial⟩)

private lemma nonseam_lower_lv {w z η : ℝ} {a b : Nat} (hη : 0 < η) (hzw : z + 2 * η ≤ w)
    (hba_lt : b < a) (hab : a + b < 160)
    (ha_le : (a : ℝ) * hLV ≤ w) (hb_le : (b : ℝ) * hLV ≤ z)
    (hwz_bound : w - z ≤ ((a : ℝ) - b + 1) * hLV)
    (hlow : ((w + 2 * η) / hLV - a) + (z / hLV - b) ≤ 1) :
    ∃ a : ℝ × ℝ × ℝ,
      let w_pt : ℝ := Real.sqrt ((w - z) / 4) * (FLVP1 w z - GLVP1 w z)
      (0 ≤ a.1 ∧ a.1 ≤ 1) ∧ (0 ≤ a.2.1 ∧ a.2.1 ≤ 3 / 2) ∧ (0 ≤ a.2.2 ∧ a.2.2 ≤ 600) ∧
      (η + (FLVP1 (w + 2 * η) z - FLVP1 w z) = 2 * η * a.1) ∧
      (η + (FLVP1 w (z + 2 * η) - FLVP1 w z) = 2 * η * a.2.1) ∧
      (η + (GLVP1 (w + η) (z + η) - GLVP1 w z) = η * a.2.2) ∧
      (∀ y0 y1 y2 : ℝ, δLV * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
        a.1 * y0 ^ 2 + a.2.1 * y1 ^ 2 + a.2.2 * y2 ^ 2 - 2 * w_pt * y0 * y2 + 2 * w_pt * y1 * y2) := by
  have hd_cast : ((Int.ofNat (a - b + 1) : ℤ) : ℝ) = (a : ℝ) - b + 1 := by
    have h1 : ((a - b : Nat) : ℝ) + b = a := by exact_mod_cast (by omega : a - b + b = a)
    change (((a - b + 1 : Nat) : ℤ) : ℝ) = (a : ℝ) - b + 1; push_cast; linarith
  have hshift_z : (w / hLV - a) + ((z + 2 * η) / hLV - b) = ((w + 2 * η) / hLV - a) + (z / hLV - b) := by ring
  have hshift_u : ((w + η) / hLV - a) + ((z + η) / hLV - b) = ((w + 2 * η) / hLV - a) + (z / hLV - b) := by ring
  have hlow0 : (w / hLV - a) + (z / hLV - b) ≤ 1 := by
    have : w / hLV ≤ (w + 2 * η) / hLV := div_le_div_of_nonneg_right (by linarith) (le_of_lt hLV_pos)
    linarith
  have hlowz : (w / hLV - a) + ((z + 2 * η) / hLV - b) ≤ 1 := hshift_z.symm ▸ hlow
  have hlowu : ((w + η) / hLV - a) + ((z + η) / hLV - b) ≤ 1 := hshift_u.symm ▸ hlow
  have eF0 := lowerSimpLV_eval hba_lt hab lvF_arr (w := w) (z := z) ha_le hb_le hlow0
  have eFw := lowerSimpLV_eval hba_lt hab lvF_arr (w := w + 2 * η) (z := z) (by linarith) hb_le hlow
  have eFz := lowerSimpLV_eval hba_lt hab lvF_arr (w := w) (z := z + 2 * η) ha_le (by linarith) hlowz
  have eG0 := lowerSimpLV_eval hba_lt hab lvG_arr (w := w) (z := z) ha_le hb_le hlow0
  have eGu := lowerSimpLV_eval hba_lt hab lvG_arr (w := w + η) (z := z + η) (by linarith) (by linarith) hlowu
  exact build_four_point_lv hη hzw (lowerSimpLV a b) (mem_lowerSimpLV hba_lt hab)
    ⟨by linarith, sub_nonneg.mpr ((le_div_iff₀ hLV_pos).mpr ha_le),
     sub_nonneg.mpr ((le_div_iff₀ hLV_pos).mpr hb_le), by ring⟩
    (by ring) (by ring) (by ring) eF0.1 eFw.1 eFz.1 eG0.1 eGu.1
    eF0.2.1 eF0.2.2 eFw.2.1 eFw.2.2 eFz.2.1 eFz.2.2 eGu.2.1 eGu.2.2
    (by simp only [lowerSimpLV, Bool.false_eq_true, ↓reduceIte, hd_cast]; exact hwz_bound)

private lemma nonseam_upper_lv {w z η : ℝ} {a b : Nat} (hη : 0 < η) (hzw : z + 2 * η ≤ w)
    (hba_lt : b < a) (hup : a + b + 2 ≤ 160)
    (hw2_lt : w + 2 * η < ((a : ℝ) + 1) * hLV) (hz2_lt : z + 2 * η < ((b : ℝ) + 1) * hLV)
    (hwz_bound : w - z ≤ ((a : ℝ) - b + 1) * hLV)
    (hge1 : 1 ≤ (w / hLV - a) + (z / hLV - b))
    (hge1w : 1 ≤ ((w + 2 * η) / hLV - a) + (z / hLV - b)) :
    ∃ a : ℝ × ℝ × ℝ,
      let w_pt : ℝ := Real.sqrt ((w - z) / 4) * (FLVP1 w z - GLVP1 w z)
      (0 ≤ a.1 ∧ a.1 ≤ 1) ∧ (0 ≤ a.2.1 ∧ a.2.1 ≤ 3 / 2) ∧ (0 ≤ a.2.2 ∧ a.2.2 ≤ 600) ∧
      (η + (FLVP1 (w + 2 * η) z - FLVP1 w z) = 2 * η * a.1) ∧
      (η + (FLVP1 w (z + 2 * η) - FLVP1 w z) = 2 * η * a.2.1) ∧
      (η + (GLVP1 (w + η) (z + η) - GLVP1 w z) = η * a.2.2) ∧
      (∀ y0 y1 y2 : ℝ, δLV * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
        a.1 * y0 ^ 2 + a.2.1 * y1 ^ 2 + a.2.2 * y2 ^ 2 - 2 * w_pt * y0 * y2 + 2 * w_pt * y1 * y2) := by
  have hd_cast : ((Int.ofNat (a - b + 1) : ℤ) : ℝ) = (a : ℝ) - b + 1 := by
    have h1 : ((a - b : Nat) : ℝ) + b = a := by exact_mod_cast (by omega : a - b + b = a)
    change (((a - b + 1 : Nat) : ℤ) : ℝ) = (a : ℝ) - b + 1; push_cast; linarith
  have hshift_z : (w / hLV - a) + ((z + 2 * η) / hLV - b) = ((w + 2 * η) / hLV - a) + (z / hLV - b) := by ring
  have hshift_u : ((w + η) / hLV - a) + ((z + η) / hLV - b) = ((w + 2 * η) / hLV - a) + (z / hLV - b) := by ring
  have hge1z : 1 ≤ (w / hLV - a) + ((z + 2 * η) / hLV - b) := hshift_z.symm ▸ hge1w
  have hge1u : 1 ≤ ((w + η) / hLV - a) + ((z + η) / hLV - b) := hshift_u.symm ▸ hge1w
  have hw_le : w ≤ ((a : ℝ) + 1) * hLV := by linarith
  have hz_le : z ≤ ((b : ℝ) + 1) * hLV := by linarith
  have hwu_le : w + η ≤ ((a : ℝ) + 1) * hLV := by linarith
  have hzu_le : z + η ≤ ((b : ℝ) + 1) * hLV := by linarith
  have hl0 : 0 ≤ 1 - (z / hLV - b) := by have := (div_le_iff₀ hLV_pos).mpr hz_le; linarith
  have hl1 : 0 ≤ 1 - (w / hLV - a) := by have := (div_le_iff₀ hLV_pos).mpr hw_le; linarith
  have hl2 : 0 ≤ (w / hLV - a) + (z / hLV - b) - 1 := sub_nonneg.mpr hge1
  have eF0 := upperSimpLV_eval hba_lt hup lvF_arr (w := w) (z := z) hw_le hz_le hge1
  have eFw := upperSimpLV_eval hba_lt hup lvF_arr (w := w + 2 * η) (z := z) (le_of_lt hw2_lt) hz_le hge1w
  have eFz := upperSimpLV_eval hba_lt hup lvF_arr (w := w) (z := z + 2 * η) hw_le (le_of_lt hz2_lt) hge1z
  have eG0 := upperSimpLV_eval hba_lt hup lvG_arr (w := w) (z := z) hw_le hz_le hge1
  have eGu := upperSimpLV_eval hba_lt hup lvG_arr (w := w + η) (z := z + η) hwu_le hzu_le hge1u
  exact build_four_point_lv hη hzw (upperSimpLV a b) (mem_upperSimpLV hba_lt hup)
    (l0 := 1 - (z / hLV - b)) (l1 := 1 - (w / hLV - a)) (l2 := (w / hLV - a) + (z / hLV - b) - 1)
    ⟨hl0, hl1, hl2, by ring⟩
    (by ring) (by ring) (by ring) eF0.1 eFw.1 eFz.1 eG0.1 eGu.1
    eF0.2.1 eF0.2.2 eFw.2.1 eFw.2.2 eFz.2.1 eFz.2.2 eGu.2.1 eGu.2.2
    (by simp only [upperSimpLV, Bool.false_eq_true, ↓reduceIte, hd_cast]; exact hwz_bound)

/-- Same-simplex four-point identification theorem for Adaptive Las Vegas (pure standard axioms):
    under the 3 floor-non-jump conditions for step `2 * η`, all four points lie in a single simplex
    with exact Las Vegas affine increments and certified 3x3 spectral margin `δLV = 1 / 10000`. -/
theorem nonseam_four_point_real_lv {w z η : ℝ} (hη : 0 < η)
    (hz0 : 0 ≤ z) (hzw : z + 2 * η ≤ w) (hsum : w + z + 2 * η ≤ 2 * TLV)
    (hfw : Nat.floor (w / hLV) = Nat.floor ((w + 2 * η) / hLV))
    (hfz : Nat.floor (z / hLV) = Nat.floor ((z + 2 * η) / hLV))
    (hfs : Nat.floor ((w + z) / hLV) = Nat.floor ((w + z + 2 * η) / hLV)) :
    ∃ a : ℝ × ℝ × ℝ,
      let w_pt : ℝ := Real.sqrt ((w - z) / 4) * (FLVP1 w z - GLVP1 w z)
      (0 ≤ a.1 ∧ a.1 ≤ 1) ∧ (0 ≤ a.2.1 ∧ a.2.1 ≤ 3 / 2) ∧ (0 ≤ a.2.2 ∧ a.2.2 ≤ 600) ∧
      (η + (FLVP1 (w + 2 * η) z - FLVP1 w z) = 2 * η * a.1) ∧
      (η + (FLVP1 w (z + 2 * η) - FLVP1 w z) = 2 * η * a.2.1) ∧
      (η + (GLVP1 (w + η) (z + η) - GLVP1 w z) = η * a.2.2) ∧
      (∀ y0 y1 y2 : ℝ, δLV * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
        a.1 * y0 ^ 2 + a.2.1 * y1 ^ 2 + a.2.2 * y2 ^ 2 - 2 * w_pt * y0 * y2 + 2 * w_pt * y1 * y2) := by
  have h2T_eq : 2 * TLV = 160 * hLV := by norm_num [hLV, TLV]
  set a := Nat.floor (w / hLV); set b := Nat.floor (z / hLV)
  have ha_le : (a : ℝ) * hLV ≤ w := (le_div_iff₀ hLV_pos).mp (Nat.floor_le (div_nonneg (by linarith) (le_of_lt hLV_pos)))
  have hb_le : (b : ℝ) * hLV ≤ z := (le_div_iff₀ hLV_pos).mp (Nat.floor_le (div_nonneg hz0 (le_of_lt hLV_pos)))
  have hw2_lt : w + 2 * η < ((a : ℝ) + 1) * hLV := by
    have h1 := (div_lt_iff₀ hLV_pos).mp (Nat.lt_floor_add_one ((w + 2 * η) / hLV))
    rw [← hfw] at h1; exact h1
  have hz2_lt : z + 2 * η < ((b : ℝ) + 1) * hLV := by
    have h1 := (div_lt_iff₀ hLV_pos).mp (Nat.lt_floor_add_one ((z + 2 * η) / hLV))
    rw [← hfz] at h1; exact h1
  have hba : b ≤ a := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) (le_of_lt hLV_pos))
  have hab : a + b < 160 := by
    have h1 : ((a + b : Nat) : ℝ) * hLV < 160 * hLV := by push_cast; linarith
    exact_mod_cast (lt_of_mul_lt_mul_right h1 (le_of_lt hLV_pos))
  by_cases heq : b = a
  · rw [← heq] at hw2_lt hab
    exact nonseam_diag_lv hη hzw (by omega) hb_le hw2_lt
  · have hba_lt : b < a := lt_of_le_of_ne hba heq
    have hwz_bound : w - z ≤ ((a : ℝ) - b + 1) * hLV := by linarith
    by_cases hlow : ((w + 2 * η) / hLV - a) + (z / hLV - b) ≤ 1
    · exact nonseam_lower_lv hη hzw hba_lt hab ha_le hb_le hwz_bound hlow
    · have hge1 : 1 ≤ (w / hLV - a) + (z / hLV - b) := by
        by_contra hlt1; push_neg at hlt1
        have hfl1 : Nat.floor ((w + z) / hLV) = a + b := by
          rw [Nat.floor_eq_iff (div_nonneg (by linarith) (le_of_lt hLV_pos))]
          have h1 : (w + z) / hLV = (a : ℝ) + b + ((w / hLV - a) + (z / hLV - b)) := by ring
          have ha0 : 0 ≤ w / hLV - a := sub_nonneg.mpr ((le_div_iff₀ hLV_pos).mpr ha_le)
          have hb0 : 0 ≤ z / hLV - b := sub_nonneg.mpr ((le_div_iff₀ hLV_pos).mpr hb_le)
          push_cast; constructor <;> linarith
        have hfl2 : a + b + 1 ≤ Nat.floor ((w + z + 2 * η) / hLV) := by
          rw [Nat.le_floor_iff (div_nonneg (by linarith) (le_of_lt hLV_pos))]
          have h1 : (w + z + 2 * η) / hLV = (a : ℝ) + b + (((w + 2 * η) / hLV - a) + (z / hLV - b)) := by ring
          push_cast; linarith
        omega
      have hup : a + b + 2 ≤ 160 := by
        have hsumu : (w + z + 2 * η) / hLV ≤ 160 := by rw [div_le_iff₀ hLV_pos]; linarith
        have hlt : ((a + b + 1 : Nat) : ℝ) < (160 : Nat) := by
          have : (w + z + 2 * η) / hLV = (a : ℝ) + b + (((w + 2 * η) / hLV - a) + (z / hLV - b)) := by ring
          push_cast; linarith
        have : a + b + 1 < 160 := by exact_mod_cast hlt
        omega
      exact nonseam_upper_lv hη hzw hba_lt hup hw2_lt hz2_lt hwz_bound hge1 (le_of_lt (lt_of_not_ge hlow))

end QROMExactConstants.LVMonotonicityAndSeams
