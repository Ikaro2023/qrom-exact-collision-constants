/-
ContinuousDomainP1Cert.lean
Closes Codex-B's #1 Single Highest-ROI CPP Theorem:
Proves that EVERY real point `(w, z) ∈ ℝ²` in the closed characteristic triangle
  `{ (w, z) : 0 ≤ z ∧ z ≤ w ∧ w + z ≤ 2 * T }`
belongs to a generated simplex `s ∈ gridSimplices 80` with valid barycentric coordinates `(l0, l1, l2)`
on which the ACTUAL interpolated P1 field coupling
  `w_pt(w, z) = √((w - z) / 4) * (G_P1(w, z) - F_P1(w, z))`
(or `F_P1 - G_P1` for Adaptive Las Vegas) is bounded INTERNALLY (via `diagonal_simplex_coupling_bound`
and convexity — ZERO external `w^2 ≤ w2` premise!) and satisfies the exact real-number quadratic form
margin inequality
  `M_3(s, w_pt(w, z)) ⪰ (1 / 10000) I_3` over ALL of `ℝ³`, plus `gw ≥ 1/10000, gz ≥ 1/10000`!

Contains:
  1. `locate_point_in_gridSimplices` (pure standard axioms `[propext, Classical.choice, Quot.sound]`):
     exact continuous covering of the closed characteristic triangle by `gridSimplices Ng` for ALL `Ng > 0`!
  2. `p1_barycentric_coupling_sq_le` (pure standard axioms):
     internal derivation of `w_pt(w, z)^2 ≤ W2(s)` from barycentric coordinates & `diagonal_simplex_coupling_bound`!
  3. `fixed_time_1805_continuous_domain_psd` & `las_vegas_1505_continuous_domain_psd`:
     complete continuous-domain pointwise real-number PSD certificate theorems for BOTH
     Fixed-Time (`T = 361/200 → 1.8000 M^{1/3}`) and Adaptive Las Vegas (`T_max = 16/5 → 1.5000 M^{1/3}`)!
-/
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
import QROMExactConstants.VerifiedP1Certificates

namespace QROMExactConstants.ContinuousDomainP1Cert

open Real QROMExactConstants.P1WitnessData QROMExactConstants.VerifiedP1Certificates

/-! ### Part 1: Pure Standard-Axiom Continuous Covering of the Closed Characteristic Triangle -/

/-- Exact continuous covering theorem: EVERY real point `(w, z)` in the closed characteristic triangle
    `0 ≤ z ∧ z ≤ w ∧ w + z ≤ 2 * Ng * h` lies in some simplex `s ∈ gridSimplices Ng` with nonnegative
    barycentric coordinates `(l0, l1, l2)` reproducing `(w, z)` AND satisfying the exact geometric
    coupling relation (`w - z = l1 * h` and `s.xmax_u = 1` on diagonal simplices; `w - z ≤ s.xmax_u * h`
    on off-diagonal simplices)! -/
theorem locate_point_in_gridSimplices {Ng : Nat} (hNg : 0 < Ng) {h w z : ℝ} (hh : 0 < h)
    (hz0 : 0 ≤ z) (hzw : z ≤ w) (hsum : w + z ≤ 2 * (Ng : ℝ) * h) :
    ∃ s ∈ gridSimplices Ng, ∃ l0 l1 l2 : ℝ,
      0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ l0 + l1 + l2 = 1 ∧
      w = (l0 * (s.v0a : ℝ) + l1 * (s.v1a : ℝ) + l2 * (s.v2a : ℝ)) * h ∧
      z = (l0 * (s.v0b : ℝ) + l1 * (s.v1b : ℝ) + l2 * (s.v2b : ℝ)) * h ∧
      (if s.isDiag = true then w - z = l1 * h ∧ s.xmax_u = 1 else w - z ≤ (s.xmax_u : ℝ) * h) := by
  set uw := w / h
  set uz := z / h
  have hw_eq : w = uw * h := (div_mul_cancel₀ w (ne_of_gt hh)).symm
  have hz_eq : z = uz * h := (div_mul_cancel₀ z (ne_of_gt hh)).symm
  have huz0 : 0 ≤ uz := div_nonneg hz0 (le_of_lt hh)
  have huzw : uz ≤ uw := div_le_div_of_nonneg_right hzw (le_of_lt hh)
  have husum : uw + uz ≤ 2 * (Ng : ℝ) := by
    have : (w + z) / h ≤ 2 * (Ng : ℝ) := by
      rw [div_le_iff₀ hh]; linarith
    simpa [uw, uz, add_div] using this
  have huz_le_Ng : uz ≤ (Ng : ℝ) := by linarith
  by_cases htop : uz = (Ng : ℝ)
  · -- Top corner `(w, z) = (Ng * h, Ng * h)`: vertex `v2` of the last diagonal simplex `b = Ng - 1, d = 0`!
    have huw_eq : uw = (Ng : ℝ) := by linarith
    let b := Ng - 1
    let s : SimplexSpec :=
      { v0a := b, v0b := b, v1a := b + 1, v1b := b, v2a := b + 1, v2b := b + 1,
        fw0a := b, fw0b := b, fw1a := b + 1, fw1b := b,
        fz0a := b + 1, fz0b := b, fz1a := b + 1, fz1b := b + 1,
        xmax_u := 1, isDiag := true }
    have hs_mem : s ∈ gridSimplices Ng := by
      unfold gridSimplices
      rw [List.mem_flatMap]
      refine ⟨b, List.mem_range.mpr (by omega), ?_⟩
      rw [List.mem_flatMap]
      refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
      simp [s]
    have hb1 : ((b + 1 : Nat) : ℝ) = (Ng : ℝ) := by exact_mod_cast (Nat.sub_add_cancel hNg)
    refine ⟨s, hs_mem, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · simp only [s]; rw [hw_eq, huw_eq, hb1]; ring
    · simp only [s]; rw [hz_eq, htop, hb1]; ring
    · simp only [s, ↓reduceIte]; constructor
      · rw [hw_eq, hz_eq, huw_eq, htop]; ring
      · trivial
  · -- General case: `uz < Ng`
    have huz_lt_Ng : uz < (Ng : ℝ) := lt_of_le_of_ne huz_le_Ng htop
    set b := Nat.floor uz
    have hb_le : (b : ℝ) ≤ uz := Nat.floor_le huz0
    have huz_lt : uz < (b : ℝ) + 1 := Nat.lt_floor_add_one uz
    have hb_lt_Ng : b < Ng := by
      have : (b : ℝ) < (Ng : ℝ) := lt_of_le_of_lt hb_le huz_lt_Ng
      exact_mod_cast this
    have huw_le_max : uw ≤ (2 * Ng - b : Nat) := by
      have hcast : ((2 * Ng - b : Nat) : ℝ) = 2 * (Ng : ℝ) - (b : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      linarith
    by_cases hright : uw = ((2 * Ng - b : Nat) : ℝ)
    · -- Right corner on boundary `w + z = 2*Ng*h` with `uz = b`: vertex `v1` of `a = 2*Ng - b - 1`!
      have huz_eq_b : uz = (b : ℝ) := by
        have hcast : ((2 * Ng - b : Nat) : ℝ) = 2 * (Ng : ℝ) - (b : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
        linarith
      let a := 2 * Ng - b - 1
      let d := a - b
      have hd_pos : 0 < d := by omega
      have hd_lt : d < 2 * Ng - 2 * b := by omega
      have hbd : b + d = a := by omega
      let s : SimplexSpec :=
        { v0a := a, v0b := b, v1a := a + 1, v1b := b, v2a := a, v2b := b + 1,
          fw0a := a, fw0b := b, fw1a := a + 1, fw1b := b,
          fz0a := a, fz0b := b, fz1a := a, fz1b := b + 1,
          xmax_u := Int.ofNat (d + 1), isDiag := false }
      have hs_mem : s ∈ gridSimplices Ng := by
        unfold gridSimplices
        rw [List.mem_flatMap]
        refine ⟨b, List.mem_range.mpr hb_lt_Ng, ?_⟩
        rw [List.mem_flatMap]
        refine ⟨d, List.mem_range.mpr hd_lt, ?_⟩
        have hd0 : (d == 0) = false := beq_false_of_ne (by omega)
        simp only [hd0, Bool.false_eq_true, ↓reduceIte, hbd]
        split_ifs <;> simp [s]
      have ha1 : ((a + 1 : Nat) : ℝ) = ((2 * Ng - b : Nat) : ℝ) := by exact_mod_cast (show a + 1 = 2 * Ng - b by omega)
      refine ⟨s, hs_mem, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
      · simp only [s]; rw [hw_eq, hright, ha1]; ring
      · simp only [s]; rw [hz_eq, huz_eq_b]; ring
      · simp only [s, Bool.false_eq_true, ↓reduceIte]
        rw [hw_eq, hz_eq, hright, huz_eq_b]
        have hx : ((Int.ofNat (d + 1) : ℤ) : ℝ) = ((2 * Ng - b : Nat) : ℝ) - (b : ℝ) := by
          have hd1 : d + 1 + b = 2 * Ng - b := by omega
          have h1 : ((d + 1 : Nat) : ℝ) + (b : ℝ) = ((2 * Ng - b : Nat) : ℝ) := by exact_mod_cast hd1
          simp only [Int.ofNat_eq_coe, Int.cast_natCast]; linarith
        rw [hx]; linarith
    · -- Interior `uw < 2 * Ng - b`
      have huw_lt_max : uw < ((2 * Ng - b : Nat) : ℝ) := lt_of_le_of_ne huw_le_max hright
      set a := Nat.floor uw
      have ha_le : (a : ℝ) ≤ uw := Nat.floor_le (le_trans huz0 huzw)
      have huw_lt : uw < (a : ℝ) + 1 := Nat.lt_floor_add_one uw
      have hba : b ≤ a := Nat.floor_mono huzw
      have ha_lt_max : a < 2 * Ng - b := by
        have : (a : ℝ) < ((2 * Ng - b : Nat) : ℝ) := lt_of_le_of_lt ha_le huw_lt_max
        exact_mod_cast this
      let d := a - b
      have hd_lt : d < 2 * Ng - 2 * b := by omega
      have hbd : b + d = a := by omega
      by_cases hd0 : d = 0
      · -- Diagonal triangle `a = b`
        have hab : a = b := by omega
        let s : SimplexSpec :=
          { v0a := a, v0b := a, v1a := a + 1, v1b := a, v2a := a + 1, v2b := a + 1,
            fw0a := a, fw0b := a, fw1a := a + 1, fw1b := a,
            fz0a := a + 1, fz0b := a, fz1a := a + 1, fz1b := a + 1,
            xmax_u := 1, isDiag := true }
        have hs_mem : s ∈ gridSimplices Ng := by
          unfold gridSimplices
          rw [List.mem_flatMap]
          refine ⟨b, List.mem_range.mpr hb_lt_Ng, ?_⟩
          rw [List.mem_flatMap]
          refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
          simp [s, hab]
        refine ⟨s, hs_mem, ((a : ℝ) + 1) - uw, uw - uz, uz - (a : ℝ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · linarith
        · linarith
        · rw [hab]; linarith
        · ring
        · simp only [s]; push_cast; rw [hw_eq]; ring
        · simp only [s]; push_cast; rw [hz_eq]; ring
        · simp only [s, ↓reduceIte]; constructor
          · rw [hw_eq, hz_eq]; ring
          · trivial
      · -- Off-diagonal cell `a > b` (`d ≥ 1`)
        have hd_pos : 0 < d := by omega
        set fw := uw - (a : ℝ)
        set fz := uz - (b : ℝ)
        have hfw0 : 0 ≤ fw := by simp only [fw]; linarith
        have hfw1 : fw < 1 := by simp only [fw]; linarith
        have hfz0 : 0 ≤ fz := by simp only [fz]; linarith
        have hfz1 : fz < 1 := by simp only [fz]; linarith
        have hd_cast : ((Int.ofNat (d + 1) : ℤ) : ℝ) = (a : ℝ) - (b : ℝ) + 1 := by
          have : d + b = a := by omega
          have h1 : (d : ℝ) + (b : ℝ) = (a : ℝ) := by exact_mod_cast this
          change (((d + 1 : Nat) : ℤ) : ℝ) = (a : ℝ) - (b : ℝ) + 1
          push_cast; linarith
        by_cases hlow : fw + fz ≤ 1
        · -- Lower triangle `s1`
          let s1 : SimplexSpec :=
            { v0a := a, v0b := b, v1a := a + 1, v1b := b, v2a := a, v2b := b + 1,
              fw0a := a, fw0b := b, fw1a := a + 1, fw1b := b,
              fz0a := a, fz0b := b, fz1a := a, fz1b := b + 1,
              xmax_u := Int.ofNat (d + 1), isDiag := false }
          have hs_mem : s1 ∈ gridSimplices Ng := by
            unfold gridSimplices
            rw [List.mem_flatMap]
            refine ⟨b, List.mem_range.mpr hb_lt_Ng, ?_⟩
            rw [List.mem_flatMap]
            refine ⟨d, List.mem_range.mpr hd_lt, ?_⟩
            have hd_f : (d == 0) = false := beq_false_of_ne hd0
            simp only [hd_f, Bool.false_eq_true, ↓reduceIte, hbd]
            split_ifs <;> simp [s1]
          refine ⟨s1, hs_mem, 1 - fw - fz, fw, fz, by linarith, hfw0, hfz0, by ring, ?_, ?_, ?_⟩
          · simp only [s1]; push_cast; rw [hw_eq]; simp only [fw, fz]; ring
          · simp only [s1]; push_cast; rw [hz_eq]; simp only [fw, fz]; ring
          · simp only [s1, Bool.false_eq_true, ↓reduceIte, hd_cast]
            rw [hw_eq, hz_eq, ← sub_mul]
            exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hh)
        · -- Upper triangle `s2` (strictly inside `a + b + 2 ≤ 2 * Ng`!)
          have hab2 : a + b + 2 ≤ 2 * Ng := by
            have hlt : ((a + b + 1 : Nat) : ℝ) < (2 * Ng : Nat) := by
              push_cast; simp only [fw, fz] at hlow; linarith
            have hlt_nat : a + b + 1 < 2 * Ng := by exact_mod_cast hlt
            omega
          let s2 : SimplexSpec :=
            { v0a := a + 1, v0b := b, v1a := a, v1b := b + 1, v2a := a + 1, v2b := b + 1,
              fw0a := a, fw0b := b + 1, fw1a := a + 1, fw1b := b + 1,
              fz0a := a + 1, fz0b := b, fz1a := a + 1, fz1b := b + 1,
              xmax_u := Int.ofNat (d + 1), isDiag := false }
          have hs_mem : s2 ∈ gridSimplices Ng := by
            unfold gridSimplices
            rw [List.mem_flatMap]
            refine ⟨b, List.mem_range.mpr hb_lt_Ng, ?_⟩
            rw [List.mem_flatMap]
            refine ⟨d, List.mem_range.mpr hd_lt, ?_⟩
            have hd_f : (d == 0) = false := beq_false_of_ne hd0
            simp only [hd_f, Bool.false_eq_true, ↓reduceIte, hbd, hab2]
            simp [s2]
          refine ⟨s2, hs_mem, 1 - fz, 1 - fw, fw + fz - 1, by linarith, by linarith, by linarith, by ring, ?_, ?_, ?_⟩
          · simp only [s2]; push_cast; rw [hw_eq]; simp only [fw, fz]; ring
          · simp only [s2]; push_cast; rw [hz_eq]; simp only [fw, fz]; ring
          · simp only [s2, Bool.false_eq_true, ↓reduceIte, hd_cast]
            rw [hw_eq, hz_eq, ← sub_mul]
            exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hh)

/-! ### Part 2: Internal Barycentric Coupling Bound (Pure Standard Axioms) -/

/-- Derives the squared pointwise P1 coupling bound `w_pt(w, z)^2 ≤ W2(s)` INTERNALLY from
    nonnegative vertex gaps `(g0, g1, g2)` and barycentric coordinates `(l0, l1, l2)` using
    `diagonal_simplex_coupling_bound` on diagonal simplices and convexity on off-diagonal simplices! -/
theorem p1_barycentric_coupling_sq_le
    {S Nh Dh xmax_u g0 g1 g2 : ℤ} {isDiag : Bool} {w z l0 l1 l2 : ℝ}
    (hS : (0 : ℝ) < S) (hNh : (0 : ℝ) < Nh) (hDh : (0 : ℝ) < Dh)
    (hg0 : (0 : ℤ) ≤ g0) (hg1 : (0 : ℤ) ≤ g1) (hg2 : (0 : ℤ) ≤ g2)
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hsum : l0 + l1 + l2 = 1)
    (hzw : z ≤ w)
    (hgeom : if isDiag = true then w - z = l1 * ((Nh : ℝ) / Dh) ∧ xmax_u = 1
             else w - z ≤ (xmax_u : ℝ) * ((Nh : ℝ) / Dh)) :
    let Dmax : ℤ :=
      if isDiag then max (77 * g0 + 200 * g1) (77 * g2 + 200 * g1)
      else 200 * max g0 (max g1 g2)
    let gap : ℝ := (l0 * (g0 : ℝ) + l1 * (g1 : ℝ) + l2 * (g2 : ℝ)) / (S : ℝ)
    let w_pt : ℝ := Real.sqrt ((w - z) / 4) * gap
    w_pt ^ 2 ≤ ((xmax_u : ℝ) * Nh * (Dmax : ℝ) ^ 2) / (160000 * (S : ℝ) ^ 2 * Dh) := by
  dsimp only
  have hh : (0 : ℝ) < (Nh : ℝ) / (Dh : ℝ) := div_pos hNh hDh
  have hg0r : (0 : ℝ) ≤ g0 := Int.cast_nonneg.mpr hg0
  have hg1r : (0 : ℝ) ≤ g1 := Int.cast_nonneg.mpr hg1
  have hg2r : (0 : ℝ) ≤ g2 := Int.cast_nonneg.mpr hg2
  have hgap_nn : 0 ≤ (l0 * (g0 : ℝ) + l1 * (g1 : ℝ) + l2 * (g2 : ℝ)) / (S : ℝ) := by positivity
  cases isDiag with
  | true =>
    simp only [↓reduceIte] at hgeom ⊢
    rcases hgeom with ⟨hwz_eq, hxmax_eq⟩
    subst hxmax_eq
    have hl1_le : l1 ≤ 1 := by linarith
    set D0 := (g0 : ℝ) / (S : ℝ)
    set D1 := (g1 : ℝ) / (S : ℝ)
    set D2 := (g2 : ℝ) / (S : ℝ)
    set Dm := max D0 D2
    have hD0 : 0 ≤ D0 := by positivity
    have hD1 : 0 ≤ D1 := by positivity
    have hDm : 0 ≤ Dm := le_trans hD0 (le_max_left D0 D2)
    have hgap_le : (l0 * (g0 : ℝ) + l1 * (g1 : ℝ) + l2 * (g2 : ℝ)) / (S : ℝ) ≤
        (1 - l1) * Dm + l1 * D1 := by
      have hrewrite : (l0 * (g0 : ℝ) + l1 * (g1 : ℝ) + l2 * (g2 : ℝ)) / (S : ℝ) =
          l0 * D0 + l1 * D1 + l2 * D2 := by simp only [D0, D1, D2]; ring
      rw [hrewrite]
      have h0 : l0 * D0 ≤ l0 * Dm := mul_le_mul_of_nonneg_left (le_max_left D0 D2) hl0
      have h2 : l2 * D2 ≤ l2 * Dm := mul_le_mul_of_nonneg_left (le_max_right D0 D2) hl2
      have h1m : l0 + l2 = 1 - l1 := by linarith
      nlinarith
    have hdiag_bd := diagonal_simplex_coupling_bound hl1 hl1_le hDm hD1
    have hmul_bd : Real.sqrt l1 * ((l0 * (g0 : ℝ) + l1 * (g1 : ℝ) + l2 * (g2 : ℝ)) / (S : ℝ)) ≤
        (77 / 200 : ℝ) * Dm + D1 :=
      le_trans (mul_le_mul_of_nonneg_left hgap_le (Real.sqrt_nonneg l1)) hdiag_bd
    have hDmax_eq : (77 / 200 : ℝ) * Dm + D1 =
        ((max (77 * g0 + 200 * g1) (77 * g2 + 200 * g1) : ℤ) : ℝ) / (200 * (S : ℝ)) := by
      rw [Int.cast_max]; push_cast
      rcases le_total (g0 : ℝ) (g2 : ℝ) with hle | hle
      · have hDle : D0 ≤ D2 := div_le_div_of_nonneg_right hle (le_of_lt hS)
        have hMle : (77 : ℝ) * g0 + 200 * g1 ≤ 77 * g2 + 200 * g1 := by linarith
        simp only [Dm, max_eq_right hDle, max_eq_right hMle, D1, D2]
        field_simp [ne_of_gt hS]; ring
      · have hDle : D2 ≤ D0 := div_le_div_of_nonneg_right hle (le_of_lt hS)
        have hMle : (77 : ℝ) * g2 + 200 * g1 ≤ 77 * g0 + 200 * g1 := by linarith
        simp only [Dm, max_eq_left hDle, max_eq_left hMle, D0, D1]
        field_simp [ne_of_gt hS]; ring
    have hsqrt_split : Real.sqrt ((w - z) / 4) = Real.sqrt (((Nh : ℝ) / Dh) / 4) * Real.sqrt l1 := by
      rw [hwz_eq, show l1 * ((Nh : ℝ) / Dh) / 4 = (((Nh : ℝ) / Dh) / 4) * l1 by ring,
        Real.sqrt_mul (by positivity)]
    have hwpt_le : Real.sqrt ((w - z) / 4) * ((l0 * (g0 : ℝ) + l1 * (g1 : ℝ) + l2 * (g2 : ℝ)) / (S : ℝ)) ≤
        Real.sqrt (((Nh : ℝ) / Dh) / 4) *
          (((max (77 * g0 + 200 * g1) (77 * g2 + 200 * g1) : ℤ) : ℝ) / (200 * (S : ℝ))) := by
      rw [hsqrt_split, mul_assoc, ← hDmax_eq]
      exact mul_le_mul_of_nonneg_left hmul_bd (Real.sqrt_nonneg _)
    have hwpt_nn : 0 ≤ Real.sqrt ((w - z) / 4) * ((l0 * (g0 : ℝ) + l1 * (g1 : ℝ) + l2 * (g2 : ℝ)) / (S : ℝ)) :=
      mul_nonneg (Real.sqrt_nonneg _) hgap_nn
    have hsq := pow_le_pow_left₀ hwpt_nn hwpt_le 2
    have hrhs : (Real.sqrt (((Nh : ℝ) / Dh) / 4) *
          (((max (77 * g0 + 200 * g1) (77 * g2 + 200 * g1) : ℤ) : ℝ) / (200 * (S : ℝ)))) ^ 2 =
        (((Nh : ℝ) / Dh) / 4) *
          (((max (77 * g0 + 200 * g1) (77 * g2 + 200 * g1) : ℤ) : ℝ) / (200 * (S : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hrhs] at hsq
    calc (Real.sqrt ((w - z) / 4) * ((l0 * (g0 : ℝ) + l1 * (g1 : ℝ) + l2 * (g2 : ℝ)) / (S : ℝ))) ^ 2
        ≤ (((Nh : ℝ) / Dh) / 4) *
            (((max (77 * g0 + 200 * g1) (77 * g2 + 200 * g1) : ℤ) : ℝ) / (200 * (S : ℝ))) ^ 2 := hsq
      _ = ((1 : ℤ) * (Nh : ℝ) * ((max (77 * g0 + 200 * g1) (77 * g2 + 200 * g1) : ℤ) : ℝ) ^ 2) /
            (160000 * (S : ℝ) ^ 2 * Dh) := by
          push_cast; field_simp [ne_of_gt hS, ne_of_gt hDh]; left; ring
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hgeom ⊢
    set M := max (g0 : ℝ) (max (g1 : ℝ) (g2 : ℝ))
    have hM_nn : 0 ≤ M := le_trans hg0r (le_max_left _ _)
    have hgap_le : (l0 * (g0 : ℝ) + l1 * (g1 : ℝ) + l2 * (g2 : ℝ)) / (S : ℝ) ≤ M / (S : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hS)
      have h0 : l0 * (g0 : ℝ) ≤ l0 * M := mul_le_mul_of_nonneg_left (le_max_left _ _) hl0
      have h1 : l1 * (g1 : ℝ) ≤ l1 * M :=
        mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_right _ _)) hl1
      have h2 : l2 * (g2 : ℝ) ≤ l2 * M :=
        mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_right _ _)) hl2
      nlinarith
    have hgap_sq : ((l0 * (g0 : ℝ) + l1 * (g1 : ℝ) + l2 * (g2 : ℝ)) / (S : ℝ)) ^ 2 ≤ (M / (S : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hgap_nn hgap_le 2
    have hwz_nn : 0 ≤ (w - z) / 4 := by linarith
    have hwz_le : (w - z) / 4 ≤ (xmax_u : ℝ) * ((Nh : ℝ) / Dh) / 4 := by linarith
    have hM_eq : ((200 * max g0 (max g1 g2) : ℤ) : ℝ) = 200 * M := by
      rw [Int.cast_mul, Int.cast_max, Int.cast_max]; push_cast; rfl
    rw [mul_pow, Real.sq_sqrt hwz_nn, hM_eq]
    calc ((w - z) / 4) * ((l0 * (g0 : ℝ) + l1 * (g1 : ℝ) + l2 * (g2 : ℝ)) / (S : ℝ)) ^ 2
        ≤ ((xmax_u : ℝ) * ((Nh : ℝ) / Dh) / 4) * (M / (S : ℝ)) ^ 2 :=
          mul_le_mul hwz_le hgap_sq (sq_nonneg _) (le_trans hwz_nn hwz_le)
      _ = ((xmax_u : ℝ) * Nh * (200 * M) ^ 2) / (160000 * (S : ℝ) ^ 2 * Dh) := by
          field_simp [ne_of_gt hS, ne_of_gt hDh]; ring

/-! ### Part 3: Live Continuous-Domain Pointwise Real-PSD Certificate Theorems (`Ng = 80`) -/

def checkFixedSimplexGaps (F G : Array Int) (Ng : Nat) (s : SimplexSpec) : Bool :=
  decide (F[nodeIdx Ng s.v0a s.v0b]! ≤ G[nodeIdx Ng s.v0a s.v0b]! ∧
          F[nodeIdx Ng s.v1a s.v1b]! ≤ G[nodeIdx Ng s.v1a s.v1b]! ∧
          F[nodeIdx Ng s.v2a s.v2b]! ≤ G[nodeIdx Ng s.v2a s.v2b]!)

def checkLVSimplexGaps (F G : Array Int) (Ng : Nat) (s : SimplexSpec) : Bool :=
  decide (G[nodeIdx Ng s.v0a s.v0b]! ≤ F[nodeIdx Ng s.v0a s.v0b]! ∧
          G[nodeIdx Ng s.v1a s.v1b]! ≤ F[nodeIdx Ng s.v1a s.v1b]! ∧
          G[nodeIdx Ng s.v2a s.v2b]! ≤ F[nodeIdx Ng s.v2a s.v2b]!)

theorem fixed_time_1805_all_simplex_gaps_nonneg :
    (gridSimplices 80).all (checkFixedSimplexGaps fixedF_arr fixedG_arr 80) = true := by
  rw [List.all_eq_true]
  intro s hs
  unfold checkFixedSimplexGaps
  simp only [decide_eq_true_eq]
  rcases mem_gridSimplices_80_cases hs with ⟨b, hb, rfl | ⟨d, hd1, hd_lt, rfl⟩ | ⟨d, hd1, hd_lt, rfl⟩⟩
  · dsimp only
    have h0 := fixed_node_bounds b 0 (by omega) (by omega)
    have h1 := fixed_node_bounds b 1 (by omega) (by omega)
    have h2 := fixed_node_bounds (b + 1) 0 (by omega) (by omega)
    simp only [Nat.add_zero] at h0 h2
    exact ⟨by omega, by omega, by omega⟩
  · dsimp only
    have h0 := fixed_node_bounds b d (by omega) (by omega)
    have h1 := fixed_node_bounds b (d + 1) (by omega) (by omega)
    have h2 := fixed_node_bounds (b + 1) (d - 1) (by omega) (by omega)
    have heq1 : b + d + 1 = b + (d + 1) := by omega
    have heq2 : b + d = (b + 1) + (d - 1) := by omega
    exact ⟨by omega, by rw [heq1]; omega, by rw [heq2]; omega⟩
  · dsimp only
    have h0 := fixed_node_bounds b (d + 1) (by omega) (by omega)
    have h1 := fixed_node_bounds (b + 1) (d - 1) (by omega) (by omega)
    have h2 := fixed_node_bounds (b + 1) d (by omega) (by omega)
    have heq0 : b + d + 1 = b + (d + 1) := by omega
    have heq1 : b + d = (b + 1) + (d - 1) := by omega
    have heq2 : b + (d + 1) = (b + 1) + d := by omega
    exact ⟨by rw [heq0]; omega, by rw [heq1]; omega, by rw [heq0, heq2]; omega⟩

theorem las_vegas_1505_all_simplex_gaps_nonneg :
    (gridSimplices 80).all (checkLVSimplexGaps lvF_arr lvG_arr 80) = true := by
  rw [List.all_eq_true]
  intro s hs
  unfold checkLVSimplexGaps
  simp only [decide_eq_true_eq]
  rcases mem_gridSimplices_80_cases hs with ⟨b, hb, rfl | ⟨d, hd1, hd_lt, rfl⟩ | ⟨d, hd1, hd_lt, rfl⟩⟩
  · dsimp only
    have h0 := lv_node_bounds b 0 (by omega) (by omega)
    have h1 := lv_node_bounds b 1 (by omega) (by omega)
    have h2 := lv_node_bounds (b + 1) 0 (by omega) (by omega)
    simp only [Nat.add_zero] at h0 h2
    exact ⟨h0.2.1, h1.2.1, h2.2.1⟩
  · dsimp only
    have h0 := lv_node_bounds b d (by omega) (by omega)
    have h1 := lv_node_bounds b (d + 1) (by omega) (by omega)
    have h2 := lv_node_bounds (b + 1) (d - 1) (by omega) (by omega)
    have heq1 : b + d + 1 = b + (d + 1) := by omega
    have heq2 : b + d = (b + 1) + (d - 1) := by omega
    exact ⟨h0.2.1, by rw [heq1]; exact h1.2.1, by rw [heq2]; exact h2.2.1⟩
  · dsimp only
    have h0 := lv_node_bounds b (d + 1) (by omega) (by omega)
    have h1 := lv_node_bounds (b + 1) (d - 1) (by omega) (by omega)
    have h2 := lv_node_bounds (b + 1) d (by omega) (by omega)
    have heq0 : b + d + 1 = b + (d + 1) := by omega
    have heq1 : b + d = (b + 1) + (d - 1) := by omega
    have heq2 : b + d + 1 = (b + 1) + d := by omega
    exact ⟨by rw [heq0]; exact h0.2.1, by rw [heq1]; exact h1.2.1, by rw [heq2]; exact h2.2.1⟩

/-- **COMPLETE CONTINUOUS-DOMAIN POINTWISE P1 CERTIFICATE (FIXED-TIME, `T = 361/200 → 1.8000 M^{1/3}`):**
    For EVERY real point `(w, z) ∈ ℝ²` in the closed characteristic triangle `0 ≤ z ≤ w, w + z ≤ 361/100`,
    there exists a simplex `s ∈ gridSimplices 80` containing `(w, z)` with valid barycentric coordinates
    `(l0, l1, l2)` such that the ACTUAL interpolated P1 matrix `M_3(s, w_pt(w, z))` — with coupling
    `w_pt(w, z) = √((w - z) / 4) * (G_P1(w, z) - F_P1(w, z))` derived INTERNALLY — satisfies
    `M_3 ⪰ (1 / 10000) I_3` over ALL of `ℝ³`, AND `-G_w ≥ 1/10000, -G_z ≥ 1/10000`! -/
theorem fixed_time_1805_continuous_domain_psd :
    ∀ w z : ℝ, 0 ≤ z → z ≤ w → w + z ≤ 2 * (361 / 200 : ℝ) →
      ∃ s ∈ gridSimplices 80, ∃ l0 l1 l2 : ℝ,
        let h : ℝ := (361 : ℝ) / 16000
        let δ : ℝ := (1 : ℝ) / 10000
        let a0 : ℝ := ((fixedF_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / ((10000000 : ℝ) * h)
        let a1 : ℝ := ((fixedF_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / ((10000000 : ℝ) * h)
        let gw_r : ℝ := ((fixedG_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / ((10000000 : ℝ) * h)
        let gz_r : ℝ := ((fixedG_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / ((10000000 : ℝ) * h)
        let a2 : ℝ := gw_r + gz_r
        let gap : ℝ :=
          (l0 * ((fixedG_arr[nodeIdx 80 s.v0a s.v0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.v0a s.v0b]! : ℝ)) +
           l1 * ((fixedG_arr[nodeIdx 80 s.v1a s.v1b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.v1a s.v1b]! : ℝ)) +
           l2 * ((fixedG_arr[nodeIdx 80 s.v2a s.v2b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.v2a s.v2b]! : ℝ))) / (10000000 : ℝ)
        let w_pt : ℝ := Real.sqrt ((w - z) / 4) * gap
        0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ l0 + l1 + l2 = 1 ∧
        w = (l0 * (s.v0a : ℝ) + l1 * (s.v1a : ℝ) + l2 * (s.v2a : ℝ)) * h ∧
        z = (l0 * (s.v0b : ℝ) + l1 * (s.v1b : ℝ) + l2 * (s.v2b : ℝ)) * h ∧
        δ ≤ gw_r ∧ δ ≤ gz_r ∧
        ∀ x0 x1 x2 : ℝ,
          δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) ≤
            a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 - 2 * w_pt * x0 * x2 + 2 * w_pt * x1 * x2 := by
  intro w z hz0 hzw hsum
  have hsum' : w + z ≤ 2 * (80 : Nat) * ((361 : ℝ) / 16000) := by push_cast; linarith
  rcases locate_point_in_gridSimplices (Ng := 80) (by omega) (h := (361 : ℝ) / 16000) (by norm_num)
    hz0 hzw hsum' with ⟨s, hs, l0, l1, l2, hl0, hl1, hl2, hl_sum, hw_eq, hz_eq, hgeom⟩
  have hpsd := fixed_time_1805_every_simplex_real_psd s hs
  have hgaps := List.all_eq_true.mp fixed_time_1805_all_simplex_gaps_nonneg s hs
  unfold checkFixedSimplexGaps at hgaps
  simp only [decide_eq_true_eq] at hgaps
  rcases hgaps with ⟨hg0, hg1, hg2⟩
  have hcp := p1_barycentric_coupling_sq_le
    (S := 10000000) (Nh := 361) (Dh := 16000) (xmax_u := s.xmax_u)
    (g0 := fixedG_arr[nodeIdx 80 s.v0a s.v0b]! - fixedF_arr[nodeIdx 80 s.v0a s.v0b]!)
    (g1 := fixedG_arr[nodeIdx 80 s.v1a s.v1b]! - fixedF_arr[nodeIdx 80 s.v1a s.v1b]!)
    (g2 := fixedG_arr[nodeIdx 80 s.v2a s.v2b]! - fixedF_arr[nodeIdx 80 s.v2a s.v2b]!)
    (isDiag := s.isDiag) (w := w) (z := z) (l0 := l0) (l1 := l1) (l2 := l2)
    (by norm_num) (by norm_num) (by norm_num)
    (sub_nonneg.mpr hg0) (sub_nonneg.mpr hg1) (sub_nonneg.mpr hg2)
    hl0 hl1 hl2 hl_sum hzw (by simpa using hgeom)
  refine ⟨s, hs, l0, l1, l2, hl0, hl1, hl2, hl_sum, hw_eq, hz_eq, hpsd.1, hpsd.2.1, ?_⟩
  apply hpsd.2.2
  simpa [fixedDmax] using hcp

/-- **COMPLETE CONTINUOUS-DOMAIN POINTWISE P1 CERTIFICATE (ADAPTIVE LAS VEGAS, `T_max = 16/5 → 1.5000 M^{1/3}`):**
    For EVERY real point `(w, z) ∈ ℝ²` in the closed characteristic triangle `0 ≤ z ≤ w, w + z ≤ 32/5`,
    there exists a simplex `s ∈ gridSimplices 80` containing `(w, z)` with valid barycentric coordinates
    `(l0, l1, l2)` such that the ACTUAL interpolated Las Vegas P1 matrix `M_3(s, w_pt(w, z))` — with
    coupling `w_pt(w, z) = √((w - z) / 4) * (F_P1(w, z) - G_P1(w, z))` derived INTERNALLY — satisfies
    `M_3 ⪰ (1 / 10000) I_3` over ALL of `ℝ³`, AND `1/2 + G_w ≥ 1/10000, 1/2 + G_z ≥ 1/10000`! -/
theorem las_vegas_1505_continuous_domain_psd :
    ∀ w z : ℝ, 0 ≤ z → z ≤ w → w + z ≤ 2 * (16 / 5 : ℝ) →
      ∃ s ∈ gridSimplices 80, ∃ l0 l1 l2 : ℝ,
        let h : ℝ := (1 : ℝ) / 25
        let δ : ℝ := (1 : ℝ) / 10000
        let a0 : ℝ := 1 / 2 + ((lvF_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) - (lvF_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ)) / ((10000000 : ℝ) * h)
        let a1 : ℝ := 1 / 2 + ((lvF_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) - (lvF_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ)) / ((10000000 : ℝ) * h)
        let gw_r : ℝ := 1 / 2 + ((lvG_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ) - (lvG_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ)) / ((10000000 : ℝ) * h)
        let gz_r : ℝ := 1 / 2 + ((lvG_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ) - (lvG_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ)) / ((10000000 : ℝ) * h)
        let a2 : ℝ := gw_r + gz_r
        let gap : ℝ :=
          (l0 * ((lvF_arr[nodeIdx 80 s.v0a s.v0b]! : ℝ) - (lvG_arr[nodeIdx 80 s.v0a s.v0b]! : ℝ)) +
           l1 * ((lvF_arr[nodeIdx 80 s.v1a s.v1b]! : ℝ) - (lvG_arr[nodeIdx 80 s.v1a s.v1b]! : ℝ)) +
           l2 * ((lvF_arr[nodeIdx 80 s.v2a s.v2b]! : ℝ) - (lvG_arr[nodeIdx 80 s.v2a s.v2b]! : ℝ))) / (10000000 : ℝ)
        let w_pt : ℝ := Real.sqrt ((w - z) / 4) * gap
        0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ l0 + l1 + l2 = 1 ∧
        w = (l0 * (s.v0a : ℝ) + l1 * (s.v1a : ℝ) + l2 * (s.v2a : ℝ)) * h ∧
        z = (l0 * (s.v0b : ℝ) + l1 * (s.v1b : ℝ) + l2 * (s.v2b : ℝ)) * h ∧
        δ ≤ gw_r ∧ δ ≤ gz_r ∧
        ∀ x0 x1 x2 : ℝ,
          δ * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) ≤
            a0 * x0 ^ 2 + a1 * x1 ^ 2 + a2 * x2 ^ 2 - 2 * w_pt * x0 * x2 + 2 * w_pt * x1 * x2 := by
  intro w z hz0 hzw hsum
  have hsum' : w + z ≤ 2 * (80 : Nat) * ((1 : ℝ) / 25) := by push_cast; linarith
  rcases locate_point_in_gridSimplices (Ng := 80) (by omega) (h := (1 : ℝ) / 25) (by norm_num)
    hz0 hzw hsum' with ⟨s, hs, l0, l1, l2, hl0, hl1, hl2, hl_sum, hw_eq, hz_eq, hgeom⟩
  have hpsd := las_vegas_1505_every_simplex_real_psd s hs
  have hgaps := List.all_eq_true.mp las_vegas_1505_all_simplex_gaps_nonneg s hs
  unfold checkLVSimplexGaps at hgaps
  simp only [decide_eq_true_eq] at hgaps
  rcases hgaps with ⟨hg0, hg1, hg2⟩
  have hcp := p1_barycentric_coupling_sq_le
    (S := 10000000) (Nh := 1) (Dh := 25) (xmax_u := s.xmax_u)
    (g0 := lvF_arr[nodeIdx 80 s.v0a s.v0b]! - lvG_arr[nodeIdx 80 s.v0a s.v0b]!)
    (g1 := lvF_arr[nodeIdx 80 s.v1a s.v1b]! - lvG_arr[nodeIdx 80 s.v1a s.v1b]!)
    (g2 := lvF_arr[nodeIdx 80 s.v2a s.v2b]! - lvG_arr[nodeIdx 80 s.v2a s.v2b]!)
    (isDiag := s.isDiag) (w := w) (z := z) (l0 := l0) (l1 := l1) (l2 := l2)
    (by norm_num) (by norm_num) (by norm_num)
    (sub_nonneg.mpr hg0) (sub_nonneg.mpr hg1) (sub_nonneg.mpr hg2)
    hl0 hl1 hl2 hl_sum hzw (by simpa using hgeom)
  refine ⟨s, hs, l0, l1, l2, hl0, hl1, hl2, hl_sum, hw_eq, hz_eq, hpsd.1, hpsd.2.1, ?_⟩
  apply hpsd.2.2
  simpa [lvDmax] using hcp

/-! ### Part 4: Out-of-Bounds Elimination, Single-Valued Global P1 Interpolant, Shared-Edge Continuity & Exact Affine Gradients (Pure Standard Axioms) -/

/-- Pure standard-axiom arithmetic proof that EVERY valid characteristic-triangle grid node `(a, b)`
    (`b ≤ a` and `a + b ≤ 2 * Ng`) maps to a strictly in-bounds flat index `< (Ng + 1) ^ 2`! -/
theorem nodeIdx_lt_sq {Ng a b : Nat} (hba : b ≤ a) (hsum : a + b ≤ 2 * Ng) :
    nodeIdx Ng a b < (Ng + 1) * (Ng + 1) := by
  unfold nodeIdx
  have hb2 : b ≤ 2 * Ng := by omega
  zify [hba, hb2]
  nlinarith

/-- Explicit structural classification of every simplex `s ∈ gridSimplices Ng` into the 3 exact geometric types
    (diagonal triangle `a = b`, off-diagonal lower triangle `s1`, off-diagonal upper triangle `s2`). -/
theorem gridSimplices_cases {Ng : Nat} {s : SimplexSpec} (hs : s ∈ gridSimplices Ng) :
    (∃ a : Nat, a < Ng ∧
      s = { v0a := a, v0b := a, v1a := a + 1, v1b := a, v2a := a + 1, v2b := a + 1,
            fw0a := a, fw0b := a, fw1a := a + 1, fw1b := a,
            fz0a := a + 1, fz0b := a, fz1a := a + 1, fz1b := a + 1,
            xmax_u := 1, isDiag := true }) ∨
    (∃ a b : Nat, b < a ∧ a + b < 2 * Ng ∧
      s = { v0a := a, v0b := b, v1a := a + 1, v1b := b, v2a := a, v2b := b + 1,
            fw0a := a, fw0b := b, fw1a := a + 1, fw1b := b,
            fz0a := a, fz0b := b, fz1a := a, fz1b := b + 1,
            xmax_u := Int.ofNat (a - b + 1), isDiag := false }) ∨
    (∃ a b : Nat, b < a ∧ a + b + 2 ≤ 2 * Ng ∧
      s = { v0a := a + 1, v0b := b, v1a := a, v1b := b + 1, v2a := a + 1, v2b := b + 1,
            fw0a := a, fw0b := b + 1, fw1a := a + 1, fw1b := b + 1,
            fz0a := a + 1, fz0b := b, fz1a := a + 1, fz1b := b + 1,
            xmax_u := Int.ofNat (a - b + 1), isDiag := false }) := by
  unfold gridSimplices at hs
  rw [List.mem_flatMap] at hs
  rcases hs with ⟨b, hb_mem, hs⟩
  rw [List.mem_range] at hb_mem
  rw [List.mem_flatMap] at hs
  rcases hs with ⟨d, hd_mem, hs⟩
  rw [List.mem_range] at hd_mem
  by_cases hd0 : d = 0
  · subst hd0
    simp only [beq_self_eq_true, ↓reduceIte, Nat.add_zero, List.mem_singleton] at hs
    exact Or.inl ⟨b, hb_mem, hs⟩
  · have hbf : (d == 0) = false := beq_false_of_ne hd0
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hs
    set a := b + d
    have hba : b < a := by omega
    have hab : a + b < 2 * Ng := by omega
    have hsub : a - b = d := by omega
    split_ifs at hs with hup
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact Or.inr (Or.inl ⟨a, b, hba, hab, by simp [hsub]⟩)
      · exact Or.inr (Or.inr ⟨a, b, hba, hup, by simp [hsub]⟩)
    · simp only [List.mem_singleton] at hs
      exact Or.inr (Or.inl ⟨a, b, hba, hab, by simp [hs, hsub]⟩)

/-- **OUT-OF-BOUNDS ELIMINATION THEOREM (Pure Standard Axioms):**
    For EVERY `Ng : Nat` and EVERY simplex `s ∈ gridSimplices Ng`, ALL 7 flat array indices
    (`v0, v1, v2, fw0, fw1, fz0, fz1`) are STRICTLY `< (Ng + 1) * (Ng + 1)`!
    Combined with `fixedF_arr_size = fixedG_arr_size = lvF_arr_size = lvG_arr_size = 6561`,
    this guarantees ZERO out-of-bounds `Array.get!` accesses across all 12,800 simplices! -/
theorem gridSimplices_in_bounds {Ng : Nat} {s : SimplexSpec} (hs : s ∈ gridSimplices Ng) :
    nodeIdx Ng s.v0a s.v0b < (Ng + 1) * (Ng + 1) ∧
    nodeIdx Ng s.v1a s.v1b < (Ng + 1) * (Ng + 1) ∧
    nodeIdx Ng s.v2a s.v2b < (Ng + 1) * (Ng + 1) ∧
    nodeIdx Ng s.fw0a s.fw0b < (Ng + 1) * (Ng + 1) ∧
    nodeIdx Ng s.fw1a s.fw1b < (Ng + 1) * (Ng + 1) ∧
    nodeIdx Ng s.fz0a s.fz0b < (Ng + 1) * (Ng + 1) ∧
    nodeIdx Ng s.fz1a s.fz1b < (Ng + 1) * (Ng + 1) := by
  rcases gridSimplices_cases hs with ⟨a, ha, rfl⟩ | ⟨a, b, hba, hab, rfl⟩ | ⟨a, b, hba, hup, rfl⟩
  · simp only
    exact ⟨nodeIdx_lt_sq (by omega) (by omega), nodeIdx_lt_sq (by omega) (by omega),
           nodeIdx_lt_sq (by omega) (by omega), nodeIdx_lt_sq (by omega) (by omega),
           nodeIdx_lt_sq (by omega) (by omega), nodeIdx_lt_sq (by omega) (by omega),
           nodeIdx_lt_sq (by omega) (by omega)⟩
  · simp only
    exact ⟨nodeIdx_lt_sq (by omega) (by omega), nodeIdx_lt_sq (by omega) (by omega),
           nodeIdx_lt_sq (by omega) (by omega), nodeIdx_lt_sq (by omega) (by omega),
           nodeIdx_lt_sq (by omega) (by omega), nodeIdx_lt_sq (by omega) (by omega),
           nodeIdx_lt_sq (by omega) (by omega)⟩
  · simp only
    exact ⟨nodeIdx_lt_sq (by omega) (by omega), nodeIdx_lt_sq (by omega) (by omega),
           nodeIdx_lt_sq (by omega) (by omega), nodeIdx_lt_sq (by omega) (by omega),
           nodeIdx_lt_sq (by omega) (by omega), nodeIdx_lt_sq (by omega) (by omega),
           nodeIdx_lt_sq (by omega) (by omega)⟩

/-- Exact array-size verification extracted directly from `fixed_time_1805_boundaries_verified`
    and `las_vegas_1505_boundaries_verified` in pure standard axioms. -/
theorem witness_array_sizes :
    fixedF_arr.size = (80 + 1) * (80 + 1) ∧
    fixedG_arr.size = (80 + 1) * (80 + 1) ∧
    lvF_arr.size = (80 + 1) * (80 + 1) ∧
    lvG_arr.size = (80 + 1) * (80 + 1) := by
  have hf := fixed_time_1805_boundaries_verified
  have hl := las_vegas_1505_boundaries_verified
  unfold checkFixedBoundaries at hf
  unfold checkLVBoundaries at hl
  simp only [Bool.and_eq_true, beq_iff_eq] at hf hl
  exact ⟨hf.1.1.1, hf.1.1.2, hl.1.1.1, hl.1.1.2⟩

/-- Local barycentric P1 evaluation on simplex `s` with barycentric coordinates `(l0, l1, l2)`. -/
noncomputable def evalOnSimplex (F : Array Int) (Ng : Nat) (SCALE : ℝ) (s : SimplexSpec)
    (l0 l1 l2 : ℝ) : ℝ :=
  (l0 * (F[nodeIdx Ng s.v0a s.v0b]! : ℝ) +
   l1 * (F[nodeIdx Ng s.v1a s.v1b]! : ℝ) +
   l2 * (F[nodeIdx Ng s.v2a s.v2b]! : ℝ)) / SCALE

/-- Canonical global single-valued P1 interpolant evaluated purely from scaled coordinates `(uw, uz) = (w/h, z/h)`. -/
noncomputable def p1CellEval (F : Array Int) (Ng : Nat) (SCALE : ℝ) (uw uz : ℝ) : ℝ :=
  let a := Nat.floor uw
  let b := Nat.floor uz
  let fw := uw - (a : ℝ)
  let fz := uz - (b : ℝ)
  if fw = 0 ∧ fz = 0 then (F[nodeIdx Ng a b]! : ℝ) / SCALE
  else if fw = 0 then
    ((1 - fz) * (F[nodeIdx Ng a b]! : ℝ) + fz * (F[nodeIdx Ng a (b + 1)]! : ℝ)) / SCALE
  else if fz = 0 then
    ((1 - fw) * (F[nodeIdx Ng a b]! : ℝ) + fw * (F[nodeIdx Ng (a + 1) b]! : ℝ)) / SCALE
  else if a = b then
    ((1 - fw) * (F[nodeIdx Ng a a]! : ℝ) + (fw - fz) * (F[nodeIdx Ng (a + 1) a]! : ℝ) +
      fz * (F[nodeIdx Ng (a + 1) (a + 1)]! : ℝ)) / SCALE
  else if fw + fz ≤ 1 then
    ((1 - fw - fz) * (F[nodeIdx Ng a b]! : ℝ) + fw * (F[nodeIdx Ng (a + 1) b]! : ℝ) +
      fz * (F[nodeIdx Ng a (b + 1)]! : ℝ)) / SCALE
  else
    ((1 - fz) * (F[nodeIdx Ng (a + 1) b]! : ℝ) + (1 - fw) * (F[nodeIdx Ng a (b + 1)]! : ℝ) +
      (fw + fz - 1) * (F[nodeIdx Ng (a + 1) (b + 1)]! : ℝ)) / SCALE

/-- **EXACT AFFINE GRADIENT IDENTIFICATION (Pure Standard Axioms):**
    On EVERY simplex `s ∈ gridSimplices Ng` and for EVERY two points `(w1, z1)` and `(w2, z2)`
    represented on `s` by `(l0, l1, l2)` and `(l0', l1', l2')`, the difference of `evalOnSimplex`
    is given IDENTICALLY by the finite-difference slopes `(F[fw1] - F[fw0]) / (SCALE * h)` and
    `(F[fz1] - F[fz0]) / (SCALE * h)` checked in `checkFixedSimplex` and `checkLVSimplex`!
    Proves that the verified discrete slopes ARE the exact partial derivatives `∂_w, ∂_z` of
    the global P1 interpolant on every triangle! -/
theorem simplex_affine_gradient {Ng : Nat} (F : Array Int) {SCALE h : ℝ}
    (hS : SCALE ≠ 0) (hh : h ≠ 0)
    {s : SimplexSpec} (hs : s ∈ gridSimplices Ng)
    {w1 z1 w2 z2 l0 l1 l2 l0' l1' l2' : ℝ}
    (hsum1 : l0 + l1 + l2 = 1) (hsum2 : l0' + l1' + l2' = 1)
    (hw1 : w1 = (l0 * (s.v0a : ℝ) + l1 * (s.v1a : ℝ) + l2 * (s.v2a : ℝ)) * h)
    (hz1 : z1 = (l0 * (s.v0b : ℝ) + l1 * (s.v1b : ℝ) + l2 * (s.v2b : ℝ)) * h)
    (hw2 : w2 = (l0' * (s.v0a : ℝ) + l1' * (s.v1a : ℝ) + l2' * (s.v2a : ℝ)) * h)
    (hz2 : z2 = (l0' * (s.v0b : ℝ) + l1' * (s.v1b : ℝ) + l2' * (s.v2b : ℝ)) * h) :
    evalOnSimplex F Ng SCALE s l0' l1' l2' - evalOnSimplex F Ng SCALE s l0 l1 l2 =
      (((F[nodeIdx Ng s.fw1a s.fw1b]! : ℝ) - (F[nodeIdx Ng s.fw0a s.fw0b]! : ℝ)) / (SCALE * h)) * (w2 - w1) +
      (((F[nodeIdx Ng s.fz1a s.fz1b]! : ℝ) - (F[nodeIdx Ng s.fz0a s.fz0b]! : ℝ)) / (SCALE * h)) * (z2 - z1) := by
  unfold evalOnSimplex
  rcases gridSimplices_cases hs with ⟨a, _, rfl⟩ | ⟨a, b, _, _, rfl⟩ | ⟨a, b, _, _, rfl⟩
  · simp only at hw1 hz1 hw2 hz2 ⊢
    rw [hw1, hz1, hw2, hz2]
    push_cast
    have hl0 : l0 = 1 - l1 - l2 := by linarith
    have hl0' : l0' = 1 - l1' - l2' := by linarith
    rw [hl0, hl0']
    field_simp [hS, hh]
    ring
  · simp only at hw1 hz1 hw2 hz2 ⊢
    rw [hw1, hz1, hw2, hz2]
    push_cast
    have hl0 : l0 = 1 - l1 - l2 := by linarith
    have hl0' : l0' = 1 - l1' - l2' := by linarith
    rw [hl0, hl0']
    field_simp [hS, hh]
    ring
  · simp only at hw1 hz1 hw2 hz2 ⊢
    rw [hw1, hz1, hw2, hz2]
    push_cast
    have hl2 : l2 = 1 - l0 - l1 := by linarith
    have hl2' : l2' = 1 - l0' - l1' := by linarith
    rw [hl2, hl2']
    field_simp [hS, hh]
    ring

private lemma floor_nat_add_frac {n : Nat} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Nat.floor ((n : ℝ) + t) = n := by
  rw [Nat.floor_eq_iff (by positivity)]
  exact ⟨by linarith, by linarith⟩

/-- **EXACT EQUIVALENCE OF LOCAL BARYCENTRIC EVALUATION AND GLOBAL CANONICAL P1 INTERPOLANT (Pure Standard Axioms):**
    On EVERY simplex `s ∈ gridSimplices Ng` and EVERY point `(w, z)` inside `s` (interior, edge, or vertex!),
    `evalOnSimplex F Ng SCALE s l0 l1 l2 = p1CellEval F Ng SCALE (w / h) (z / h)`! -/
theorem evalOnSimplex_eq_p1CellEval {Ng : Nat} (F : Array Int) (SCALE : ℝ) {h : ℝ} (hh : 0 < h)
    {s : SimplexSpec} (hs : s ∈ gridSimplices Ng)
    {w z l0 l1 l2 : ℝ} (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hsum : l0 + l1 + l2 = 1)
    (hw : w = (l0 * (s.v0a : ℝ) + l1 * (s.v1a : ℝ) + l2 * (s.v2a : ℝ)) * h)
    (hz : z = (l0 * (s.v0b : ℝ) + l1 * (s.v1b : ℝ) + l2 * (s.v2b : ℝ)) * h) :
    evalOnSimplex F Ng SCALE s l0 l1 l2 = p1CellEval F Ng SCALE (w / h) (z / h) := by
  have hh_ne : h ≠ 0 := ne_of_gt hh
  unfold evalOnSimplex p1CellEval
  rcases gridSimplices_cases hs with ⟨a, _, rfl⟩ | ⟨a, b, hba, _, rfl⟩ | ⟨a, b, hba, _, rfl⟩
  · -- Case 0: diagonal simplex `(a, a), (a+1, a), (a+1, a+1)`
    simp only at hw hz ⊢
    have huw : w / h = (a : ℝ) + (1 - l0) := by
      rw [hw, mul_div_cancel_right₀ _ hh_ne]; push_cast; linear_combination (a : ℝ) * hsum + hsum
    have huz : z / h = (a : ℝ) + l2 := by
      rw [hz, mul_div_cancel_right₀ _ hh_ne]; push_cast; linear_combination (a : ℝ) * hsum
    rw [huw, huz]
    by_cases hl0z : l0 = 0
    · have hw_nat : (a : ℝ) + (1 - l0) = ((a + 1 : Nat) : ℝ) := by push_cast; linarith
      rw [hw_nat, Nat.floor_natCast]
      by_cases hl2one : l2 = 1
      · have hl1z : l1 = 0 := by linarith
        have hz_nat : (a : ℝ) + l2 = ((a + 1 : Nat) : ℝ) := by push_cast; linarith
        rw [hz_nat, Nat.floor_natCast]
        simp [hl0z, hl1z, hl2one]
      · have hl2_lt : l2 < 1 := lt_of_le_of_ne (by linarith) hl2one
        rw [floor_nat_add_frac hl2 hl2_lt]
        have hfz_sub : (a : ℝ) + l2 - (a : ℝ) = l2 := by ring
        have hfw_sub : ((a + 1 : Nat) : ℝ) - ((a + 1 : Nat) : ℝ) = 0 := by ring
        simp only [hfw_sub, hfz_sub, true_and, ↓reduceIte]
        split_ifs with hl2z
        · have hl1one : l1 = 1 := by linarith
          simp [hl0z, hl1one, hl2z]
        · have hl1eq : l1 = 1 - l2 := by linarith
          rw [hl0z, hl1eq]; ring
    · have hl0p : 0 < l0 := lt_of_le_of_ne hl0 (Ne.symm hl0z)
      rw [floor_nat_add_frac (by linarith) (by linarith), floor_nat_add_frac hl2 (by linarith)]
      have hfw_sub : (a : ℝ) + (1 - l0) - (a : ℝ) = 1 - l0 := by ring
      have hfz_sub : (a : ℝ) + l2 - (a : ℝ) = l2 := by ring
      simp only [hfw_sub, hfz_sub]
      split_ifs with h1z h2z h3z
      · have hl0one : l0 = 1 := by linarith [h1z.1]
        have hl2z : l2 = 0 := h1z.2
        have hl1z : l1 = 0 := by linarith
        simp [hl0one, hl1z, hl2z]
      · exact absurd ⟨h2z, by linarith⟩ h1z
      · have hl1eq : l1 = 1 - l0 := by linarith
        rw [h3z, hl1eq]; ring
      · have hl1eq : l1 = 1 - l0 - l2 := by linarith
        rw [hl1eq]; ring
  · -- Case 1: off-diagonal lower simplex `(a, b), (a+1, b), (a, b+1)` with `b < a`
    simp only at hw hz ⊢
    have hab_ne : a ≠ b := ne_of_gt hba
    have huw : w / h = (a : ℝ) + l1 := by
      rw [hw, mul_div_cancel_right₀ _ hh_ne]; push_cast; linear_combination (a : ℝ) * hsum
    have huz : z / h = (b : ℝ) + l2 := by
      rw [hz, mul_div_cancel_right₀ _ hh_ne]; push_cast; linear_combination (b : ℝ) * hsum
    rw [huw, huz]
    by_cases hl1one : l1 = 1
    · have hl0z : l0 = 0 := by linarith
      have hl2z : l2 = 0 := by linarith
      have hw_nat : (a : ℝ) + l1 = ((a + 1 : Nat) : ℝ) := by push_cast; linarith
      have hz_nat : (b : ℝ) + l2 = (b : ℝ) := by linarith
      rw [hw_nat, hz_nat, Nat.floor_natCast, Nat.floor_natCast]
      simp [hl0z, hl1one, hl2z]
    · have hl1_lt : l1 < 1 := lt_of_le_of_ne (by linarith) hl1one
      rw [floor_nat_add_frac hl1 hl1_lt]
      by_cases hl2one : l2 = 1
      · have hl0z : l0 = 0 := by linarith
        have hl1z : l1 = 0 := by linarith
        have hz_nat : (b : ℝ) + l2 = ((b + 1 : Nat) : ℝ) := by push_cast; linarith
        rw [hz_nat, Nat.floor_natCast]
        simp [hl0z, hl1z, hl2one]
      · have hl2_lt : l2 < 1 := lt_of_le_of_ne (by linarith) hl2one
        rw [floor_nat_add_frac hl2 hl2_lt]
        have hfw_sub : (a : ℝ) + l1 - (a : ℝ) = l1 := by ring
        have hfz_sub : (b : ℝ) + l2 - (b : ℝ) = l2 := by ring
        have hl12 : l1 + l2 ≤ 1 := by linarith
        simp only [hfw_sub, hfz_sub, hab_ne, hl12, ↓reduceIte]
        split_ifs with h1z h2z h3z
        · have hl0one : l0 = 1 := by linarith [h1z.1, h1z.2]
          simp [hl0one, h1z.1, h1z.2]
        · have hl0eq : l0 = 1 - l2 := by linarith
          rw [h2z, hl0eq]; ring
        · have hl0eq : l0 = 1 - l1 := by linarith
          rw [h3z, hl0eq]; ring
        · have hl0eq : l0 = 1 - l1 - l2 := by linarith
          rw [hl0eq]
  · -- Case 2: off-diagonal upper simplex `(a+1, b), (a, b+1), (a+1, b+1)` with `b < a`
    simp only at hw hz ⊢
    have hab_ne : a ≠ b := ne_of_gt hba
    have huw : w / h = (a : ℝ) + (1 - l1) := by
      rw [hw, mul_div_cancel_right₀ _ hh_ne]; push_cast; linear_combination (a : ℝ) * hsum + hsum
    have huz : z / h = (b : ℝ) + (1 - l0) := by
      rw [hz, mul_div_cancel_right₀ _ hh_ne]; push_cast; linear_combination (b : ℝ) * hsum + hsum
    rw [huw, huz]
    by_cases hl1z : l1 = 0
    · have hw_nat : (a : ℝ) + (1 - l1) = ((a + 1 : Nat) : ℝ) := by push_cast; linarith
      rw [hw_nat, Nat.floor_natCast]
      by_cases hl0z : l0 = 0
      · have hl2one : l2 = 1 := by linarith
        have hz_nat : (b : ℝ) + (1 - l0) = ((b + 1 : Nat) : ℝ) := by push_cast; linarith
        rw [hz_nat, Nat.floor_natCast]
        simp [hl0z, hl1z, hl2one]
      · have hl0p : 0 < l0 := lt_of_le_of_ne hl0 (Ne.symm hl0z)
        rw [floor_nat_add_frac (by linarith) (by linarith)]
        have hfw_sub : ((a + 1 : Nat) : ℝ) - ((a + 1 : Nat) : ℝ) = 0 := by ring
        have hfz_sub : (b : ℝ) + (1 - l0) - (b : ℝ) = 1 - l0 := by ring
        simp only [hfw_sub, hfz_sub, true_and, ↓reduceIte]
        split_ifs with h0one
        · have hl0one : l0 = 1 := by linarith
          have hl2z : l2 = 0 := by linarith
          simp [hl0one, hl1z, hl2z]
        · have hl2eq : l2 = 1 - l0 := by linarith
          rw [hl1z, hl2eq]; ring
    · have hl1p : 0 < l1 := lt_of_le_of_ne hl1 (Ne.symm hl1z)
      rw [floor_nat_add_frac (by linarith) (by linarith)]
      by_cases hl0z : l0 = 0
      · have hz_nat : (b : ℝ) + (1 - l0) = ((b + 1 : Nat) : ℝ) := by push_cast; linarith
        rw [hz_nat, Nat.floor_natCast]
        have hfw_sub : (a : ℝ) + (1 - l1) - (a : ℝ) = 1 - l1 := by ring
        have hfz_sub : ((b + 1 : Nat) : ℝ) - ((b + 1 : Nat) : ℝ) = 0 := by ring
        simp only [hfw_sub, hfz_sub, and_true, ↓reduceIte]
        split_ifs with h1one
        · have hl1one : l1 = 1 := by linarith
          have hl2z : l2 = 0 := by linarith
          simp [hl0z, hl1one, hl2z]
        · have hl2eq : l2 = 1 - l1 := by linarith
          rw [hl0z, hl2eq]; ring
      · have hl0p : 0 < l0 := lt_of_le_of_ne hl0 (Ne.symm hl0z)
        rw [floor_nat_add_frac (by linarith) (by linarith)]
        have hfw_sub : (a : ℝ) + (1 - l1) - (a : ℝ) = 1 - l1 := by ring
        have hfz_sub : (b : ℝ) + (1 - l0) - (b : ℝ) = 1 - l0 := by ring
        have hfw_ne : 1 - l1 ≠ 0 := by linarith
        have hfz_ne : 1 - l0 ≠ 0 := by linarith
        simp only [hfw_sub, hfz_sub, hfw_ne, hfz_ne, false_and, ↓reduceIte, hab_ne]
        split_ifs with hdiag
        · have hl2z : l2 = 0 := by linarith
          have hl0eq : l0 = 1 - l1 := by linarith
          have hl1eq : l1 = 1 - l0 := by linarith
          rw [hl2z, show 1 - (1 - l1) - (1 - l0) = 0 by linarith, ← hl0eq, ← hl1eq]
          ring
        · have hl2eq : l2 = (1 - l1) + (1 - l0) - 1 := by linarith
          rw [hl2eq]; ring

/-- **SHARED-EDGE UNIQUENESS / GLOBAL SINGLE-VALUED CONTINUITY OF THE P1 INTERPOLANT (Pure Standard Axioms):**
    For ANY TWO simplices `s1, s2 ∈ gridSimplices Ng` containing the SAME real point `(w, z) ∈ ℝ²`
    via nonnegative barycentric coordinates `(l0, l1, l2)` and `(m0, m1, m2)`, the local P1 evaluations
    AGREE IDENTICALLY across every shared edge and vertex! -/
theorem p1_shared_edge_unique {Ng : Nat} (F : Array Int) (SCALE : ℝ) {h : ℝ} (hh : 0 < h)
    {s1 s2 : SimplexSpec} (hs1 : s1 ∈ gridSimplices Ng) (hs2 : s2 ∈ gridSimplices Ng)
    {w z l0 l1 l2 m0 m1 m2 : ℝ}
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hlsum : l0 + l1 + l2 = 1)
    (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hmsum : m0 + m1 + m2 = 1)
    (hw1 : w = (l0 * (s1.v0a : ℝ) + l1 * (s1.v1a : ℝ) + l2 * (s1.v2a : ℝ)) * h)
    (hz1 : z = (l0 * (s1.v0b : ℝ) + l1 * (s1.v1b : ℝ) + l2 * (s1.v2b : ℝ)) * h)
    (hw2 : w = (m0 * (s2.v0a : ℝ) + m1 * (s2.v1a : ℝ) + m2 * (s2.v2a : ℝ)) * h)
    (hz2 : z = (m0 * (s2.v0b : ℝ) + m1 * (s2.v1b : ℝ) + m2 * (s2.v2b : ℝ)) * h) :
    evalOnSimplex F Ng SCALE s1 l0 l1 l2 = evalOnSimplex F Ng SCALE s2 m0 m1 m2 := by
  rw [evalOnSimplex_eq_p1CellEval F SCALE hh hs1 hl0 hl1 hl2 hlsum hw1 hz1,
      evalOnSimplex_eq_p1CellEval F SCALE hh hs2 hm0 hm1 hm2 hmsum hw2 hz2]

end QROMExactConstants.ContinuousDomainP1Cert
