/-
HypothesisFreeCollisionBound.lean
Module 11B — Discrete-Box Convolution & Hypothesis-Free Exact-Constant Fixed-Time QROM Bound.

Proves `unconditional_fixed_time_1800_collision_bound` and `unconditional_bitstring_xor_qrom_fixed_time_1800`:
  For every finite ancilla `A`, finite domain `X`, finite output alphabet `Y` with `|Y| ≥ 10^{34}`
  (covering uniform QROM with `n`-bit outputs for all `n ≥ 113`, including `n = 256`),
  every balanced XOR-type `±1`-character family `χ`, every `U_init`, every `U t`, every normalized `v₀`,
  and every query count `T ≤ (1800 / 1000) * |Y|^(1/3)`:
    `globalExp (globalCompPot (fun D => if has2Coll D then 1 else 0))`
    `  (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤ 9994154 / 10000000` (`< 1`).

Axiom footprint: pure standard axioms `[propext, Classical.choice, Quot.sound]` (zero `Lean.ofReduceBool`, zero `sorry`).
-/
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import QROMExactConstants.P1MonotonicityAndSeams
import QROMExactConstants.ExactPhysical4x4Block

namespace QROMExactConstants.HypothesisFreeCollisionBound

open Matrix BigOperators Real Complex
  QROMExactConstants.P1WitnessData
  QROMExactConstants.VerifiedP1Certificates
  QROMExactConstants.ContinuousDomainP1Cert
  QROMExactConstants.P1MonotonicityAndSeams
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.ConcreteMultiSlotQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.ExactPhysical4x4Block

/-! ### Part 4: Discrete-Box Averaged Potential & Concrete 2-Collision Predicate -/

/-- Exact 2-collision predicate on a compressed database `D : X → Option Y`. -/
def has2Coll {X Y : Type*} (D : X → Option Y) : Prop :=
  ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ ∃ y : Y, D x₁ = some y ∧ D x₂ = some y

/-- Collision subset `A(d) ⊆ Y` of values already appearing in context `d : CompCtx X Y x`. -/
def ctxValues {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {x : X} (d : CompCtx X Y x) : Finset Y :=
  Finset.univ.filter (fun y : Y => ∃ k : OtherSlots X x, d k = some y)

lemma ctxValues_card_le {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {x : X} (d : CompCtx X Y x) :
    (ctxValues d).card ≤ ctxSize d := by
  unfold ctxValues ctxSize
  have hsub : (Finset.univ.filter (fun y : Y => ∃ k : OtherSlots X x, d k = some y)).image some ⊆
      (Finset.univ.filter (fun k : OtherSlots X x => (d k).isSome)).image d := by
    intro o ho
    rcases Finset.mem_image.mp ho with ⟨y, hy, rfl⟩
    rcases (Finset.mem_filter.mp hy).2 with ⟨k, hk⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, by simp [hk]⟩, hk⟩
  calc (Finset.univ.filter (fun y : Y => ∃ k : OtherSlots X x, d k = some y)).card
      = ((Finset.univ.filter (fun y : Y => ∃ k : OtherSlots X x, d k = some y)).image some).card :=
          (Finset.card_image_of_injective _ (Option.some_injective Y)).symm
    _ ≤ ((Finset.univ.filter (fun k : OtherSlots X x => (d k).isSome)).image d).card :=
          Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun k : OtherSlots X x => (d k).isSome)).card :=
          Finset.card_image_le

/-- 2-collision predicate inside the context `d : CompCtx X Y x` (excluding slot `x`). -/
def has2CollCtx {X Y : Type*} {x : X} (d : CompCtx X Y x) : Prop :=
  ∃ k₁ k₂ : OtherSlots X x, k₁ ≠ k₂ ∧ ∃ y : Y, d k₁ = some y ∧ d k₂ = some y

lemma has2Coll_patchOpt_none {X Y : Type*} [DecidableEq X] (x : X) (d : CompCtx X Y x) :
    has2Coll (patchOpt x none d) ↔ has2CollCtx d := by
  constructor
  · rintro ⟨x₁, x₂, hne, y, h1, h2⟩
    have hx1 : x₁ ≠ x := by intro h; subst h; simp [patchOpt] at h1
    have hx2 : x₂ ≠ x := by intro h; subst h; simp [patchOpt] at h2
    refine ⟨⟨x₁, hx1⟩, ⟨x₂, hx2⟩, fun heq => hne (congrArg Subtype.val heq), y, ?_, ?_⟩
    · simpa [patchOpt, hx1] using h1
    · simpa [patchOpt, hx2] using h2
  · rintro ⟨⟨x₁, hx1⟩, ⟨x₂, hx2⟩, hne, y, h1, h2⟩
    refine ⟨x₁, x₂, fun heq => hne (Subtype.ext heq), y, ?_, ?_⟩
    · simpa [patchOpt, hx1] using h1
    · simpa [patchOpt, hx2] using h2

lemma has2Coll_patchOpt_some {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (x : X) (y : Y) (d : CompCtx X Y x) :
    has2Coll (patchOpt x (some y) d) ↔ has2CollCtx d ∨ y ∈ ctxValues d := by
  constructor
  · rintro ⟨x₁, x₂, hne, y', h1, h2⟩
    by_cases hx1 : x₁ = x
    · rw [hx1] at hne h1
      have hx2 : x₂ ≠ x := Ne.symm hne
      simp [patchOpt] at h1; subst h1
      right; simp only [ctxValues, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨x₂, hx2⟩, by simpa [patchOpt, hx2] using h2⟩
    · by_cases hx2 : x₂ = x
      · rw [hx2] at h2
        simp [patchOpt] at h2; subst h2
        right; simp only [ctxValues, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨x₁, hx1⟩, by simpa [patchOpt, hx1] using h1⟩
      · left
        refine ⟨⟨x₁, hx1⟩, ⟨x₂, hx2⟩, fun heq => hne (congrArg Subtype.val heq), y', ?_, ?_⟩
        · simpa [patchOpt, hx1] using h1
        · simpa [patchOpt, hx2] using h2
  · rintro (⟨⟨x₁, hx1⟩, ⟨x₂, hx2⟩, hne, y', h1, h2⟩ | hy)
    · refine ⟨x₁, x₂, fun heq => hne (Subtype.ext heq), y', ?_, ?_⟩
      · simpa [patchOpt, hx1] using h1
      · simpa [patchOpt, hx2] using h2
    · rcases (Finset.mem_filter.mp hy).2 with ⟨⟨x₂, hx2⟩, h2⟩
      refine ⟨x, x₂, Ne.symm hx2, y, by simp [patchOpt], by simpa [patchOpt, hx2] using h2⟩

/-- Shifted discrete characteristic coordinate `w(t, r, i) = (t + r + 2K + 2 + i) * η`. -/
noncomputable def wCoord (η : ℝ) (K t r i : Nat) : ℝ :=
  ((t + r + 2 * K + 2 + i : Nat) : ℝ) * η

/-- Shifted discrete characteristic coordinate `z(t, r, j) = (t - r + K + j) * η`. -/
noncomputable def zCoord (η : ℝ) (K t r j : Nat) : ℝ :=
  ((t : ℝ) - (r : ℝ) + (K : ℝ) + (j : ℝ)) * η

/-- Discrete-box averaged non-collision potential `F_disc(t, r)`. -/
noncomputable def FDisc (η : ℝ) (K t r : Nat) : ℝ :=
  (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K, FP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1)

/-- Discrete-box averaged post-collision potential `G_disc(t, r)`. -/
noncomputable def GDisc (η : ℝ) (K t r : Nat) : ℝ :=
  (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K, GP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1)

/-- Concrete time-indexed database potential `W_disc(t, D)` for ALL `D : X → Option Y`. -/
noncomputable def WDisc {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (η : ℝ) (K t : Nat) (D : X → Option Y) : ℝ :=
  letI : Decidable (has2Coll D) := Classical.dec _
  if has2Coll D then
    if dbSize D ≤ t + 1 then GDisc η K t (dbSize D) else 1
  else
    if dbSize D ≤ t + 1 then FDisc η K t (dbSize D) else 0

private lemma coord_inTri {η : ℝ} {K T t r i j : Nat} (hη : 0 < η)
    (hK : 10 ≤ K) (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 500)
    (hTη : (T : ℝ) * η ≤ (9 : ℝ) / 5) (ht : t ≤ T) (hr : r ≤ t + 1)
    (hi : i < K) (hj : j < K) :
    inTri (wCoord η K t r i) (zCoord η K t r j) := by
  unfold inTri wCoord zCoord
  have hKr : (10 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have htr : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
  have hrr : (r : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hr
  have hir : (i : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hi
  have hjr : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hj
  have hKη' : ((K : ℝ) + 4) * η ≤ (1 : ℝ) / 500 := by push_cast at hKη; exact hKη
  refine ⟨?_, ?_, ?_⟩
  · apply mul_nonneg _ (le_of_lt hη); linarith
  · apply mul_le_mul_of_nonneg_right _ (le_of_lt hη); push_cast; linarith
  · have hsum_le : ((t + r + 2 * K + 2 + i : Nat) : ℝ) + ((t : ℝ) - (r : ℝ) + (K : ℝ) + (j : ℝ)) ≤
        2 * (T : ℝ) + 5 * (K : ℝ) := by push_cast; linarith
    have hmul : (((t + r + 2 * K + 2 + i : Nat) : ℝ) + ((t : ℝ) - (r : ℝ) + (K : ℝ) + (j : ℝ))) * η ≤
        (2 * (T : ℝ) + 5 * (K : ℝ)) * η := mul_le_mul_of_nonneg_right hsum_le (le_of_lt hη)
    push_cast at hmul ⊢
    norm_num [TFix]
    nlinarith only [hmul, hTη, hKη', hη]

private lemma FDisc_GDisc_bounds {η : ℝ} {K T t r : Nat} (hη : 0 < η)
    (hK : 10 ≤ K) (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 500)
    (hTη : (T : ℝ) * η ≤ (9 : ℝ) / 5) (ht : t ≤ T) (hr : r ≤ t + 1) :
    (0 ≤ FDisc η K t r ∧ FDisc η K t r ≤ (9994154 : ℝ) / 10000000) ∧
    (1 ≤ GDisc η K t r ∧ GDisc η K t r ≤ 5) ∧
    (0 ≤ GDisc η K t r - FDisc η K t r ∧ GDisc η K t r - FDisc η K t r ≤ 5) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKsq : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hKpos
  have hcard : ((Finset.univ : Finset (Fin K × Fin K)).card : ℝ) = (K : ℝ) ^ 2 := by
    simp [sq]
  have hpt : ∀ p : Fin K × Fin K,
      (0 ≤ FP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) ∧
       FP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) ≤ (9994154 : ℝ) / 10000000) ∧
      (1 ≤ GP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) ∧
       GP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) ≤ 5) ∧
      (0 ≤ GP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) - FP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) ∧
       GP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) - FP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) ≤ 5) :=
    fun p => fp1_gp1_value_bounds (coord_inTri hη hK hKη hTη ht hr p.1.2 p.2.2)
  have havg : ∀ (f : Fin K × Fin K → ℝ) (lo hi : ℝ), (∀ p, lo ≤ f p ∧ f p ≤ hi) →
      lo ≤ (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K, f p ∧
      (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K, f p ≤ hi := by
    intro f lo hi hf
    have hlo : ∑ _p : Fin K × Fin K, lo ≤ ∑ p : Fin K × Fin K, f p :=
      Finset.sum_le_sum (fun p _ => (hf p).1)
    have hhi : ∑ p : Fin K × Fin K, f p ≤ ∑ _p : Fin K × Fin K, hi :=
      Finset.sum_le_sum (fun p _ => (hf p).2)
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hlo hhi
    constructor
    · calc lo = (1 / ((K : ℝ) ^ 2)) * ((K : ℝ) ^ 2 * lo) := by field_simp [ne_of_gt hKsq]
        _ ≤ (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K, f p :=
            mul_le_mul_of_nonneg_left hlo (by positivity)
    · calc (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K, f p
          ≤ (1 / ((K : ℝ) ^ 2)) * ((K : ℝ) ^ 2 * hi) :=
            mul_le_mul_of_nonneg_left hhi (by positivity)
        _ = hi := by field_simp [ne_of_gt hKsq]
  have hF := havg (fun p => FP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1)) 0 (9994154 / 10000000) (fun p => (hpt p).1)
  have hG := havg (fun p => GP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1)) 1 5 (fun p => (hpt p).2.1)
  have hD := havg (fun p => GP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) - FP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1)) 0 5 (fun p => (hpt p).2.2)
  have hDeq : GDisc η K t r - FDisc η K t r =
      (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K,
        (GP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) - FP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1)) := by
    unfold GDisc FDisc; rw [Finset.sum_sub_distrib]; ring
  rw [hDeq]; exact ⟨hF, hG, hD⟩

/-- Monotonicity & Lipschitz bounds on `FDisc` and `GDisc` for single time/size steps! -/
private lemma disc_step_mono_lip {η : ℝ} {K T t r : Nat} (hη : 0 < η)
    (hK : 10 ≤ K) (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 500)
    (hTη : (T : ℝ) * η ≤ (9 : ℝ) / 5) (ht : t < T) (hr : r ≤ t) :
    (0 ≤ FDisc η K t r - FDisc η K (t + 1) r ∧ FDisc η K t r - FDisc η K (t + 1) r ≤ 30 * η) ∧
    (0 ≤ FDisc η K t (r + 1) - FDisc η K (t + 1) (r + 1) ∧ FDisc η K t (r + 1) - FDisc η K (t + 1) (r + 1) ≤ 30 * η) ∧
    (0 ≤ GDisc η K t r - GDisc η K (t + 1) r ∧ GDisc η K t r - GDisc η K (t + 1) r ≤ 200 * η) ∧
    (0 ≤ GDisc η K t (r + 1) - GDisc η K (t + 1) (r + 1) ∧ GDisc η K t (r + 1) - GDisc η K (t + 1) (r + 1) ≤ 200 * η) ∧
    (0 ≤ GDisc η K t r - GDisc η K (t + 1) (r + 1)) ∧
    (0 ≤ GDisc η K t (r + 1) - GDisc η K (t + 1) r) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKsq : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hKpos
  have hcard : ((Finset.univ : Finset (Fin K × Fin K)).card : ℝ) = (K : ℝ) ^ 2 := by simp [sq]
  have h2η_le : 2 * η ≤ hFix := by
    have hK4 : (14 : ℝ) ≤ ((K + 4 : Nat) : ℝ) := by exact_mod_cast (by omega : 14 ≤ K + 4)
    have hη_le : η ≤ (1 : ℝ) / 500 := by nlinarith only [hK4, hKη, hη]
    norm_num [hFix]; linarith
  have hFslope : ∀ s ∈ gridSimplices 80,
      let fw := ((fixedF_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
      let fz := ((fixedF_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
      (0 ≤ fw ∧ fw ≤ 15) ∧ (0 ≤ fz ∧ fz ≤ 15) :=
    fun s hs => ⟨(simplex_slope_bounds hs).1, (simplex_slope_bounds hs).2.1⟩
  have hGslope : ∀ s ∈ gridSimplices 80,
      let fw := ((fixedG_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
      let fz := ((fixedG_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
      (0 ≤ fw ∧ fw ≤ 100) ∧ (0 ≤ fz ∧ fz ≤ 100) :=
    fun s hs => ⟨(simplex_slope_bounds hs).2.2.1, (simplex_slope_bounds hs).2.2.2⟩
  have havg_bnd : ∀ (f : Fin K × Fin K → ℝ) (hi : ℝ), (∀ p, 0 ≤ f p ∧ f p ≤ hi) →
      0 ≤ (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K, f p ∧
      (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K, f p ≤ hi := by
    intro f hi hf
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg (fun p _ => (hf p).1)), ?_⟩
    have hhi : ∑ p : Fin K × Fin K, f p ≤ ∑ _p : Fin K × Fin K, hi := Finset.sum_le_sum (fun p _ => (hf p).2)
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hhi
    calc (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K, f p
        ≤ (1 / ((K : ℝ) ^ 2)) * ((K : ℝ) ^ 2 * hi) := mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = hi := by field_simp [ne_of_gt hKsq]
  -- Helper for `(t, r') → (t+1, r')` (`Δw = η, Δz = η`)
  have hstep_same_r : ∀ r' : Nat, r' ≤ t + 1 →
      (0 ≤ FDisc η K t r' - FDisc η K (t + 1) r' ∧ FDisc η K t r' - FDisc η K (t + 1) r' ≤ 30 * η) ∧
      (0 ≤ GDisc η K t r' - GDisc η K (t + 1) r' ∧ GDisc η K t r' - GDisc η K (t + 1) r' ≤ 200 * η) := by
    intro r' hr'
    have hFeq : FDisc η K t r' - FDisc η K (t + 1) r' =
        (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K,
          (FP1 (wCoord η K t r' p.1.1) (zCoord η K t r' p.2.1) - FP1 (wCoord η K (t + 1) r' p.1.1) (zCoord η K (t + 1) r' p.2.1)) := by
      unfold FDisc; rw [Finset.sum_sub_distrib]; ring
    have hGeq : GDisc η K t r' - GDisc η K (t + 1) r' =
        (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K,
          (GP1 (wCoord η K t r' p.1.1) (zCoord η K t r' p.2.1) - GP1 (wCoord η K (t + 1) r' p.1.1) (zCoord η K (t + 1) r' p.2.1)) := by
      unfold GDisc; rw [Finset.sum_sub_distrib]; ring
    rw [hFeq, hGeq]
    constructor
    · apply havg_bnd _ (30 * η); intro p
      have hw : wCoord η K (t + 1) r' p.1.1 - wCoord η K t r' p.1.1 = η := by unfold wCoord; push_cast; ring
      have hz : zCoord η K (t + 1) r' p.2.1 - zCoord η K t r' p.2.1 = η := by unfold zCoord; push_cast; ring
      have h1 := p1_short_step_bounds fixedF_arr hFslope
        (coord_inTri hη hK hKη hTη (t := t) (r := r') (by omega) hr' p.1.2 p.2.2)
        (coord_inTri hη hK hKη hTη (t := t + 1) (r := r') (by omega) (by omega) p.1.2 p.2.2)
        (by linarith) (by linarith) (by linarith) (by linarith)
      unfold FP1; exact ⟨h1.1, by linarith [h1.2]⟩
    · apply havg_bnd _ (200 * η); intro p
      have hw : wCoord η K (t + 1) r' p.1.1 - wCoord η K t r' p.1.1 = η := by unfold wCoord; push_cast; ring
      have hz : zCoord η K (t + 1) r' p.2.1 - zCoord η K t r' p.2.1 = η := by unfold zCoord; push_cast; ring
      have h1 := p1_short_step_bounds fixedG_arr hGslope
        (coord_inTri hη hK hKη hTη (t := t) (r := r') (by omega) hr' p.1.2 p.2.2)
        (coord_inTri hη hK hKη hTη (t := t + 1) (r := r') (by omega) (by omega) p.1.2 p.2.2)
        (by linarith) (by linarith) (by linarith) (by linarith)
      unfold GP1; exact ⟨h1.1, by linarith [h1.2]⟩
  refine ⟨(hstep_same_r r (by omega)).1, (hstep_same_r (r + 1) (by omega)).1,
          (hstep_same_r r (by omega)).2, (hstep_same_r (r + 1) (by omega)).2, ?_, ?_⟩
  · have hGeq : GDisc η K t r - GDisc η K (t + 1) (r + 1) =
        (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K,
          (GP1 (wCoord η K t r p.1.1) (zCoord η K t r p.2.1) - GP1 (wCoord η K (t + 1) (r + 1) p.1.1) (zCoord η K (t + 1) (r + 1) p.2.1)) := by
      unfold GDisc; rw [Finset.sum_sub_distrib]; ring
    rw [hGeq]; apply mul_nonneg (by positivity); apply Finset.sum_nonneg; intro p _
    have hw : wCoord η K (t + 1) (r + 1) p.1.1 - wCoord η K t r p.1.1 = 2 * η := by unfold wCoord; push_cast; ring
    have hz : zCoord η K (t + 1) (r + 1) p.2.1 - zCoord η K t r p.2.1 = 0 := by unfold zCoord; push_cast; ring
    unfold GP1
    exact (p1_short_step_bounds fixedG_arr hGslope
      (coord_inTri hη hK hKη hTη (t := t) (r := r) (by omega) (by omega) p.1.2 p.2.2)
      (coord_inTri hη hK hKη hTη (t := t + 1) (r := r + 1) (by omega) (by omega) p.1.2 p.2.2)
      (by linarith) (by linarith) (by linarith) (by linarith)).1
  · have hGeq : GDisc η K t (r + 1) - GDisc η K (t + 1) r =
        (1 / ((K : ℝ) ^ 2)) * ∑ p : Fin K × Fin K,
          (GP1 (wCoord η K t (r + 1) p.1.1) (zCoord η K t (r + 1) p.2.1) - GP1 (wCoord η K (t + 1) r p.1.1) (zCoord η K (t + 1) r p.2.1)) := by
      unfold GDisc; rw [Finset.sum_sub_distrib]; ring
    rw [hGeq]; apply mul_nonneg (by positivity); apply Finset.sum_nonneg; intro p _
    have hw : wCoord η K (t + 1) r p.1.1 - wCoord η K t (r + 1) p.1.1 = 0 := by unfold wCoord; push_cast; ring
    have hz : zCoord η K (t + 1) r p.2.1 - zCoord η K t (r + 1) p.2.1 = 2 * η := by unfold zCoord; push_cast; ring
    unfold GP1
    exact (p1_short_step_bounds fixedG_arr hGslope
      (coord_inTri hη hK hKη hTη (t := t) (r := r + 1) (by omega) (by omega) p.1.2 p.2.2)
      (coord_inTri hη hK hKη hTη (t := t + 1) (r := r) (by omega) (by omega) p.1.2 p.2.2)
      (by linarith) (by linarith) (by linarith) (by linarith)).1

/-- Good non-seam interior subset of `Fin K × Fin K` centered at `(t, r + 1)`. -/
private noncomputable def goodBox (η : ℝ) (K t r : Nat) : Finset (Fin K × Fin K) :=
  Finset.univ.filter (fun p : Fin K × Fin K =>
    p.1.1 + 1 < K ∧ 1 ≤ p.2.1 ∧
    Nat.floor (wCoord η K t (r + 1) p.1.1 / hFix) = Nat.floor ((wCoord η K t (r + 1) p.1.1 + 2 * η) / hFix) ∧
    Nat.floor (zCoord η K t (r + 1) p.2.1 / hFix) = Nat.floor ((zCoord η K t (r + 1) p.2.1 + 2 * η) / hFix) ∧
    Nat.floor ((wCoord η K t (r + 1) p.1.1 + zCoord η K t (r + 1) p.2.1) / hFix) =
      Nat.floor ((wCoord η K t (r + 1) p.1.1 + zCoord η K t (r + 1) p.2.1 + 2 * η) / hFix))

private lemma bad_box_card_le {K t r : Nat} {η : ℝ} (hη_pos : 0 < η) (hK10 : 10 ≤ K)
    (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 500) (hr : r ≤ t) :
    (Finset.univ \ goodBox η K t r).card ≤ 8 * K := by
  classical
  let wp : Fin K × Fin K → ℝ := fun p => wCoord η K t (r + 1) p.1.1
  let zp : Fin K × Fin K → ℝ := fun p => zCoord η K t (r + 1) p.2.1
  set d : ℝ := η / hFix
  have hd_pos : 0 < d := div_pos hη_pos hFix_pos
  have hspan : ((K + 2 : Nat) : ℝ) * d < 1 := by
    have hK2 : ((K + 2 : Nat) : ℝ) ≤ ((K + 4 : Nat) : ℝ) := by exact_mod_cast (by omega : K + 2 ≤ K + 4)
    have h1 : ((K + 2 : Nat) : ℝ) * η ≤ (1 : ℝ) / 500 :=
      le_trans (mul_le_mul_of_nonneg_right hK2 (le_of_lt hη_pos)) hKη
    have h2 : ((K + 2 : Nat) : ℝ) * d = (((K + 2 : Nat) : ℝ) * η) / hFix := by simp only [d]; ring
    rw [h2, div_lt_one hFix_pos]; push_cast at h1 ⊢; norm_num [hFix]; linarith
  set x0w : ℝ := ((t + (r + 1) + 2 * K + 2 : Nat) : ℝ) * η / hFix
  set x0z : ℝ := ((t : ℝ) - ((r + 1 : Nat) : ℝ) + (K : ℝ)) * η / hFix
  have hx0w_nn : 0 ≤ x0w := by positivity
  have hx0z_nn : 0 ≤ x0z := by
    apply div_nonneg _ (le_of_lt hFix_pos)
    apply mul_nonneg _ (le_of_lt hη_pos)
    have hrr : ((r + 1 : Nat) : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast (by omega : r + 1 ≤ t + 1)
    have hKr : (10 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK10
    linarith
  let B1 : Finset (Fin K × Fin K) := Finset.univ.filter (fun p : Fin K × Fin K => ¬ p.1.1 + 1 < K)
  let B2 : Finset (Fin K × Fin K) := Finset.univ.filter (fun p : Fin K × Fin K => ¬ 1 ≤ p.2.1)
  let B3 : Finset (Fin K × Fin K) :=
    (Finset.univ.filter (fun i : Fin K => Nat.floor (x0w + (i.1 : ℝ) * d) ≠ Nat.floor (x0w + ((i.1 : ℝ) + 2) * d))) ×ˢ Finset.univ
  let B4 : Finset (Fin K × Fin K) :=
    Finset.univ ×ˢ (Finset.univ.filter (fun j : Fin K => Nat.floor (x0z + (j.1 : ℝ) * d) ≠ Nat.floor (x0z + ((j.1 : ℝ) + 2) * d)))
  let x0s : Fin K → ℝ := fun i => (wCoord η K t (r + 1) i.1 + ((t : ℝ) - ((r + 1 : Nat) : ℝ) + (K : ℝ)) * η) / hFix
  let B5 : Finset (Fin K × Fin K) :=
    Finset.univ.biUnion (fun i : Fin K =>
      ({i} : Finset (Fin K)) ×ˢ (Finset.univ.filter (fun j : Fin K =>
        Nat.floor (x0s i + (j.1 : ℝ) * d) ≠ Nat.floor (x0s i + ((j.1 : ℝ) + 2) * d))))
  have hsub : Finset.univ \ goodBox η K t r ⊆ (((B1 ∪ B2) ∪ B3) ∪ B4) ∪ B5 := by
    intro p hp
    have hnot : ¬ (p.1.1 + 1 < K ∧ 1 ≤ p.2.1 ∧
        Nat.floor (wp p / hFix) = Nat.floor ((wp p + 2 * η) / hFix) ∧
        Nat.floor (zp p / hFix) = Nat.floor ((zp p + 2 * η) / hFix) ∧
        Nat.floor ((wp p + zp p) / hFix) = Nat.floor ((wp p + zp p + 2 * η) / hFix)) := by
      simpa [goodBox, wp, zp] using (Finset.mem_sdiff.mp hp).2
    by_cases h1 : p.1.1 + 1 < K
    · by_cases h2 : 1 ≤ p.2.1
      · by_cases h3 : Nat.floor (wp p / hFix) = Nat.floor ((wp p + 2 * η) / hFix)
        · by_cases h4 : Nat.floor (zp p / hFix) = Nat.floor ((zp p + 2 * η) / hFix)
          · have h5 : Nat.floor ((wp p + zp p) / hFix) ≠ Nat.floor ((wp p + zp p + 2 * η) / hFix) :=
              fun h => hnot ⟨h1, h2, h3, h4, h⟩
            apply Finset.mem_union_right
            refine Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
            have he1 : (wp p + zp p) / hFix = x0s p.1 + (p.2.1 : ℝ) * d := by
              simp only [wp, zp, wCoord, zCoord, x0s, d]; push_cast; ring
            have he2 : (wp p + zp p + 2 * η) / hFix = x0s p.1 + ((p.2.1 : ℝ) + 2) * d := by
              simp only [wp, zp, wCoord, zCoord, x0s, d]; push_cast; ring
            rw [← he1, ← he2]; exact h5
          · apply Finset.mem_union_left; apply Finset.mem_union_right
            refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            have he1 : zp p / hFix = x0z + (p.2.1 : ℝ) * d := by
              simp only [zp, zCoord, x0z, d]; push_cast; ring
            have he2 : (zp p + 2 * η) / hFix = x0z + ((p.2.1 : ℝ) + 2) * d := by
              simp only [zp, zCoord, x0z, d]; push_cast; ring
            rw [← he1, ← he2]; exact h4
        · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
          have he1 : wp p / hFix = x0w + (p.1.1 : ℝ) * d := by
            simp only [wp, wCoord, x0w, d]; push_cast; ring
          have he2 : (wp p + 2 * η) / hFix = x0w + ((p.1.1 : ℝ) + 2) * d := by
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
            apply div_nonneg _ (le_of_lt hFix_pos)
            have hw_nn : 0 ≤ wCoord η K t (r + 1) i.1 := by unfold wCoord; positivity
            have hz_nn : 0 ≤ ((t : ℝ) - ((r + 1 : Nat) : ℝ) + (K : ℝ)) * η := by
              apply mul_nonneg _ (le_of_lt hη_pos)
              have hrr : ((r + 1 : Nat) : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast (by omega : r + 1 ≤ t + 1)
              have hKr : (10 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK10
              linarith
            linarith
          exact fin_floor_jump_card_le_two hx0si_nn hd_pos hspan
      _ = 2 * K := by simp [mul_comm]
  calc (Finset.univ \ goodBox η K t r).card
      ≤ ((((B1 ∪ B2) ∪ B3) ∪ B4) ∪ B5).card := Finset.card_le_card hsub
    _ ≤ (((B1 ∪ B2) ∪ B3) ∪ B4).card + B5.card := Finset.card_union_le _ _
    _ ≤ ((B1 ∪ B2) ∪ B3).card + B4.card + B5.card := by have := Finset.card_union_le ((B1 ∪ B2) ∪ B3) B4; omega
    _ ≤ (B1 ∪ B2).card + B3.card + B4.card + B5.card := by have := Finset.card_union_le (B1 ∪ B2) B3; omega
    _ ≤ B1.card + B2.card + B3.card + B4.card + B5.card := by have := Finset.card_union_le B1 B2; omega
    _ ≤ 8 * K := by omega

/-- Pure-real existential wrapper around `nonseam_four_point_simplex` + `simplex_slope_bounds`
    (completely hides `fixedF_arr` / `fixedG_arr` from downstream tactics!). -/
private lemma nonseam_four_point_real {w z η : ℝ} (hη : 0 < η)
    (hz0 : 0 ≤ z) (hzw : z + 2 * η ≤ w) (hsum : w + z + 2 * η ≤ 2 * TFix)
    (hfw : Nat.floor (w / hFix) = Nat.floor ((w + 2 * η) / hFix))
    (hfz : Nat.floor (z / hFix) = Nat.floor ((z + 2 * η) / hFix))
    (hfs : Nat.floor ((w + z) / hFix) = Nat.floor ((w + z + 2 * η) / hFix)) :
    ∃ a : ℝ × ℝ × ℝ,
      let w_pt : ℝ := Real.sqrt ((w - z) / 4) * (GP1 w z - FP1 w z)
      (0 ≤ a.1 ∧ a.1 ≤ 15) ∧ (0 ≤ a.2.1 ∧ a.2.1 ≤ 15) ∧ (0 ≤ a.2.2 ∧ a.2.2 ≤ 200) ∧
      (FP1 w z - FP1 (w + 2 * η) z = 2 * η * a.1) ∧
      (FP1 w z - FP1 w (z + 2 * η) = 2 * η * a.2.1) ∧
      (GP1 w z - GP1 (w + η) (z + η) = η * a.2.2) ∧
      (∀ y0 y1 y2 : ℝ, δFix * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
        a.1 * y0 ^ 2 + a.2.1 * y1 ^ 2 + a.2.2 * y2 ^ 2 - 2 * w_pt * y0 * y2 + 2 * w_pt * y1 * y2) := by
  rcases nonseam_four_point_simplex hη hz0 hzw hsum hfw hfz hfs with ⟨s, hs, h0, h1, h2, hM3⟩
  have hsb := simplex_slope_bounds hs
  exact ⟨(((fixedF_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix),
          ((fixedF_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix),
          (((fixedG_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)) +
          (((fixedG_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix))),
         hsb.1, hsb.2.1,
         ⟨add_nonneg hsb.2.2.1.1 hsb.2.2.2.1, le_trans (add_le_add hsb.2.2.1.2 hsb.2.2.2.2) (by norm_num)⟩,
         h0, h1, h2, hM3⟩

private lemma fp1_step_2w_nonneg {w z η : ℝ} (h1 : inTri w z) (h2 : inTri (w + 2 * η) z)
    (hη : 0 < η) (h2η : 2 * η ≤ hFix) : 0 ≤ FP1 w z - FP1 (w + 2 * η) z := by
  have hFslope : ∀ s ∈ gridSimplices 80,
      let fw := ((fixedF_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
      let fz := ((fixedF_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
      (0 ≤ fw ∧ fw ≤ 15) ∧ (0 ≤ fz ∧ fz ≤ 15) :=
    fun s hs => ⟨(simplex_slope_bounds hs).1, (simplex_slope_bounds hs).2.1⟩
  unfold FP1
  exact (p1_short_step_bounds fixedF_arr hFslope h1 h2 (by linarith) (le_refl z)
    (by linarith) (by norm_num [hFix])).1

private lemma fp1_step_2z_nonneg {w z η : ℝ} (h1 : inTri w z) (h2 : inTri w (z + 2 * η))
    (hη : 0 < η) (h2η : 2 * η ≤ hFix) : 0 ≤ FP1 w z - FP1 w (z + 2 * η) := by
  have hFslope : ∀ s ∈ gridSimplices 80,
      let fw := ((fixedF_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
      let fz := ((fixedF_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedF_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
      (0 ≤ fw ∧ fw ≤ 15) ∧ (0 ≤ fz ∧ fz ≤ 15) :=
    fun s hs => ⟨(simplex_slope_bounds hs).1, (simplex_slope_bounds hs).2.1⟩
  unfold FP1
  exact (p1_short_step_bounds fixedF_arr hFslope h1 h2 (le_refl w) (by linarith)
    (by norm_num [hFix]) (by linarith)).1

private lemma gp1_step_wz_nonneg {w z η : ℝ} (h1 : inTri w z) (h2 : inTri (w + η) (z + η))
    (hη : 0 < η) (h2η : 2 * η ≤ hFix) : 0 ≤ GP1 w z - GP1 (w + η) (z + η) := by
  have hGslope : ∀ s ∈ gridSimplices 80,
      let fw := ((fixedG_arr[nodeIdx 80 s.fw0a s.fw0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fw1a s.fw1b]! : ℝ)) / (SFix * hFix)
      let fz := ((fixedG_arr[nodeIdx 80 s.fz0a s.fz0b]! : ℝ) - (fixedG_arr[nodeIdx 80 s.fz1a s.fz1b]! : ℝ)) / (SFix * hFix)
      (0 ≤ fw ∧ fw ≤ 100) ∧ (0 ≤ fz ∧ fz ≤ 100) :=
    fun s hs => ⟨(simplex_slope_bounds hs).2.2.1, (simplex_slope_bounds hs).2.2.2⟩
  unfold GP1
  exact (p1_short_step_bounds fixedG_arr hGslope h1 h2 (by linarith) (by linarith)
    (by linarith) (by linarith)).1

private lemma avg_psd_3x3 {ι : Type*} (S : Finset ι) (hS : 0 < (S.card : ℝ))
    (a0 a1 a2 w : ι → ℝ)
    (hpt : ∀ p ∈ S, ∀ y0 y1 y2 : ℝ, δFix * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
      a0 p * y0 ^ 2 + a1 p * y1 ^ 2 + a2 p * y2 ^ 2 - 2 * w p * y0 * y2 + 2 * w p * y1 * y2) :
    ∀ y0 y1 y2 : ℝ, δFix * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
      ((1 / (S.card : ℝ)) * ∑ p ∈ S, a0 p) * y0 ^ 2 +
      ((1 / (S.card : ℝ)) * ∑ p ∈ S, a1 p) * y1 ^ 2 +
      ((1 / (S.card : ℝ)) * ∑ p ∈ S, a2 p) * y2 ^ 2 -
      2 * ((1 / (S.card : ℝ)) * ∑ p ∈ S, w p) * y0 * y2 +
      2 * ((1 / (S.card : ℝ)) * ∑ p ∈ S, w p) * y1 * y2 := by
  intro y0 y1 y2
  set N : ℝ := (S.card : ℝ)
  have hsum : ∑ _p ∈ S, (δFix * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2)) ≤
      ∑ p ∈ S, (a0 p * y0 ^ 2 + a1 p * y1 ^ 2 + a2 p * y2 ^ 2 - 2 * w p * y0 * y2 + 2 * w p * y1 * y2) :=
    Finset.sum_le_sum (fun p hp => hpt p hp y0 y1 y2)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hinv_nn : 0 ≤ 1 / N := div_nonneg zero_le_one (le_of_lt hS)
  have hmul := mul_le_mul_of_nonneg_left hsum hinv_nn
  have hlhs : (1 / N) * (N * (δFix * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2))) = δFix * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) := by
    field_simp [ne_of_gt hS]
  have hrhs : (1 / N) * ∑ p ∈ S, (a0 p * y0 ^ 2 + a1 p * y1 ^ 2 + a2 p * y2 ^ 2 -
        2 * w p * y0 * y2 + 2 * w p * y1 * y2) =
      ((1 / N) * ∑ p ∈ S, a0 p) * y0 ^ 2 + ((1 / N) * ∑ p ∈ S, a1 p) * y1 ^ 2 +
      ((1 / N) * ∑ p ∈ S, a2 p) * y2 ^ 2 - 2 * ((1 / N) * ∑ p ∈ S, w p) * y0 * y2 +
      2 * ((1 / N) * ∑ p ∈ S, w p) * y1 * y2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma loss_scale_bound {c a NG NK K η B : ℝ}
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

private lemma subset_avg_gap_bound {NG NK K SG SB : ℝ}
    (hNG : 0 < NG) (hNK : 0 < NK)
    (hNG_le : NG ≤ NK) (hfrac : (NK - NG) / NK ≤ 8 / K)
    (hSG0 : 0 ≤ SG) (hSG5 : SG ≤ 5 * NG) (hSB0 : 0 ≤ SB) (hSB5 : SB ≤ 5 * (NK - NG)) :
    |(1 / NK) * (SG + SB) - (1 / NG) * SG| ≤ 40 / K := by
  have halg : (1 / NK) * (SG + SB) - (1 / NG) * SG = SB / NK - (SG / NG) * ((NK - NG) / NK) := by
    field_simp [ne_of_gt hNK, ne_of_gt hNG]; ring
  rw [halg]
  have hT1_nn : 0 ≤ SB / NK := div_nonneg hSB0 (le_of_lt hNK)
  have hT1_le : SB / NK ≤ 40 / K := by
    calc SB / NK ≤ (5 * (NK - NG)) / NK := div_le_div_of_nonneg_right hSB5 (le_of_lt hNK)
      _ = 5 * ((NK - NG) / NK) := by ring
      _ ≤ 5 * (8 / K) := mul_le_mul_of_nonneg_left hfrac (by norm_num)
      _ = 40 / K := by ring
  have hfrac_nn : 0 ≤ (NK - NG) / NK := div_nonneg (by linarith) (le_of_lt hNK)
  have hT2_nn : 0 ≤ (SG / NG) * ((NK - NG) / NK) :=
    mul_nonneg (div_nonneg hSG0 (le_of_lt hNG)) hfrac_nn
  have hSG5' : SG / NG ≤ 5 := (div_le_iff₀ hNG).mpr (by linarith)
  have hT2_le : (SG / NG) * ((NK - NG) / NK) ≤ 40 / K := by
    calc (SG / NG) * ((NK - NG) / NK)
        ≤ 5 * (8 / K) := mul_le_mul hSG5' hfrac hfrac_nn (by norm_num)
      _ = 40 / K := by ring
  rw [abs_le]; constructor <;> linarith

private lemma discrete_box_goal_coupling
    {K T t r aCard : Nat} {η M : ℝ}
    (hM_pos : 0 < M) (hη_pos : 0 < η) (hη_cube : η ^ 3 * M = 1)
    (hK10 : 10 ≤ K) (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 500)
    (hTη : (T : ℝ) * η ≤ (9 : ℝ) / 5)
    (ht : t < T) (hr : r ≤ t) (hA : aCard ≤ r)
    (GSet : Finset (Fin K × Fin K)) (hNG_pos : 0 < (GSet.card : ℝ)) :
    let wp : Fin K × Fin K → ℝ := fun p => wCoord η K t (r + 1) p.1.1
    let zp : Fin K × Fin K → ℝ := fun p => zCoord η K t (r + 1) p.2.1
    let Γ_ref : ℝ := (1 / (GSet.card : ℝ)) * ∑ p ∈ GSet, (GP1 (wp p) (zp p) - FP1 (wp p) (zp p))
    let w_avg : ℝ := (1 / (GSet.card : ℝ)) * ∑ p ∈ GSet,
      (Real.sqrt ((wp p - zp p) / 4) * (GP1 (wp p) (zp p) - FP1 (wp p) (zp p)))
    Real.sqrt ((aCard : ℝ) / M) * |Γ_ref| ≤ Real.sqrt 2 * η * w_avg := by
  dsimp only
  set wp : Fin K × Fin K → ℝ := fun p => wCoord η K t (r + 1) p.1.1
  set zp : Fin K × Fin K → ℝ := fun p => zCoord η K t (r + 1) p.2.1
  have hinvNG_nn : 0 ≤ 1 / (GSet.card : ℝ) := div_nonneg zero_le_one (le_of_lt hNG_pos)
  have hΓ_nn : 0 ≤ (1 / (GSet.card : ℝ)) * ∑ p ∈ GSet, (GP1 (wp p) (zp p) - FP1 (wp p) (zp p)) := by
    apply mul_nonneg hinvNG_nn
    apply Finset.sum_nonneg; intro p _
    exact (fp1_gp1_value_bounds (coord_inTri hη_pos hK10 hKη hTη (t := t) (r := r + 1) (by omega) (by omega) p.1.2 p.2.2)).2.2.1
  rw [_root_.abs_of_nonneg hΓ_nn]
  have hsum_cp :
      ∑ p ∈ GSet, Real.sqrt ((aCard : ℝ) / M) * (GP1 (wp p) (zp p) - FP1 (wp p) (zp p)) ≤
      ∑ p ∈ GSet, Real.sqrt 2 * η * (Real.sqrt ((wp p - zp p) / 4) * (GP1 (wp p) (zp p) - FP1 (wp p) (zp p))) := by
    apply Finset.sum_le_sum; intro p _
    have hgap_nn : 0 ≤ GP1 (wp p) (zp p) - FP1 (wp p) (zp p) :=
      (fp1_gp1_value_bounds (coord_inTri hη_pos hK10 hKη hTη (t := t) (r := r + 1) (by omega) (by omega) p.1.2 p.2.2)).2.2.1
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
    calc Real.sqrt ((aCard : ℝ) / M) * (GP1 (wp p) (zp p) - FP1 (wp p) (zp p))
        ≤ (Real.sqrt 2 * η * Real.sqrt ((wp p - zp p) / 4)) * (GP1 (wp p) (zp p) - FP1 (wp p) (zp p)) :=
          mul_le_mul_of_nonneg_right hrad hgap_nn
      _ = Real.sqrt 2 * η * (Real.sqrt ((wp p - zp p) / 4) * (GP1 (wp p) (zp p) - FP1 (wp p) (zp p))) := by ring
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_cp
  have hmul := mul_le_mul_of_nonneg_left hsum_cp hinvNG_nn
  linarith

private lemma discrete_box_goal_h00
    {K T t r : Nat} {η aM : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * (10 ^ 11 : ℝ)))
    (hK10 : 10 ≤ K) (hKr_ge : (3 * 10 ^ 8 : ℝ) ≤ (K : ℝ))
    (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 500)
    (hTη : (T : ℝ) * η ≤ (9 : ℝ) / 5)
    (ht : t < T) (hr : r ≤ t)
    (haM_le : aM ≤ (9 / 5 : ℝ) * η ^ 2)
    (hNG_pos : 0 < ((goodBox η K t r).card : ℝ))
    (hNG_le_NK : ((goodBox η K t r).card : ℝ) ≤ (K : ℝ) ^ 2)
    (hloss_frac : ((K : ℝ) ^ 2 - ((goodBox η K t r).card : ℝ)) / (K : ℝ) ^ 2 ≤ 8 / (K : ℝ))
    (a0p : Fin K × Fin K → ℝ)
    (ha0_bnd : ∀ p ∈ goodBox η K t r, 0 ≤ a0p p ∧ a0p p ≤ 15)
    (ha0_eq : ∀ p ∈ goodBox η K t r,
      FP1 (wCoord η K t (r + 1) p.1.1) (zCoord η K t (r + 1) p.2.1) -
      FP1 (wCoord η K t (r + 1) p.1.1 + 2 * η) (zCoord η K t (r + 1) p.2.1) = 2 * η * a0p p) :
    let GSet := goodBox η K t r
    let a0_avg : ℝ := (1 / (GSet.card : ℝ)) * ∑ p ∈ GSet, a0p p
    2 * η * a0_avg - (δFix * η / 2) ≤
      (FDisc η K t r - FDisc η K (t + 1) (r + 1)) -
        aM * (GDisc η K (t + 1) (r + 1) - FDisc η K (t + 1) (r + 1)) := by
  dsimp only
  set GSet := goodBox η K t r
  set NG : ℝ := (GSet.card : ℝ)
  set NK : ℝ := (K : ℝ) ^ 2
  set a0_avg : ℝ := (1 / NG) * ∑ p ∈ GSet, a0p p
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKsq_pos : (0 : ℝ) < NK := sq_pos_of_pos hKpos
  have hinvNG_nn : 0 ≤ 1 / NG := div_nonneg zero_le_one (le_of_lt hNG_pos)
  have hinvNK_nn : 0 ≤ 1 / NK := div_nonneg zero_le_one (le_of_lt hKsq_pos)
  have h2η_le : 2 * η ≤ hFix := by norm_num [hFix]; linarith
  have ha0_nn : 0 ≤ a0_avg := mul_nonneg hinvNG_nn (Finset.sum_nonneg (fun p hp => (ha0_bnd p hp).1))
  have ha0_avg_le : a0_avg ≤ 15 := by
    have hsum : ∑ p ∈ GSet, a0p p ≤ ∑ _p ∈ GSet, (15 : ℝ) := Finset.sum_le_sum (fun p hp => (ha0_bnd p hp).2)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    calc a0_avg ≤ (1 / NG) * (NG * 15) := mul_le_mul_of_nonneg_left hsum hinvNG_nn
      _ = 15 := by field_simp [ne_of_gt hNG_pos]
  let sh : Fin K × Fin K → Fin K × Fin K := fun p =>
    (⟨(p.1.1 + 1) % K, Nat.mod_lt _ (by omega)⟩, ⟨p.2.1 - 1, by omega⟩)
  have hshift_inj : Set.InjOn sh (GSet : Set (Fin K × Fin K)) := by
    intro p1 hp1 p2 hp2 heq
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    have hf1 : (p1.1.1 + 1) % K = (p2.1.1 + 1) % K := congrArg (fun q => q.1.1) heq
    have hf2 : p1.2.1 - 1 = p2.2.1 - 1 := congrArg (fun q => q.2.1) heq
    rw [Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at hf1
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hbf'_diff : FDisc η K t r - FDisc η K (t + 1) (r + 1) =
      (1 / NK) * ∑ q : Fin K × Fin K,
        (FP1 (wCoord η K t r q.1.1) (zCoord η K t r q.2.1) -
         FP1 (wCoord η K (t + 1) (r + 1) q.1.1) (zCoord η K (t + 1) (r + 1) q.2.1)) := by
    unfold FDisc; simp only [NK]; rw [Finset.sum_sub_distrib]; ring
  have hterm_nn : ∀ q : Fin K × Fin K,
      0 ≤ FP1 (wCoord η K t r q.1.1) (zCoord η K t r q.2.1) -
          FP1 (wCoord η K (t + 1) (r + 1) q.1.1) (zCoord η K (t + 1) (r + 1) q.2.1) := by
    intro q
    have hw : wCoord η K (t + 1) (r + 1) q.1.1 = wCoord η K t r q.1.1 + 2 * η := by unfold wCoord; push_cast; ring
    have hz : zCoord η K (t + 1) (r + 1) q.2.1 = zCoord η K t r q.2.1 := by unfold zCoord; push_cast; ring
    have h1 := coord_inTri hη_pos hK10 hKη hTη (t := t) (r := r) (by omega) (by omega) q.1.2 q.2.2
    have h2 := coord_inTri hη_pos hK10 hKη hTη (t := t + 1) (r := r + 1) (by omega) (by omega) q.1.2 q.2.2
    rw [hw, hz] at h2 ⊢
    exact fp1_step_2w_nonneg h1 h2 hη_pos h2η_le
  have hsum_ge : (NG / NK) * (2 * η * a0_avg) ≤ FDisc η K t r - FDisc η K (t + 1) (r + 1) := by
    rw [hbf'_diff]
    have hsub_sum : ∑ q ∈ GSet.image sh,
          (FP1 (wCoord η K t r q.1.1) (zCoord η K t r q.2.1) -
           FP1 (wCoord η K (t + 1) (r + 1) q.1.1) (zCoord η K (t + 1) (r + 1) q.2.1)) ≤
        ∑ q : Fin K × Fin K,
          (FP1 (wCoord η K t r q.1.1) (zCoord η K t r q.2.1) -
           FP1 (wCoord η K (t + 1) (r + 1) q.1.1) (zCoord η K (t + 1) (r + 1) q.2.1)) :=
      Finset.sum_le_univ_sum_of_nonneg hterm_nn
    rw [Finset.sum_image hshift_inj] at hsub_sum
    have heq_good : ∑ p ∈ GSet,
          (FP1 (wCoord η K t r (sh p).1.1) (zCoord η K t r (sh p).2.1) -
           FP1 (wCoord η K (t + 1) (r + 1) (sh p).1.1) (zCoord η K (t + 1) (r + 1) (sh p).2.1)) =
        ∑ p ∈ GSet, (2 * η * a0p p) := by
      apply Finset.sum_congr rfl; intro p hp
      have hm := (Finset.mem_filter.mp hp).2
      have hi_eq : (sh p).1.1 = p.1.1 + 1 := Nat.mod_eq_of_lt hm.1
      have hj_eq : ((sh p).2.1 : ℝ) = (p.2.1 : ℝ) - 1 := by
        change ((p.2.1 - 1 : Nat) : ℝ) = (p.2.1 : ℝ) - 1
        rw [Nat.cast_sub hm.2.1]; simp
      have hw1 : wCoord η K t r (sh p).1.1 = wCoord η K t (r + 1) p.1.1 := by
        simp only [wCoord, hi_eq]; push_cast; ring
      have hz1 : zCoord η K t r (sh p).2.1 = zCoord η K t (r + 1) p.2.1 := by
        simp only [zCoord, hj_eq]; push_cast; ring
      have hw2 : wCoord η K (t + 1) (r + 1) (sh p).1.1 = wCoord η K t (r + 1) p.1.1 + 2 * η := by
        simp only [wCoord, hi_eq]; push_cast; ring
      have hz2 : zCoord η K (t + 1) (r + 1) (sh p).2.1 = zCoord η K t (r + 1) p.2.1 := by
        simp only [zCoord, hj_eq]; push_cast; ring
      rw [hw1, hz1, hw2, hz2]
      exact ha0_eq p hp
    rw [heq_good, ← Finset.mul_sum] at hsub_sum
    have hlhs_eq : (NG / NK) * (2 * η * a0_avg) = (1 / NK) * (2 * η * ∑ p ∈ GSet, a0p p) := by
      simp only [a0_avg]; field_simp [ne_of_gt hNG_pos, ne_of_gt hKsq_pos]; ring
    rw [hlhs_eq]
    exact mul_le_mul_of_nonneg_left hsub_sum hinvNK_nn
  have hloss1 : (2 * η * a0_avg) - (NG / NK) * (2 * η * a0_avg) ≤ (240 / (K : ℝ)) * η := by
    have h1 := loss_scale_bound (c := 2) (B := 15) hKsq_pos hη_pos hKpos
      (by norm_num) ha0_nn ha0_avg_le hNG_le_NK hloss_frac
    linarith
  have hval_t1r1 := FDisc_GDisc_bounds hη_pos hK10 hKη hTη (by omega : t + 1 ≤ T) (by omega : r + 1 ≤ t + 2)
  have h95η2_nn : 0 ≤ (9 / 5 : ℝ) * η ^ 2 := mul_nonneg (by norm_num) (sq_nonneg η)
  have hloss2 : aM * (GDisc η K (t + 1) (r + 1) - FDisc η K (t + 1) (r + 1)) ≤ 9 * η ^ 2 := by
    calc aM * (GDisc η K (t + 1) (r + 1) - FDisc η K (t + 1) (r + 1))
        ≤ ((9 / 5 : ℝ) * η ^ 2) * 5 :=
          mul_le_mul haM_le hval_t1r1.2.2.2 hval_t1r1.2.2.1 h95η2_nn
      _ = 9 * η ^ 2 := by ring
  have h240K : (240 : ℝ) / (K : ℝ) ≤ (1 : ℝ) / 100000 := by
    rw [div_le_div_iff₀ hKpos (by norm_num)]; linarith
  have h9η : 9 * η ≤ (1 : ℝ) / 100000 := by linarith
  norm_num [δFix]
  nlinarith only [hsum_ge, hloss1, hloss2, h240K, h9η, hη_pos]

private lemma discrete_box_goal_h11
    {K T t r : Nat} {η aM : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * (10 ^ 11 : ℝ)))
    (hK10 : 10 ≤ K) (hKr_ge : (3 * 10 ^ 8 : ℝ) ≤ (K : ℝ))
    (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 500)
    (hTη : (T : ℝ) * η ≤ (9 : ℝ) / 5)
    (ht : t < T) (hr : r ≤ t)
    (haM_nn : 0 ≤ aM)
    (hNG_pos : 0 < ((goodBox η K t r).card : ℝ))
    (hNG_le_NK : ((goodBox η K t r).card : ℝ) ≤ (K : ℝ) ^ 2)
    (hloss_frac : ((K : ℝ) ^ 2 - ((goodBox η K t r).card : ℝ)) / (K : ℝ) ^ 2 ≤ 8 / (K : ℝ))
    (a1p : Fin K × Fin K → ℝ)
    (ha1_bnd : ∀ p ∈ goodBox η K t r, 0 ≤ a1p p ∧ a1p p ≤ 15)
    (ha1_eq : ∀ p ∈ goodBox η K t r,
      FP1 (wCoord η K t (r + 1) p.1.1) (zCoord η K t (r + 1) p.2.1) -
      FP1 (wCoord η K t (r + 1) p.1.1) (zCoord η K t (r + 1) p.2.1 + 2 * η) = 2 * η * a1p p) :
    let GSet := goodBox η K t r
    let a1_avg : ℝ := (1 / (GSet.card : ℝ)) * ∑ p ∈ GSet, a1p p
    2 * η * a1_avg - (δFix * η / 2) ≤
      (FDisc η K t (r + 1) - FDisc η K (t + 1) r) +
        aM * (GDisc η K t (r + 1) - FDisc η K t (r + 1)) := by
  dsimp only
  set GSet := goodBox η K t r
  set NG : ℝ := (GSet.card : ℝ)
  set NK : ℝ := (K : ℝ) ^ 2
  set a1_avg : ℝ := (1 / NG) * ∑ p ∈ GSet, a1p p
  set wp : Fin K × Fin K → ℝ := fun p => wCoord η K t (r + 1) p.1.1
  set zp : Fin K × Fin K → ℝ := fun p => zCoord η K t (r + 1) p.2.1
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKsq_pos : (0 : ℝ) < NK := sq_pos_of_pos hKpos
  have hinvNG_nn : 0 ≤ 1 / NG := div_nonneg zero_le_one (le_of_lt hNG_pos)
  have hinvNK_nn : 0 ≤ 1 / NK := div_nonneg zero_le_one (le_of_lt hKsq_pos)
  have h2η_le : 2 * η ≤ hFix := by norm_num [hFix]; linarith
  have ha1_nn : 0 ≤ a1_avg := mul_nonneg hinvNG_nn (Finset.sum_nonneg (fun p hp => (ha1_bnd p hp).1))
  have ha1_avg_le : a1_avg ≤ 15 := by
    have hsum : ∑ p ∈ GSet, a1p p ≤ ∑ _p ∈ GSet, (15 : ℝ) := Finset.sum_le_sum (fun p hp => (ha1_bnd p hp).2)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    calc a1_avg ≤ (1 / NG) * (NG * 15) := mul_le_mul_of_nonneg_left hsum hinvNG_nn
      _ = 15 := by field_simp [ne_of_gt hNG_pos]
  have hfb'_diff : FDisc η K t (r + 1) - FDisc η K (t + 1) r =
      (1 / NK) * ∑ p : Fin K × Fin K, (FP1 (wp p) (zp p) - FP1 (wp p) (zp p + 2 * η)) := by
    unfold FDisc; simp only [NK]; rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; apply Finset.sum_congr rfl; intro p _
    have hw : wCoord η K (t + 1) r p.1.1 = wp p := by simp only [wCoord, wp]; push_cast; ring
    have hz : zCoord η K (t + 1) r p.2.1 = zp p + 2 * η := by simp only [zCoord, zp]; push_cast; ring
    rw [hw, hz]
  have hterm_nn : ∀ p : Fin K × Fin K, 0 ≤ FP1 (wp p) (zp p) - FP1 (wp p) (zp p + 2 * η) := by
    intro p
    have hw : wCoord η K (t + 1) r p.1.1 = wp p := by simp only [wCoord, wp]; push_cast; ring
    have hz : zCoord η K (t + 1) r p.2.1 = zp p + 2 * η := by simp only [zCoord, zp]; push_cast; ring
    have h1 := coord_inTri hη_pos hK10 hKη hTη (t := t) (r := r + 1) (by omega) (by omega) p.1.2 p.2.2
    have h2 : inTri (wp p) (zp p + 2 * η) := by
      rw [← hw, ← hz]; exact coord_inTri hη_pos hK10 hKη hTη (t := t + 1) (r := r) (by omega) (by omega) p.1.2 p.2.2
    exact fp1_step_2z_nonneg h1 h2 hη_pos h2η_le
  have hsum_ge : (NG / NK) * (2 * η * a1_avg) ≤ FDisc η K t (r + 1) - FDisc η K (t + 1) r := by
    rw [hfb'_diff]
    have hsub_sum : ∑ p ∈ GSet, (FP1 (wp p) (zp p) - FP1 (wp p) (zp p + 2 * η)) ≤
        ∑ p : Fin K × Fin K, (FP1 (wp p) (zp p) - FP1 (wp p) (zp p + 2 * η)) :=
      Finset.sum_le_univ_sum_of_nonneg hterm_nn
    have heq_good : ∑ p ∈ GSet, (FP1 (wp p) (zp p) - FP1 (wp p) (zp p + 2 * η)) =
        ∑ p ∈ GSet, (2 * η * a1p p) :=
      Finset.sum_congr rfl (fun p hp => ha1_eq p hp)
    rw [heq_good, ← Finset.mul_sum] at hsub_sum
    have hlhs_eq : (NG / NK) * (2 * η * a1_avg) = (1 / NK) * (2 * η * ∑ p ∈ GSet, a1p p) := by
      simp only [a1_avg]; field_simp [ne_of_gt hNG_pos, ne_of_gt hKsq_pos]; ring
    rw [hlhs_eq]
    exact mul_le_mul_of_nonneg_left hsub_sum hinvNK_nn
  have hloss1 : (2 * η * a1_avg) - (NG / NK) * (2 * η * a1_avg) ≤ (240 / (K : ℝ)) * η := by
    have h1 := loss_scale_bound (c := 2) (B := 15) hKsq_pos hη_pos hKpos
      (by norm_num) ha1_nn ha1_avg_le hNG_le_NK hloss_frac
    linarith
  have hval_tr1 := FDisc_GDisc_bounds hη_pos hK10 hKη hTη (by omega : t ≤ T) (by omega : r + 1 ≤ t + 1)
  have hbonus : 0 ≤ aM * (GDisc η K t (r + 1) - FDisc η K t (r + 1)) :=
    mul_nonneg haM_nn hval_tr1.2.2.1
  have h240K : (240 : ℝ) / (K : ℝ) ≤ (1 : ℝ) / 100000 := by
    rw [div_le_div_iff₀ hKpos (by norm_num)]; linarith
  norm_num [δFix]
  nlinarith only [hsum_ge, hloss1, hbonus, h240K, hη_pos]

private lemma discrete_box_goal_h22
    {K T t r : Nat} {η aM : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * (10 ^ 11 : ℝ)))
    (hK10 : 10 ≤ K) (hKr_ge : (3 * 10 ^ 8 : ℝ) ≤ (K : ℝ))
    (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 500)
    (hTη : (T : ℝ) * η ≤ (9 : ℝ) / 5)
    (ht : t < T) (hr : r ≤ t)
    (haM_le : aM ≤ (9 / 5 : ℝ) * η ^ 2)
    (hNG_pos : 0 < ((goodBox η K t r).card : ℝ))
    (hNG_le_NK : ((goodBox η K t r).card : ℝ) ≤ (K : ℝ) ^ 2)
    (hloss_frac : ((K : ℝ) ^ 2 - ((goodBox η K t r).card : ℝ)) / (K : ℝ) ^ 2 ≤ 8 / (K : ℝ))
    (a2p : Fin K × Fin K → ℝ)
    (ha2_bnd : ∀ p ∈ goodBox η K t r, 0 ≤ a2p p ∧ a2p p ≤ 200)
    (ha2_eq : ∀ p ∈ goodBox η K t r,
      GP1 (wCoord η K t (r + 1) p.1.1) (zCoord η K t (r + 1) p.2.1) -
      GP1 (wCoord η K t (r + 1) p.1.1 + η) (zCoord η K t (r + 1) p.2.1 + η) = η * a2p p) :
    let GSet := goodBox η K t r
    let a2_avg : ℝ := (1 / (GSet.card : ℝ)) * ∑ p ∈ GSet, a2p p
    η * a2_avg - (δFix * η / 2) ≤
      (GDisc η K t (r + 1) - GDisc η K (t + 1) (r + 1)) -
        (2 * aM) * |(GDisc η K t (r + 1) - GDisc η K (t + 1) (r + 1)) -
          (FDisc η K t (r + 1) - FDisc η K (t + 1) (r + 1))| := by
  dsimp only
  set GSet := goodBox η K t r
  set NG : ℝ := (GSet.card : ℝ)
  set NK : ℝ := (K : ℝ) ^ 2
  set a2_avg : ℝ := (1 / NG) * ∑ p ∈ GSet, a2p p
  set wp : Fin K × Fin K → ℝ := fun p => wCoord η K t (r + 1) p.1.1
  set zp : Fin K × Fin K → ℝ := fun p => zCoord η K t (r + 1) p.2.1
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKsq_pos : (0 : ℝ) < NK := sq_pos_of_pos hKpos
  have hinvNG_nn : 0 ≤ 1 / NG := div_nonneg zero_le_one (le_of_lt hNG_pos)
  have hinvNK_nn : 0 ≤ 1 / NK := div_nonneg zero_le_one (le_of_lt hKsq_pos)
  have h2η_le : 2 * η ≤ hFix := by norm_num [hFix]; linarith
  have ha2_nn : 0 ≤ a2_avg := mul_nonneg hinvNG_nn (Finset.sum_nonneg (fun p hp => (ha2_bnd p hp).1))
  have ha2_avg_le : a2_avg ≤ 200 := by
    have hsum : ∑ p ∈ GSet, a2p p ≤ ∑ _p ∈ GSet, (200 : ℝ) := Finset.sum_le_sum (fun p hp => (ha2_bnd p hp).2)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    calc a2_avg ≤ (1 / NG) * (NG * 200) := mul_le_mul_of_nonneg_left hsum hinvNG_nn
      _ = 200 := by field_simp [ne_of_gt hNG_pos]
  have hgg'_diff : GDisc η K t (r + 1) - GDisc η K (t + 1) (r + 1) =
      (1 / NK) * ∑ p : Fin K × Fin K, (GP1 (wp p) (zp p) - GP1 (wp p + η) (zp p + η)) := by
    unfold GDisc; simp only [NK]; rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; apply Finset.sum_congr rfl; intro p _
    have hw : wCoord η K (t + 1) (r + 1) p.1.1 = wp p + η := by simp only [wCoord, wp]; push_cast; ring
    have hz : zCoord η K (t + 1) (r + 1) p.2.1 = zp p + η := by simp only [zCoord, zp]; push_cast; ring
    rw [hw, hz]
  have hterm_nn : ∀ p : Fin K × Fin K, 0 ≤ GP1 (wp p) (zp p) - GP1 (wp p + η) (zp p + η) := by
    intro p
    have hw : wCoord η K (t + 1) (r + 1) p.1.1 = wp p + η := by simp only [wCoord, wp]; push_cast; ring
    have hz : zCoord η K (t + 1) (r + 1) p.2.1 = zp p + η := by simp only [zCoord, zp]; push_cast; ring
    have h1 := coord_inTri hη_pos hK10 hKη hTη (t := t) (r := r + 1) (by omega) (by omega) p.1.2 p.2.2
    have h2 : inTri (wp p + η) (zp p + η) := by
      rw [← hw, ← hz]; exact coord_inTri hη_pos hK10 hKη hTη (t := t + 1) (r := r + 1) (by omega) (by omega) p.1.2 p.2.2
    exact gp1_step_wz_nonneg h1 h2 hη_pos h2η_le
  have hsum_ge : (NG / NK) * (η * a2_avg) ≤ GDisc η K t (r + 1) - GDisc η K (t + 1) (r + 1) := by
    rw [hgg'_diff]
    have hsub_sum : ∑ p ∈ GSet, (GP1 (wp p) (zp p) - GP1 (wp p + η) (zp p + η)) ≤
        ∑ p : Fin K × Fin K, (GP1 (wp p) (zp p) - GP1 (wp p + η) (zp p + η)) :=
      Finset.sum_le_univ_sum_of_nonneg hterm_nn
    have heq_good : ∑ p ∈ GSet, (GP1 (wp p) (zp p) - GP1 (wp p + η) (zp p + η)) =
        ∑ p ∈ GSet, (η * a2p p) :=
      Finset.sum_congr rfl (fun p hp => ha2_eq p hp)
    rw [heq_good, ← Finset.mul_sum] at hsub_sum
    have hlhs_eq : (NG / NK) * (η * a2_avg) = (1 / NK) * (η * ∑ p ∈ GSet, a2p p) := by
      simp only [a2_avg]; field_simp [ne_of_gt hNG_pos, ne_of_gt hKsq_pos]; ring
    rw [hlhs_eq]
    exact mul_le_mul_of_nonneg_left hsub_sum hinvNK_nn
  have hloss1 : (η * a2_avg) - (NG / NK) * (η * a2_avg) ≤ (1600 / (K : ℝ)) * η := by
    have h1 := loss_scale_bound (c := 1) (B := 200) hKsq_pos hη_pos hKpos
      (by norm_num) ha2_nn ha2_avg_le hNG_le_NK hloss_frac
    linarith
  have hstep := disc_step_mono_lip hη_pos hK10 hKη hTη ht hr
  have hdiff_abs : |(GDisc η K t (r + 1) - GDisc η K (t + 1) (r + 1)) -
      (FDisc η K t (r + 1) - FDisc η K (t + 1) (r + 1))| ≤ 200 * η := by
    rw [abs_le]; constructor <;> linarith [hstep.2.1.1, hstep.2.1.2, hstep.2.2.2.1.1, hstep.2.2.2.1.2]
  have h185η2_nn : 0 ≤ (18 / 5 : ℝ) * η ^ 2 := mul_nonneg (by norm_num) (sq_nonneg η)
  have hloss2 : (2 * aM) * |(GDisc η K t (r + 1) - GDisc η K (t + 1) (r + 1)) -
      (FDisc η K t (r + 1) - FDisc η K (t + 1) (r + 1))| ≤ 720 * η ^ 3 := by
    have h2AM : 2 * aM ≤ (18 / 5 : ℝ) * η ^ 2 := by linarith
    calc (2 * aM) * |(GDisc η K t (r + 1) - GDisc η K (t + 1) (r + 1)) -
            (FDisc η K t (r + 1) - FDisc η K (t + 1) (r + 1))|
        ≤ ((18 / 5 : ℝ) * η ^ 2) * (200 * η) :=
          mul_le_mul h2AM hdiff_abs (abs_nonneg _) h185η2_nn
      _ = 720 * η ^ 3 := by ring
  have h1600K : (1600 : ℝ) / (K : ℝ) ≤ (1 : ℝ) / 100000 := by
    rw [div_le_div_iff₀ hKpos (by norm_num)]; linarith
  have h720η2 : 720 * η ^ 2 ≤ (1 : ℝ) / 100000 := by nlinarith only [hη_pos, hη_le]
  norm_num [δFix]
  nlinarith only [hsum_ge, hloss1, hloss2, h1600K, h720η2, hη_pos]

private lemma discrete_box_goal_hgap
    {K T t r : Nat} {η sqrtAM : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * (10 ^ 11 : ℝ)))
    (hK10 : 10 ≤ K) (hKr_ge : (3 * 10 ^ 8 : ℝ) ≤ (K : ℝ))
    (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 500)
    (hTη : (T : ℝ) * η ≤ (9 : ℝ) / 5)
    (ht : t < T) (hr : r ≤ t)
    (hsqrtAM_le : sqrtAM ≤ 2 * η)
    (hG_add_bad : (goodBox η K t r).card + (Finset.univ \ goodBox η K t r).card = K * K)
    (hNG_pos : 0 < ((goodBox η K t r).card : ℝ))
    (hNG_le_NK : ((goodBox η K t r).card : ℝ) ≤ (K : ℝ) ^ 2)
    (hloss_frac : ((K : ℝ) ^ 2 - ((goodBox η K t r).card : ℝ)) / (K : ℝ) ^ 2 ≤ 8 / (K : ℝ)) :
    let GSet := goodBox η K t r
    let wp : Fin K × Fin K → ℝ := fun p => wCoord η K t (r + 1) p.1.1
    let zp : Fin K × Fin K → ℝ := fun p => zCoord η K t (r + 1) p.2.1
    let Γ_ref : ℝ := (1 / (GSet.card : ℝ)) * ∑ p ∈ GSet, (GP1 (wp p) (zp p) - FP1 (wp p) (zp p))
    sqrtAM * max |(GDisc η K (t + 1) (r + 1) - FDisc η K (t + 1) (r + 1)) - Γ_ref|
                 |(GDisc η K t (r + 1) - FDisc η K t (r + 1)) - Γ_ref| ≤ δFix * η / 4 := by
  dsimp only
  set GSet := goodBox η K t r
  set NG : ℝ := (GSet.card : ℝ)
  set NK : ℝ := (K : ℝ) ^ 2
  set wp : Fin K × Fin K → ℝ := fun p => wCoord η K t (r + 1) p.1.1
  set zp : Fin K × Fin K → ℝ := fun p => zCoord η K t (r + 1) p.2.1
  set gp_fn : Fin K × Fin K → ℝ := fun p => GP1 (wp p) (zp p) - FP1 (wp p) (zp p)
  set SG : ℝ := ∑ p ∈ GSet, gp_fn p
  set SB : ℝ := ∑ p ∈ Finset.univ \ GSet, gp_fn p
  set Γ_ref : ℝ := (1 / NG) * SG
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKsq_pos : (0 : ℝ) < NK := sq_pos_of_pos hKpos
  have hgp_bnd : ∀ p : Fin K × Fin K, 0 ≤ gp_fn p ∧ gp_fn p ≤ 5 := fun p =>
    (fp1_gp1_value_bounds (coord_inTri hη_pos hK10 hKη hTη (t := t) (r := r + 1) (by omega) (by omega) p.1.2 p.2.2)).2.2
  have hgf_eq : GDisc η K t (r + 1) - FDisc η K t (r + 1) = (1 / NK) * (SG + SB) := by
    have h1 : GDisc η K t (r + 1) - FDisc η K t (r + 1) = (1 / NK) * ∑ p : Fin K × Fin K, gp_fn p := by
      unfold GDisc FDisc; simp only [NK, gp_fn, wp, zp]; rw [Finset.sum_sub_distrib]; ring
    have hsplit : ∑ p : Fin K × Fin K, gp_fn p = SG + SB := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ GSet)]
    rw [h1, hsplit]
  have hSG_nn : 0 ≤ SG := Finset.sum_nonneg (fun p _ => (hgp_bnd p).1)
  have hSB_nn : 0 ≤ SB := Finset.sum_nonneg (fun p _ => (hgp_bnd p).1)
  have hSG_le : SG ≤ 5 * NG := by
    have h1 : SG ≤ ∑ _p ∈ GSet, (5 : ℝ) := Finset.sum_le_sum (fun p _ => (hgp_bnd p).2)
    rw [Finset.sum_const, nsmul_eq_mul] at h1; linarith
  have hSB_le : SB ≤ 5 * (NK - NG) := by
    have h1 : SB ≤ ∑ _p ∈ Finset.univ \ GSet, (5 : ℝ) := Finset.sum_le_sum (fun p _ => (hgp_bnd p).2)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard_b : ((Finset.univ \ GSet).card : ℝ) = NK - NG := by
      have : (GSet.card : ℝ) + ((Finset.univ \ GSet).card : ℝ) = (K : ℝ) * (K : ℝ) := by exact_mod_cast hG_add_bad
      simp only [NK, NG, sq]; linarith
    rw [hcard_b] at h1; linarith
  have hgf_sub_Γ : |(GDisc η K t (r + 1) - FDisc η K t (r + 1)) - Γ_ref| ≤ 40 / (K : ℝ) := by
    rw [hgf_eq]; exact subset_avg_gap_bound hNG_pos hKsq_pos hNG_le_NK hloss_frac hSG_nn hSG_le hSB_nn hSB_le
  have hstep := disc_step_mono_lip hη_pos hK10 hKη hTη ht hr
  have hdiff_abs : |(GDisc η K (t + 1) (r + 1) - FDisc η K (t + 1) (r + 1)) -
      (GDisc η K t (r + 1) - FDisc η K t (r + 1))| ≤ 200 * η := by
    rw [abs_le]; constructor <;> linarith [hstep.2.1.1, hstep.2.1.2, hstep.2.2.2.1.1, hstep.2.2.2.1.2]
  have hg'f'_sub_Γ : |(GDisc η K (t + 1) (r + 1) - FDisc η K (t + 1) (r + 1)) - Γ_ref| ≤ 200 * η + 40 / (K : ℝ) := by
    calc |(GDisc η K (t + 1) (r + 1) - FDisc η K (t + 1) (r + 1)) - Γ_ref|
        = |((GDisc η K (t + 1) (r + 1) - FDisc η K (t + 1) (r + 1)) - (GDisc η K t (r + 1) - FDisc η K t (r + 1))) +
           ((GDisc η K t (r + 1) - FDisc η K t (r + 1)) - Γ_ref)| := by ring_nf
      _ ≤ |(GDisc η K (t + 1) (r + 1) - FDisc η K (t + 1) (r + 1)) - (GDisc η K t (r + 1) - FDisc η K t (r + 1))| +
          |(GDisc η K t (r + 1) - FDisc η K t (r + 1)) - Γ_ref| := abs_add_le _ _
      _ ≤ 200 * η + 40 / (K : ℝ) := add_le_add hdiff_abs hgf_sub_Γ
  have hmax_le : max |(GDisc η K (t + 1) (r + 1) - FDisc η K (t + 1) (r + 1)) - Γ_ref|
      |(GDisc η K t (r + 1) - FDisc η K t (r + 1)) - Γ_ref| ≤ 200 * η + 40 / (K : ℝ) :=
    max_le hg'f'_sub_Γ (by linarith)
  have h40K : (40 : ℝ) / (K : ℝ) ≤ (1 : ℝ) / 1000000 := by
    rw [div_le_div_iff₀ hKpos (by norm_num)]; linarith
  have h200η : 200 * η ≤ (1 : ℝ) / 1000000 := by linarith
  have hmax_small : max |(GDisc η K (t + 1) (r + 1) - FDisc η K (t + 1) (r + 1)) - Γ_ref|
      |(GDisc η K t (r + 1) - FDisc η K t (r + 1)) - Γ_ref| ≤ (1 : ℝ) / 100000 := by linarith
  calc sqrtAM *
          max |(GDisc η K (t + 1) (r + 1) - FDisc η K (t + 1) (r + 1)) - Γ_ref|
              |(GDisc η K t (r + 1) - FDisc η K t (r + 1)) - Γ_ref|
      ≤ (2 * η) * ((1 : ℝ) / 100000) :=
        mul_le_mul hsqrtAM_le hmax_small (le_trans (abs_nonneg _) (le_max_left _ _)) (by linarith)
    _ ≤ δFix * η / 4 := by norm_num [δFix]; linarith

/-- **DISCRETE-BOX SEAM-AVERAGING & FINITE-`M` PERTURBATION BUDGET THEOREM (Pure Standard Axioms + `P1WitnessData`):**
    For `M ≥ 10^{34}`, `η = M^{-1/3}`, `K = ⌊(1/500)/η⌋ - 4`, `T ≤ (9/5) M^{1/3}`, `t < T`, `r ≤ t`,
    and any collision subset `A` with `A.card ≤ r`, constructs the averaged 3×3 certified PDE matrix
    `(a0_avg, a1_avg, a2_avg, w_avg)` and reference gap `Γ_ref` satisfying ALL hypotheses of
    `physical_one_query_fixed_of_3x3_psd`! -/
theorem discrete_box_fixed_budgets {Y : Type*} [Fintype Y] [Nonempty Y]
    {K T t r : Nat} {η : ℝ}
    (hM_big : (10 ^ 34 : ℝ) ≤ (Fintype.card Y : ℝ))
    (hη_pos : 0 < η)
    (hη_cube : η ^ 3 * (Fintype.card Y : ℝ) = 1)
    (hη_le : η ≤ 1 / (2 * (10 ^ 11 : ℝ)))
    (hK_ge : 3 * 10 ^ 8 ≤ K)
    (hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 500)
    (hTη : (T : ℝ) * η ≤ (9 : ℝ) / 5)
    (ht : t < T) (hr : r ≤ t)
    (A : Finset Y) (hA : A.card ≤ r) :
    let b := FDisc η K t r
    let f := FDisc η K t (r + 1)
    let g := GDisc η K t (r + 1)
    let b' := FDisc η K (t + 1) r
    let f' := FDisc η K (t + 1) (r + 1)
    let g' := GDisc η K (t + 1) (r + 1)
    ∃ a0 a1 a2 w_pt Γ_ref : ℝ,
      (∀ y0 y1 y2 : ℝ, δFix * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
        a0 * y0 ^ 2 + a1 * y1 ^ 2 + a2 * y2 ^ 2 - 2 * w_pt * y0 * y2 + 2 * w_pt * y1 * y2) ∧
      (Real.sqrt ((A.card : ℝ) / (Fintype.card Y : ℝ)) * |Γ_ref| ≤ Real.sqrt 2 * η * w_pt) ∧
      (2 * η * a0 - (δFix * η / 2) ≤ (b - f') - ((A.card : ℝ) / (Fintype.card Y : ℝ)) * (g' - f')) ∧
      (2 * η * a1 - (δFix * η / 2) ≤ (f - b') + ((A.card : ℝ) / (Fintype.card Y : ℝ)) * (g - f)) ∧
      (η * a2 - (δFix * η / 2) ≤ (g - g') - (2 * (A.card : ℝ) / (Fintype.card Y : ℝ)) * |(g - g') - (f - f')|) ∧
      (Real.sqrt ((A.card : ℝ) / (Fintype.card Y : ℝ)) * max |(g' - f') - Γ_ref| |(g - f) - Γ_ref| ≤ δFix * η / 4) := by
  classical
  dsimp only
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := by linarith
  have hK10 : 10 ≤ K := by omega
  have hKr_ge : (3 * 10 ^ 8 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKsq_pos : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hKpos
  let wp : Fin K × Fin K → ℝ := fun p => wCoord η K t (r + 1) p.1.1
  let zp : Fin K × Fin K → ℝ := fun p => zCoord η K t (r + 1) p.2.1
  let GSet : Finset (Fin K × Fin K) := goodBox η K t r
  have hbad_card : (Finset.univ \ GSet).card ≤ 8 * K := bad_box_card_le hη_pos hK10 hKη hr
  set NG : ℝ := (GSet.card : ℝ)
  set NK : ℝ := (K : ℝ) ^ 2
  have hG_add_bad : GSet.card + (Finset.univ \ GSet).card = K * K := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ GSet)
    have h2 : (Finset.univ : Finset (Fin K × Fin K)).card = K * K := by simp
    omega
  have hNK_sub_NG : NK - NG ≤ 8 * (K : ℝ) := by
    have h1 : NK - NG = ((Finset.univ \ GSet).card : ℝ) := by
      have : (GSet.card : ℝ) + ((Finset.univ \ GSet).card : ℝ) = (K : ℝ) * (K : ℝ) := by exact_mod_cast hG_add_bad
      simp only [NK, NG, sq]; linarith
    have h2 : ((Finset.univ \ GSet).card : ℝ) ≤ 8 * (K : ℝ) := by exact_mod_cast hbad_card
    linarith
  have hNG_le_NK : NG ≤ NK := by
    have : GSet.card ≤ K * K := by omega
    have : (GSet.card : ℝ) ≤ (K : ℝ) * (K : ℝ) := by exact_mod_cast this
    simpa [NG, NK, sq] using this
  have hNG_pos : 0 < NG := by nlinarith only [hNK_sub_NG, hKr_ge, show NK = (K : ℝ) ^ 2 from rfl]
  have hloss_frac : (NK - NG) / NK ≤ 8 / (K : ℝ) := by
    rw [div_le_div_iff₀ hKsq_pos hKpos]; nlinarith only [hNK_sub_NG, hKpos, show NK = (K : ℝ) ^ 2 from rfl]
  have hgood_ex : ∀ p : Fin K × Fin K, p ∈ GSet →
      ∃ a : ℝ × ℝ × ℝ,
        let w_pt : ℝ := Real.sqrt ((wp p - zp p) / 4) * (GP1 (wp p) (zp p) - FP1 (wp p) (zp p))
        (0 ≤ a.1 ∧ a.1 ≤ 15) ∧ (0 ≤ a.2.1 ∧ a.2.1 ≤ 15) ∧ (0 ≤ a.2.2 ∧ a.2.2 ≤ 200) ∧
        (FP1 (wp p) (zp p) - FP1 (wp p + 2 * η) (zp p) = 2 * η * a.1) ∧
        (FP1 (wp p) (zp p) - FP1 (wp p) (zp p + 2 * η) = 2 * η * a.2.1) ∧
        (GP1 (wp p) (zp p) - GP1 (wp p + η) (zp p + η) = η * a.2.2) ∧
        (∀ y0 y1 y2 : ℝ, δFix * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
          a.1 * y0 ^ 2 + a.2.1 * y1 ^ 2 + a.2.2 * y2 ^ 2 - 2 * w_pt * y0 * y2 + 2 * w_pt * y1 * y2) := by
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).2
    have hT := coord_inTri hη_pos hK10 hKη hTη (t := t) (r := r + 1) (by omega) (by omega) p.1.2 p.2.2
    have hzw2 : zp p + 2 * η ≤ wp p := by
      simp only [wp, zp, wCoord, zCoord]
      have hjr : (p.2.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast p.2.2
      have hdiff : ((t + (r + 1) + 2 * K + 2 + p.1.1 : Nat) : ℝ) - ((t : ℝ) - ((r + 1 : Nat) : ℝ) + (K : ℝ) + (p.2.1 : ℝ)) ≥ 2 := by
        push_cast; linarith
      nlinarith only [hdiff, hη_pos]
    have hsum2 : wp p + zp p + 2 * η ≤ 2 * TFix := by
      simp only [wp, zp, wCoord, zCoord]
      have htr : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
      have hir : (p.1.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast p.1.2
      have hjr : (p.2.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast p.2.2
      have hKη' : ((K : ℝ) + 4) * η ≤ (1 : ℝ) / 500 := by push_cast at hKη; exact hKη
      have hsum_le : ((t + (r + 1) + 2 * K + 2 + p.1.1 : Nat) : ℝ) + ((t : ℝ) - ((r + 1 : Nat) : ℝ) + (K : ℝ) + (p.2.1 : ℝ)) + 2 ≤
          2 * (T : ℝ) + 5 * (K : ℝ) := by push_cast; linarith
      have hmul : (((t + (r + 1) + 2 * K + 2 + p.1.1 : Nat) : ℝ) + ((t : ℝ) - ((r + 1 : Nat) : ℝ) + (K : ℝ) + (p.2.1 : ℝ)) + 2) * η ≤
          (2 * (T : ℝ) + 5 * (K : ℝ)) * η := mul_le_mul_of_nonneg_right hsum_le (le_of_lt hη_pos)
      push_cast at hmul ⊢
      norm_num [TFix]; nlinarith only [hmul, hTη, hKη', hη_pos]
    exact nonseam_four_point_real hη_pos hT.1 hzw2 hsum2 hmem.2.2.1 hmem.2.2.2.1 hmem.2.2.2.2
  let a0p : Fin K × Fin K → ℝ := fun p => if hp : p ∈ GSet then (hgood_ex p hp).choose.1 else 0
  let a1p : Fin K × Fin K → ℝ := fun p => if hp : p ∈ GSet then (hgood_ex p hp).choose.2.1 else 0
  let a2p : Fin K × Fin K → ℝ := fun p => if hp : p ∈ GSet then (hgood_ex p hp).choose.2.2 else 0
  let wptp : Fin K × Fin K → ℝ := fun p =>
    Real.sqrt ((wp p - zp p) / 4) * (GP1 (wp p) (zp p) - FP1 (wp p) (zp p))
  have ha0_bnd : ∀ p ∈ GSet, 0 ≤ a0p p ∧ a0p p ≤ 15 := fun p hp => by
    simp only [a0p, hp, ↓reduceDIte]; exact (hgood_ex p hp).choose_spec.1
  have ha1_bnd : ∀ p ∈ GSet, 0 ≤ a1p p ∧ a1p p ≤ 15 := fun p hp => by
    simp only [a1p, hp, ↓reduceDIte]; exact (hgood_ex p hp).choose_spec.2.1
  have ha2_bnd : ∀ p ∈ GSet, 0 ≤ a2p p ∧ a2p p ≤ 200 := fun p hp => by
    simp only [a2p, hp, ↓reduceDIte]; exact (hgood_ex p hp).choose_spec.2.2.1
  have ha0_eq : ∀ p ∈ GSet, FP1 (wp p) (zp p) - FP1 (wp p + 2 * η) (zp p) = 2 * η * a0p p := fun p hp => by
    simp only [a0p, hp, ↓reduceDIte]; exact (hgood_ex p hp).choose_spec.2.2.2.1
  have ha1_eq : ∀ p ∈ GSet, FP1 (wp p) (zp p) - FP1 (wp p) (zp p + 2 * η) = 2 * η * a1p p := fun p hp => by
    simp only [a1p, hp, ↓reduceDIte]; exact (hgood_ex p hp).choose_spec.2.2.2.2.1
  have ha2_eq : ∀ p ∈ GSet, GP1 (wp p) (zp p) - GP1 (wp p + η) (zp p + η) = η * a2p p := fun p hp => by
    simp only [a2p, hp, ↓reduceDIte]; exact (hgood_ex p hp).choose_spec.2.2.2.2.2.1
  have hpt_psd : ∀ p ∈ GSet, ∀ y0 y1 y2 : ℝ, δFix * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) ≤
      a0p p * y0 ^ 2 + a1p p * y1 ^ 2 + a2p p * y2 ^ 2 - 2 * wptp p * y0 * y2 + 2 * wptp p * y1 * y2 := by
    intro p hp y0 y1 y2
    simpa only [a0p, a1p, a2p, wptp, hp, ↓reduceDIte] using (hgood_ex p hp).choose_spec.2.2.2.2.2.2 y0 y1 y2
  have hA_le_T : (A.card : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : A.card ≤ T)
  have hAM_nn : 0 ≤ (A.card : ℝ) / M := div_nonneg (Nat.cast_nonneg A.card) (le_of_lt hM_pos)
  have hAM_le : (A.card : ℝ) / M ≤ (9 / 5 : ℝ) * η ^ 2 := by
    have h1 : (A.card : ℝ) / M = ((A.card : ℝ) * η) * η ^ 2 := by
      have : (1 : ℝ) / M = η ^ 3 := by rw [div_eq_iff (ne_of_gt hM_pos)]; linarith
      calc (A.card : ℝ) / M = (A.card : ℝ) * (1 / M) := by ring
        _ = (A.card : ℝ) * η ^ 3 := by rw [this]
        _ = ((A.card : ℝ) * η) * η ^ 2 := by ring
    rw [h1]
    have h2 : (A.card : ℝ) * η ≤ (9 / 5 : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hA_le_T (le_of_lt hη_pos)) hTη
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg η)
  have hsqrtAM_le : Real.sqrt ((A.card : ℝ) / M) ≤ 2 * η := by
    have h1 : (A.card : ℝ) / M ≤ (2 * η) ^ 2 := by nlinarith only [hAM_le, sq_nonneg η]
    calc Real.sqrt ((A.card : ℝ) / M) ≤ Real.sqrt ((2 * η) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 2 * η := Real.sqrt_sq (by linarith)
  refine ⟨(1 / NG) * ∑ p ∈ GSet, a0p p, (1 / NG) * ∑ p ∈ GSet, a1p p,
          (1 / NG) * ∑ p ∈ GSet, a2p p, (1 / NG) * ∑ p ∈ GSet, wptp p,
          (1 / NG) * ∑ p ∈ GSet, (GP1 (wp p) (zp p) - FP1 (wp p) (zp p)),
    avg_psd_3x3 GSet hNG_pos a0p a1p a2p wptp hpt_psd,
    discrete_box_goal_coupling hM_pos hη_pos hη_cube hK10 hKη hTη ht hr hA GSet hNG_pos,
    discrete_box_goal_h00 hη_pos hη_le hK10 hKr_ge hKη hTη ht hr hAM_le hNG_pos hNG_le_NK hloss_frac a0p ha0_bnd ha0_eq,
    discrete_box_goal_h11 hη_pos hη_le hK10 hKr_ge hKη hTη ht hr hAM_nn hNG_pos hNG_le_NK hloss_frac a1p ha1_bnd ha1_eq,
    ?_,
    discrete_box_goal_hgap hη_pos hη_le hK10 hKr_ge hKη hTη ht hr hsqrtAM_le hG_add_bad hNG_pos hNG_le_NK hloss_frac⟩
  have h22 := discrete_box_goal_h22 hη_pos hη_le hK10 hKr_ge hKη hTη ht hr hAM_le hNG_pos hNG_le_NK hloss_frac a2p ha2_bnd ha2_eq
  simpa only [mul_div_assoc] using h22

/-! ### Part 5: Hypothesis-Free Fixed-Time Exact-Constant QROM Collision Bound -/

/-- Hypothesis-free fixed-time `1.800 * |Y|^{1/3}` QROM collision bound:
    for every finite ancilla `A`, finite domain `X`, finite output alphabet `Y` with
    `|Y| ≥ 10^{34}` (covering `n`-bit output QROM for `n ≥ 113`, including `n = 256`),
    every balanced XOR-type `±1`-character family `χ`, every initial algorithm unitary `U_init`,
    every sequence of algorithm unitaries `U t`, every normalized initial state `v₀`,
    and every query count `T ≤ (1800 / 1000) * |Y|^(1/3)`:
      `globalExp (globalCompPot (fun D => if has2Coll D then 1 else 0))`
      `  (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤ 9994154 / 10000000` (`< 1`).
    Proved in pure standard axioms (`[propext, Classical.choice, Quot.sound]`, zero `Lean.ofReduceBool`, zero `sorry`). -/
theorem unconditional_fixed_time_1800_collision_bound
    {A X Y : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (hM_big : (10 ^ 34 : ℝ) ≤ (Fintype.card Y : ℝ))
    (χ : Y → Y → ℝ)
    (hχ_sq : ∀ c y : Y, χ c y ^ 2 = 1)
    (hχ_bal : ∀ c : Y, (∀ y : Y, χ c y = 1) ∨ (∑ y : Y, χ c y = 0))
    (U_init : Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X Y) (AlgIdx A X Y) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X Y → ℂ) (hv₀ : ∑ p : AlgIdx A X Y, ‖v₀ p‖ ^ 2 = 1)
    (T : Nat)
    (hT : (T : ℝ) ≤ (1800 / 1000 : ℝ) * (Fintype.card Y : ℝ) ^ ((1 : ℝ) / 3)) :
    letI : DecidablePred (has2Coll (X := X) (Y := Y)) := Classical.decPred _
    globalExp (globalCompPot (fun D => if has2Coll D then 1 else 0))
        (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      (9994154 : ℝ) / 10000000 := by
  classical
  set M : ℝ := (Fintype.card Y : ℝ)
  have hM_pos : 0 < M := by linarith
  set s3 : ℝ := M ^ ((1 : ℝ) / 3)
  have hs3_pos : 0 < s3 := Real.rpow_pos_of_pos hM_pos _
  have hs3_cube : s3 ^ 3 = M := by
    simp only [s3]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hM_pos)]
    have hexp : ((1 : ℝ) / 3) * ((3 : Nat) : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
  have hs3_ge : 2 * (10 ^ 11 : ℝ) ≤ s3 := by
    by_contra hlt; push_neg at hlt
    have hcube : s3 ^ 3 < (2 * (10 ^ 11 : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hlt (le_of_lt hs3_pos) (by norm_num)
    rw [hs3_cube] at hcube
    have hM_big' : (10 ^ 34 : ℝ) ≤ M := hM_big
    norm_num at hM_big' hcube
    linarith
  set η : ℝ := 1 / s3
  have hη_pos : 0 < η := one_div_pos.mpr hs3_pos
  have hη_cube : η ^ 3 * M = 1 := by
    simp only [η, one_div, inv_pow, ← hs3_cube]
    field_simp [ne_of_gt hs3_pos]
  have hη_le : η ≤ 1 / (2 * (10 ^ 11 : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) hs3_ge
  set K : Nat := Nat.floor (((1 : ℝ) / 500) / η) - 4
  have hfl_ge : 4 * 10 ^ 8 ≤ Nat.floor (((1 : ℝ) / 500) / η) := by
    rw [Nat.le_floor_iff (by positivity)]
    have h1 : ((1 : ℝ) / 500) / η = s3 / 500 := by simp only [η]; field_simp [ne_of_gt hs3_pos]
    rw [h1]; push_cast; linarith
  have hK_ge : 3 * 10 ^ 8 ≤ K := by omega
  have hK10 : 10 ≤ K := by omega
  have hKη : ((K + 4 : Nat) : ℝ) * η ≤ (1 : ℝ) / 500 := by
    have hK4_eq : K + 4 = Nat.floor (((1 : ℝ) / 500) / η) := by omega
    rw [hK4_eq]
    have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ ((1 : ℝ) / 500) / η)
    exact (le_div_iff₀ hη_pos).mp hfl
  have hTη : (T : ℝ) * η ≤ (9 : ℝ) / 5 := by
    have h1 : (T : ℝ) ≤ (9 / 5 : ℝ) * s3 := by
      change (T : ℝ) ≤ (9 / 5 : ℝ) * (Fintype.card Y : ℝ) ^ ((1 : ℝ) / 3)
      have hT' := hT; norm_num at hT'; exact hT'
    have h2 : (T : ℝ) * η = (T : ℝ) / s3 := by simp only [η]; ring
    rw [h2, div_le_iff₀ hs3_pos]; exact h1
  -- Step A: Terminal domination `if has2Coll D then 1 else 0 ≤ WDisc η K T D` for ALL `D`!
  have hterm : ∀ D : X → Option Y,
      (if has2Coll D then (1 : ℝ) else 0) ≤ WDisc η K T D := by
    intro D
    unfold WDisc
    split_ifs with hcoll hsz1 hsz2
    · exact (FDisc_GDisc_bounds hη_pos hK10 hKη hTη (le_refl T) hsz1).2.1.1
    · exact le_refl 1
    · exact (FDisc_GDisc_bounds hη_pos hK10 hKη hTη (le_refl T) hsz2).1.1
    · exact le_refl 0
  have hmono_term :
      globalExp (globalCompPot (fun D => if has2Coll D then 1 else 0))
          (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      globalExp (globalCompPot (WDisc η K T))
          (execFixedQROM χ U (applyAlgUnitary U_init (uniformInitState v₀)) T) := by
    unfold globalExp globalCompPot
    apply Finset.sum_le_sum; intro a _
    apply Finset.sum_le_sum; intro x _
    apply Finset.sum_le_sum; intro c _
    apply Finset.sum_le_sum; intro D _
    exact mul_le_mul_of_nonneg_right (hterm D) (sq_nonneg _)
  -- Step B: Discharge `h_step` of `end_to_end_fixed_time_T_query_bound_supported` on every reachable context `ctxSize d ≤ t`!
  have hstep_all : ∀ t < T, ∀ x : X, ∀ c : Y, ∀ d : CompCtx X Y x, ctxSize d ≤ t → ∀ u : Y → ℝ,
      singleSlotPotReal (fun y => WDisc η K (t + 1) (patchOpt x (some y) d))
        (WDisc η K (t + 1) (patchOpt x none d)) (fun y => χ c y * u y) ≤
      singleSlotPotReal (fun y => WDisc η K t (patchOpt x (some y) d))
        (WDisc η K t (patchOpt x none d)) u := by
    intro t ht x c d hctx u
    set r := ctxSize d
    have hstep_d := disc_step_mono_lip hη_pos hK10 hKη hTη ht hctx
    have hdb_none : dbSize (patchOpt x none d) = r := dbSize_patchOpt_none x d
    have hdb_some : ∀ y : Y, dbSize (patchOpt x (some y) d) = r + 1 := fun y => dbSize_patchOpt_some x y d
    by_cases hcoll_ctx : has2CollCtx d
    · -- Case 0: context `d` ALREADY contains a 2-collision (`A = ∅`, constant `GDisc`!)
      have hb_eq : WDisc η K t (patchOpt x none d) = GDisc η K t r := by
        unfold WDisc; rw [if_pos ((has2Coll_patchOpt_none x d).mpr hcoll_ctx), hdb_none, if_pos (by omega)]
      have hb'_eq : WDisc η K (t + 1) (patchOpt x none d) = GDisc η K (t + 1) r := by
        unfold WDisc; rw [if_pos ((has2Coll_patchOpt_none x d).mpr hcoll_ctx), hdb_none, if_pos (by omega)]
      have hd_eq : (fun y => WDisc η K t (patchOpt x (some y) d)) = fun _ => GDisc η K t (r + 1) := by
        funext y; unfold WDisc
        rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inl hcoll_ctx)), hdb_some y, if_pos (by omega)]
      have hd'_eq : (fun y => WDisc η K (t + 1) (patchOpt x (some y) d)) = fun _ => GDisc η K (t + 1) (r + 1) := by
        funext y; unfold WDisc
        rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inl hcoll_ctx)), hdb_some y, if_pos (by omega)]
      rw [hb_eq, hb'_eq, hd_eq, hd'_eq]
      rcases hχ_bal c with htriv | hbal
      · have hcu : (fun y => χ c y * u y) = (fun y => 1 * u y) := by funext y; rw [htriv y]
        rw [hcu]
        simpa using singleSlotPotReal_c0_fixed (∅ : Finset Y)
          (GDisc η K t r) (GDisc η K t (r + 1)) (GDisc η K t (r + 1))
          (GDisc η K (t + 1) r) (GDisc η K (t + 1) (r + 1)) (GDisc η K (t + 1) (r + 1))
          (by linarith [hstep_d.2.2.1.1]) (by linarith [hstep_d.2.2.2.1.1]) (by linarith [hstep_d.2.2.2.1.1]) u
      · have hcard0 : 2 * (∅ : Finset Y).card < Fintype.card Y := by simp [Fintype.card_pos]
        rcases singleSlotPotReal_exact_4x4_fixed (∅ : Finset Y) (χ c) (hχ_sq c) hbal hcard0
            (GDisc η K t r) (GDisc η K t (r + 1)) (GDisc η K t (r + 1))
            (GDisc η K (t + 1) r) (GDisc η K (t + 1) (r + 1)) (GDisc η K (t + 1) (r + 1)) u
          with ⟨x0, x1, zp, zm, _, h4⟩
        have hfn : (fun y : Y => if y ∈ (∅ : Finset Y) then GDisc η K t (r + 1) else GDisc η K t (r + 1)) =
            (fun _ : Y => GDisc η K t (r + 1)) := by funext y; simp
        have hfn' : (fun y : Y => if y ∈ (∅ : Finset Y) then GDisc η K (t + 1) (r + 1) else GDisc η K (t + 1) (r + 1)) =
            (fun _ : Y => GDisc η K (t + 1) (r + 1)) := by funext y; simp
        simp only [hfn, hfn', Finset.filter_empty, Finset.card_empty, Nat.cast_zero, add_zero, zero_div,
          zero_mul, sub_zero, sub_self, mul_zero, Real.sqrt_zero, Finset.sum_empty] at h4
        rw [← sub_nonneg, h4]
        have hperp : 0 ≤ (GDisc η K t (r + 1) - GDisc η K (t + 1) (r + 1)) *
            ∑ y ∈ (∅ : Finset Y)ᶜ, perpProj4D ∅ (χ c) u y ^ 2 :=
          mul_nonneg hstep_d.2.2.2.1.1 (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        nlinarith only [hstep_d.2.2.2.2.1, hstep_d.2.2.2.2.2, hstep_d.2.2.2.1.1,
                        sq_nonneg x0, sq_nonneg x1, sq_nonneg zp, sq_nonneg zm, hperp]
    · -- Case A: context `d` has NO 2-collision yet (`A = ctxValues d`, `A.card ≤ r ≤ t < T`!)
      let Aset : Finset Y := ctxValues d
      have hA_le_r : Aset.card ≤ r := ctxValues_card_le d
      have hb_eq : WDisc η K t (patchOpt x none d) = FDisc η K t r := by
        unfold WDisc; rw [if_neg (mt (has2Coll_patchOpt_none x d).mp hcoll_ctx), hdb_none, if_pos (by omega)]
      have hb'_eq : WDisc η K (t + 1) (patchOpt x none d) = FDisc η K (t + 1) r := by
        unfold WDisc; rw [if_neg (mt (has2Coll_patchOpt_none x d).mp hcoll_ctx), hdb_none, if_pos (by omega)]
      have hd_eq : (fun y => WDisc η K t (patchOpt x (some y) d)) =
          fun y => if y ∈ Aset then GDisc η K t (r + 1) else FDisc η K t (r + 1) := by
        funext y; unfold WDisc
        by_cases hy : y ∈ Aset
        · rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inr hy)), hdb_some y, if_pos (by omega), if_pos hy]
        · have hnot : ¬ has2Coll (patchOpt x (some y) d) := by
            rw [has2Coll_patchOpt_some]; tauto
          rw [if_neg hnot, hdb_some y, if_pos (by omega), if_neg hy]
      have hd'_eq : (fun y => WDisc η K (t + 1) (patchOpt x (some y) d)) =
          fun y => if y ∈ Aset then GDisc η K (t + 1) (r + 1) else FDisc η K (t + 1) (r + 1) := by
        funext y; unfold WDisc
        by_cases hy : y ∈ Aset
        · rw [if_pos ((has2Coll_patchOpt_some x y d).mpr (Or.inr hy)), hdb_some y, if_pos (by omega), if_pos hy]
        · have hnot : ¬ has2Coll (patchOpt x (some y) d) := by
            rw [has2Coll_patchOpt_some]; tauto
          rw [if_neg hnot, hdb_some y, if_pos (by omega), if_neg hy]
      rw [hb_eq, hb'_eq, hd_eq, hd'_eq]
      rcases hχ_bal c with htriv | hbal
      · have hcu : (fun y => χ c y * u y) = (fun y => 1 * u y) := by funext y; rw [htriv y]
        rw [hcu]
        exact singleSlotPotReal_c0_fixed Aset
          (FDisc η K t r) (FDisc η K t (r + 1)) (GDisc η K t (r + 1))
          (FDisc η K (t + 1) r) (FDisc η K (t + 1) (r + 1)) (GDisc η K (t + 1) (r + 1))
          (by linarith [hstep_d.1.1]) (by linarith [hstep_d.2.1.1]) (by linarith [hstep_d.2.2.2.1.1]) u
      · have h2A_lt : 2 * Aset.card < Fintype.card Y := by
          have h1 : ((2 * Aset.card : Nat) : ℝ) < (Fintype.card Y : ℝ) := by
            have hAT : (Aset.card : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : Aset.card ≤ T)
            have hT_lt : (T : ℝ) ≤ (9 / 5 : ℝ) * s3 := by
              change (T : ℝ) ≤ (9 / 5 : ℝ) * (Fintype.card Y : ℝ) ^ ((1 : ℝ) / 3)
              have hT' := hT; norm_num at hT'; exact hT'
            have hs2 : (4 : ℝ) ≤ s3 ^ 2 := by nlinarith only [hs3_ge]
            have h2s : 2 * ((9 / 5 : ℝ) * s3) < s3 ^ 3 := by nlinarith only [hs2, hs3_pos]
            rw [hs3_cube] at h2s
            have hM_eq : M = (Fintype.card Y : ℝ) := rfl
            push_cast; linarith
          exact_mod_cast h1
        rcases discrete_box_fixed_budgets hM_big hη_pos hη_cube hη_le hK_ge hKη hTη ht hctx Aset hA_le_r
          with ⟨a0, a1, a2, w_pt, Γ_ref, hM3, hw_ge, h00, h11, h22, hgap⟩
        exact physical_one_query_fixed_of_3x3_psd Aset (χ c) (hχ_sq c) hbal h2A_lt
          hη_pos (by norm_num [δFix]) (by linarith [hstep_d.2.2.2.1.1]) (by linarith [hstep_d.2.1.1])
          hM3 hw_ge h00 h11 h22 hgap u
  -- Step C: Apply `end_to_end_fixed_time_T_query_bound_supported` and bound `WDisc η K 0 (fun _ => none)`!
  have hind := end_to_end_fixed_time_T_query_bound_supported χ U_init hU_init U hU v₀ hv₀ (WDisc η K) T hstep_all
  have hinit_le : WDisc η K 0 (fun _ : X => (none : Option Y)) ≤ (9994154 : ℝ) / 10000000 := by
    have hno_coll : ¬ has2Coll (fun _ : X => (none : Option Y)) := by
      rintro ⟨_, _, _, _, h1, _⟩; simp at h1
    have hdb0 : dbSize (fun _ : X => (none : Option Y)) = 0 := by simp [dbSize]
    unfold WDisc
    rw [if_neg hno_coll, hdb0, if_pos (by omega)]
    exact (FDisc_GDisc_bounds hη_pos hK10 hKη hTη (Nat.zero_le T) (by omega)).1.2
  exact le_trans hmono_term (le_trans hind hinit_le)

/-! ### Part 6: Concrete `n`-Bit Bitstring XOR-QROM Corollary (`n ≥ 113`, Including `n = 256`) -/

/-- Standard concrete `n`-bit XOR phase character `χ_n(c, y) = (-1)^{⟨c, y⟩}` on `Fin n → Bool`. -/
def bitstringXorChar (n : Nat) (c y : Fin n → Bool) : ℝ :=
  if (Finset.univ.filter (fun k : Fin n => c k && y k)).card % 2 = 0 then 1 else -1

lemma bitstringXorChar_sq (n : Nat) (c y : Fin n → Bool) : bitstringXorChar n c y ^ 2 = 1 := by
  unfold bitstringXorChar; split_ifs <;> norm_num

lemma bitstringXorChar_balanced (n : Nat) (c : Fin n → Bool) :
    (∀ y : Fin n → Bool, bitstringXorChar n c y = 1) ∨ (∑ y : Fin n → Bool, bitstringXorChar n c y = 0) := by
  by_cases hc : ∀ k : Fin n, c k = false
  · left; intro y; unfold bitstringXorChar
    have h0 : (Finset.univ.filter (fun k : Fin n => c k && y k)) = ∅ := by
      ext k; simp [hc k]
    rw [h0]; simp
  · right
    push_neg at hc
    rcases hc with ⟨k₀, hk₀⟩
    have hck₀ : c k₀ = true := Bool.eq_true_of_not_eq_false hk₀
    -- Involution flipping bit `k₀` negates `bitstringXorChar n c y`!
    let flip : (Fin n → Bool) → (Fin n → Bool) := fun y k => if k = k₀ then !y k₀ else y k
    have hflip_inv : ∀ y, flip (flip y) = y := by
      intro y; funext k; simp only [flip]; split_ifs with h
      · subst h; simp
      · rfl
    have hflip_neg : ∀ y, bitstringXorChar n c (flip y) = -bitstringXorChar n c y := by
      intro y
      set S := Finset.univ.filter (fun k : Fin n => c k && y k)
      set S' := Finset.univ.filter (fun k : Fin n => c k && flip y k)
      have hcard_parity : S'.card % 2 ≠ S.card % 2 := by
        cases hy0 : y k₀
        · have hmem : k₀ ∉ S := by simp [S, hck₀, hy0]
          have hS'_eq : S' = insert k₀ S := by
            ext k; simp only [S, S', flip, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hk : k = k₀
            · subst hk; simp [hck₀, hy0]
            · simp [hk]
          rw [hS'_eq, Finset.card_insert_of_not_mem hmem]; omega
        · have hmem : k₀ ∈ S := by simp [S, hck₀, hy0]
          have hS_eq : S = insert k₀ S' := by
            ext k; simp only [S, S', flip, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hk : k = k₀
            · subst hk; simp [hck₀, hy0]
            · simp [hk]
          have hnot : k₀ ∉ S' := by simp [S', flip, hck₀, hy0]
          rw [hS_eq, Finset.card_insert_of_not_mem hnot]; omega
      unfold bitstringXorChar
      change (if S'.card % 2 = 0 then (1 : ℝ) else -1) = -(if S.card % 2 = 0 then (1 : ℝ) else -1)
      have h1 : S.card % 2 = 0 ∨ S.card % 2 = 1 := Nat.mod_two_eq_zero_or_one S.card
      have h2 : S'.card % 2 = 0 ∨ S'.card % 2 = 1 := Nat.mod_two_eq_zero_or_one S'.card
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · omega
      · simp [h1, h2]
      · simp [h1, h2]
      · omega
    have hsum_eq : ∑ y : Fin n → Bool, bitstringXorChar n c (flip y) = ∑ y : Fin n → Bool, bitstringXorChar n c y := by
      refine Fintype.sum_equiv (Equiv.mk flip flip hflip_inv hflip_inv) _ _ (fun _ => rfl)
    simp_rw [hflip_neg, Finset.sum_neg_distrib] at hsum_eq
    linarith

/-- Concrete `n`-bit XOR-QROM collision bound for uniform `n`-bit outputs (`n ≥ 113`, including `n = 256`):
    depends only on unitarity of `U_init, U t`, normalization of `v₀`, `113 ≤ n`, and `T ≤ 1.800 * 2^{n/3}`. -/
theorem unconditional_bitstring_xor_qrom_fixed_time_1800
    {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (n : Nat) (hn : 113 ≤ n)
    (U_init : Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU_init : U_initᴴ * U_init = 1)
    (U : Nat → Matrix (AlgIdx A X (Fin n → Bool)) (AlgIdx A X (Fin n → Bool)) ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (v₀ : AlgIdx A X (Fin n → Bool) → ℂ) (hv₀ : ∑ p : AlgIdx A X (Fin n → Bool), ‖v₀ p‖ ^ 2 = 1)
    (T : Nat)
    (hT : (T : ℝ) ≤ (1800 / 1000 : ℝ) * ((2 ^ n : Nat) : ℝ) ^ ((1 : ℝ) / 3)) :
    letI : DecidablePred (has2Coll (X := X) (Y := Fin n → Bool)) := Classical.decPred _
    globalExp (globalCompPot (fun D => if has2Coll D then 1 else 0))
        (execFixedQROM (bitstringXorChar n) U (applyAlgUnitary U_init (uniformInitState v₀)) T) ≤
      (9994154 : ℝ) / 10000000 := by
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hM_big : (10 ^ 34 : ℝ) ≤ (Fintype.card (Fin n → Bool) : ℝ) := by
    rw [hcard]
    have hpow : 10 ^ 34 ≤ 2 ^ n := le_trans (by norm_num : 10 ^ 34 ≤ 2 ^ 113) (Nat.pow_le_pow_right (by omega) hn)
    exact_mod_cast hpow
  have hT' : (T : ℝ) ≤ (1800 / 1000 : ℝ) * (Fintype.card (Fin n → Bool) : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [hcard]; exact hT
  exact unconditional_fixed_time_1800_collision_bound hM_big (bitstringXorChar n)
    (bitstringXorChar_sq n) (bitstringXorChar_balanced n) U_init hU_init U hU v₀ hv₀ T hT'

end QROMExactConstants.HypothesisFreeCollisionBound
