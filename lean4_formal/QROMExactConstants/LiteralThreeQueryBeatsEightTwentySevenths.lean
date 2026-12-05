/-
LiteralThreeQueryBeatsEightTwentySevenths.lean
Round 21 (Module 37) — End-to-End Unconditional Literal Standard Bitstring XOR-QROM
(`execStdBitstringXorQROM`) 3-Query Fixed-Anchor Compute–Phase–Erase Circuit on `X = Fin (2^n)`:
- Strictly beats BOTH `8/27 = 0.296296...` AND `3/10 = 0.300000` for EVERY `n ≥ 10` (with `d = 52`),
- Strictly beats BOTH `31/100 = 0.310` AND `251/800 = 0.31375` for EVERY `n ≥ 12` (with `d = 104`),
- Approaches `1/3 = 9/27 = 0.333333...` as `n, d → ∞`,
with **ZERO readout queries**, **ZERO domain-size caveats**, and **100% pure standard axioms**
(`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`, zero `native_decide`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats`).

Note on finite-horizon vs asymptotic interpretation:
Just like Module 32b (`T = 8` beating `20/117`) and Module 35 (`T = 5` reaching `34`), this `T = 3`
literal witness achieves `> 8/27` via the finite-horizon `+O(1/T)` / `+√2` zero-readout effect;
the sharpest asymptotic `T → ∞` lower bound remains the Coherent Coset Stack Walk `C_stack* = 0.324267`.

Credits:
- 3-query fixed-anchor compute–phase–erase `(3 - 4/d)/√d` construction & count: ChatGPT (`gpt-6.2-sol`)
- Explicit `execStdBitstringXorQROM` Householder/Grover unitary circuit (`swapVY`, `loadPool`,
  `signMatch`, `diffPool`, `swapCandX`), exact fixed-`H` tracking, & Lean 4 formalization: Antigravity
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import QROMExactConstants.LiteralFiveQuery34Witness

namespace QROMExactConstants.LiteralThreeQueryBeatsEightTwentySevenths

open Matrix BigOperators Real Complex
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.StandardOracleCollisionFinding
  QROMExactConstants.V3CircuitUnitary
  QROMExactConstants.SubspaceSuperBHTEightTwentySevenths
  QROMExactConstants.LiteralFiveQuery34Witness

/-! ### Part 1: Ancilla, Initial State, Output Map, & Elementary Unitary Gates -/

/-- Ancilla state `(v, cand)` storing the anchor hash `v = H(0)` and output candidate `cand`. -/
abbrev ThreeAnc (n : Nat) := (Fin n → Bool) × Fin (2 ^ n)

/-- Full algorithm index space for `X = Fin (2^n)`, `Y = Fin n → Bool`. -/
abbrev ThreeIdx (n : Nat) := AlgIdx (ThreeAnc n) (Fin (2 ^ n)) (Fin n → Bool)

/-- Initial basis state `|((0, 0), 0, 0)⟩`. -/
def threeV0 (n : Nat) : ThreeIdx n → ℂ :=
  fun p => if p = ((zeroY n, anchor0 n), anchor0 n, zeroY n) then 1 else 0

theorem threeV0_norm_sq (n : Nat) : ∑ p : ThreeIdx n, ‖threeV0 n p‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single ((zeroY n, anchor0 n), anchor0 n, zeroY n)]
  · simp [threeV0]
  · intro p _ hp; simp [threeV0, hp]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Output map extracting the candidate collision pair `(0, cand)`. -/
def threeOut (n : Nat) : ThreeAnc n → Fin (2 ^ n) × Fin (2 ^ n) :=
  fun a => (anchor0 n, a.2)

/-- Involution swapping the ancilla hash register `v` and oracle output register `y`. -/
def swapVYEquiv (n : Nat) : Equiv.Perm (ThreeIdx n) where
  toFun p := ((p.2.2, p.1.2), p.2.1, p.1.1)
  invFun p := ((p.2.2, p.1.2), p.2.1, p.1.1)
  left_inv p := by rcases p with ⟨⟨v, c⟩, x, y⟩; rfl
  right_inv p := by rcases p with ⟨⟨v, c⟩, x, y⟩; rfl

def swapVYMat (n : Nat) : Matrix (ThreeIdx n) (ThreeIdx n) ℂ :=
  permMat (swapVYEquiv n)

lemma swapVYEquiv_invol (n : Nat) (p : ThreeIdx n) : swapVYEquiv n (swapVYEquiv n p) = p := by
  rcases p with ⟨⟨v, c⟩, x, y⟩; rfl

lemma swapVYMat_unitary (n : Nat) : (swapVYMat n)ᴴ * swapVYMat n = 1 :=
  permMat_unitary (swapVYEquiv n) (swapVYEquiv_invol n)

/-- Involution swapping the ancilla candidate register `cand` and query address register `x`. -/
def swapCandXEquiv (n : Nat) : Equiv.Perm (ThreeIdx n) where
  toFun p := ((p.1.1, p.2.1), p.1.2, p.2.2)
  invFun p := ((p.1.1, p.2.1), p.1.2, p.2.2)
  left_inv p := by rcases p with ⟨⟨v, c⟩, x, y⟩; rfl
  right_inv p := by rcases p with ⟨⟨v, c⟩, x, y⟩; rfl

def swapCandXMat (n : Nat) : Matrix (ThreeIdx n) (ThreeIdx n) ℂ :=
  permMat (swapCandXEquiv n)

lemma swapCandXEquiv_invol (n : Nat) (p : ThreeIdx n) : swapCandXEquiv n (swapCandXEquiv n p) = p := by
  rcases p with ⟨⟨v, c⟩, x, y⟩; rfl

lemma swapCandXMat_unitary (n : Nat) : (swapCandXMat n)ᴴ * swapCandXMat n = 1 :=
  permMat_unitary (swapCandXEquiv n) (swapCandXEquiv_invol n)

/-- Diagonal sign-flip gate marking `q_y = v` (i.e. `H(x) = H(0)` after Query 2). -/
def signMatchMat (n : Nat) : Matrix (ThreeIdx n) (ThreeIdx n) ℂ :=
  diagSignMat (fun p : ThreeIdx n => p.2.2 = p.1.1)

lemma signMatchMat_unitary (n : Nat) : (signMatchMat n)ᴴ * signMatchMat n = 1 :=
  diagSignMat_unitary _

/-- Unit vector `|u_pool⟩` uniform on `inPool d` (acting on `x : Fin (2^n)`). -/
noncomputable def uPoolVec (n d : Nat) (x : Fin (2 ^ n)) : ℝ :=
  if inPool d x then 1 / Real.sqrt (d : ℝ) else 0

lemma uPoolVec_norm_sq {n d : Nat} (hd : 1 ≤ d) (hdN : d + 1 ≤ 2 ^ n) :
    ∑ x : Fin (2 ^ n), uPoolVec n d x ^ 2 = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsd : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hd_pos)
  have hrew : ∀ x : Fin (2 ^ n), uPoolVec n d x ^ 2 = if x ∈ poolSet n d then 1 / (d : ℝ) else 0 := by
    intro x; unfold uPoolVec poolSet
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs
    · rw [div_pow, one_pow, hsd]
    · simp
  simp_rw [hrew, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_poolSet hdN, nsmul_eq_mul]
  field_simp [ne_of_gt hd_pos]

/-- Normalized Householder vector `w = (e_{anchor0} - u_pool) / √2` on `Fin (2^n)`. -/
noncomputable def wLoadVec (n d : Nat) (x : Fin (2 ^ n)) : ℝ :=
  if x = anchor0 n then 1 / Real.sqrt 2
  else if inPool d x then -(1 / (Real.sqrt 2 * Real.sqrt (d : ℝ)))
  else 0

lemma anchor0_not_inPool {n d : Nat} : ¬ inPool d (anchor0 n) := by
  unfold inPool anchor0; dsimp only; omega

lemma wLoadVec_norm_sq {n d : Nat} (hd : 1 ≤ d) (hdN : d + 1 ≤ 2 ^ n) :
    ∑ x : Fin (2 ^ n), wLoadVec n d x ^ 2 = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsd : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hd_pos)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsplit : ∀ x : Fin (2 ^ n),
      wLoadVec n d x ^ 2 =
      (if x = anchor0 n then (1 / 2 : ℝ) else 0) +
      (if x ∈ poolSet n d then 1 / (2 * (d : ℝ)) else 0) := by
    intro x; unfold wLoadVec poolSet
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : x = anchor0 n
    · subst h0; simp only [↓reduceIte, anchor0_not_inPool, add_zero]
      rw [div_pow, one_pow, hs2]
    · simp only [h0, ↓reduceIte, zero_add]
      split_ifs
      · rw [neg_sq, div_pow, one_pow, mul_pow, hs2, hsd]
      · simp
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
             Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_poolSet hdN, nsmul_eq_mul]
  field_simp [ne_of_gt hd_pos]; ring

/-- Householder reflection on `x` (`I - 2 w wᵀ`, acting identically on `(v, cand, y)`):
    maps `|anchor0⟩ ↦ |u_pool⟩` cleanly! -/
noncomputable def loadPoolMat (n d : Nat) : Matrix (ThreeIdx n) (ThreeIdx n) ℂ :=
  fun p q =>
    if p.1 = q.1 ∧ p.2.2 = q.2.2 then
      (if p.2.1 = q.2.1 then (1 : ℂ) else 0) -
        ((2 * wLoadVec n d p.2.1 * wLoadVec n d q.2.1 : ℝ) : ℂ)
    else 0

/-- Grover diffusion on `x` (`2 u_pool u_poolᵀ - I`, acting identically on `(v, cand, y)`). -/
noncomputable def diffPoolMat (n d : Nat) : Matrix (ThreeIdx n) (ThreeIdx n) ℂ :=
  fun p q =>
    if p.1 = q.1 ∧ p.2.2 = q.2.2 then
      ((2 * uPoolVec n d p.2.1 * uPoolVec n d q.2.1 : ℝ) : ℂ) -
        (if p.2.1 = q.2.1 then (1 : ℂ) else 0)
    else 0

/-- Generic unitarity of any real Householder/Grover reflection `s * (I - 2 v vᵀ)` on the `x`-slot
    (for `s ∈ {1, -1}` and `∑ x, v x ^ 2 = 1`). -/
private lemma xRefl_unitary {n : Nat} (v : Fin (2 ^ n) → ℝ) (hv : ∑ x : Fin (2 ^ n), v x ^ 2 = 1)
    (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    let M : Matrix (ThreeIdx n) (ThreeIdx n) ℂ := fun p q =>
      if p.1 = q.1 ∧ p.2.2 = q.2.2 then
        ((sgn : ℝ) : ℂ) * ((if p.2.1 = q.2.1 then (1 : ℂ) else 0) - ((2 * v p.2.1 * v q.2.1 : ℝ) : ℂ))
      else 0
    Mᴴ * M = 1 := by
  intro M
  ext p q
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
  -- Collapse sum over `k : ThreeIdx n` to `k = (p.1, kx, p.2.2)` when `p.1 = q.1 ∧ p.2.2 = q.2.2`!
  by_cases hanc : p.1 = q.1 ∧ p.2.2 = q.2.2
  · rcases hanc with ⟨ha, hy⟩
    have hkill : ∀ k : ThreeIdx n,
        star (M k p) * M k q =
        if k.1 = p.1 ∧ k.2.2 = p.2.2 then
          (((sgn ^ 2 : ℝ) : ℂ)) *
            (((if k.2.1 = p.2.1 then (1 : ℂ) else 0) - ((2 * v k.2.1 * v p.2.1 : ℝ) : ℂ)) *
             ((if k.2.1 = q.2.1 then (1 : ℂ) else 0) - ((2 * v k.2.1 * v q.2.1 : ℝ) : ℂ)))
        else 0 := by
      intro k
      by_cases hk : k.1 = p.1 ∧ k.2.2 = p.2.2
      · have hkq : k.1 = q.1 ∧ k.2.2 = q.2.2 := ⟨hk.1.trans ha, hk.2.trans hy⟩
        simp only [M, if_pos hk, if_pos hkq]
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]
        have hst : (starRingEnd ℂ) ((if k.2.1 = p.2.1 then (1 : ℂ) else 0) - ((2 * v k.2.1 * v p.2.1 : ℝ) : ℂ)) =
            (if k.2.1 = p.2.1 then (1 : ℂ) else 0) - ((2 * v k.2.1 * v p.2.1 : ℝ) : ℂ) := by
          rw [map_sub, Complex.conj_ofReal]; split_ifs <;> simp
        rw [hst, Complex.ofReal_pow]; ring
      · simp only [M, if_neg hk, star_zero, zero_mul]
    simp_rw [hkill]
    rw [Fintype.sum_prod_type]
    have hsum_a : ∀ ka : ThreeAnc n,
        (∑ kxy : Fin (2 ^ n) × (Fin n → Bool),
          if ka = p.1 ∧ kxy.2 = p.2.2 then
            (((sgn ^ 2 : ℝ) : ℂ)) *
              (((if kxy.1 = p.2.1 then (1 : ℂ) else 0) - ((2 * v kxy.1 * v p.2.1 : ℝ) : ℂ)) *
               ((if kxy.1 = q.2.1 then (1 : ℂ) else 0) - ((2 * v kxy.1 * v q.2.1 : ℝ) : ℂ)))
          else 0) =
        if ka = p.1 then
          ∑ kx : Fin (2 ^ n),
            (((if kx = p.2.1 then (1 : ℂ) else 0) - ((2 * v kx * v p.2.1 : ℝ) : ℂ)) *
             ((if kx = q.2.1 then (1 : ℂ) else 0) - ((2 * v kx * v q.2.1 : ℝ) : ℂ)))
        else 0 := by
      intro ka; rw [Fintype.sum_prod_type]; by_cases hka : ka = p.1
      · subst hka; rw [if_pos rfl]
        apply Finset.sum_congr rfl; intro kx _
        simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsgn, Complex.ofReal_one, one_mul]
      · rw [if_neg hka]; apply Finset.sum_eq_zero; intro kx _; apply Finset.sum_eq_zero; intro ky _
        simp [hka]
    simp_rw [hsum_a]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    -- Expand `(δ_{kx,px} - 2 v_kx v_px)(δ_{kx,qx} - 2 v_kx v_qx)`!
    have hexp : ∀ kx : Fin (2 ^ n),
        ((if kx = p.2.1 then (1 : ℂ) else 0) - ((2 * v kx * v p.2.1 : ℝ) : ℂ)) *
        ((if kx = q.2.1 then (1 : ℂ) else 0) - ((2 * v kx * v q.2.1 : ℝ) : ℂ)) =
        (if kx = p.2.1 then (if p.2.1 = q.2.1 then (1 : ℂ) else 0) else 0) -
        (if kx = p.2.1 then ((2 * v p.2.1 * v q.2.1 : ℝ) : ℂ) else 0) -
        (if kx = q.2.1 then ((2 * v q.2.1 * v p.2.1 : ℝ) : ℂ) else 0) +
        ((4 * v p.2.1 * v q.2.1 : ℝ) : ℂ) * ((v kx ^ 2 : ℝ) : ℂ) := by
      intro kx
      by_cases hp1 : kx = p.2.1 <;> by_cases hq1 : kx = q.2.1
      · subst hp1; simp only [hq1, ↓reduceIte]; push_cast; ring
      · subst hp1; simp only [hq1, ↓reduceIte]; push_cast; ring
      · subst hq1; simp only [hp1, ↓reduceIte]; push_cast; ring
      · simp only [hp1, hq1, ↓reduceIte]; push_cast; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Complex.ofReal_sum, hv,
               Complex.ofReal_one, mul_one]
    have hcancel : (if p.2.1 = q.2.1 then (1 : ℂ) else 0) -
        ((2 * v p.2.1 * v q.2.1 : ℝ) : ℂ) - ((2 * v q.2.1 * v p.2.1 : ℝ) : ℂ) +
        ((4 * v p.2.1 * v q.2.1 : ℝ) : ℂ) =
        if p.2.1 = q.2.1 then (1 : ℂ) else 0 := by push_cast; ring
    rw [hcancel]
    have hpq_iff : p = q ↔ p.2.1 = q.2.1 := by
      rcases p with ⟨pa, px, py⟩; rcases q with ⟨qa, qx, qy⟩
      dsimp only at ha hy ⊢; subst ha hy; simp
    by_cases hpx : p.2.1 = q.2.1
    · rw [if_pos hpx, if_pos (hpq_iff.mpr hpx)]
    · rw [if_neg hpx, if_neg (mt hpq_iff.mp hpx)]
  · have hpq : p ≠ q := fun h => hanc (by subst h; exact ⟨rfl, rfl⟩)
    rw [if_neg hpq]
    apply Finset.sum_eq_zero; intro k _
    by_cases hkp : k.1 = p.1 ∧ k.2.2 = p.2.2
    · have hkq : ¬ (k.1 = q.1 ∧ k.2.2 = q.2.2) := fun h => hanc ⟨hkp.1.symm.trans h.1, hkp.2.symm.trans h.2⟩
      simp [M, hkq]
    · simp [M, hkp]

lemma loadPoolMat_unitary {n d : Nat} (hd : 1 ≤ d) (hdN : d + 1 ≤ 2 ^ n) :
    (loadPoolMat n d)ᴴ * loadPoolMat n d = 1 := by
  have h := xRefl_unitary (wLoadVec n d) (wLoadVec_norm_sq hd hdN) 1 (by norm_num)
  have hMeq : loadPoolMat n d = fun p q =>
      if p.1 = q.1 ∧ p.2.2 = q.2.2 then
        ((1 : ℝ) : ℂ) * ((if p.2.1 = q.2.1 then (1 : ℂ) else 0) - ((2 * wLoadVec n d p.2.1 * wLoadVec n d q.2.1 : ℝ) : ℂ))
      else 0 := by
    ext p q; unfold loadPoolMat; simp
  rw [hMeq]; exact h

lemma diffPoolMat_unitary {n d : Nat} (hd : 1 ≤ d) (hdN : d + 1 ≤ 2 ^ n) :
    (diffPoolMat n d)ᴴ * diffPoolMat n d = 1 := by
  have h := xRefl_unitary (uPoolVec n d) (uPoolVec_norm_sq hd hdN) (-1) (by norm_num)
  have hMeq : diffPoolMat n d = fun p q =>
      if p.1 = q.1 ∧ p.2.2 = q.2.2 then
        (((-1 : ℝ) : ℂ)) * ((if p.2.1 = q.2.1 then (1 : ℂ) else 0) - ((2 * uPoolVec n d p.2.1 * uPoolVec n d q.2.1 : ℝ) : ℂ))
      else 0 := by
    ext p q; unfold diffPoolMat
    by_cases h : p.1 = q.1 ∧ p.2.2 = q.2.2
    · rw [if_pos h, if_pos h]; push_cast; ring
    · rw [if_neg h, if_neg h]
  rw [hMeq]; exact h

/-- Complete 3-query fixed-anchor compute–phase–erase circuit `threeU n d`. -/
noncomputable def threeU (n d : Nat) : Nat → Matrix (ThreeIdx n) (ThreeIdx n) ℂ
  | 0 => loadPoolMat n d * swapVYMat n
  | 1 => signMatchMat n
  | 2 => swapCandXMat n * diffPoolMat n d
  | _ => 1

theorem threeU_unitary {n d : Nat} (hd : 1 ≤ d) (hdN : d + 1 ≤ 2 ^ n) (t : Nat) :
    (threeU n d t)ᴴ * threeU n d t = 1 := by
  match t with
  | 0 => exact unitary_mul (loadPoolMat_unitary hd hdN) (swapVYMat_unitary n)
  | 1 => exact signMatchMat_unitary n
  | 2 => exact unitary_mul (swapCandXMat_unitary n) (diffPoolMat_unitary hd hdN)
  | t + 3 => simp [threeU]

/-! ### Part 2: Exact Fixed-`H` 3-Step Tracking on Unique-Match Oracles (`(3 - 4/d)/√d`) -/

/-- Unique-match favorable oracle event at `xStar ∈ Pool` (allows ANY anchor hash `H(0)`, even `0`!). -/
def IsUniqueMatchAt (n d : Nat) (xStar : Fin (2 ^ n)) (H : Fin (2 ^ n) → (Fin n → Bool)) : Prop :=
  inPool d xStar ∧
  H xStar = H (anchor0 n) ∧
  ∀ x : Fin (2 ^ n), inPool d x → x ≠ xStar → H x ≠ H (anchor0 n)

instance instDecIsUniqueMatchAt (n d : Nat) (xStar : Fin (2 ^ n)) :
    DecidablePred (IsUniqueMatchAt n d xStar) :=
  fun H => by unfold IsUniqueMatchAt; infer_instance

/-- Fixed-`H` state evolution `execFixedH3 n d H t : ThreeIdx n → ℂ`. -/
noncomputable def execFixedH3 (n d : Nat) (H : Fin (2 ^ n) → (Fin n → Bool)) : Nat → ThreeIdx n → ℂ
  | 0 => threeV0 n
  | t + 1 => fun p =>
      ∑ q : ThreeIdx n, threeU n d t p q *
        execFixedH3 n d H t (q.1, q.2.1, xorVec q.2.2 (H q.2.1))

lemma execStdBitstringXorQROM_eq_fixedH3 (n d : Nat) (t : Nat)
    (a : ThreeAnc n) (x : Fin (2 ^ n)) (y : Fin n → Bool) (H : Fin (2 ^ n) → (Fin n → Bool)) :
    execStdBitstringXorQROM n (threeU n d)
        (applyAlgUnitary (1 : Matrix (ThreeIdx n) (ThreeIdx n) ℂ) (uniformInitState (threeV0 n))) t
        ⟨a, x, y, H⟩ =
      ((1 / Real.sqrt (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ) : ℝ) : ℂ) *
        execFixedH3 n d H t (a, x, y) := by
  induction t generalizing a x y with
  | zero =>
    simp only [execStdBitstringXorQROM, applyAlgUnitary, uniformInitState, execFixedH3]
    rw [Finset.sum_eq_single (a, x, y)]
    · simp only [Matrix.one_apply, ↓reduceIte, one_mul]
      have hsqrt_pow : ∀ (x : ℝ) (_ : 0 ≤ x) (k : Nat), Real.sqrt x ^ k = Real.sqrt (x ^ k) := by
        intro x hx k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg hx k)]
      have hcard_eq : (Fintype.card (Fin n → Bool) : ℝ) ^ (2 ^ n) =
          (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ) := by
        simp [Fintype.card_fun]
      have hprod : (∏ _k : Fin (2 ^ n), (1 / Real.sqrt (Fintype.card (Fin n → Bool) : ℝ))) =
          1 / Real.sqrt (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, one_pow,
            hsqrt_pow _ (Nat.cast_nonneg _) _, hcard_eq]
      rw [hprod, mul_comm]
    · intro q _ hq; simp [Matrix.one_apply, Ne.symm hq]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ t ih =>
    simp only [execStdBitstringXorQROM, applyAlgUnitary, stdBitstringXorOracle, execFixedH3]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _
    rcases q with ⟨qa, qx, qy⟩
    have hxor : (fun k => xor (qy k) (H qx k)) = xorVec qy (H qx) := rfl
    rw [hxor, ih qa qx (xorVec qy (H qx))]
    ring

lemma execFixedH3_step1 {n d : Nat} (H : Fin (2 ^ n) → (Fin n → Bool)) (p : ThreeIdx n) :
    execFixedH3 n d H 1 p =
      if p.1 = (H (anchor0 n), anchor0 n) ∧ p.2.2 = zeroY n then
        ((uPoolVec n d p.2.1 : ℝ) : ℂ)
      else 0 := by
  simp only [execFixedH3, threeU]
  rw [mul_mulVec_apply]
  have hinner : ∀ k : ThreeIdx n,
      ∑ q : ThreeIdx n, swapVYMat n k q * threeV0 n (q.1, q.2.1, xorVec q.2.2 (H q.2.1)) =
      if k = ((H (anchor0 n), anchor0 n), anchor0 n, zeroY n) then 1 else 0 := by
    intro k
    unfold swapVYMat
    rw [permMat_mulVec _ (swapVYEquiv_invol n)]
    simp only [swapVYEquiv, Equiv.coe_fn_mk, threeV0]
    rcases k with ⟨⟨kv, kc⟩, kx, ky⟩
    simp only [Prod.mk.injEq]
    by_cases h : (kv = H (anchor0 n) ∧ kc = anchor0 n) ∧ kx = anchor0 n ∧ ky = zeroY n
    · rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      simp [xorVec_self]
    · rw [if_neg h]
      split_ifs with h2
      · rcases h2 with ⟨⟨rfl, rfl⟩, rfl, hxor⟩
        exfalso; apply h; refine ⟨⟨?_, rfl⟩, rfl, rfl⟩
        have := congrArg (fun z => xorVec z (H (anchor0 n))) hxor
        simp only [xorVec_cancel_right, xorVec_zero_left] at this
        exact this
      · rfl
  simp_rw [hinner]
  rw [Finset.sum_eq_single ((H (anchor0 n), anchor0 n), anchor0 n, zeroY n)]
  · rw [if_pos rfl, mul_one]
    unfold loadPoolMat
    by_cases hanc : p.1 = (H (anchor0 n), anchor0 n) ∧ p.2.2 = zeroY n
    · rw [if_pos hanc, if_pos hanc]
      have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      by_cases hx0 : p.2.1 = anchor0 n
      · rw [hx0, if_pos rfl]
        unfold uPoolVec wLoadVec
        simp only [↓reduceIte, anchor0_not_inPool]
        have h1 : 2 * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 := by
          field_simp [hs2_ne]
        rw [h1]; simp
      · rw [if_neg hx0, zero_sub]
        unfold uPoolVec wLoadVec
        rw [if_neg hx0, if_pos rfl]
        by_cases hxp : inPool d p.2.1
        · rw [if_pos hxp, if_pos hxp]
          have h2 : -(2 * -(1 / (Real.sqrt 2 * Real.sqrt (d : ℝ))) * (1 / Real.sqrt 2)) =
              1 / Real.sqrt (d : ℝ) := by
            calc -(2 * -(1 / (Real.sqrt 2 * Real.sqrt (d : ℝ))) * (1 / Real.sqrt 2))
                = 2 / (Real.sqrt 2 ^ 2 * Real.sqrt (d : ℝ)) := by ring
              _ = 1 / Real.sqrt (d : ℝ) := by rw [hs2_sq]; ring
          rw [← Complex.ofReal_neg, h2]
        · rw [if_neg hxp, if_neg hxp]; simp
    · rw [if_neg hanc, if_neg hanc]
  · intro k _ hk; rw [if_neg hk, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma execFixedH3_step2 {n d : Nat} {xStar : Fin (2 ^ n)} {H : Fin (2 ^ n) → (Fin n → Bool)}
    (hfav : IsUniqueMatchAt n d xStar H) (p : ThreeIdx n) :
    execFixedH3 n d H 2 p =
      if p.1 = (H (anchor0 n), anchor0 n) ∧ p.2.2 = H p.2.1 then
        (if p.2.1 = xStar then -((uPoolVec n d p.2.1 : ℝ) : ℂ) else ((uPoolVec n d p.2.1 : ℝ) : ℂ))
      else 0 := by
  change ∑ q : ThreeIdx n, signMatchMat n p q *
      execFixedH3 n d H 1 (q.1, q.2.1, xorVec q.2.2 (H q.2.1)) = _
  unfold signMatchMat
  rw [diagSignMat_mulVec, execFixedH3_step1]
  have hxor_iff : xorVec p.2.2 (H p.2.1) = zeroY n ↔ p.2.2 = H p.2.1 := by
    constructor
    · intro h
      have := congrArg (fun z => xorVec z (H p.2.1)) h
      simpa [xorVec_cancel_right, xorVec_zero_left] using this
    · intro h; rw [h, xorVec_self]
  by_cases hanc : p.1 = (H (anchor0 n), anchor0 n) ∧ p.2.2 = H p.2.1
  · rcases hanc with ⟨h1, h2⟩
    simp only [h1, h2, xorVec_self, and_self, ↓reduceIte]
    by_cases hxs : p.2.1 = xStar
    · simp only [hxs, hfav.2.1, ↓reduceIte]
    · simp only [hxs, ↓reduceIte]
      by_cases hxp : inPool d p.2.1
      · have hne : H p.2.1 ≠ H (anchor0 n) := hfav.2.2 p.2.1 hxp hxs
        simp only [hne, ↓reduceIte]
      · unfold uPoolVec; simp only [hxp, ↓reduceIte, Complex.ofReal_zero, neg_zero, ite_self]
  · have h1x : ¬ (p.1 = (H (anchor0 n), anchor0 n) ∧ xorVec p.2.2 (H p.2.1) = zeroY n) :=
      fun h => hanc ⟨h.1, hxor_iff.mp h.2⟩
    simp only [h1x, hanc, ↓reduceIte, neg_zero, ite_self]

/-- **Exact 3-Query Marked Amplitude (`(3 - 4/d) / √d`):**
    On EVERY unique-match oracle `IsUniqueMatchAt n d xStar H`, the final literal state
    `execFixedH3 n d H 3` places amplitude `(3 - 4/d) / √d` on `((H (anchor0 n), xStar), anchor0 n, 0)`! -/
theorem execFixedH3_step3_marked {n d : Nat} (hd : 1 ≤ d) (hdN : d + 1 ≤ 2 ^ n)
    {xStar : Fin (2 ^ n)} {H : Fin (2 ^ n) → (Fin n → Bool)}
    (hfav : IsUniqueMatchAt n d xStar H) :
    execFixedH3 n d H 3 ((H (anchor0 n), xStar), anchor0 n, zeroY n) =
      (((3 - 4 / (d : ℝ)) / Real.sqrt (d : ℝ) : ℝ) : ℂ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsd_sq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hd_pos)
  have hsd_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
  change ∑ q : ThreeIdx n, (swapCandXMat n * diffPoolMat n d)
      ((H (anchor0 n), xStar), anchor0 n, zeroY n) q *
      execFixedH3 n d H 2 (q.1, q.2.1, xorVec q.2.2 (H q.2.1)) = _
  rw [mul_mulVec_apply]
  unfold swapCandXMat
  rw [permMat_mulVec _ (swapCandXEquiv_invol n)]
  simp only [swapCandXEquiv, Equiv.coe_fn_mk]
  -- Evaluate `diffPoolMat` applied to the Query-3-erased state at `((H 0, 0), xStar, 0)`!
  have hstep2_erased : ∀ q : ThreeIdx n,
      execFixedH3 n d H 2 (q.1, q.2.1, xorVec q.2.2 (H q.2.1)) =
      if q.1 = (H (anchor0 n), anchor0 n) ∧ q.2.2 = zeroY n then
        (if q.2.1 = xStar then -((uPoolVec n d q.2.1 : ℝ) : ℂ) else ((uPoolVec n d q.2.1 : ℝ) : ℂ))
      else 0 := by
    intro q
    rw [execFixedH3_step2 hfav]
    have hiff : xorVec q.2.2 (H q.2.1) = H q.2.1 ↔ q.2.2 = zeroY n := by
      constructor
      · intro h
        have := congrArg (fun z => xorVec z (H q.2.1)) h
        simpa [xorVec_cancel_right, xorVec_self] using this
      · intro h; rw [h, xorVec_zero_left]
    by_cases h1 : q.1 = (H (anchor0 n), anchor0 n) ∧ q.2.2 = zeroY n
    · rw [if_pos ⟨h1.1, hiff.mpr h1.2⟩, if_pos h1]
    · rw [if_neg (fun h => h1 ⟨h.1, hiff.mp h.2⟩), if_neg h1]
  simp_rw [hstep2_erased]
  rw [Fintype.sum_prod_type]
  have hcol : ∀ qa : ThreeAnc n,
      (∑ qxy : Fin (2 ^ n) × (Fin n → Bool),
        diffPoolMat n d ((H (anchor0 n), anchor0 n), xStar, zeroY n) (qa, qxy.1, qxy.2) *
          if qa = (H (anchor0 n), anchor0 n) ∧ qxy.2 = zeroY n then
            (if qxy.1 = xStar then -((uPoolVec n d qxy.1 : ℝ) : ℂ) else ((uPoolVec n d qxy.1 : ℝ) : ℂ))
          else 0) =
      if qa = (H (anchor0 n), anchor0 n) then
        ∑ qx : Fin (2 ^ n),
          (((2 * uPoolVec n d xStar * uPoolVec n d qx : ℝ) : ℂ) - (if xStar = qx then 1 else 0)) *
            (if qx = xStar then -((uPoolVec n d qx : ℝ) : ℂ) else ((uPoolVec n d qx : ℝ) : ℂ))
      else 0 := by
    intro qa; rw [Fintype.sum_prod_type]; by_cases hqa : qa = (H (anchor0 n), anchor0 n)
    · subst hqa; rw [if_pos rfl]
      apply Finset.sum_congr rfl; intro qx _
      rw [Finset.sum_eq_single (zeroY n)]
      · unfold diffPoolMat; simp
      · intro qy _ hqy; simp [hqy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hqa]; apply Finset.sum_eq_zero; intro qx _; apply Finset.sum_eq_zero; intro qy _
      simp [hqa]
  simp_rw [hcol]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Split sum into `2 u(xStar) * ∑ u(qx) * sign(qx) u(qx)` minus `(-u(xStar))`!
  have hsplit : ∀ qx : Fin (2 ^ n),
      (((2 * uPoolVec n d xStar * uPoolVec n d qx : ℝ) : ℂ) - (if xStar = qx then 1 else 0)) *
        (if qx = xStar then -((uPoolVec n d qx : ℝ) : ℂ) else ((uPoolVec n d qx : ℝ) : ℂ)) =
      ((2 * uPoolVec n d xStar : ℝ) : ℂ) * ((uPoolVec n d qx ^ 2 : ℝ) : ℂ) -
      (if qx = xStar then ((4 * uPoolVec n d xStar ^ 3 : ℝ) : ℂ) else 0) +
      (if qx = xStar then ((uPoolVec n d xStar : ℝ) : ℂ) else 0) := by
    intro qx; by_cases h : qx = xStar
    · subst h; simp only [↓reduceIte]; push_cast; ring
    · simp only [h, Ne.symm h, ↓reduceIte]; push_cast; ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Complex.ofReal_sum,
             uPoolVec_norm_sq hd hdN, Complex.ofReal_one, mul_one]
  have hux : uPoolVec n d xStar = 1 / Real.sqrt (d : ℝ) := by unfold uPoolVec; rw [if_pos hfav.1]
  rw [hux]
  have hreal : 2 * (1 / Real.sqrt (d : ℝ)) - 4 * (1 / Real.sqrt (d : ℝ)) ^ 3 + 1 / Real.sqrt (d : ℝ) =
      (3 - 4 / (d : ℝ)) / Real.sqrt (d : ℝ) := by
    have h3 : (1 / Real.sqrt (d : ℝ)) ^ 3 = 1 / ((d : ℝ) * Real.sqrt (d : ℝ)) := by
      rw [div_pow, one_pow, pow_succ, hsd_sq]
    rw [h3]; field_simp [ne_of_gt hd_pos, hsd_ne]; ring
  rw [← Complex.ofReal_sub, ← Complex.ofReal_add]
  exact congrArg (fun r : ℝ => (r : ℂ)) hreal

/-- Fixed-`H` collision-finding lower bound `(3 - 4/d)^2 / d` on every unique-match oracle. -/
theorem fixedH3_collProb_ge {n d : Nat} (hd : 1 ≤ d) (hdN : d + 1 ≤ 2 ^ n)
    {xStar : Fin (2 ^ n)} {H : Fin (2 ^ n) → (Fin n → Bool)}
    (hfav : IsUniqueMatchAt n d xStar H) :
    ((3 - 4 / (d : ℝ)) ^ 2 / (d : ℝ)) ≤
      ∑ a : ThreeAnc n, ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
        if (threeOut n a).1 ≠ (threeOut n a).2 ∧ H (threeOut n a).1 = H (threeOut n a).2 then
          ‖execFixedH3 n d H 3 (a, x, y)‖ ^ 2
        else 0 := by
  have h0_ne : anchor0 n ≠ xStar := fun h => by
    have := congrArg Fin.val h; simp only [anchor0] at this; have := hfav.1.1; omega
  have hgood : (threeOut n (H (anchor0 n), xStar)).1 ≠ (threeOut n (H (anchor0 n), xStar)).2 ∧
      H (threeOut n (H (anchor0 n), xStar)).1 = H (threeOut n (H (anchor0 n), xStar)).2 :=
    ⟨h0_ne, hfav.2.1.symm⟩
  have hterm_le : ‖execFixedH3 n d H 3 ((H (anchor0 n), xStar), anchor0 n, zeroY n)‖ ^ 2 ≤
      ∑ a : ThreeAnc n, ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
        if (threeOut n a).1 ≠ (threeOut n a).2 ∧ H (threeOut n a).1 = H (threeOut n a).2 then
          ‖execFixedH3 n d H 3 (a, x, y)‖ ^ 2
        else 0 := by
    have h1 := Finset.single_le_sum
      (f := fun y : Fin n → Bool =>
        if (threeOut n (H (anchor0 n), xStar)).1 ≠ (threeOut n (H (anchor0 n), xStar)).2 ∧
          H (threeOut n (H (anchor0 n), xStar)).1 = H (threeOut n (H (anchor0 n), xStar)).2 then
          ‖execFixedH3 n d H 3 ((H (anchor0 n), xStar), anchor0 n, y)‖ ^ 2 else 0)
      (fun y _ => by dsimp only; rw [if_pos hgood]; positivity) (Finset.mem_univ (zeroY n))
    have h2 := Finset.single_le_sum
      (f := fun x : Fin (2 ^ n) => ∑ y : Fin n → Bool,
        if (threeOut n (H (anchor0 n), xStar)).1 ≠ (threeOut n (H (anchor0 n), xStar)).2 ∧
          H (threeOut n (H (anchor0 n), xStar)).1 = H (threeOut n (H (anchor0 n), xStar)).2 then
          ‖execFixedH3 n d H 3 ((H (anchor0 n), xStar), x, y)‖ ^ 2 else 0)
      (fun x _ => Finset.sum_nonneg (fun y _ => by rw [if_pos hgood]; positivity))
      (Finset.mem_univ (anchor0 n))
    have h3 := Finset.single_le_sum
      (f := fun a : ThreeAnc n => ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
        if (threeOut n a).1 ≠ (threeOut n a).2 ∧ H (threeOut n a).1 = H (threeOut n a).2 then
          ‖execFixedH3 n d H 3 (a, x, y)‖ ^ 2 else 0)
      (fun a _ => Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => by split_ifs <;> positivity)))
      (Finset.mem_univ (H (anchor0 n), xStar))
    dsimp only at h1 h2 h3
    rw [if_pos hgood] at h1
    exact le_trans h1 (le_trans h2 h3)
  rw [execFixedH3_step3_marked hd hdN hfav, Complex.norm_real, Real.norm_eq_abs, _root_.sq_abs,
      div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ))] at hterm_le
  exact hterm_le

/-! ### Part 3: Exact `Fintype.card_piFinset` Count & Master Unconditional Theorem -/

lemma card_uniqueMatchAt_fixed_v {n d : Nat} (hd : 1 ≤ d) (hdN : d + 1 ≤ 2 ^ n)
    (xStar : Fin (2 ^ n)) (hxS : inPool d xStar) (v : Fin n → Bool) :
    (Finset.univ.filter (fun H : Fin (2 ^ n) → (Fin n → Bool) =>
      IsUniqueMatchAt n d xStar H ∧ H (anchor0 n) = v)).card =
      (2 ^ n - 1) ^ (d - 1) * (2 ^ n) ^ (2 ^ n - d - 1) := by
  let allowed : Fin (2 ^ n) → Finset (Fin n → Bool) := fun x =>
    if x = anchor0 n ∨ x = xStar then {v}
    else if inPool d x then Finset.univ.erase v
    else Finset.univ
  have heq : Finset.univ.filter (fun H : Fin (2 ^ n) → (Fin n → Bool) =>
      IsUniqueMatchAt n d xStar H ∧ H (anchor0 n) = v) = Fintype.piFinset allowed := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, IsUniqueMatchAt]
    constructor
    · rintro ⟨⟨_, hxStar_eq, hother⟩, h0⟩ x
      unfold allowed
      by_cases h0s : x = anchor0 n ∨ x = xStar
      · rw [if_pos h0s]; simp only [Finset.mem_singleton]
        rcases h0s with rfl | rfl
        · exact h0
        · rw [hxStar_eq, h0]
      · rw [if_neg h0s]
        by_cases hxp : inPool d x
        · rw [if_pos hxp]
          have hne : x ≠ xStar := fun h => h0s (Or.inr h)
          have h1 := hother x hxp hne
          rw [h0] at h1; simp [h1]
        · rw [if_neg hxp]; exact Finset.mem_univ _
    · intro hall
      have h0 : H (anchor0 n) = v := by have := hall (anchor0 n); unfold allowed at this; simpa using this
      have hxs : H xStar = v := by have := hall xStar; unfold allowed at this; simpa using this
      refine ⟨⟨hxS, by rw [hxs, h0], ?_⟩, h0⟩
      intro x hxp hne
      have hx0 : x ≠ anchor0 n := fun h => by subst h; unfold inPool anchor0 at hxp; dsimp only at hxp; omega
      have hmem := hall x; unfold allowed at hmem
      rw [if_neg (by tauto), if_pos hxp] at hmem
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hmem
      rw [h0]; exact hmem
  rw [heq, Fintype.card_piFinset]
  let A : Finset (Fin (2 ^ n)) := {anchor0 n, xStar}
  let B : Finset (Fin (2 ^ n)) := (poolSet n d).erase xStar
  let C : Finset (Fin (2 ^ n)) := Finset.univ.filter (fun x => x ≠ anchor0 n ∧ ¬ inPool d x)
  have h0_ne_xs : anchor0 n ≠ xStar := fun h => by
    have := congrArg Fin.val h; simp only [anchor0] at this; have := hxS.1; omega
  have hcardA : A.card = 2 := Finset.card_pair h0_ne_xs
  have hcardB : B.card = d - 1 := by
    have hmem : xStar ∈ poolSet n d := by simp [poolSet, hxS]
    rw [Finset.card_erase_of_mem hmem, card_poolSet hdN]
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
    simp only [B, poolSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hxB
    rcases hxA with rfl | rfl
    · unfold inPool anchor0 at hxB; dsimp only at hxB; omega
    · exact hxB.1 rfl
  have hdisj_ABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]; intro x hxAB hxC
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hxC
    simp only [Finset.mem_union, A, B, poolSet, Finset.mem_insert, Finset.mem_singleton,
               Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hxAB
    rcases hxAB with (rfl | rfl) | ⟨_, hxp⟩
    · exact hxC.1 rfl
    · exact hxC.2 hxS
    · exact hxC.2 hxp
  have hunion : (A ∪ B) ∪ C = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, A, B, C, poolSet,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, Finset.mem_filter, true_and]
    by_cases h0 : x = anchor0 n
    · left; left; left; exact h0
    · by_cases hxp : inPool d x
      · by_cases hxs : x = xStar
        · left; left; right; exact hxs
        · left; right; exact ⟨hxs, hxp⟩
      · right; exact ⟨h0, hxp⟩
  have hcardC : C.card = 2 ^ n - d - 1 := by
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj_ABC, Finset.card_union_of_disjoint hdisj_AB,
        Finset.card_univ, Fintype.card_fin, hcardA, hcardB] at htot
    omega
  rw [← hunion, Finset.prod_union hdisj_ABC, Finset.prod_union hdisj_AB]
  have hprodA : ∏ x ∈ A, (allowed x).card = 1 := by
    apply Finset.prod_eq_one; intro x hx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    unfold allowed; rw [if_pos hx]; simp
  have hprodB : ∏ x ∈ B, (allowed x).card = (2 ^ n - 1) ^ (d - 1) := by
    have hconst : ∀ x ∈ B, (allowed x).card = 2 ^ n - 1 := by
      intro x hx
      simp only [B, poolSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hx0 : x ≠ anchor0 n := fun h => by subst h; unfold inPool anchor0 at hx; dsimp only at hx; omega
      unfold allowed; rw [if_neg (by tauto), if_pos hx.2, Finset.card_erase_of_mem (Finset.mem_univ v),
                          Finset.card_univ]; simp
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcardB]
  have hprodC : ∏ x ∈ C, (allowed x).card = (2 ^ n) ^ (2 ^ n - d - 1) := by
    have hconst : ∀ x ∈ C, (allowed x).card = 2 ^ n := by
      intro x hx
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hne_xs : x ≠ xStar := fun h => hx.2 (h ▸ hxS)
      unfold allowed; rw [if_neg (by tauto), if_neg hx.2, Finset.card_univ]; simp
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcardC]
  rw [hprodA, hprodB, hprodC, one_mul]

/-- **MASTER UNCONDITIONAL 3-QUERY LITERAL `execStdBitstringXorQROM` LOWER BOUND:**
    For ALL `n, d` with `1 ≤ d` and `d + 1 ≤ 2^n`, our explicit 3-query unitary circuit on the
    literal standard bitstring XOR-QROM (`X = Fin (2^n)`) satisfies:
      `2^n * stdCollisionFindProb (threeOut n) ψ_3 ≥ (1 - (d - 1) / 2^n) * (3 - 4 / d)^2`! -/
theorem literal_three_query_collision_find_master_lb (n d : Nat) (hd : 1 ≤ d) (hdN : d + 1 ≤ 2 ^ n) :
    (1 - ((d - 1 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) * ((3 - 4 / (d : ℝ)) ^ 2) ≤
      ((2 ^ n : Nat) : ℝ) *
        stdCollisionFindProb (threeOut n)
          (execStdBitstringXorQROM n (threeU n d)
            (applyAlgUnitary (1 : Matrix (ThreeIdx n) (ThreeIdx n) ℂ) (uniformInitState (threeV0 n))) 3) := by
  set M : ℝ := ((2 ^ n : Nat) : ℝ)
  have hM_pos : 0 < M := by dsimp only [M]; exact_mod_cast Nat.two_pow_pos n
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hcardH_pos : (0 : ℝ) < (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin (2 ^ n) → (Fin n → Bool))
  have hcardH_eq : (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ) = M ^ (2 ^ n) := by simp [M]
  have hprob_eq :
      stdCollisionFindProb (threeOut n)
        (execStdBitstringXorQROM n (threeU n d)
          (applyAlgUnitary (1 : Matrix (ThreeIdx n) (ThreeIdx n) ℂ) (uniformInitState (threeV0 n))) 3) =
      (1 / (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ)) *
        ∑ H : Fin (2 ^ n) → (Fin n → Bool),
          ∑ a : ThreeAnc n, ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
            if (threeOut n a).1 ≠ (threeOut n a).2 ∧ H (threeOut n a).1 = H (threeOut n a).2 then
              ‖execFixedH3 n d H 3 (a, x, y)‖ ^ 2
            else 0 := by
    unfold stdCollisionFindProb
    have hnorm_fac : ∀ a x y H,
        ‖execStdBitstringXorQROM n (threeU n d)
          (applyAlgUnitary (1 : Matrix (ThreeIdx n) (ThreeIdx n) ℂ) (uniformInitState (threeV0 n))) 3
          ⟨a, x, y, H⟩‖ ^ 2 =
        (1 / (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ)) * ‖execFixedH3 n d H 3 (a, x, y)‖ ^ 2 := by
      intro a x y H
      rw [execStdBitstringXorQROM_eq_fixedH3, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          _root_.sq_abs, div_pow, one_pow, Real.sq_sqrt (le_of_lt hcardH_pos)]
    have hrew : ∀ a x y H,
        (if (threeOut n a).1 ≠ (threeOut n a).2 ∧ H (threeOut n a).1 = H (threeOut n a).2 then
          ‖execStdBitstringXorQROM n (threeU n d)
            (applyAlgUnitary (1 : Matrix (ThreeIdx n) (ThreeIdx n) ℂ) (uniformInitState (threeV0 n))) 3
            ⟨a, x, y, H⟩‖ ^ 2
        else 0) =
        (1 / (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ)) *
          (if (threeOut n a).1 ≠ (threeOut n a).2 ∧ H (threeOut n a).1 = H (threeOut n a).2 then
            ‖execFixedH3 n d H 3 (a, x, y)‖ ^ 2
          else 0) := by
      intro a x y H; split_ifs with h
      · exact hnorm_fac a x y H
      · simp
    simp_rw [hrew, ← Finset.mul_sum]; congr 1
    calc ∑ a, ∑ x, ∑ y, ∑ H,
          (if (threeOut n a).1 ≠ (threeOut n a).2 ∧ H (threeOut n a).1 = H (threeOut n a).2 then
            ‖execFixedH3 n d H 3 (a, x, y)‖ ^ 2 else 0)
        = ∑ a, ∑ x, ∑ H, ∑ y,
            (if (threeOut n a).1 ≠ (threeOut n a).2 ∧ H (threeOut n a).1 = H (threeOut n a).2 then
              ‖execFixedH3 n d H 3 (a, x, y)‖ ^ 2 else 0) := by
          apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
      _ = ∑ a, ∑ H, ∑ x, ∑ y,
            (if (threeOut n a).1 ≠ (threeOut n a).2 ∧ H (threeOut n a).1 = H (threeOut n a).2 then
              ‖execFixedH3 n d H 3 (a, x, y)‖ ^ 2 else 0) := by
          apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
      _ = ∑ H, ∑ a, ∑ x, ∑ y,
            (if (threeOut n a).1 ≠ (threeOut n a).2 ∧ H (threeOut n a).1 = H (threeOut n a).2 then
              ‖execFixedH3 n d H 3 (a, x, y)‖ ^ 2 else 0) := Finset.sum_comm
  rw [hprob_eq]
  let Fset : Finset (Fin (2 ^ n) → (Fin n → Bool)) :=
    (poolSet n d).biUnion (fun xStar =>
      Finset.univ.biUnion (fun v : Fin n → Bool =>
        Finset.univ.filter (fun H => IsUniqueMatchAt n d xStar H ∧ H (anchor0 n) = v)))
  have hsub :
      (∑ _H ∈ Fset, ((3 - 4 / (d : ℝ)) ^ 2 / (d : ℝ))) ≤
      ∑ H : Fin (2 ^ n) → (Fin n → Bool),
        ∑ a : ThreeAnc n, ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
          if (threeOut n a).1 ≠ (threeOut n a).2 ∧ H (threeOut n a).1 = H (threeOut n a).2 then
            ‖execFixedH3 n d H 3 (a, x, y)‖ ^ 2
          else 0 := by
    have h1 : (∑ _H ∈ Fset, ((3 - 4 / (d : ℝ)) ^ 2 / (d : ℝ))) ≤
        ∑ H ∈ Fset,
          ∑ a : ThreeAnc n, ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
            if (threeOut n a).1 ≠ (threeOut n a).2 ∧ H (threeOut n a).1 = H (threeOut n a).2 then
              ‖execFixedH3 n d H 3 (a, x, y)‖ ^ 2
            else 0 := by
      apply Finset.sum_le_sum; intro H hH
      simp only [Fset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hH
      rcases hH with ⟨xStar, _, v, hfav, _⟩
      exact fixedH3_collProb_ge hd hdN hfav
    refine le_trans h1 ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Fset)
      (fun H _ _ => Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun x _ =>
        Finset.sum_nonneg (fun y _ => by split_ifs <;> positivity))))
  have hFcard : Fset.card = d * 2 ^ n * (2 ^ n - 1) ^ (d - 1) * (2 ^ n) ^ (2 ^ n - d - 1) := by
    have hdisj_x : Set.PairwiseDisjoint (poolSet n d : Set (Fin (2 ^ n)))
        (fun xStar => Finset.univ.biUnion (fun v : Fin n → Bool =>
          Finset.univ.filter (fun H => IsUniqueMatchAt n d xStar H ∧ H (anchor0 n) = v))) := by
      intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro H h1 h2
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨v₁, hfav₁, _⟩; rcases h2 with ⟨v₂, hfav₂, _⟩
      exact hfav₁.2.2 x₂ hfav₂.1 (Ne.symm hne) hfav₂.2.1
    rw [Finset.card_biUnion hdisj_x]
    have hinner_card : ∀ xStar ∈ poolSet n d,
        (Finset.univ.biUnion (fun v : Fin n → Bool =>
          Finset.univ.filter (fun H => IsUniqueMatchAt n d xStar H ∧ H (anchor0 n) = v))).card =
        2 ^ n * (2 ^ n - 1) ^ (d - 1) * (2 ^ n) ^ (2 ^ n - d - 1) := by
      intro xStar hxS
      have hxs_p : inPool d xStar := by
        simp only [poolSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxS; exact hxS
      have hdisj_v : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n → Bool)) : Set (Fin n → Bool))
          (fun v => Finset.univ.filter (fun H => IsUniqueMatchAt n d xStar H ∧ H (anchor0 n) = v)) := by
        intro v₁ _ v₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro H h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
      rw [Finset.card_biUnion hdisj_v]
      have hconst_v : ∀ v ∈ (Finset.univ : Finset (Fin n → Bool)),
          (Finset.univ.filter (fun H => IsUniqueMatchAt n d xStar H ∧ H (anchor0 n) = v)).card =
          (2 ^ n - 1) ^ (d - 1) * (2 ^ n) ^ (2 ^ n - d - 1) :=
        fun v _ => card_uniqueMatchAt_fixed_v hd hdN xStar hxs_p v
      rw [Finset.sum_congr rfl hconst_v, Finset.sum_const, Finset.card_univ]
      have hcardY : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
      rw [hcardY, smul_eq_mul]; ring
    rw [Finset.sum_congr rfl hinner_card, Finset.sum_const, card_poolSet hdN, smul_eq_mul]; ring
  rw [Finset.sum_const, hFcard, nsmul_eq_mul] at hsub
  have hprob_lb :
      M * ((1 / M ^ (2 ^ n)) *
        (((d * 2 ^ n * (2 ^ n - 1) ^ (d - 1) * (2 ^ n) ^ (2 ^ n - d - 1) : Nat) : ℝ) *
          ((3 - 4 / (d : ℝ)) ^ 2 / (d : ℝ)))) ≤
      M * ((1 / (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ)) *
        ∑ H : Fin (2 ^ n) → (Fin n → Bool),
          ∑ a : ThreeAnc n, ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
            if (threeOut n a).1 ≠ (threeOut n a).2 ∧ H (threeOut n a).1 = H (threeOut n a).2 then
              ‖execFixedH3 n d H 3 (a, x, y)‖ ^ 2
            else 0) := by
    rw [hcardH_eq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (by positivity)) (le_of_lt hM_pos)
  refine le_trans ?_ hprob_lb
  have hpow_split : M ^ (2 ^ n) = M ^ (d + 1) * M ^ (2 ^ n - d - 1) := by
    rw [← pow_add]; congr 1; omega
  have hcast1 : ((2 ^ n - 1 : Nat) : ℝ) = M - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ n)]; simp [M]
  have hfac_eq :
      M * ((1 / M ^ (2 ^ n)) *
        (((d * 2 ^ n * (2 ^ n - 1) ^ (d - 1) * (2 ^ n) ^ (2 ^ n - d - 1) : Nat) : ℝ) *
          ((3 - 4 / (d : ℝ)) ^ 2 / (d : ℝ)))) =
      ((1 - 1 / M) ^ (d - 1)) * ((3 - 4 / (d : ℝ)) ^ 2) := by
    push_cast [hcast1]
    rw [show ((2 : ℝ) ^ n) = M by simp [M], hpow_split]
    have hM_d1 : M ^ (d + 1) = M * M * M ^ (d - 1) := by
      have hexp : d + 1 = 1 + 1 + (d - 1) := by omega
      rw [hexp, pow_add, pow_add, pow_one]
    rw [hM_d1]
    have h1m : (1 - 1 / M) ^ (d - 1) = (M - 1) ^ (d - 1) / M ^ (d - 1) := by
      rw [show 1 - 1 / M = (M - 1) / M by field_simp [hM_ne], div_pow]
    rw [h1m]
    have hMp1 : M ^ (2 ^ n - d - 1) ≠ 0 := pow_ne_zero _ hM_ne
    have hMp2 : M ^ (d - 1) ≠ 0 := pow_ne_zero _ hM_ne
    field_simp [hM_ne, ne_of_gt hd_pos, hMp1, hMp2]; ring
  rw [hfac_eq]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hε1 : 1 / M ≤ 1 := by
    rw [div_le_one hM_pos]; dsimp only [M]; exact_mod_cast (by omega : 1 ≤ 2 ^ n)
  have hbern := bernoulli_pow_ge hε1 (d - 1)
  have hrew : ((d - 1 : Nat) : ℝ) * (1 / M) = ((d - 1 : Nat) : ℝ) / M := by ring
  linarith only [hbern, hrew]

/-! ### Part 4: Headline Concrete (`∀ n ≥ 10`, `∀ n ≥ 12`) & Asymptotic (`→ 1/3`) Theorems -/

/-- **HEADLINE THEOREM 1 (Every `n ≥ 10` — Including SHA-128/256/512 — Strictly Beats `8/27` & `3/10`!):**
    For EVERY `n ≥ 10`, our explicit 3-query literal `execStdBitstringXorQROM` circuit (`d = 52`)
    with ZERO readout queries satisfies `(8/27) · 3³ < (3/10) · 3³ < 2^n · stdCollisionFindProb`! -/
theorem unconditional_literal_T3_all_n_ge_10_beats_8_27_and_3_10 (n : Nat) (hn : 10 ≤ n) :
    (8 / 27 : ℝ) * (3 : ℝ) ^ 3 < (3 / 10 : ℝ) * (3 : ℝ) ^ 3 ∧
    (3 / 10 : ℝ) * (3 : ℝ) ^ 3 <
      ((2 ^ n : Nat) : ℝ) *
        stdCollisionFindProb (threeOut n)
          (execStdBitstringXorQROM n (threeU n 52)
            (applyAlgUnitary (1 : Matrix (ThreeIdx n) (ThreeIdx n) ℂ) (uniformInitState (threeV0 n))) 3) := by
  have h2n : 1024 ≤ 2 ^ n := le_trans (by norm_num : 1024 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by omega) hn)
  have hlb := literal_three_query_collision_find_master_lb n 52 (by omega) (by omega)
  refine ⟨by norm_num, lt_of_lt_of_le ?_ hlb⟩
  have h2n_r : (1024 : ℝ) ≤ ((2 ^ n : Nat) : ℝ) := by exact_mod_cast h2n
  have hfrac : ((52 - 1 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) ≤ (51 : ℝ) / 1024 := by
    simp only [show 52 - 1 = 51 from rfl, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2n_r
  have hnum : (3 / 10 : ℝ) * (3 : ℝ) ^ 3 < (1 - (51 : ℝ) / 1024) * (3 - 4 / (52 : ℝ)) ^ 2 := by norm_num
  have hmul : (1 - (51 : ℝ) / 1024) * (3 - 4 / (52 : ℝ)) ^ 2 ≤
      (1 - ((52 - 1 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) * (3 - 4 / (52 : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hfrac]) (sq_nonneg _)
  linarith only [hnum, hmul]

/-- **HEADLINE THEOREM 2 (Every `n ≥ 12` Strictly Beats `31/100` & `251/800`!):**
    For EVERY `n ≥ 12`, our explicit 3-query literal `execStdBitstringXorQROM` circuit (`d = 104`)
    satisfies `(31/100) · 3³ < (251/800) · 3³ < 2^n · stdCollisionFindProb`! -/
theorem unconditional_literal_T3_all_n_ge_12_beats_31_100_and_251_800 (n : Nat) (hn : 12 ≤ n) :
    (31 / 100 : ℝ) * (3 : ℝ) ^ 3 < (251 / 800 : ℝ) * (3 : ℝ) ^ 3 ∧
    (251 / 800 : ℝ) * (3 : ℝ) ^ 3 <
      ((2 ^ n : Nat) : ℝ) *
        stdCollisionFindProb (threeOut n)
          (execStdBitstringXorQROM n (threeU n 104)
            (applyAlgUnitary (1 : Matrix (ThreeIdx n) (ThreeIdx n) ℂ) (uniformInitState (threeV0 n))) 3) := by
  have h2n : 4096 ≤ 2 ^ n := le_trans (by norm_num : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by omega) hn)
  have hlb := literal_three_query_collision_find_master_lb n 104 (by omega) (by omega)
  refine ⟨by norm_num, lt_of_lt_of_le ?_ hlb⟩
  have h2n_r : (4096 : ℝ) ≤ ((2 ^ n : Nat) : ℝ) := by exact_mod_cast h2n
  have hfrac : ((104 - 1 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) ≤ (103 : ℝ) / 4096 := by
    simp only [show 104 - 1 = 103 from rfl, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2n_r
  have hnum : (251 / 800 : ℝ) * (3 : ℝ) ^ 3 < (1 - (103 : ℝ) / 4096) * (3 - 4 / (104 : ℝ)) ^ 2 := by norm_num
  have hmul : (1 - (103 : ℝ) / 4096) * (3 - 4 / (104 : ℝ)) ^ 2 ≤
      (1 - ((104 - 1 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) * (3 - 4 / (104 : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hfrac]) (sq_nonneg _)
  linarith only [hnum, hmul]

/-- **HEADLINE THEOREM 3 (Asymptotic `n, d → ∞` Limit `1/3` at `T = 3`):**
    For EVERY `ε > 0`, there exist `n, d` (`1 ≤ d`, `d + 1 ≤ 2^n`) such that our explicit 3-query
    literal `execStdBitstringXorQROM` circuit achieves `2^n · stdCollisionFindProb > (1/3 - ε) · 3³`! -/
theorem unconditional_literal_T3_approaches_one_third (ε : ℝ) (hε : 0 < ε) :
    ∃ (n d : Nat), 1 ≤ d ∧ d + 1 ≤ 2 ^ n ∧
      ((1 / 3 : ℝ) - ε) * (3 : ℝ) ^ 3 <
        ((2 ^ n : Nat) : ℝ) *
          stdCollisionFindProb (threeOut n)
            (execStdBitstringXorQROM n (threeU n d)
              (applyAlgUnitary (1 : Matrix (ThreeIdx n) (ThreeIdx n) ℂ) (uniformInitState (threeV0 n))) 3) := by
  obtain ⟨d, hd_gt⟩ := exists_nat_gt (max (10 : ℝ) (4 / ε))
  have hd_ge10 : (10 : ℝ) < (d : ℝ) := lt_of_le_of_lt (le_max_left _ _) hd_gt
  have hd_ge_eps : 4 / ε < (d : ℝ) := lt_of_le_of_lt (le_max_right _ _) hd_gt
  have hd_nat : 10 < d := by exact_mod_cast hd_ge10
  have hd1 : 1 ≤ d := by omega
  obtain ⟨M0, hM0_gt⟩ := exists_nat_gt (max (2 * (d : ℝ)) (2 * (d : ℝ) / ε))
  let n : Nat := M0 + 1
  have h2n_gt : (M0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by
    have hnat : M0 < 2 ^ n := by
      have := Nat.lt_two_pow_self (n := M0)
      have hmono : 2 ^ M0 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact_mod_cast hnat
  have h2n_ge2d : 2 * (d : ℝ) < ((2 ^ n : Nat) : ℝ) :=
    lt_trans (lt_of_le_of_lt (le_max_left _ _) hM0_gt) h2n_gt
  have h2n_ge_eps : 2 * (d : ℝ) / ε < ((2 ^ n : Nat) : ℝ) :=
    lt_trans (lt_of_le_of_lt (le_max_right _ _) hM0_gt) h2n_gt
  have hdN : d + 1 ≤ 2 ^ n := by
    have hnat : 2 * d < 2 ^ n := by exact_mod_cast h2n_ge2d
    omega
  refine ⟨n, d, hd1, hdN, ?_⟩
  have hlb := literal_three_query_collision_find_master_lb n d hd1 hdN
  refine lt_of_lt_of_le ?_ hlb
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by exact_mod_cast Nat.two_pow_pos n
  have hpart1 : 9 - 6 * ε < (3 - 4 / (d : ℝ)) ^ 2 := by
    have h4d : 4 / (d : ℝ) < ε := by
      rw [div_lt_iff₀ hd_pos]; have := (div_lt_iff₀ hε).mp hd_ge_eps; linarith
    have hsq : (3 - 4 / (d : ℝ)) ^ 2 = 9 - 24 / (d : ℝ) + (4 / (d : ℝ)) ^ 2 := by ring
    -- Wait: `24 / d < 6 * ε`!
    have h24 : 24 / (d : ℝ) < 6 * ε := by linarith
    nlinarith [hsq, h24, sq_nonneg (4 / (d : ℝ))]
  have hpart2 : 1 - ε / 2 < 1 - ((d - 1 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) := by
    have hcast : ((d - 1 : Nat) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
    have hfrac : ((d - 1 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) ≤ (d : ℝ) / ((2 ^ n : Nat) : ℝ) :=
      div_le_div_of_nonneg_right hcast (le_of_lt h2n_pos)
    have hsmall : (d : ℝ) / ((2 ^ n : Nat) : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ h2n_pos]; have := (div_lt_iff₀ hε).mp h2n_ge_eps; linarith
    linarith
  by_cases hε_big : 1 / 3 ≤ ε
  · have hpos1 : 0 < 1 - ((d - 1 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) := by
      rw [sub_pos, div_lt_one h2n_pos]
      have : ((d - 1 : Nat) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
      linarith
    have hpos2 : 0 < (3 - 4 / (d : ℝ)) ^ 2 := by
      have : (4 : ℝ) / (d : ℝ) < 3 := by rw [div_lt_iff₀ hd_pos]; linarith
      exact sq_pos_of_pos (by linarith)
    have hprod := mul_pos hpos1 hpos2
    have hlhs : ((1 / 3 : ℝ) - ε) * (3 : ℝ) ^ 3 ≤ 0 := by nlinarith
    linarith
  · push_neg at hε_big
    have h1_nn : 0 ≤ 1 - ε / 2 := by linarith
    have h2_nn : 0 ≤ 9 - 6 * ε := by linarith
    have hprod_lt : (1 - ε / 2) * (9 - 6 * ε) <
        (1 - ((d - 1 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) * (3 - 4 / (d : ℝ)) ^ 2 :=
      mul_lt_mul'' hpart2 hpart1 h1_nn h2_nn
    -- `(1 - ε/2)*(9 - 6ε) = 9 - 10.5 ε + 3 ε² > 9 - 27 ε = (1/3 - ε) * 27`!
    have halg : ((1 / 3 : ℝ) - ε) * (3 : ℝ) ^ 3 < (1 - ε / 2) * (9 - 6 * ε) := by nlinarith [hε]
    linarith

end QROMExactConstants.LiteralThreeQueryBeatsEightTwentySevenths
