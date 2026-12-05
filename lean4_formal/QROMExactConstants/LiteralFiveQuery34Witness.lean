/-
LiteralFiveQuery34Witness.lean
Round 20 (Module 35) — End-to-End Unconditional Literal Standard Bitstring XOR-QROM
(`execStdBitstringXorQROM`) 5-Query Single-Anchor Subspace-Grover Circuit on `X = Fin (2^n)`
Achieving `2^30 · stdCollisionFindProb > 33` (and Asymptotically Approaching `34` as `d → ∞`),
Strictly Separating Direct Collision Finding `P_find` from the Compressed-Oracle Ceiling `30.05406`
at `T = 5` via Zero-Readout Uniform-Candidate Interference!

Proved exclusively in pure standard axioms (`[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, zero `Lean.ofReduceBool`, zero `native_decide`, zero `maxHeartbeats`).

Credits:
- 5-query single-anchor 3D `(U, B, V)` Grover witness & `34 - 193 δ + 320 δ² - 204 δ³ + 40 δ⁴`
  algebraic amplification: ChatGPT (`gpt-6.2-sol`)
- Explicit `execStdBitstringXorQROM` unitary circuit (`permMat` + `diagSignMat` + `blockDiffMat`),
  zero-error fixed-`H` tracking, `Fintype.card_piFinset` counting, & pure-axiom Lean 4 formalization: Antigravity
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import QROMExactConstants.StandardOracleCollisionFinding
import QROMExactConstants.V3CircuitUnitary
import QROMExactConstants.SubspaceSuperBHTEightTwentySevenths

namespace QROMExactConstants.LiteralFiveQuery34Witness

open Matrix BigOperators Real Complex
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.StandardOracleCollisionFinding
  QROMExactConstants.V3CircuitUnitary
  QROMExactConstants.SubspaceSuperBHTEightTwentySevenths

/-! ### Part 1: Generic Unitary Matrix Product & Diagonal Sign-Flip Helpers -/

section MatrixHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma unitary_mul {A B : Matrix ι ι ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (A * B)ᴴ * (A * B) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A B, hA, Matrix.one_mul, hB]

/-- Diagonal `±1` sign-flip matrix: `-1` where `P p` holds, `+1` otherwise. -/
def diagSignMat (P : ι → Prop) [DecidablePred P] : Matrix ι ι ℂ :=
  fun p q => if p = q then (if P p then -1 else 1) else 0

theorem diagSignMat_unitary (P : ι → Prop) [DecidablePred P] :
    (diagSignMat P)ᴴ * diagSignMat P = 1 := by
  ext p q
  simp only [Matrix.mul_apply, conjTranspose_apply, diagSignMat, Matrix.one_apply]
  have hterm : ∀ k : ι,
      star (if k = p then (if P k then (-1 : ℂ) else 1) else 0) *
      (if k = q then (if P k then (-1 : ℂ) else 1) else 0) =
      if k = p then (if p = q then 1 else 0) else 0 := by
    intro k
    by_cases hkp : k = p
    · subst hkp
      by_cases hpq : k = q
      · subst hpq; split_ifs <;> simp
      · simp [hpq]
    · simp [hkp]
  simp_rw [hterm]; simp

lemma diagSignMat_mulVec (P : ι → Prop) [DecidablePred P] (ψ : ι → ℂ) (p : ι) :
    ∑ q : ι, diagSignMat P p q * ψ q = if P p then -ψ p else ψ p := by
  have hterm : ∀ q : ι, diagSignMat P p q * ψ q =
      if q = p then (if P p then -ψ p else ψ p) else 0 := by
    intro q; unfold diagSignMat
    by_cases hqp : q = p
    · subst hqp; split_ifs <;> simp
    · have hpq : p ≠ q := Ne.symm hqp
      simp [hqp, hpq]
  simp_rw [hterm]; simp

omit [DecidableEq ι] in
lemma mul_mulVec_apply (A B : Matrix ι ι ℂ) (ψ : ι → ℂ) (p : ι) :
    ∑ q : ι, (A * B) p q * ψ q = ∑ k : ι, A p k * (∑ q : ι, B k q * ψ q) := by
  simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro q _; ring

end MatrixHelpers

/-! ### Part 2: Ancilla, Candidate Pool, Summation Helpers, & Concrete 5-Query Unitary Circuit -/

/-- Phase register of the 5-query single-anchor circuit. -/
inductive FivePhase : Type
  | init
  | dummy
  | push
  | live
  deriving DecidableEq, Fintype

/-- Ancilla state `(v, ph, cand)` storing the anchor hash `v = H(0)`, phase `ph`,
    and final output candidate `cand : Fin (2^n)`. -/
abbrev FiveAnc (n : Nat) := (Fin n → Bool) × FivePhase × Fin (2 ^ n)

/-- Full algorithm index space for `X = Fin (2^n)`, `Y = Fin n → Bool`. -/
abbrev FiveIdx (n : Nat) := AlgIdx (FiveAnc n) (Fin (2 ^ n)) (Fin n → Bool)

/-- Anchor address `0 : Fin (2^n)`. -/
def anchor0 (n : Nat) : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩

/-- Candidate pool predicate `1 ≤ x.val ≤ d`. -/
def inPool (d : Nat) {n : Nat} (x : Fin (2 ^ n)) : Prop :=
  1 ≤ x.val ∧ x.val ≤ d

instance instDecInPool (d n : Nat) : DecidablePred (inPool d (n := n)) :=
  fun x => inferInstanceAs (Decidable (1 ≤ x.val ∧ x.val ≤ d))

/-- Candidate pool as a `Finset (Fin (2^n))`. -/
def poolSet (n d : Nat) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter (inPool d)

lemma card_poolSet {n d : Nat} (hdN : d + 1 ≤ 2 ^ n) : (poolSet n d).card = d := by
  have hbij : (poolSet n d).card = (Finset.univ : Finset (Fin d)).card := by
    apply Finset.card_bij (fun (x : Fin (2 ^ n)) hx =>
      (⟨x.val - 1, by
        simp only [poolSet, Finset.mem_filter, Finset.mem_univ, true_and, inPool] at hx
        omega⟩ : Fin d))
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [poolSet, Finset.mem_filter, Finset.mem_univ, true_and, inPool] at hx₁ hx₂
      have hv : x₁.val - 1 = x₂.val - 1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro i _
      refine ⟨⟨i.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
      simp only [poolSet, Finset.mem_filter, Finset.mem_univ, true_and, inPool]
      omega
  simpa using hbij

lemma sum_fiveIdx {n : Nat} {M : Type*} [AddCommMonoid M] (f : FiveIdx n → M) :
    ∑ p : FiveIdx n, f p =
      ∑ v : Fin n → Bool, ∑ ph : FivePhase, ∑ cand : Fin (2 ^ n),
        ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool, f ((v, ph, cand), x, y) := by
  simp only [Fintype.sum_prod_type]

lemma sum_fivePhase {M : Type*} [AddCommMonoid M] (f : FivePhase → M) :
    ∑ ph : FivePhase, f ph = f .init + f .dummy + f .push + f .live := by
  have huniv : (Finset.univ : Finset FivePhase) = {.init, .dummy, .push, .live} := by
    ext ph; cases ph <;> simp
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
             not_false_eq_true, Finset.sum_singleton]
  simp only [add_assoc]

lemma sum_two_points_Y {n : Nat} {v : Fin n → Bool} (hv : v ≠ zeroY n) (c : ℝ) :
    ∑ y : Fin n → Bool, (if y = zeroY n ∨ y = v then c else 0) = 2 * c := by
  have hdisj : ∀ y : Fin n → Bool,
      (if y = zeroY n ∨ y = v then c else 0) =
      (if y = zeroY n then c else 0) + (if y = v then c else 0) := by
    intro y
    by_cases h1 : y = zeroY n
    · subst h1; simp [Ne.symm hv]
    · by_cases h2 : y = v
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp_rw [hdisj, Finset.sum_add_distrib]; simp; ring

lemma sum_two_points_YC {n : Nat} {v : Fin n → Bool} (hv : v ≠ zeroY n) (c : ℝ) :
    ∑ y : Fin n → Bool, (if y = zeroY n ∨ y = v then (c : ℂ) else 0) = ((2 * c : ℝ) : ℂ) := by
  have hcast : (∑ y : Fin n → Bool, if y = zeroY n ∨ y = v then (c : ℂ) else 0) =
      ((∑ y : Fin n → Bool, if y = zeroY n ∨ y = v then c else 0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro y _; split_ifs <;> simp
  rw [hcast, sum_two_points_Y hv]

/-- Deterministic classical output readout `fiveOut (v, ph, cand) = (0, cand)`. -/
def fiveOut (n : Nat) (a : FiveAnc n) : Fin (2 ^ n) × Fin (2 ^ n) :=
  (anchor0 n, a.2.2)

/-- Initial normalized algorithm vector concentrated at `((0^n, .init, 0), 0, 0^n)`. -/
def fiveV0 (n : Nat) : FiveIdx n → ℂ :=
  fun p => if p = ((zeroY n, FivePhase.init, anchor0 n), anchor0 n, zeroY n) then 1 else 0

lemma fiveV0_norm_sq (n : Nat) : ∑ p : FiveIdx n, ‖fiveV0 n p‖ ^ 2 = 1 := by
  have hterm : ∀ p : FiveIdx n,
      ‖fiveV0 n p‖ ^ 2 =
        if p = ((zeroY n, FivePhase.init, anchor0 n), anchor0 n, zeroY n) then 1 else 0 := by
    intro p; unfold fiveV0; split_ifs <;> simp
  simp_rw [hterm]; simp

/-! #### Unitary Components of `U 0, U 1, U 2, U 3, U 4` -/

/-- `U0_swap`: involution swapping stored anchor `v ↔ y` when `ph = .init, cand = 0, x = 0`. -/
def sigmaU0Swap (n : Nat) (p : FiveIdx n) : FiveIdx n :=
  if p.1.2.1 = FivePhase.init ∧ p.1.2.2 = anchor0 n ∧ p.2.1 = anchor0 n then
    ((p.2.2, FivePhase.init, anchor0 n), anchor0 n, p.1.1)
  else p

lemma sigmaU0Swap_invol (n : Nat) (p : FiveIdx n) : sigmaU0Swap n (sigmaU0Swap n p) = p := by
  rcases p with ⟨⟨v, ph, cand⟩, x, y⟩
  unfold sigmaU0Swap; dsimp only
  by_cases h : ph = FivePhase.init ∧ cand = anchor0 n ∧ x = anchor0 n
  · rcases h with ⟨rfl, rfl, rfl⟩; simp
  · simp [h]

def matU0Swap (n : Nat) : Matrix (FiveIdx n) (FiveIdx n) ℂ :=
  permMat (sigmaU0Swap n)

lemma matU0Swap_unitary (n : Nat) : (matU0Swap n)ᴴ * matU0Swap n = 1 :=
  permMat_unitary (sigmaU0Swap n) (sigmaU0Swap_invol n)

/-- Block partition for `U0_prep` on each anchor value `v ≠ 0^n`. -/
def blockU0Prep (n d : Nat) (p : FiveIdx n) : Option (Fin n → Bool) :=
  if p.1.1 ≠ zeroY n ∧ p.1.2.2 = anchor0 n ∧
      ((p.1.2.1 = FivePhase.init ∧ p.2.1 = anchor0 n ∧ p.2.2 = zeroY n) ∨
       (p.1.2.1 = FivePhase.dummy ∧ inPool d p.2.1) ∨
       (p.1.2.1 = FivePhase.push ∧ inPool d p.2.1 ∧ (p.2.2 = zeroY n ∨ p.2.2 = p.1.1))) then
    some p.1.1
  else none

/-- Unit reflection vector `w = (|init⟩ + (3/√34)|u_dummy⟩ - (5/√34)|u_push⟩) / √2` on block `v ≠ 0`. -/
noncomputable def vecU0Prep (n d : Nat) (v : Fin n → Bool) (p : FiveIdx n) : ℝ :=
  if p.1.1 = v ∧ v ≠ zeroY n ∧ p.1.2.2 = anchor0 n then
    if p.1.2.1 = FivePhase.init ∧ p.2.1 = anchor0 n ∧ p.2.2 = zeroY n then
      1 / Real.sqrt 2
    else if p.1.2.1 = FivePhase.dummy ∧ inPool d p.2.1 then
      (3 / Real.sqrt 34) / (Real.sqrt 2 * Real.sqrt (d : ℝ) * Real.sqrt ((2 ^ n : Nat) : ℝ))
    else if p.1.2.1 = FivePhase.push ∧ inPool d p.2.1 ∧ (p.2.2 = zeroY n ∨ p.2.2 = v) then
      -(5 / Real.sqrt 34) / (Real.sqrt 2 * Real.sqrt (d : ℝ) * Real.sqrt 2)
    else 0
  else 0

lemma vecU0Prep_supp (n d : Nat) (v : Fin n → Bool) (p : FiveIdx n)
    (hp : blockU0Prep n d p ≠ some v) : vecU0Prep n d v p = 0 := by
  unfold vecU0Prep blockU0Prep at *
  split_ifs at * <;> simp_all

lemma vecU0Prep_norm_sq {n d : Nat} (hd : 2 ≤ d) (hdN : d + 1 ≤ 2 ^ n) (v : Fin n → Bool)
    (hex : ∃ p, blockU0Prep n d p = some v) :
    ∑ p : FiveIdx n, vecU0Prep n d v p ^ 2 = 1 := by
  have hv : v ≠ zeroY n := by
    rcases hex with ⟨p, hp⟩
    unfold blockU0Prep at hp
    split_ifs at hp with h
    have := Option.some.inj hp; rw [← this]; exact h.1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by exact_mod_cast Nat.two_pow_pos n
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs34 : Real.sqrt 34 ^ 2 = 34 := Real.sq_sqrt (by norm_num)
  have hsd : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hd_pos)
  have hs2n : Real.sqrt ((2 ^ n : Nat) : ℝ) ^ 2 = ((2 ^ n : Nat) : ℝ) := Real.sq_sqrt (le_of_lt h2n_pos)
  rw [sum_fiveIdx]
  -- Filter `vp = v` and `cand = anchor0 n`:
  have hvp_sum : ∀ vp : Fin n → Bool,
      (∑ ph : FivePhase, ∑ cand : Fin (2 ^ n), ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
        vecU0Prep n d v ((vp, ph, cand), x, y) ^ 2) =
      if vp = v then
        ∑ ph : FivePhase, ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
          vecU0Prep n d v ((v, ph, anchor0 n), x, y) ^ 2
      else 0 := by
    intro vp
    by_cases hvp : vp = v
    · subst hvp; rw [if_pos rfl]
      apply Finset.sum_congr rfl; intro ph _
      have hc : ∀ cand : Fin (2 ^ n),
          (∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool, vecU0Prep n d vp ((vp, ph, cand), x, y) ^ 2) =
          if cand = anchor0 n then
            ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool, vecU0Prep n d vp ((vp, ph, anchor0 n), x, y) ^ 2
          else 0 := by
        intro cand; by_cases h : cand = anchor0 n
        · subst h; rw [if_pos rfl]
        · rw [if_neg h]; apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
          unfold vecU0Prep; simp [h]
      rw [Finset.sum_congr rfl (fun cand _ => hc cand)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [if_neg hvp]
      apply Finset.sum_eq_zero; intro ph _; apply Finset.sum_eq_zero; intro cand _
      apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
      unfold vecU0Prep; simp [hvp]
  simp_rw [hvp_sum]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [sum_fivePhase]
  have h_init : ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
      vecU0Prep n d v ((v, FivePhase.init, anchor0 n), x, y) ^ 2 = 1 / 2 := by
    have ht : ∀ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
        vecU0Prep n d v ((v, FivePhase.init, anchor0 n), x, y) ^ 2 =
        if x = anchor0 n then 1 / 2 else 0 := by
      intro x; by_cases hx : x = anchor0 n
      · subst hx; rw [if_pos rfl]
        have hy : ∀ y : Fin n → Bool,
            vecU0Prep n d v ((v, FivePhase.init, anchor0 n), anchor0 n, y) ^ 2 =
            if y = zeroY n then 1 / 2 else 0 := by
          intro y; unfold vecU0Prep
          by_cases hy0 : y = zeroY n
          · subst hy0; simp [hv, div_pow, hs2]
          · simp [hv, hy0]
        simp_rw [hy]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · rw [if_neg hx]; apply Finset.sum_eq_zero; intro y _; unfold vecU0Prep; simp [hv, hx]
    simp_rw [ht]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h_dummy : ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
      vecU0Prep n d v ((v, FivePhase.dummy, anchor0 n), x, y) ^ 2 = 9 / 68 := by
    have ht : ∀ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
        vecU0Prep n d v ((v, FivePhase.dummy, anchor0 n), x, y) ^ 2 =
        if inPool d x then 9 / (68 * (d : ℝ)) else 0 := by
      intro x; by_cases hx : inPool d x
      · rw [if_pos hx]
        have hy : ∀ y : Fin n → Bool,
            vecU0Prep n d v ((v, FivePhase.dummy, anchor0 n), x, y) ^ 2 =
            9 / (68 * (d : ℝ) * ((2 ^ n : Nat) : ℝ)) := by
          intro y
          have hv_eq : vecU0Prep n d v ((v, FivePhase.dummy, anchor0 n), x, y) =
              (3 / Real.sqrt 34) / (Real.sqrt 2 * Real.sqrt (d : ℝ) * Real.sqrt ((2 ^ n : Nat) : ℝ)) := by
            unfold vecU0Prep; simp [hv, hx]
          rw [hv_eq, div_pow, div_pow, mul_pow, mul_pow, hs34, hs2, hsd, hs2n]
          field_simp [ne_of_gt hd_pos, ne_of_gt h2n_pos]; ring
        simp_rw [hy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcardY : (Fintype.card (Fin n → Bool) : ℝ) = ((2 ^ n : Nat) : ℝ) := by simp
        rw [hcardY]; field_simp [ne_of_gt hd_pos, ne_of_gt h2n_pos]; ring
      · rw [if_neg hx]; apply Finset.sum_eq_zero; intro y _; unfold vecU0Prep; simp [hv, hx]
    simp_rw [ht, ← Finset.sum_filter]
    change ∑ _x ∈ poolSet n d, (9 / (68 * (d : ℝ))) = 9 / 68
    rw [Finset.sum_const, card_poolSet hdN, nsmul_eq_mul]
    field_simp [ne_of_gt hd_pos]; ring
  have h_push : ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
      vecU0Prep n d v ((v, FivePhase.push, anchor0 n), x, y) ^ 2 = 25 / 68 := by
    have ht : ∀ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
        vecU0Prep n d v ((v, FivePhase.push, anchor0 n), x, y) ^ 2 =
        if inPool d x then 25 / (68 * (d : ℝ)) else 0 := by
      intro x; by_cases hx : inPool d x
      · rw [if_pos hx]
        have hy : ∀ y : Fin n → Bool,
            vecU0Prep n d v ((v, FivePhase.push, anchor0 n), x, y) ^ 2 =
            if y = zeroY n ∨ y = v then 25 / (136 * (d : ℝ)) else 0 := by
          intro y; by_cases hy0 : y = zeroY n ∨ y = v
          · rw [if_pos hy0]
            have hv_eq : vecU0Prep n d v ((v, FivePhase.push, anchor0 n), x, y) =
                -(5 / Real.sqrt 34) / (Real.sqrt 2 * Real.sqrt (d : ℝ) * Real.sqrt 2) := by
              unfold vecU0Prep; simp [hv, hx, hy0]
            rw [hv_eq, div_pow, neg_sq, div_pow, mul_pow, mul_pow, hs34, hs2, hsd]
            field_simp [ne_of_gt hd_pos]; ring
          · rw [if_neg hy0]; unfold vecU0Prep; simp [hv, hx, hy0]
        simp_rw [hy, sum_two_points_Y hv]
        field_simp [ne_of_gt hd_pos]; ring
      · rw [if_neg hx]; apply Finset.sum_eq_zero; intro y _; unfold vecU0Prep; simp [hv, hx]
    simp_rw [ht, ← Finset.sum_filter]
    change ∑ _x ∈ poolSet n d, (25 / (68 * (d : ℝ))) = 25 / 68
    rw [Finset.sum_const, card_poolSet hdN, nsmul_eq_mul]
    field_simp [ne_of_gt hd_pos]; ring
  have h_live : ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
      vecU0Prep n d v ((v, FivePhase.live, anchor0 n), x, y) ^ 2 = 0 := by
    apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
    unfold vecU0Prep; simp
  rw [h_init, h_dummy, h_push, h_live]; norm_num

noncomputable def matU0Prep (n d : Nat) : Matrix (FiveIdx n) (FiveIdx n) ℂ :=
  blockDiffMat (blockU0Prep n d) (vecU0Prep n d)

lemma matU0Prep_unitary {n d : Nat} (hd : 2 ≤ d) (hdN : d + 1 ≤ 2 ^ n) :
    (matU0Prep n d)ᴴ * matU0Prep n d = 1 :=
  blockDiffMat_unitary _ _ (vecU0Prep_supp n d) (vecU0Prep_norm_sq hd hdN)

/-- `U 0 = U0_prep * U0_swap`. -/
noncomputable def matU0 (n d : Nat) : Matrix (FiveIdx n) (FiveIdx n) ℂ :=
  matU0Prep n d * matU0Swap n

lemma matU0_unitary {n d : Nat} (hd : 2 ≤ d) (hdN : d + 1 ≤ 2 ^ n) :
    (matU0 n d)ᴴ * matU0 n d = 1 :=
  unitary_mul (matU0Prep_unitary hd hdN) (matU0Swap_unitary n)

/-- `U1_dummy_to_Lv`: maps `|+^n⟩ ↦ |L_v⟩` on each `(v ≠ 0, x ∈ S, ph = .dummy, cand = 0)` block. -/
def blockU1DummyToLv (n d : Nat) (p : FiveIdx n) : Option ((Fin n → Bool) × Fin (2 ^ n)) :=
  if p.1.1 ≠ zeroY n ∧ p.1.2.1 = FivePhase.dummy ∧ p.1.2.2 = anchor0 n ∧ inPool d p.2.1 then
    some (p.1.1, p.2.1)
  else none

noncomputable def normDummyLv (n : Nat) : ℝ :=
  Real.sqrt (2 + 2 * Real.sqrt (2 / ((2 ^ n : Nat) : ℝ)))

lemma normDummyLv_pos (n : Nat) : 0 < normDummyLv n := by
  unfold normDummyLv; apply Real.sqrt_pos.mpr
  have := Real.sqrt_nonneg (2 / ((2 ^ n : Nat) : ℝ)); linarith

noncomputable def vecU1DummyToLv (n d : Nat) (g : (Fin n → Bool) × Fin (2 ^ n)) (p : FiveIdx n) : ℝ :=
  if p.1.1 = g.1 ∧ g.1 ≠ zeroY n ∧ p.1.2.1 = FivePhase.dummy ∧ p.1.2.2 = anchor0 n ∧
      p.2.1 = g.2 ∧ inPool d g.2 then
    (1 / Real.sqrt ((2 ^ n : Nat) : ℝ) + if p.2.2 = zeroY n ∨ p.2.2 = g.1 then 1 / Real.sqrt 2 else 0) /
      normDummyLv n
  else 0

lemma vecU1DummyToLv_supp (n d : Nat) (g : (Fin n → Bool) × Fin (2 ^ n)) (p : FiveIdx n)
    (hp : blockU1DummyToLv n d p ≠ some g) : vecU1DummyToLv n d g p = 0 := by
  rcases g with ⟨v, x⟩
  unfold vecU1DummyToLv blockU1DummyToLv at *; dsimp only at *
  split_ifs at * <;> simp_all

lemma vecU1DummyToLv_norm_sq (n d : Nat) (g : (Fin n → Bool) × Fin (2 ^ n))
    (hex : ∃ p, blockU1DummyToLv n d p = some g) :
    ∑ p : FiveIdx n, vecU1DummyToLv n d g p ^ 2 = 1 := by
  rcases g with ⟨v, x⟩
  have ⟨hv, hx⟩ : v ≠ zeroY n ∧ inPool d x := by
    rcases hex with ⟨p, hp⟩
    unfold blockU1DummyToLv at hp
    split_ifs at hp with h
    have := Prod.mk.inj (Option.some.inj hp)
    rw [← this.1, ← this.2]; exact ⟨h.1, h.2.2.2⟩
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by exact_mod_cast Nat.two_pow_pos n
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2n : Real.sqrt ((2 ^ n : Nat) : ℝ) ^ 2 = ((2 ^ n : Nat) : ℝ) := Real.sq_sqrt (le_of_lt h2n_pos)
  have hN2 : normDummyLv n ^ 2 = 2 + 2 * Real.sqrt (2 / ((2 ^ n : Nat) : ℝ)) := by
    unfold normDummyLv; exact Real.sq_sqrt (by have := Real.sqrt_nonneg (2 / ((2 ^ n : Nat) : ℝ)); linarith)
  rw [sum_fiveIdx]
  -- Collapse `(vp, ph, cand, xp)` to `(v, .dummy, 0, x)`:
  have hred : (∑ vp : Fin n → Bool, ∑ ph : FivePhase, ∑ cand : Fin (2 ^ n),
      ∑ xp : Fin (2 ^ n), ∑ y : Fin n → Bool, vecU1DummyToLv n d (v, x) ((vp, ph, cand), xp, y) ^ 2) =
      ∑ y : Fin n → Bool,
        ((1 / Real.sqrt ((2 ^ n : Nat) : ℝ) +
          if y = zeroY n ∨ y = v then 1 / Real.sqrt 2 else 0) / normDummyLv n) ^ 2 := by
    have hf1 : ∀ vp, (∑ ph : FivePhase, ∑ cand : Fin (2 ^ n), ∑ xp : Fin (2 ^ n), ∑ y : Fin n → Bool,
        vecU1DummyToLv n d (v, x) ((vp, ph, cand), xp, y) ^ 2) =
        if vp = v then ∑ y : Fin n → Bool,
          ((1 / Real.sqrt ((2 ^ n : Nat) : ℝ) +
            if y = zeroY n ∨ y = v then 1 / Real.sqrt 2 else 0) / normDummyLv n) ^ 2 else 0 := by
      intro vp; by_cases h1 : vp = v
      · subst h1; rw [if_pos rfl, sum_fivePhase]
        have hz_ph : ∀ ph : FivePhase, ph ≠ FivePhase.dummy →
            ∑ cand : Fin (2 ^ n), ∑ xp : Fin (2 ^ n), ∑ y : Fin n → Bool,
              vecU1DummyToLv n d (vp, x) ((vp, ph, cand), xp, y) ^ 2 = 0 := by
          intro ph hne; apply Finset.sum_eq_zero; intro cand _; apply Finset.sum_eq_zero; intro xp _
          apply Finset.sum_eq_zero; intro y _; unfold vecU1DummyToLv; simp [hne]
        rw [hz_ph .init (by decide), hz_ph .push (by decide), hz_ph .live (by decide)]
        simp only [zero_add, add_zero]
        have hf2 : ∀ cand, (∑ xp : Fin (2 ^ n), ∑ y : Fin n → Bool,
            vecU1DummyToLv n d (vp, x) ((vp, FivePhase.dummy, cand), xp, y) ^ 2) =
            if cand = anchor0 n then ∑ y : Fin n → Bool,
              ((1 / Real.sqrt ((2 ^ n : Nat) : ℝ) +
                if y = zeroY n ∨ y = vp then 1 / Real.sqrt 2 else 0) / normDummyLv n) ^ 2 else 0 := by
          intro cand; by_cases h2 : cand = anchor0 n
          · subst h2; rw [if_pos rfl]
            have hf3 : ∀ xp, (∑ y : Fin n → Bool,
                vecU1DummyToLv n d (vp, x) ((vp, FivePhase.dummy, anchor0 n), xp, y) ^ 2) =
                if xp = x then ∑ y : Fin n → Bool,
                  ((1 / Real.sqrt ((2 ^ n : Nat) : ℝ) +
                    if y = zeroY n ∨ y = vp then 1 / Real.sqrt 2 else 0) / normDummyLv n) ^ 2 else 0 := by
              intro xp; by_cases h3 : xp = x
              · subst h3; rw [if_pos rfl]; apply Finset.sum_congr rfl; intro y _
                unfold vecU1DummyToLv; simp [hv, hx]
              · rw [if_neg h3]; apply Finset.sum_eq_zero; intro y _; unfold vecU1DummyToLv; simp [h3]
            simp_rw [hf3]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          · rw [if_neg h2]; apply Finset.sum_eq_zero; intro xp _; apply Finset.sum_eq_zero; intro y _
            unfold vecU1DummyToLv; simp [h2]
        rw [Finset.sum_congr rfl (fun qc _ => hf2 qc)]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · rw [if_neg h1]; apply Finset.sum_eq_zero; intro ph _; apply Finset.sum_eq_zero; intro cand _
        apply Finset.sum_eq_zero; intro xp _; apply Finset.sum_eq_zero; intro y _
        unfold vecU1DummyToLv; simp [h1]
    simp_rw [hf1]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hred]
  have hexp : ∀ y : Fin n → Bool,
      ((1 / Real.sqrt ((2 ^ n : Nat) : ℝ) +
        if y = zeroY n ∨ y = v then 1 / Real.sqrt 2 else 0) / normDummyLv n) ^ 2 =
      (1 / ((2 ^ n : Nat) : ℝ) +
        (if y = zeroY n ∨ y = v then 2 / (Real.sqrt ((2 ^ n : Nat) : ℝ) * Real.sqrt 2) + 1 / 2 else 0)) /
        normDummyLv n ^ 2 := by
    intro y; rw [div_pow]; congr 1
    by_cases hy : y = zeroY n ∨ y = v
    · rw [if_pos hy, if_pos hy]
      have hsq : (1 / Real.sqrt ((2 ^ n : Nat) : ℝ) + 1 / Real.sqrt 2) ^ 2 =
          1 / Real.sqrt ((2 ^ n : Nat) : ℝ) ^ 2 +
            2 / (Real.sqrt ((2 ^ n : Nat) : ℝ) * Real.sqrt 2) + 1 / Real.sqrt 2 ^ 2 := by ring
      rw [hsq, hs2n, hs2]; ring
    · rw [if_neg hy, if_neg hy, add_zero, add_zero, div_pow, one_pow, hs2n]
  simp_rw [hexp, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sum_two_points_Y hv]
  have hcardY : (Fintype.card (Fin n → Bool) : ℝ) = ((2 ^ n : Nat) : ℝ) := by simp
  rw [hcardY, mul_one_div_cancel (ne_of_gt h2n_pos)]
  have hcross : 2 * (2 / (Real.sqrt ((2 ^ n : Nat) : ℝ) * Real.sqrt 2) + 1 / 2) =
      2 * Real.sqrt (2 / ((2 ^ n : Nat) : ℝ)) + 1 := by
    rw [Real.sqrt_div (by norm_num)]
    have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hs2n_ne : Real.sqrt ((2 ^ n : Nat) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2n_pos)
    field_simp [hs2_ne, hs2n_ne]; ring_nf; rw [hs2]; ring
  rw [hcross, hN2]
  have hden : 2 + 2 * Real.sqrt (2 / ((2 ^ n : Nat) : ℝ)) ≠ 0 := ne_of_gt (by
    have := Real.sqrt_nonneg (2 / ((2 ^ n : Nat) : ℝ)); linarith)
  field_simp [hden]; ring

noncomputable def matU1DummyToLv (n d : Nat) : Matrix (FiveIdx n) (FiveIdx n) ℂ :=
  blockDiffMat (blockU1DummyToLv n d) (vecU1DummyToLv n d)

lemma matU1DummyToLv_unitary (n d : Nat) :
    (matU1DummyToLv n d)ᴴ * matU1DummyToLv n d = 1 :=
  blockDiffMat_unitary _ _ (vecU1DummyToLv_supp n d) (vecU1DummyToLv_norm_sq n d)

/-- `U1_swap_push_live`: involution swapping `.push ↔ .live` on `v ≠ 0, cand = 0, x ∈ S`. -/
def sigmaPushLive (n d : Nat) (p : FiveIdx n) : FiveIdx n :=
  if p.1.1 ≠ zeroY n ∧ p.1.2.2 = anchor0 n ∧ inPool d p.2.1 then
    match p.1.2.1 with
    | FivePhase.push => ((p.1.1, FivePhase.live, p.1.2.2), p.2.1, p.2.2)
    | FivePhase.live => ((p.1.1, FivePhase.push, p.1.2.2), p.2.1, p.2.2)
    | _ => p
  else p

lemma sigmaPushLive_invol (n d : Nat) (p : FiveIdx n) :
    sigmaPushLive n d (sigmaPushLive n d p) = p := by
  rcases p with ⟨⟨v, ph, cand⟩, x, y⟩
  unfold sigmaPushLive; dsimp only
  by_cases h : v ≠ zeroY n ∧ cand = anchor0 n ∧ inPool d x
  · cases ph <;> simp [h]
  · simp [h]

def matU1SwapPushLive (n d : Nat) : Matrix (FiveIdx n) (FiveIdx n) ℂ :=
  permMat (sigmaPushLive n d)

lemma matU1SwapPushLive_unitary (n d : Nat) :
    (matU1SwapPushLive n d)ᴴ * matU1SwapPushLive n d = 1 :=
  permMat_unitary (sigmaPushLive n d) (sigmaPushLive_invol n d)

/-- `U1_swap_U`: Householder reflection swapping `|dummy, U⟩ ↔ |live, U⟩` AND flipping `|live, V⟩`! -/
def blockU1SwapU (n d : Nat) (p : FiveIdx n) : Option (Fin n → Bool) :=
  if p.1.1 ≠ zeroY n ∧ (p.1.2.1 = FivePhase.dummy ∨ p.1.2.1 = FivePhase.live) ∧
      p.1.2.2 = anchor0 n ∧ inPool d p.2.1 ∧ (p.2.2 = zeroY n ∨ p.2.2 = p.1.1) then
    some p.1.1
  else none

noncomputable def vecU1SwapU (n d : Nat) (v : Fin n → Bool) (p : FiveIdx n) : ℝ :=
  if p.1.1 = v ∧ v ≠ zeroY n ∧ (p.1.2.1 = FivePhase.dummy ∨ p.1.2.1 = FivePhase.live) ∧
      p.1.2.2 = anchor0 n ∧ inPool d p.2.1 ∧ (p.2.2 = zeroY n ∨ p.2.2 = v) then
    1 / (2 * Real.sqrt (d : ℝ))
  else 0

lemma vecU1SwapU_supp (n d : Nat) (v : Fin n → Bool) (p : FiveIdx n)
    (hp : blockU1SwapU n d p ≠ some v) : vecU1SwapU n d v p = 0 := by
  unfold vecU1SwapU blockU1SwapU at *
  split_ifs at * <;> simp_all

lemma vecU1SwapU_norm_sq {n d : Nat} (hd : 2 ≤ d) (hdN : d + 1 ≤ 2 ^ n) (v : Fin n → Bool)
    (hex : ∃ p, blockU1SwapU n d p = some v) :
    ∑ p : FiveIdx n, vecU1SwapU n d v p ^ 2 = 1 := by
  have hv : v ≠ zeroY n := by
    rcases hex with ⟨p, hp⟩
    unfold blockU1SwapU at hp
    split_ifs at hp with h
    rw [← Option.some.inj hp]; exact h.1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsd : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hd_pos)
  rw [sum_fiveIdx]
  have hf1 : ∀ vp, (∑ ph : FivePhase, ∑ cand : Fin (2 ^ n), ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
      vecU1SwapU n d v ((vp, ph, cand), x, y) ^ 2) =
      if vp = v then ∑ ph : FivePhase, ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
        vecU1SwapU n d v ((v, ph, anchor0 n), x, y) ^ 2 else 0 := by
    intro vp; by_cases h1 : vp = v
    · subst h1; rw [if_pos rfl]
      apply Finset.sum_congr rfl; intro ph _
      have hc : ∀ cand, (∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
          vecU1SwapU n d vp ((vp, ph, cand), x, y) ^ 2) =
          if cand = anchor0 n then ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
            vecU1SwapU n d vp ((vp, ph, anchor0 n), x, y) ^ 2 else 0 := by
        intro cand; by_cases h2 : cand = anchor0 n
        · subst h2; rw [if_pos rfl]
        · rw [if_neg h2]; apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
          unfold vecU1SwapU; simp [h2]
      rw [Finset.sum_congr rfl (fun cand _ => hc cand)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [if_neg h1]; apply Finset.sum_eq_zero; intro ph _; apply Finset.sum_eq_zero; intro cand _
      apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
      unfold vecU1SwapU; simp [h1]
  simp_rw [hf1]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hph_val : ∀ ph : FivePhase,
      ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool, vecU1SwapU n d v ((v, ph, anchor0 n), x, y) ^ 2 =
      if ph = FivePhase.dummy ∨ ph = FivePhase.live then 1 / 2 else 0 := by
    intro ph; by_cases hp : ph = FivePhase.dummy ∨ ph = FivePhase.live
    · rw [if_pos hp]
      have hx : ∀ x : Fin (2 ^ n),
          ∑ y : Fin n → Bool, vecU1SwapU n d v ((v, ph, anchor0 n), x, y) ^ 2 =
          if inPool d x then 1 / (2 * (d : ℝ)) else 0 := by
        intro x; by_cases hxp : inPool d x
        · rw [if_pos hxp]
          have hy : ∀ y : Fin n → Bool,
              vecU1SwapU n d v ((v, ph, anchor0 n), x, y) ^ 2 =
              if y = zeroY n ∨ y = v then 1 / (4 * (d : ℝ)) else 0 := by
            intro y; by_cases hy0 : y = zeroY n ∨ y = v
            · rw [if_pos hy0]
              have hval : vecU1SwapU n d v ((v, ph, anchor0 n), x, y) = 1 / (2 * Real.sqrt (d : ℝ)) := by
                unfold vecU1SwapU; simp [hv, hp, hxp, hy0]
              rw [hval, div_pow, one_pow, mul_pow, hsd]; ring
            · rw [if_neg hy0]; unfold vecU1SwapU; simp [hy0]
          simp_rw [hy, sum_two_points_Y hv]; field_simp [ne_of_gt hd_pos]; ring
        · rw [if_neg hxp]; apply Finset.sum_eq_zero; intro y _; unfold vecU1SwapU; simp [hxp]
      simp_rw [hx, ← Finset.sum_filter]
      change ∑ _x ∈ poolSet n d, (1 / (2 * (d : ℝ))) = 1 / 2
      rw [Finset.sum_const, card_poolSet hdN, nsmul_eq_mul]; field_simp [ne_of_gt hd_pos]; ring
    · rw [if_neg hp]; apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
      unfold vecU1SwapU; simp [hp]
  simp_rw [hph_val]; rw [sum_fivePhase]; simp; norm_num

noncomputable def matU1SwapU (n d : Nat) : Matrix (FiveIdx n) (FiveIdx n) ℂ :=
  blockDiffMat (blockU1SwapU n d) (vecU1SwapU n d)

lemma matU1SwapU_unitary {n d : Nat} (hd : 2 ≤ d) (hdN : d + 1 ≤ 2 ^ n) :
    (matU1SwapU n d)ᴴ * matU1SwapU n d = 1 :=
  blockDiffMat_unitary _ _ (vecU1SwapU_supp n d) (vecU1SwapU_norm_sq hd hdN)

/-- `U 1`: maps `|+^n⟩ ↦ |L_v⟩` on `.dummy`, moves `.push → .live`, and applies `matU1SwapU`! -/
noncomputable def matU1 (n d : Nat) : Matrix (FiveIdx n) (FiveIdx n) ℂ :=
  matU1SwapU n d * (matU1SwapPushLive n d * matU1DummyToLv n d)

lemma matU1_unitary {n d : Nat} (hd : 2 ≤ d) (hdN : d + 1 ≤ 2 ^ n) :
    (matU1 n d)ᴴ * matU1 n d = 1 :=
  unitary_mul (matU1SwapU_unitary hd hdN)
    (unitary_mul (matU1SwapPushLive_unitary n d) (matU1DummyToLv_unitary n d))

/-- Grover reflection `R_U` on `ph = .live ∧ v ≠ 0 ∧ cand = 0 ∧ x ∈ S ∧ y ∈ {0, v}` about `|live, U⟩`. -/
def blockGroverU (n d : Nat) (p : FiveIdx n) : Option (Fin n → Bool) :=
  if p.1.1 ≠ zeroY n ∧ p.1.2.1 = FivePhase.live ∧ p.1.2.2 = anchor0 n ∧
      inPool d p.2.1 ∧ (p.2.2 = zeroY n ∨ p.2.2 = p.1.1) then
    some p.1.1
  else none

noncomputable def vecGroverU (n d : Nat) (v : Fin n → Bool) (p : FiveIdx n) : ℝ :=
  if p.1.1 = v ∧ v ≠ zeroY n ∧ p.1.2.1 = FivePhase.live ∧ p.1.2.2 = anchor0 n ∧
      inPool d p.2.1 ∧ (p.2.2 = zeroY n ∨ p.2.2 = v) then
    1 / (Real.sqrt (d : ℝ) * Real.sqrt 2)
  else 0

lemma vecGroverU_supp (n d : Nat) (v : Fin n → Bool) (p : FiveIdx n)
    (hp : blockGroverU n d p ≠ some v) : vecGroverU n d v p = 0 := by
  unfold vecGroverU blockGroverU at *
  split_ifs at * <;> simp_all

lemma vecGroverU_norm_sq {n d : Nat} (hd : 2 ≤ d) (hdN : d + 1 ≤ 2 ^ n) (v : Fin n → Bool)
    (hex : ∃ p, blockGroverU n d p = some v) :
    ∑ p : FiveIdx n, vecGroverU n d v p ^ 2 = 1 := by
  have hv : v ≠ zeroY n := by
    rcases hex with ⟨p, hp⟩
    unfold blockGroverU at hp
    split_ifs at hp with h
    rw [← Option.some.inj hp]; exact h.1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsd : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hd_pos)
  rw [sum_fiveIdx]
  have hf1 : ∀ vp, (∑ ph : FivePhase, ∑ cand : Fin (2 ^ n), ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
      vecGroverU n d v ((vp, ph, cand), x, y) ^ 2) =
      if vp = v then ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
        vecGroverU n d v ((v, FivePhase.live, anchor0 n), x, y) ^ 2 else 0 := by
    intro vp; by_cases h1 : vp = v
    · subst h1; rw [if_pos rfl, sum_fivePhase]
      have hz_ph : ∀ ph : FivePhase, ph ≠ FivePhase.live →
          ∑ cand : Fin (2 ^ n), ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
            vecGroverU n d vp ((vp, ph, cand), x, y) ^ 2 = 0 := by
        intro ph hne; apply Finset.sum_eq_zero; intro cand _; apply Finset.sum_eq_zero; intro x _
        apply Finset.sum_eq_zero; intro y _; unfold vecGroverU; simp [hne]
      rw [hz_ph .init (by decide), hz_ph .dummy (by decide), hz_ph .push (by decide)]
      simp only [zero_add]
      have hc : ∀ cand, (∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
          vecGroverU n d vp ((vp, FivePhase.live, cand), x, y) ^ 2) =
          if cand = anchor0 n then ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
            vecGroverU n d vp ((vp, FivePhase.live, anchor0 n), x, y) ^ 2 else 0 := by
        intro cand; by_cases h2 : cand = anchor0 n
        · subst h2; rw [if_pos rfl]
        · rw [if_neg h2]; apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
          unfold vecGroverU; simp [h2]
      rw [Finset.sum_congr rfl (fun cand _ => hc cand)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [if_neg h1]; apply Finset.sum_eq_zero; intro ph _; apply Finset.sum_eq_zero; intro cand _
      apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
      unfold vecGroverU; simp [h1]
  simp_rw [hf1]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hx : ∀ x : Fin (2 ^ n),
      ∑ y : Fin n → Bool, vecGroverU n d v ((v, FivePhase.live, anchor0 n), x, y) ^ 2 =
      if inPool d x then 1 / (d : ℝ) else 0 := by
    intro x; by_cases hxp : inPool d x
    · rw [if_pos hxp]
      have hy : ∀ y : Fin n → Bool,
          vecGroverU n d v ((v, FivePhase.live, anchor0 n), x, y) ^ 2 =
          if y = zeroY n ∨ y = v then 1 / (2 * (d : ℝ)) else 0 := by
        intro y; by_cases hy0 : y = zeroY n ∨ y = v
        · rw [if_pos hy0]
          have hval : vecGroverU n d v ((v, FivePhase.live, anchor0 n), x, y) =
              1 / (Real.sqrt (d : ℝ) * Real.sqrt 2) := by
            unfold vecGroverU; simp [hv, hxp, hy0]
          rw [hval, div_pow, one_pow, mul_pow, hsd, hs2]; ring
        · rw [if_neg hy0]; unfold vecGroverU; simp [hy0]
      simp_rw [hy, sum_two_points_Y hv]; field_simp [ne_of_gt hd_pos]
    · rw [if_neg hxp]; apply Finset.sum_eq_zero; intro y _; unfold vecGroverU; simp [hxp]
  simp_rw [hx, ← Finset.sum_filter]
  change ∑ _x ∈ poolSet n d, (1 / (d : ℝ)) = 1
  rw [Finset.sum_const, card_poolSet hdN, nsmul_eq_mul]; field_simp [ne_of_gt hd_pos]

/-- `U_grover = S_live * R_U`: implements exact `diag(-1, -1, +1)` on `(U, B, V)`! -/
noncomputable def matGrover (n d : Nat) : Matrix (FiveIdx n) (FiveIdx n) ℂ :=
  diagSignMat (fun p : FiveIdx n =>
    p.1.1 ≠ zeroY n ∧ p.1.2.1 = FivePhase.live ∧ p.1.2.2 = anchor0 n) *
  blockDiffMat (blockGroverU n d) (vecGroverU n d)

lemma matGrover_unitary {n d : Nat} (hd : 2 ≤ d) (hdN : d + 1 ≤ 2 ^ n) :
    (matGrover n d)ᴴ * matGrover n d = 1 :=
  unitary_mul (diagSignMat_unitary _)
    (blockDiffMat_unitary _ _ (vecGroverU_supp n d) (vecGroverU_norm_sq hd hdN))

/-- `U_out_swap`: involution swapping `cand ↔ x` so classical readout `fiveOut` sees `x`! -/
def sigmaOutSwap (n : Nat) (p : FiveIdx n) : FiveIdx n :=
  ((p.1.1, p.1.2.1, p.2.1), p.1.2.2, p.2.2)

lemma sigmaOutSwap_invol (n : Nat) (p : FiveIdx n) : sigmaOutSwap n (sigmaOutSwap n p) = p := by
  rcases p with ⟨⟨v, ph, cand⟩, x, y⟩; rfl

def matOutSwap (n : Nat) : Matrix (FiveIdx n) (FiveIdx n) ℂ :=
  permMat (sigmaOutSwap n)

lemma matOutSwap_unitary (n : Nat) : (matOutSwap n)ᴴ * matOutSwap n = 1 :=
  permMat_unitary (sigmaOutSwap n) (sigmaOutSwap_invol n)

/-- Complete 5-query algorithm unitary sequence `fiveU n d t`. -/
noncomputable def fiveU (n d : Nat) : Nat → Matrix (FiveIdx n) (FiveIdx n) ℂ
  | 0 => matU0 n d
  | 1 => matU1 n d
  | 2 => matGrover n d
  | 3 => matGrover n d
  | 4 => matOutSwap n * matGrover n d
  | _ => 1

theorem fiveU_unitary {n d : Nat} (hd : 2 ≤ d) (hdN : d + 1 ≤ 2 ^ n) (t : Nat) :
    (fiveU n d t)ᴴ * fiveU n d t = 1 := by
  match t with
  | 0 => exact matU0_unitary hd hdN
  | 1 => exact matU1_unitary hd hdN
  | 2 => exact matGrover_unitary hd hdN
  | 3 => exact matGrover_unitary hd hdN
  | 4 => exact unitary_mul (matOutSwap_unitary n) (matGrover_unitary hd hdN)
  | t + 5 => simp [fiveU]

/-! ### Part 3: Exact Fixed-`H` 3D `(U, B, V)` Tracking on Favorable Oracles -/

/-- Favorable oracle event at unique marked candidate `xStar ∈ S`. -/
def IsFavOracleAt (n d : Nat) (xStar : Fin (2 ^ n)) (H : Fin (2 ^ n) → (Fin n → Bool)) : Prop :=
  inPool d xStar ∧
  H (anchor0 n) ≠ zeroY n ∧
  H xStar = H (anchor0 n) ∧
  ∀ x : Fin (2 ^ n), inPool d x → x ≠ xStar →
    H x ≠ zeroY n ∧ H x ≠ H (anchor0 n)

instance instDecIsFavOracleAt (n d : Nat) (xStar : Fin (2 ^ n)) :
    DecidablePred (IsFavOracleAt n d xStar) :=
  fun H => by unfold IsFavOracleAt; infer_instance

/-- Fixed-`H` state evolution `execFixedH n d H t : FiveIdx n → ℂ`. -/
noncomputable def execFixedH (n d : Nat) (H : Fin (2 ^ n) → (Fin n → Bool)) : Nat → FiveIdx n → ℂ
  | 0 => fiveV0 n
  | t + 1 => fun p =>
      ∑ q : FiveIdx n, fiveU n d t p q *
        execFixedH n d H t (q.1, q.2.1, xorVec q.2.2 (H q.2.1))

lemma execStdBitstringXorQROM_eq_fixedH (n d : Nat) (t : Nat)
    (a : FiveAnc n) (x : Fin (2 ^ n)) (y : Fin n → Bool) (H : Fin (2 ^ n) → (Fin n → Bool)) :
    execStdBitstringXorQROM n (fiveU n d)
        (applyAlgUnitary (1 : Matrix (FiveIdx n) (FiveIdx n) ℂ) (uniformInitState (fiveV0 n))) t
        ⟨a, x, y, H⟩ =
      ((1 / Real.sqrt (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ) : ℝ) : ℂ) *
        execFixedH n d H t (a, x, y) := by
  induction t generalizing a x y with
  | zero =>
    simp only [execStdBitstringXorQROM, applyAlgUnitary, uniformInitState, execFixedH]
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
    simp only [execStdBitstringXorQROM, applyAlgUnitary, stdBitstringXorOracle, execFixedH]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _
    rcases q with ⟨qa, qx, qy⟩
    have hxor : (fun k => xor (qy k) (H qx k)) = xorVec qy (H qx) := rfl
    rw [hxor, ih qa qx (xorVec qy (H qx))]
    ring

/-- The 3 orthonormal live basis states `U`, `B`, `V` for fixed favorable `(H, xStar)`! -/
noncomputable def liveBasisState (n d : Nat) (H : Fin (2 ^ n) → (Fin n → Bool))
    (xStar : Fin (2 ^ n)) (u v w : ℝ) : FiveIdx n → ℂ :=
  fun p =>
    let v0 := H (anchor0 n)
    if p.1.1 = v0 ∧ p.1.2.1 = FivePhase.live ∧ p.1.2.2 = anchor0 n ∧ inPool d p.2.1 then
      if p.2.2 = zeroY n ∨ p.2.2 = v0 then
        if p.2.1 = xStar then
          (((u / Real.sqrt (d : ℝ) + w * Real.sqrt (((d : ℝ) - 1) / (d : ℝ))) / Real.sqrt 2 : ℝ) : ℂ)
        else
          (((u / Real.sqrt (d : ℝ) - w / (Real.sqrt (d : ℝ) * Real.sqrt ((d : ℝ) - 1))) / Real.sqrt 2 : ℝ) : ℂ)
      else if p.2.1 ≠ xStar ∧ (p.2.2 = H p.2.1 ∨ p.2.2 = xorVec (H p.2.1) v0) then
        (((v / (Real.sqrt ((d : ℝ) - 1) * Real.sqrt 2) : ℝ)) : ℂ)
      else 0
    else 0

/-- Exact 3D step function `(u, v, w) ↦ (u', v', w')` matching `diag(-1, -1, 1) * Q`! -/
noncomputable def step3D (d : Nat) (u v w : ℝ) : ℝ × ℝ × ℝ :=
  let δ : ℝ := 1 / (d : ℝ)
  let a : ℝ := Real.sqrt δ
  let b : ℝ := Real.sqrt (1 - δ)
  (-(δ * u + b * v + a * b * w),
   -(b * u - a * w),
   a * b * u - a * v + (1 - δ) * w)

/-- XOR coset characterization helpers for clean readability. -/
lemma xor_mem_two_self {n : Nat} (y v0 : Fin n → Bool) :
    (xorVec y v0 = zeroY n ∨ xorVec y v0 = v0) ↔ (y = zeroY n ∨ y = v0) := by
  constructor <;> rintro (h | h)
  · right; rw [← xorVec_cancel_right y v0, h, xorVec_zero_left]
  · left; rw [← xorVec_cancel_right y v0, h, xorVec_self]
  · right; rw [h, xorVec_zero_left]
  · left; rw [h, xorVec_self]

lemma xor_mem_two_shift {n : Nat} (y h v0 : Fin n → Bool) :
    (xorVec y h = zeroY n ∨ xorVec y h = v0) ↔ (y = h ∨ y = xorVec h v0) := by
  constructor <;> rintro (h1 | h1)
  · left; rw [← xorVec_cancel_right y h, h1, xorVec_zero_left]
  · right; rw [← xorVec_cancel_right y h, h1, xorVec_comm]
  · left; rw [h1, xorVec_self]
  · right; rw [h1, xorVec_comm h v0, xorVec_cancel_right]

lemma xor_mem_two_unshift {n : Nat} (y h v0 : Fin n → Bool) :
    (xorVec y h = h ∨ xorVec y h = xorVec h v0) ↔ (y = zeroY n ∨ y = v0) := by
  constructor <;> rintro (h1 | h1)
  · left; rw [← xorVec_cancel_right y h, h1, xorVec_self]
  · right; rw [← xorVec_cancel_right y h, h1, xorVec_comm h v0, xorVec_cancel_right]
  · left; rw [h1, xorVec_zero_left]
  · right; rw [h1, xorVec_comm]

lemma two_cosets_disjoint {n : Nat} {y h v0 : Fin n → Bool}
    (hh0 : h ≠ zeroY n) (hhv : h ≠ v0) :
    ¬ ((y = zeroY n ∨ y = v0) ∧ (y = h ∨ y = xorVec h v0)) := by
  rintro ⟨h1 | h1, h2 | h2⟩
  · exact hh0 (h2.symm.trans h1)
  · exact hhv (by rw [← xorVec_cancel_right h v0, ← h2, h1, xorVec_zero_left])
  · exact hhv (h2.symm.trans h1)
  · exact hh0 (by
      have h' : xorVec h v0 = v0 := h2.symm.trans h1
      rw [← xorVec_cancel_right h v0, h', xorVec_self])

/-- Exact action of `stdBitstringXorOracle` + `matGrover` on ANY state whose `.live` slice is
    `liveBasisState n d H xStar u v w`! -/
lemma live_grover_step_exact {n d : Nat} (hd : 2 ≤ d) (hdN : d + 1 ≤ 2 ^ n)
    {H : Fin (2 ^ n) → (Fin n → Bool)} {xStar : Fin (2 ^ n)}
    (hfav : IsFavOracleAt n d xStar H)
    (ψ : FiveIdx n → ℂ) (u v w : ℝ)
    (hlive : ∀ p : FiveIdx n, p.1.2.1 = FivePhase.live → ψ p = liveBasisState n d H xStar u v w p) :
    let (u', v', w') := step3D d u v w
    ∀ p : FiveIdx n, p.1.2.1 = FivePhase.live →
      ∑ q : FiveIdx n, matGrover n d p q * ψ (q.1, q.2.1, xorVec q.2.2 (H q.2.1)) =
        liveBasisState n d H xStar u' v' w' p := by
  rcases hfav with ⟨hxS, hv0_ne, hxStar_eq, hother⟩
  set v0 := H (anchor0 n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := ne_of_gt hd1_pos
  have hsd_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
  have hsd1_ne : Real.sqrt ((d : ℝ) - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd1_pos)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsd_sq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hd_pos)
  have hsd1_sq : Real.sqrt ((d : ℝ) - 1) ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (le_of_lt hd1_pos)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha_eq : Real.sqrt (1 / (d : ℝ)) = 1 / Real.sqrt (d : ℝ) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hb_eq : Real.sqrt (1 - 1 / (d : ℝ)) = Real.sqrt ((d : ℝ) - 1) / Real.sqrt (d : ℝ) := by
    rw [show 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) by field_simp [hd_ne], Real.sqrt_div (le_of_lt hd1_pos)]
  let φ : FiveIdx n → ℂ := fun q => ψ (q.1, q.2.1, xorVec q.2.2 (H q.2.1))
  have hφ_live : ∀ vp cand x y,
      φ ((vp, FivePhase.live, cand), x, y) =
        if vp = v0 ∧ cand = anchor0 n ∧ inPool d x then
          if x = xStar then
            if y = zeroY n ∨ y = v0 then
              (((u / Real.sqrt (d : ℝ) + w * (Real.sqrt ((d : ℝ) - 1) / Real.sqrt (d : ℝ))) / Real.sqrt 2 : ℝ) : ℂ)
            else 0
          else
            if y = zeroY n ∨ y = v0 then
              (((v / (Real.sqrt ((d : ℝ) - 1) * Real.sqrt 2) : ℝ)) : ℂ)
            else if y = H x ∨ y = xorVec (H x) v0 then
              (((u / Real.sqrt (d : ℝ) - w / (Real.sqrt (d : ℝ) * Real.sqrt ((d : ℝ) - 1))) / Real.sqrt 2 : ℝ) : ℂ)
            else 0
        else 0 := by
    intro vp cand x y
    change ψ ((vp, FivePhase.live, cand), x, xorVec y (H x)) = _
    rw [hlive _ rfl]; unfold liveBasisState; dsimp only
    by_cases hcond : vp = v0 ∧ cand = anchor0 n ∧ inPool d x
    · rcases hcond with ⟨hvp, hcand, hxp⟩
      simp only [v0, hvp, hcand, hxp, true_and, ↓reduceIte]
      by_cases hxs : x = xStar
      · subst hxs; simp only [hxStar_eq, v0, ↓reduceIte]
        by_cases hy : y = zeroY n ∨ y = v0
        · simp only [v0] at hy
          simp only [xor_mem_two_self, hy, ↓reduceIte, Real.sqrt_div (le_of_lt hd1_pos)]
        · simp only [v0] at hy
          simp [xor_mem_two_self, hy]
      · simp only [hxs, ↓reduceIte]
        have ⟨hHx0, hHxv⟩ := hother x hxp hxs
        by_cases hy0 : y = zeroY n ∨ y = v0
        · have hny1 : ¬ (y = H x ∨ y = xorVec (H x) v0) := fun h => two_cosets_disjoint hHx0 hHxv ⟨hy0, h⟩
          simp only [v0] at hy0 hny1
          simp [hxs, hy0, hny1, xor_mem_two_shift, xor_mem_two_unshift]
        · by_cases hy1 : y = H x ∨ y = xorVec (H x) v0
          · simp only [v0] at hy0 hy1
            simp [hxs, hy0, hy1, xor_mem_two_shift]
          · simp only [v0] at hy0 hy1
            simp [hxs, hy0, hy1, xor_mem_two_shift, xor_mem_two_unshift]
    · rw [if_neg hcond, if_neg (fun h => hcond ⟨h.1, h.2.2.1, h.2.2.2⟩)]
  -- Inner product `∑ q, vecGroverU n d v0 q * φ q`:
  have hinner_U : ∑ q : FiveIdx n, ((vecGroverU n d v0 q : ℝ) : ℂ) * φ q =
      ((1 / (d : ℝ) * u + (Real.sqrt ((d : ℝ) - 1) / Real.sqrt (d : ℝ)) * v +
        (Real.sqrt ((d : ℝ) - 1) / (d : ℝ)) * w : ℝ) : ℂ) := by
    rw [sum_fiveIdx]
    have hf1 : ∀ qv, (∑ qph : FivePhase, ∑ qc : Fin (2 ^ n), ∑ qx : Fin (2 ^ n), ∑ qy : Fin n → Bool,
        ((vecGroverU n d v0 ((qv, qph, qc), qx, qy) : ℝ) : ℂ) * φ ((qv, qph, qc), qx, qy)) =
        if qv = v0 then ∑ qx : Fin (2 ^ n), ∑ qy : Fin n → Bool,
          ((vecGroverU n d v0 ((v0, FivePhase.live, anchor0 n), qx, qy) : ℝ) : ℂ) *
            φ ((v0, FivePhase.live, anchor0 n), qx, qy) else 0 := by
      intro qv; by_cases h1 : qv = v0
      · rw [h1, if_pos rfl, sum_fivePhase]
        have hz_ph : ∀ qph : FivePhase, qph ≠ FivePhase.live →
            ∑ qc : Fin (2 ^ n), ∑ qx : Fin (2 ^ n), ∑ qy : Fin n → Bool,
              ((vecGroverU n d v0 ((v0, qph, qc), qx, qy) : ℝ) : ℂ) * φ ((v0, qph, qc), qx, qy) = 0 := by
          intro qph hne; apply Finset.sum_eq_zero; intro qc _; apply Finset.sum_eq_zero; intro qx _
          apply Finset.sum_eq_zero; intro qy _; unfold vecGroverU; simp [hne]
        rw [hz_ph .init (by decide), hz_ph .dummy (by decide), hz_ph .push (by decide)]
        simp only [zero_add]
        have hf2 : ∀ qc, (∑ qx : Fin (2 ^ n), ∑ qy : Fin n → Bool,
            ((vecGroverU n d v0 ((v0, FivePhase.live, qc), qx, qy) : ℝ) : ℂ) *
              φ ((v0, FivePhase.live, qc), qx, qy)) =
            if qc = anchor0 n then ∑ qx : Fin (2 ^ n), ∑ qy : Fin n → Bool,
              ((vecGroverU n d v0 ((v0, FivePhase.live, anchor0 n), qx, qy) : ℝ) : ℂ) *
                φ ((v0, FivePhase.live, anchor0 n), qx, qy) else 0 := by
          intro qc; by_cases h2 : qc = anchor0 n
          · subst h2; rw [if_pos rfl]
          · rw [if_neg h2]; apply Finset.sum_eq_zero; intro qx _; apply Finset.sum_eq_zero; intro qy _
            unfold vecGroverU; simp [h2]
        rw [Finset.sum_congr rfl (fun qc _ => hf2 qc)]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · rw [if_neg h1]; apply Finset.sum_eq_zero; intro qph _; apply Finset.sum_eq_zero; intro qc _
        apply Finset.sum_eq_zero; intro qx _; apply Finset.sum_eq_zero; intro qy _
        unfold vecGroverU; simp [h1]
    simp_rw [hf1]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hx_sum : ∀ x : Fin (2 ^ n),
        ∑ y : Fin n → Bool,
          ((vecGroverU n d v0 ((v0, FivePhase.live, anchor0 n), x, y) : ℝ) : ℂ) *
            φ ((v0, FivePhase.live, anchor0 n), x, y) =
        if inPool d x then
          if x = xStar then
            (((1 / (d : ℝ)) * u + (Real.sqrt ((d : ℝ) - 1) / (d : ℝ)) * w : ℝ) : ℂ)
          else
            (((v / (Real.sqrt (d : ℝ) * Real.sqrt ((d : ℝ) - 1)) : ℝ)) : ℂ)
        else 0 := by
      intro x; by_cases hxp : inPool d x
      · rw [if_pos hxp]
        by_cases hxs : x = xStar
        · rw [if_pos hxs]
          have hy : ∀ y : Fin n → Bool,
              ((vecGroverU n d v0 ((v0, FivePhase.live, anchor0 n), x, y) : ℝ) : ℂ) *
                φ ((v0, FivePhase.live, anchor0 n), x, y) =
              if y = zeroY n ∨ y = v0 then
                ((((1 / (d : ℝ)) * u + (Real.sqrt ((d : ℝ) - 1) / (d : ℝ)) * w) / 2 : ℝ) : ℂ) else 0 := by
            intro y; rw [hφ_live]
            by_cases hy0 : y = zeroY n ∨ y = v0
            · rw [if_pos hy0]
              have hve : vecGroverU n d v0 ((v0, FivePhase.live, anchor0 n), x, y) =
                  1 / (Real.sqrt (d : ℝ) * Real.sqrt 2) := by unfold vecGroverU; simp [hv0_ne, hxp, hy0]
              rw [hve, if_pos ⟨rfl, rfl, hxp⟩, if_pos hxs, if_pos hy0, ← Complex.ofReal_mul]; congr 1
              field_simp [hsd_ne, hs2_ne, hd_ne]; ring_nf; rw [hsd_sq, hs2_sq]; ring
            · rw [if_neg hy0]; unfold vecGroverU; simp [hy0]
          simp_rw [hy, sum_two_points_YC hv0_ne]; congr 1; ring
        · rw [if_neg hxs]
          have hy : ∀ y : Fin n → Bool,
              ((vecGroverU n d v0 ((v0, FivePhase.live, anchor0 n), x, y) : ℝ) : ℂ) *
                φ ((v0, FivePhase.live, anchor0 n), x, y) =
              if y = zeroY n ∨ y = v0 then
                (((v / (2 * Real.sqrt (d : ℝ) * Real.sqrt ((d : ℝ) - 1)) : ℝ)) : ℂ) else 0 := by
            intro y; rw [hφ_live]
            by_cases hy0 : y = zeroY n ∨ y = v0
            · have hve : vecGroverU n d v0 ((v0, FivePhase.live, anchor0 n), x, y) =
                  1 / (Real.sqrt (d : ℝ) * Real.sqrt 2) := by unfold vecGroverU; simp [hv0_ne, hxp, hy0]
              simp only [hve, hxp, hxs, hy0, true_and, ↓reduceIte, ← Complex.ofReal_mul]; congr 1
              calc (1 / (Real.sqrt (d : ℝ) * Real.sqrt 2)) * (v / (Real.sqrt ((d : ℝ) - 1) * Real.sqrt 2))
                  = v / (Real.sqrt 2 ^ 2 * Real.sqrt (d : ℝ) * Real.sqrt ((d : ℝ) - 1)) := by ring
                _ = v / (2 * Real.sqrt (d : ℝ) * Real.sqrt ((d : ℝ) - 1)) := by rw [hs2_sq]
            · rw [if_neg hy0]; unfold vecGroverU; simp [hy0]
          simp_rw [hy, sum_two_points_YC hv0_ne]; congr 1; ring
      · rw [if_neg hxp]; apply Finset.sum_eq_zero; intro y _; unfold vecGroverU; simp [hxp]
    simp_rw [hx_sum, ← Finset.sum_filter]
    change ∑ x ∈ poolSet n d, _ = _
    have hxStar_mem : xStar ∈ poolSet n d := by simp [poolSet, hxS]
    rw [← Finset.add_sum_erase _ _ hxStar_mem, if_pos rfl]
    have herase : ∑ x ∈ (poolSet n d).erase xStar,
        (if x = xStar then
          ((((1 / (d : ℝ)) * u + (Real.sqrt ((d : ℝ) - 1) / (d : ℝ)) * w : ℝ)) : ℂ)
        else (((v / (Real.sqrt (d : ℝ) * Real.sqrt ((d : ℝ) - 1)) : ℝ)) : ℂ)) =
        (((Real.sqrt ((d : ℝ) - 1) / Real.sqrt (d : ℝ)) * v : ℝ) : ℂ) := by
      have hterm : ∀ x ∈ (poolSet n d).erase xStar,
          (if x = xStar then
            ((((1 / (d : ℝ)) * u + (Real.sqrt ((d : ℝ) - 1) / (d : ℝ)) * w : ℝ)) : ℂ)
          else (((v / (Real.sqrt (d : ℝ) * Real.sqrt ((d : ℝ) - 1)) : ℝ)) : ℂ)) =
          (((v / (Real.sqrt (d : ℝ) * Real.sqrt ((d : ℝ) - 1)) : ℝ)) : ℂ) := by
        intro x hx; rw [if_neg (Finset.ne_of_mem_erase hx)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem hxStar_mem,
          card_poolSet hdN, nsmul_eq_mul]
      have hcast_d1 : ((d - 1 : Nat) : ℂ) = (((d : ℝ) - 1 : ℝ) : ℂ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
      rw [hcast_d1, ← Complex.ofReal_mul]; congr 1
      rw [mul_div_assoc', ← div_mul_eq_mul_div]
      congr 1
      rw [div_eq_div_iff (mul_ne_zero hsd_ne hsd1_ne) hsd_ne]
      calc ((d : ℝ) - 1) * Real.sqrt (d : ℝ)
          = Real.sqrt ((d : ℝ) - 1) ^ 2 * Real.sqrt (d : ℝ) := by rw [hsd1_sq]
        _ = Real.sqrt ((d : ℝ) - 1) * (Real.sqrt (d : ℝ) * Real.sqrt ((d : ℝ) - 1)) := by ring
    rw [herase, ← Complex.ofReal_add]; congr 1; ring
  -- Evaluate `matGrover * φ` at every `p` with `p.1.2.1 = .live`:
  dsimp only [step3D]
  intro p hph_live
  rcases p with ⟨⟨vp, ph, cand⟩, x, y⟩
  dsimp only at hph_live; subst hph_live
  unfold matGrover
  rw [mul_mulVec_apply, diagSignMat_mulVec]
  by_cases hcond : vp = v0 ∧ cand = anchor0 n ∧ inPool d x
  · rcases hcond with ⟨hvp, hcand, hxp⟩
    rw [hvp, hcand, if_pos ⟨hv0_ne, rfl, rfl⟩]
    by_cases hy0 : y = zeroY n ∨ y = v0
    · have hblk : blockGroverU n d ((v0, FivePhase.live, anchor0 n), x, y) = some v0 := by
        unfold blockGroverU; simp [hv0_ne, hxp, hy0]
      rw [blockDiffMat_mulVec_some _ _ (vecGroverU_supp n d) φ hblk, hinner_U, hφ_live]
      have hvec : vecGroverU n d v0 ((v0, FivePhase.live, anchor0 n), x, y) =
          1 / (Real.sqrt (d : ℝ) * Real.sqrt 2) := by unfold vecGroverU; simp [hv0_ne, hxp, hy0]
      unfold liveBasisState; dsimp only
      simp only [hvec, hxp, hy0, v0, true_and, ↓reduceIte]
      by_cases hxs : x = xStar
      · simp only [hxs, ↓reduceIte, ha_eq, hb_eq, Real.sqrt_div (le_of_lt hd1_pos),
            ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_neg]; congr 1
        field_simp [hd_ne, hsd_ne, hsd1_ne, hs2_ne]
        generalize h1 : Real.sqrt (d : ℝ) = sd
        generalize h2 : Real.sqrt ((d : ℝ) - 1) = sd1
        have h2' : sd1 ^ 2 = (d : ℝ) - 1 := h2 ▸ hsd1_sq
        ring_nf; rw [h2']; ring
      · simp only [hxs, ↓reduceIte, ha_eq, hb_eq,
            ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_neg]; congr 1
        field_simp [hd_ne, hd1_ne, hsd_ne, hsd1_ne, hs2_ne]
        generalize h1 : Real.sqrt (d : ℝ) = sd
        generalize h2 : Real.sqrt ((d : ℝ) - 1) = sd1
        have h1' : sd ^ 2 = (d : ℝ) := h1 ▸ hsd_sq
        have h2' : sd1 ^ 2 = (d : ℝ) - 1 := h2 ▸ hsd1_sq
        have hsd6 : sd ^ 6 = (d : ℝ) * sd ^ 4 := by rw [show sd ^ 6 = sd ^ 2 * sd ^ 4 by ring, h1']
        have hsd13 : sd1 ^ 3 = ((d : ℝ) - 1) * sd1 := by rw [show sd1 ^ 3 = sd1 ^ 2 * sd1 by ring, h2']
        ring_nf; rw [hsd6, hsd13, h2']; ring
    · have hblk : blockGroverU n d ((v0, FivePhase.live, anchor0 n), x, y) = none := by
        unfold blockGroverU; simp [hy0]
      rw [blockDiffMat_mulVec_none _ _ φ hblk, hφ_live]
      unfold liveBasisState; dsimp only
      simp only [v0] at hy0
      simp only [hxp, hy0, v0, true_and, ↓reduceIte]
      by_cases hxs : x = xStar
      · simp [hxs]
      · simp only [hxs, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
        by_cases hyH : y = H x ∨ y = xorVec (H x) v0
        · simp only [v0] at hyH
          simp only [hyH, ↓reduceIte, ha_eq, hb_eq, ← Complex.ofReal_neg]; congr 1
          field_simp [hsd_ne, hsd1_ne, hs2_ne]; ring
        · simp only [v0] at hyH
          simp [hyH]
  · have hφ_zero : φ ((vp, FivePhase.live, cand), x, y) = 0 := by rw [hφ_live, if_neg hcond]
    have hlhs_zero : ∑ q : FiveIdx n,
        blockDiffMat (blockGroverU n d) (vecGroverU n d) ((vp, FivePhase.live, cand), x, y) q * φ q = 0 := by
      cases hblk : blockGroverU n d ((vp, FivePhase.live, cand), x, y) with
      | none => rw [blockDiffMat_mulVec_none _ _ φ hblk, hφ_zero]
      | some g =>
        rw [blockDiffMat_mulVec_some _ _ (vecGroverU_supp n d) φ hblk, hφ_zero, sub_zero]
        have hg_ne : g ≠ v0 := by
          unfold blockGroverU at hblk; dsimp only at hblk
          split_ifs at hblk with h
          rw [← Option.some.inj hblk]; intro heq; exact hcond ⟨heq, h.2.2.1, h.2.2.2.1⟩
        have hsum0 : ∑ q : FiveIdx n, ((vecGroverU n d g q : ℝ) : ℂ) * φ q = 0 := by
          apply Finset.sum_eq_zero; intro q _
          rcases q with ⟨⟨qv, qph, qcand⟩, qx, qy⟩
          by_cases hqv : qv = g ∧ qph = FivePhase.live
          · rw [hqv.1, hqv.2, hφ_live, if_neg (fun h => hg_ne h.1), mul_zero]
          · have hvec0 : vecGroverU n d g ((qv, qph, qcand), qx, qy) = 0 := by
              unfold vecGroverU; dsimp only; split_ifs with h
              · exfalso; exact hqv ⟨h.1, h.2.2.1⟩
              · rfl
            rw [hvec0]; simp
        rw [hsum0, mul_zero]
    rw [hlhs_zero]; simp only [neg_zero, ite_self]
    unfold liveBasisState; dsimp only
    rw [if_neg (fun h => hcond ⟨h.1, h.2.2.1, h.2.2.2⟩)]

/-- Exact Query 1 + `U 0` state on any favorable oracle `H` (`v0 = H 0 ≠ 0`). -/
lemma execFixedH_1_exact {n d : Nat} (hd : 2 ≤ d) (_hdN : d + 1 ≤ 2 ^ n)
    {H : Fin (2 ^ n) → (Fin n → Bool)} (hv0 : H (anchor0 n) ≠ zeroY n) :
    let v0 := H (anchor0 n)
    ∀ p : FiveIdx n,
      execFixedH n d H 1 p =
        if p.1.1 = v0 ∧ p.1.2.2 = anchor0 n ∧ inPool d p.2.1 then
          if p.1.2.1 = FivePhase.dummy then
            (((3 / Real.sqrt 34) / (Real.sqrt (d : ℝ) * Real.sqrt ((2 ^ n : Nat) : ℝ)) : ℝ) : ℂ)
          else if p.1.2.1 = FivePhase.push ∧ (p.2.2 = zeroY n ∨ p.2.2 = v0) then
            ((-(5 / Real.sqrt 34) / (Real.sqrt (d : ℝ) * Real.sqrt 2) : ℝ) : ℂ)
          else 0
        else 0 := by
  intro v0 p
  change v0 ≠ zeroY n at hv0
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [execFixedH, fiveU, matU0, mul_mulVec_apply]
  let eInit : FiveIdx n := ((v0, FivePhase.init, anchor0 n), anchor0 n, zeroY n)
  let δInit : FiveIdx n → ℂ := fun k => if k = eInit then 1 else 0
  have hmid : ∀ k : FiveIdx n,
      (∑ q : FiveIdx n, matU0Swap n k q * fiveV0 n (q.1, q.2.1, xorVec q.2.2 (H q.2.1))) = δInit k := by
    intro k; unfold matU0Swap δInit
    rw [permMat_mulVec _ (sigmaU0Swap_invol n)]
    rcases k with ⟨⟨vk, phk, ck⟩, xk, yk⟩
    unfold sigmaU0Swap fiveV0 eInit; dsimp only
    by_cases hk : phk = FivePhase.init ∧ ck = anchor0 n ∧ xk = anchor0 n
    · rcases hk with ⟨rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have hiff : (((yk, FivePhase.init, anchor0 n), anchor0 n, xorVec vk (H (anchor0 n))) : FiveIdx n) =
            ((zeroY n, FivePhase.init, anchor0 n), anchor0 n, zeroY n) ↔
          (((vk, FivePhase.init, anchor0 n), anchor0 n, yk) : FiveIdx n) =
            ((v0, FivePhase.init, anchor0 n), anchor0 n, zeroY n) := by
        simp only [Prod.mk.injEq, and_true, true_and]
        constructor
        · rintro ⟨hy, hv⟩
          exact ⟨by rw [← xorVec_cancel_right vk v0, hv, xorVec_zero_left], hy⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨rfl, xorVec_self _⟩
      by_cases h : (((vk, FivePhase.init, anchor0 n), anchor0 n, yk) : FiveIdx n) =
          ((v0, FivePhase.init, anchor0 n), anchor0 n, zeroY n)
      · simp only [hiff, h, ↓reduceIte]
      · simp only [hiff, h, ↓reduceIte]
    · rw [if_neg hk]
      have hne1 : (((vk, phk, ck), xk, xorVec yk (H xk)) : FiveIdx n) ≠
          ((zeroY n, FivePhase.init, anchor0 n), anchor0 n, zeroY n) := fun heq => by
        have h1 := congrArg (fun z : FiveIdx n => (z.1.2.1, z.1.2.2, z.2.1)) heq
        simp only [Prod.mk.injEq] at h1; exact hk ⟨h1.1, h1.2.1, h1.2.2⟩
      have hne2 : (((vk, phk, ck), xk, yk) : FiveIdx n) ≠
          ((v0, FivePhase.init, anchor0 n), anchor0 n, zeroY n) := fun heq => by
        have h1 := congrArg (fun z : FiveIdx n => (z.1.2.1, z.1.2.2, z.2.1)) heq
        simp only [Prod.mk.injEq] at h1; exact hk ⟨h1.1, h1.2.1, h1.2.2⟩
      rw [if_neg hne1, if_neg hne2]
  simp_rw [hmid]
  unfold matU0Prep
  rcases p with ⟨⟨vp, ph, cand⟩, x, y⟩
  cases hblk : blockU0Prep n d ((vp, ph, cand), x, y) with
  | none =>
    rw [blockDiffMat_mulVec_none _ _ δInit hblk]
    have hne : ((vp, ph, cand), x, y) ≠ eInit := fun heq => by
      have h1 := congrArg (fun z : FiveIdx n => (z.1.1, z.1.2.1, z.1.2.2, z.2.1, z.2.2)) heq
      simp only [eInit, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl⟩
      unfold blockU0Prep at hblk; simp [hv0] at hblk
    have hnot : ¬ (vp = v0 ∧ cand = anchor0 n ∧ inPool d x ∧
        (ph = FivePhase.dummy ∨ (ph = FivePhase.push ∧ (y = zeroY n ∨ y = v0)))) := by
      rintro ⟨rfl, rfl, hxp, hph⟩; unfold blockU0Prep at hblk
      rcases hph with rfl | ⟨rfl, hy⟩
      · simp [hv0, hxp] at hblk
      · simp [hv0, hxp, hy] at hblk
    simp only [δInit, if_neg hne]
    by_cases h1 : vp = v0 ∧ cand = anchor0 n ∧ inPool d x
    · rw [if_pos h1]
      by_cases h2 : ph = FivePhase.dummy
      · exfalso; exact hnot ⟨h1.1, h1.2.1, h1.2.2, Or.inl h2⟩
      · rw [if_neg h2]
        by_cases h3 : ph = FivePhase.push ∧ (y = zeroY n ∨ y = v0)
        · exfalso; exact hnot ⟨h1.1, h1.2.1, h1.2.2, Or.inr h3⟩
        · rw [if_neg h3]
    · rw [if_neg h1]
  | some g =>
    rw [blockDiffMat_mulVec_some _ _ (vecU0Prep_supp n d) δInit hblk]
    have hsum_δ : ∑ q : FiveIdx n, ((vecU0Prep n d g q : ℝ) : ℂ) * δInit q =
        ((vecU0Prep n d g eInit : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single eInit]
      · simp [δInit]
      · intro q _ hq; simp [δInit, hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_δ]
    have hgv : vp = g := by
      unfold blockU0Prep at hblk; dsimp only at hblk
      split_ifs at hblk with h; exact Option.some.inj hblk
    subst hgv
    by_cases hvp : vp = v0
    · rw [hvp]
      have hvec_init : vecU0Prep n d v0 eInit = 1 / Real.sqrt 2 := by unfold vecU0Prep eInit; simp [hv0]
      rw [hvec_init]
      have hcand0 : cand = anchor0 n := by
        unfold blockU0Prep at hblk; dsimp only at hblk
        split_ifs at hblk with h; exact h.2.1
      subst hcand0
      by_cases hi : ph = FivePhase.init ∧ x = anchor0 n ∧ y = zeroY n
      · rcases hi with ⟨rfl, rfl, rfl⟩
        have h0not : ¬ inPool d (anchor0 n) := by unfold inPool anchor0; simp
        have hve : vecU0Prep n d v0 ((v0, FivePhase.init, anchor0 n), anchor0 n, zeroY n) = 1 / Real.sqrt 2 := by
          unfold vecU0Prep; simp [hv0]
        have hδ : δInit ((v0, FivePhase.init, anchor0 n), anchor0 n, zeroY n) = 1 := by simp [δInit, eInit]
        rw [hve, hδ, if_neg (fun h => h0not h.2.2), ← Complex.ofReal_mul, ← Complex.ofReal_one,
            ← Complex.ofReal_sub]
        have h0 : 2 * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) - 1 = 0 := by
          rw [show 2 * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 2 / Real.sqrt 2 ^ 2 by ring, hs2_sq]; norm_num
        rw [h0]; simp
      · have hδ : δInit ((v0, ph, anchor0 n), x, y) = 0 := by
          unfold δInit eInit; rw [if_neg]
          intro h; apply hi
          have h1 := congrArg (fun z : FiveIdx n => (z.1.2.1, z.2.1, z.2.2)) h
          simp only [Prod.mk.injEq] at h1; exact h1
        rw [hδ, sub_zero]
        by_cases hxp : inPool d x
        · rw [if_pos ⟨rfl, rfl, hxp⟩]
          by_cases hdu : ph = FivePhase.dummy
          · subst hdu
            have hve : vecU0Prep n d v0 ((v0, FivePhase.dummy, anchor0 n), x, y) =
                (3 / Real.sqrt 34) / (Real.sqrt 2 * Real.sqrt (d : ℝ) * Real.sqrt ((2 ^ n : Nat) : ℝ)) := by
              unfold vecU0Prep; simp [hv0, hxp]
            rw [hve, if_pos rfl, ← Complex.ofReal_mul]; congr 1
            field_simp [hs2_ne]; ring_nf; rw [hs2_sq]; ring
          · rw [if_neg hdu]
            by_cases hpu : ph = FivePhase.push ∧ (y = zeroY n ∨ y = v0)
            · rcases hpu with ⟨rfl, hy⟩
              have hve : vecU0Prep n d v0 ((v0, FivePhase.push, anchor0 n), x, y) =
                  -(5 / Real.sqrt 34) / (Real.sqrt 2 * Real.sqrt (d : ℝ) * Real.sqrt 2) := by
                unfold vecU0Prep; simp [hv0, hxp, hy]
              rw [hve, if_pos ⟨rfl, hy⟩, ← Complex.ofReal_mul]; congr 1
              have hs2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hs2_sq]
              field_simp [hs2_ne]; ring_nf; rw [hs2_3]; ring
            · have hve : vecU0Prep n d v0 ((v0, ph, anchor0 n), x, y) = 0 := by
                unfold vecU0Prep; simp [hv0, hi, hdu, hxp, hpu]
              rw [hve, if_neg hpu]; simp
        · exfalso; unfold blockU0Prep at hblk; dsimp only at hblk
          split_ifs at hblk with h
          rcases h.2.2 with h1 | h2 | h3
          · exact hi h1
          · exact hxp h2.2
          · exact hxp h3.2.1
    · have hvec0 : vecU0Prep n d vp eInit = 0 := by unfold vecU0Prep eInit; simp [Ne.symm hvp]
      have hδ0 : δInit ((vp, ph, cand), x, y) = 0 := by
        unfold δInit eInit; rw [if_neg]; intro h; exact hvp (congrArg (fun z : FiveIdx n => z.1.1) h)
      rw [hvec0, hδ0]; simp [hvp]

/-- Helper Steps A + B of Query 2 + `U 1`: exact formula for `matU1DummyToLv * O_H (execFixedH 1)`. -/
private lemma execFixedH_2_stepB_exact {n d : Nat} (hd : 2 ≤ d) (hdN : d + 1 ≤ 2 ^ n)
    {H : Fin (2 ^ n) → (Fin n → Bool)} {xStar : Fin (2 ^ n)}
    (hfav : IsFavOracleAt n d xStar H) :
    let v0 := H (anchor0 n)
    ∀ vp ph cand x y,
      (∑ q : FiveIdx n, matU1DummyToLv n d ((vp, ph, cand), x, y) q *
          execFixedH n d H 1 (q.1, q.2.1, xorVec q.2.2 (H q.2.1))) =
        if vp = v0 ∧ cand = anchor0 n ∧ inPool d x then
          if ph = FivePhase.dummy ∧ (y = zeroY n ∨ y = v0) then
            (((3 / Real.sqrt 34) / (Real.sqrt (d : ℝ) * Real.sqrt 2) : ℝ) : ℂ)
          else if ph = FivePhase.push ∧
              (if x = xStar then (y = zeroY n ∨ y = v0) else (y = H x ∨ y = xorVec (H x) v0)) then
            ((-(5 / Real.sqrt 34) / (Real.sqrt (d : ℝ) * Real.sqrt 2) : ℝ) : ℂ)
          else 0
        else 0 := by
  intro v0
  rcases hfav with ⟨_, hv0_ne, hxStar_eq, _⟩
  change v0 ≠ zeroY n at hv0_ne
  change H xStar = v0 at hxStar_eq
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by exact_mod_cast Nat.two_pow_pos n
  have h2n_ne : ((2 ^ n : Nat) : ℝ) ≠ 0 := ne_of_gt h2n_pos
  have hsd_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2n_ne : Real.sqrt ((2 ^ n : Nat) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2n_pos)
  have hs34_ne : Real.sqrt 34 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let ψ1 : FiveIdx n → ℂ := fun q => execFixedH n d H 1 (q.1, q.2.1, xorVec q.2.2 (H q.2.1))
  have hψ1 : ∀ vp ph cand x y,
      ψ1 ((vp, ph, cand), x, y) =
        if vp = v0 ∧ cand = anchor0 n ∧ inPool d x then
          if ph = FivePhase.dummy then
            (((3 / Real.sqrt 34) / (Real.sqrt (d : ℝ) * Real.sqrt ((2 ^ n : Nat) : ℝ)) : ℝ) : ℂ)
          else if ph = FivePhase.push ∧
              (if x = xStar then (y = zeroY n ∨ y = v0) else (y = H x ∨ y = xorVec (H x) v0)) then
            ((-(5 / Real.sqrt 34) / (Real.sqrt (d : ℝ) * Real.sqrt 2) : ℝ) : ℂ)
          else 0
        else 0 := by
    intro vp ph cand x y
    change execFixedH n d H 1 ((vp, ph, cand), x, xorVec y (H x)) = _
    rw [execFixedH_1_exact hd hdN hv0_ne]; dsimp only
    by_cases hcond : vp = v0 ∧ cand = anchor0 n ∧ inPool d x
    · rw [if_pos hcond, if_pos hcond]
      by_cases hdu : ph = FivePhase.dummy
      · simp [hdu]
      · rw [if_neg hdu, if_neg hdu]
        by_cases hpu : ph = FivePhase.push
        · subst hpu
          by_cases hxs : x = xStar
          · subst hxs; simp only [hxStar_eq, v0, ↓reduceIte, xor_mem_two_self]
          · simp only [hxs, v0, ↓reduceIte, xor_mem_two_shift]
        · simp [hpu]
    · rw [if_neg hcond, if_neg hcond]
  exact fun vp ph cand x y => by
    change ∑ q : FiveIdx n, matU1DummyToLv n d ((vp, ph, cand), x, y) q * ψ1 q = _
    unfold matU1DummyToLv
    cases hblk : blockU1DummyToLv n d ((vp, ph, cand), x, y) with
    | none =>
      rw [blockDiffMat_mulVec_none _ _ ψ1 hblk, hψ1]
      have hnd : ¬ (vp = v0 ∧ ph = FivePhase.dummy ∧ cand = anchor0 n ∧ inPool d x) := by
        rintro ⟨rfl, rfl, rfl, hxp⟩; unfold blockU1DummyToLv at hblk; simp [hv0_ne, hxp] at hblk
      by_cases hcond : vp = v0 ∧ cand = anchor0 n ∧ inPool d x
      · have hph_ne : ph ≠ FivePhase.dummy := fun h => hnd ⟨hcond.1, h, hcond.2.1, hcond.2.2⟩
        simp [hcond, hph_ne]
      · simp [hcond]
    | some g =>
      rw [blockDiffMat_mulVec_some _ _ (vecU1DummyToLv_supp n d) ψ1 hblk, hψ1]
      have hg : g = (vp, x) ∧ vp ≠ zeroY n ∧ ph = FivePhase.dummy ∧ cand = anchor0 n ∧ inPool d x := by
        unfold blockU1DummyToLv at hblk; dsimp only at hblk
        split_ifs at hblk with h
        exact ⟨(Option.some.inj hblk).symm, h⟩
      rcases hg with ⟨rfl, hvp_ne, rfl, rfl, hxp⟩
      by_cases hvp : vp = v0
      · rw [hvp]
        have hN_ne : normDummyLv n ≠ 0 := ne_of_gt (normDummyLv_pos n)
        have hN2 : normDummyLv n ^ 2 = 2 + 2 * Real.sqrt (2 / ((2 ^ n : Nat) : ℝ)) := by
          unfold normDummyLv; exact Real.sq_sqrt (by have := Real.sqrt_nonneg (2 / ((2 ^ n : Nat) : ℝ)); linarith)
        have hinner : ∑ q : FiveIdx n, ((vecU1DummyToLv n d (v0, x) q : ℝ) : ℂ) * ψ1 q =
            (((3 / Real.sqrt 34) / Real.sqrt (d : ℝ) * (normDummyLv n / 2) : ℝ) : ℂ) := by
          rw [sum_fiveIdx]
          have hf1 : ∀ qv, (∑ qph : FivePhase, ∑ qc : Fin (2 ^ n), ∑ qx : Fin (2 ^ n), ∑ qy : Fin n → Bool,
              ((vecU1DummyToLv n d (v0, x) ((qv, qph, qc), qx, qy) : ℝ) : ℂ) * ψ1 ((qv, qph, qc), qx, qy)) =
              if qv = v0 then ∑ qy : Fin n → Bool,
                ((vecU1DummyToLv n d (v0, x) ((v0, FivePhase.dummy, anchor0 n), x, qy) : ℝ) : ℂ) *
                  ψ1 ((v0, FivePhase.dummy, anchor0 n), x, qy) else 0 := by
            intro qv; by_cases h1 : qv = v0
            · rw [h1, if_pos rfl, sum_fivePhase]
              have hz_ph : ∀ qph : FivePhase, qph ≠ FivePhase.dummy →
                  ∑ qc : Fin (2 ^ n), ∑ qx : Fin (2 ^ n), ∑ qy : Fin n → Bool,
                    ((vecU1DummyToLv n d (v0, x) ((v0, qph, qc), qx, qy) : ℝ) : ℂ) *
                      ψ1 ((v0, qph, qc), qx, qy) = 0 := by
                intro qph hne; apply Finset.sum_eq_zero; intro qc _; apply Finset.sum_eq_zero; intro qx _
                apply Finset.sum_eq_zero; intro qy _; unfold vecU1DummyToLv; simp [hne]
              rw [hz_ph .init (by decide), hz_ph .push (by decide), hz_ph .live (by decide)]
              simp only [zero_add, add_zero]
              have hf2 : ∀ qc, (∑ qx : Fin (2 ^ n), ∑ qy : Fin n → Bool,
                  ((vecU1DummyToLv n d (v0, x) ((v0, FivePhase.dummy, qc), qx, qy) : ℝ) : ℂ) *
                    ψ1 ((v0, FivePhase.dummy, qc), qx, qy)) =
                  if qc = anchor0 n then ∑ qy : Fin n → Bool,
                    ((vecU1DummyToLv n d (v0, x) ((v0, FivePhase.dummy, anchor0 n), x, qy) : ℝ) : ℂ) *
                      ψ1 ((v0, FivePhase.dummy, anchor0 n), x, qy) else 0 := by
                intro qc; by_cases h2 : qc = anchor0 n
                · subst h2; rw [if_pos rfl]
                  have hf3 : ∀ qx, (∑ qy : Fin n → Bool,
                      ((vecU1DummyToLv n d (v0, x) ((v0, FivePhase.dummy, anchor0 n), qx, qy) : ℝ) : ℂ) *
                        ψ1 ((v0, FivePhase.dummy, anchor0 n), qx, qy)) =
                      if qx = x then ∑ qy : Fin n → Bool,
                        ((vecU1DummyToLv n d (v0, x) ((v0, FivePhase.dummy, anchor0 n), x, qy) : ℝ) : ℂ) *
                          ψ1 ((v0, FivePhase.dummy, anchor0 n), x, qy) else 0 := by
                    intro qx; by_cases h3 : qx = x
                    · subst h3; rw [if_pos rfl]
                    · rw [if_neg h3]; apply Finset.sum_eq_zero; intro qy _; unfold vecU1DummyToLv; simp [h3]
                  rw [Finset.sum_congr rfl (fun qx _ => hf3 qx)]
                  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                · rw [if_neg h2]; apply Finset.sum_eq_zero; intro qx _; apply Finset.sum_eq_zero; intro qy _
                  unfold vecU1DummyToLv; simp [h2]
              rw [Finset.sum_congr rfl (fun qc _ => hf2 qc)]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            · rw [if_neg h1]; apply Finset.sum_eq_zero; intro qph _; apply Finset.sum_eq_zero; intro qc _
              apply Finset.sum_eq_zero; intro qx _; apply Finset.sum_eq_zero; intro qy _
              unfold vecU1DummyToLv; simp [h1]
          simp_rw [hf1]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hy_t : ∀ qy : Fin n → Bool,
              ((vecU1DummyToLv n d (v0, x) ((v0, FivePhase.dummy, anchor0 n), x, qy) : ℝ) : ℂ) *
                ψ1 ((v0, FivePhase.dummy, anchor0 n), x, qy) =
              ((((3 / Real.sqrt 34) / (Real.sqrt (d : ℝ) * normDummyLv n)) *
                (1 / ((2 ^ n : Nat) : ℝ) +
                  if qy = zeroY n ∨ qy = v0 then 1 / (Real.sqrt 2 * Real.sqrt ((2 ^ n : Nat) : ℝ)) else 0) : ℝ) : ℂ) := by
            intro qy; rw [hψ1]
            have hve : vecU1DummyToLv n d (v0, x) ((v0, FivePhase.dummy, anchor0 n), x, qy) =
                (1 / Real.sqrt ((2 ^ n : Nat) : ℝ) + if qy = zeroY n ∨ qy = v0 then 1 / Real.sqrt 2 else 0) /
                  normDummyLv n := by unfold vecU1DummyToLv; simp [hv0_ne, hxp]
            simp only [hve, hxp, true_and, ↓reduceIte, ← Complex.ofReal_mul]; congr 1
            have hs2n_sq' : Real.sqrt ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ n := Real.sq_sqrt (by positivity)
            have hs2n_3' : Real.sqrt ((2 : ℝ) ^ n) ^ 3 = (2 : ℝ) ^ n * Real.sqrt ((2 : ℝ) ^ n) := by
              rw [pow_succ, hs2n_sq']
            split_ifs
            · field_simp [hsd_ne, hs2_ne, hs2n_ne, hN_ne, h2n_ne, hs34_ne]; ring_nf; rw [hs2n_3', hs2n_sq']; ring
            · field_simp [hsd_ne, hs2n_ne, hN_ne, h2n_ne, hs34_ne]; ring_nf; rw [hs2n_sq']
          simp_rw [hy_t, ← Complex.ofReal_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sum_two_points_Y hv0_ne]
          have hcardY : (Fintype.card (Fin n → Bool) : ℝ) = ((2 ^ n : Nat) : ℝ) := by simp
          rw [hcardY, mul_one_div_cancel h2n_ne]
          have hbr : 1 + 2 * (1 / (Real.sqrt 2 * Real.sqrt ((2 ^ n : Nat) : ℝ))) = normDummyLv n ^ 2 / 2 := by
            rw [hN2, Real.sqrt_div (by norm_num)]
            field_simp [hs2_ne, hs2n_ne]; ring_nf; rw [hs2_sq]; ring
          rw [hbr]; field_simp [hN_ne, hsd_ne, hs34_ne]; ring
        rw [hinner]
        have hve : vecU1DummyToLv n d (v0, x) ((v0, FivePhase.dummy, anchor0 n), x, y) =
            (1 / Real.sqrt ((2 ^ n : Nat) : ℝ) + if y = zeroY n ∨ y = v0 then 1 / Real.sqrt 2 else 0) /
              normDummyLv n := by unfold vecU1DummyToLv; simp [hv0_ne, hxp]
        simp only [hve, hxp, true_and, ↓reduceIte]
        by_cases hy : y = zeroY n ∨ y = v0
        · simp only [hy, ↓reduceIte, ← Complex.ofReal_mul, ← Complex.ofReal_sub]; congr 1
          field_simp [hN_ne, hsd_ne, hs2_ne, hs2n_ne, hs34_ne]; ring
        · simp only [hy, reduceCtorEq, false_and, ↓reduceIte, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
          have h0 : 2 * ((1 / Real.sqrt ((2 ^ n : Nat) : ℝ) + 0) / normDummyLv n) *
              (3 / Real.sqrt 34 / Real.sqrt (d : ℝ) * (normDummyLv n / 2)) -
              3 / Real.sqrt 34 / (Real.sqrt (d : ℝ) * Real.sqrt ((2 ^ n : Nat) : ℝ)) = 0 := by
            field_simp [hN_ne, hsd_ne, hs2n_ne, hs34_ne]; ring
          rw [h0]; simp
      · have hsum0 : ∑ q : FiveIdx n, ((vecU1DummyToLv n d (vp, x) q : ℝ) : ℂ) * ψ1 q = 0 := by
          apply Finset.sum_eq_zero; intro q _
          rcases q with ⟨⟨qv, qph, qc⟩, qx, qy⟩
          by_cases hqv : qv = vp
          · rw [hqv, hψ1, if_neg (fun h => hvp h.1), mul_zero]
          · unfold vecU1DummyToLv; simp [hqv]
        rw [hsum0, mul_zero, zero_sub, if_neg (fun h => hvp h.1), if_neg (fun h => hvp h.1), neg_zero]

/-- Exact Query 2 + `U 1` live state on any favorable oracle `(H, xStar)`:
    `execFixedH n d H 2` on `ph = .live` is IDENTICALLY `liveBasisState n d H xStar p (-q*b) (q*a*b)`! -/
lemma execFixedH_2_live_exact {n d : Nat} (hd : 2 ≤ d) (hdN : d + 1 ≤ 2 ^ n)
    {H : Fin (2 ^ n) → (Fin n → Bool)} {xStar : Fin (2 ^ n)}
    (hfav : IsFavOracleAt n d xStar H) :
    let δ : ℝ := 1 / (d : ℝ)
    let a : ℝ := Real.sqrt δ
    let b : ℝ := Real.sqrt (1 - δ)
    let p0 : ℝ := 3 / Real.sqrt 34
    let q0 : ℝ := 5 / Real.sqrt 34
    ∀ p : FiveIdx n, p.1.2.1 = FivePhase.live →
      execFixedH n d H 2 p = liveBasisState n d H xStar p0 (-q0 * b) (q0 * a * b) p := by
  intro δ a b p0 q0
  have hψ2_raw := execFixedH_2_stepB_exact hd hdN hfav
  rcases hfav with ⟨hxS, hv0_ne, _, hother⟩
  set v0 := H (anchor0 n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hsd_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
  have hsd1_ne : Real.sqrt ((d : ℝ) - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd1_pos)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs34_ne : Real.sqrt 34 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsd_sq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hd_pos)
  have hsd1_sq : Real.sqrt ((d : ℝ) - 1) ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (le_of_lt hd1_pos)
  have ha_eq : a = 1 / Real.sqrt (d : ℝ) := by
    simp only [a, δ]; rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hb_eq : b = Real.sqrt ((d : ℝ) - 1) / Real.sqrt (d : ℝ) := by
    simp only [b, δ]
    rw [show 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) by field_simp [hd_ne], Real.sqrt_div (le_of_lt hd1_pos)]
  let ψ1 : FiveIdx n → ℂ := fun q => execFixedH n d H 1 (q.1, q.2.1, xorVec q.2.2 (H q.2.1))
  let ψ2 : FiveIdx n → ℂ := fun k => ∑ q : FiveIdx n, matU1DummyToLv n d k q * ψ1 q
  have hψ2 : ∀ vp ph cand x y,
      ψ2 ((vp, ph, cand), x, y) =
        if vp = v0 ∧ cand = anchor0 n ∧ inPool d x then
          if ph = FivePhase.dummy ∧ (y = zeroY n ∨ y = v0) then
            (((3 / Real.sqrt 34) / (Real.sqrt (d : ℝ) * Real.sqrt 2) : ℝ) : ℂ)
          else if ph = FivePhase.push ∧
              (if x = xStar then (y = zeroY n ∨ y = v0) else (y = H x ∨ y = xorVec (H x) v0)) then
            ((-(5 / Real.sqrt 34) / (Real.sqrt (d : ℝ) * Real.sqrt 2) : ℝ) : ℂ)
          else 0
        else 0 := hψ2_raw
  -- Step C: `ψ3 := matU1SwapPushLive * ψ2`
  let ψ3 : FiveIdx n → ℂ := fun k => ∑ q : FiveIdx n, matU1SwapPushLive n d k q * ψ2 q
  have hψ3_dl : ∀ vp ph cand x y, (ph = FivePhase.dummy ∨ ph = FivePhase.live) →
      ψ3 ((vp, ph, cand), x, y) =
        if vp = v0 ∧ cand = anchor0 n ∧ inPool d x then
          if ph = FivePhase.dummy then
            if y = zeroY n ∨ y = v0 then
              (((3 / Real.sqrt 34) / (Real.sqrt (d : ℝ) * Real.sqrt 2) : ℝ) : ℂ)
            else 0
          else
            if x = xStar then
              if y = zeroY n ∨ y = v0 then
                ((-(5 / Real.sqrt 34) / (Real.sqrt (d : ℝ) * Real.sqrt 2) : ℝ) : ℂ)
              else 0
            else
              if y = H x ∨ y = xorVec (H x) v0 then
                ((-(5 / Real.sqrt 34) / (Real.sqrt (d : ℝ) * Real.sqrt 2) : ℝ) : ℂ)
              else 0
        else 0 := by
    intro vp ph cand x y hdl
    unfold ψ3 matU1SwapPushLive
    rw [permMat_mulVec _ (sigmaPushLive_invol n d)]
    rcases hdl with rfl | rfl
    · have hfix : sigmaPushLive n d ((vp, FivePhase.dummy, cand), x, y) =
          ((vp, FivePhase.dummy, cand), x, y) := by unfold sigmaPushLive; dsimp only; split_ifs <;> rfl
      rw [hfix, hψ2]
      by_cases hcond : vp = v0 ∧ cand = anchor0 n ∧ inPool d x
      · rw [if_pos hcond, if_pos hcond, if_pos rfl]
        by_cases hy : y = zeroY n ∨ y = v0 <;> simp [hy]
      · rw [if_neg hcond, if_neg hcond]
    · by_cases hcond : vp = v0 ∧ cand = anchor0 n ∧ inPool d x
      · rcases hcond with ⟨hvp, hcand, hxp⟩
        have hswap : sigmaPushLive n d ((vp, FivePhase.live, cand), x, y) =
            ((vp, FivePhase.push, cand), x, y) := by
          unfold sigmaPushLive; dsimp only; rw [hvp, hcand, if_pos ⟨hv0_ne, rfl, hxp⟩]
        rw [hswap, hψ2]
        simp only [hvp, hcand, hxp, true_and, reduceCtorEq, false_and, ↓reduceIte]
        by_cases hxs : x = xStar <;> simp [hxs]
      · have hzero : ψ2 (sigmaPushLive n d ((vp, FivePhase.live, cand), x, y)) = 0 := by
          unfold sigmaPushLive; dsimp only; split_ifs <;> rw [hψ2] <;> simp [hcond]
        rw [hzero, if_neg hcond]
  -- Step D: Apply `matU1SwapU` to `ψ3` and read off `ph = .live`!
  intro p hph_live
  rcases p with ⟨⟨vp, ph, cand⟩, x, y⟩
  dsimp only at hph_live; subst hph_live
  have hexec2 : execFixedH n d H 2 ((vp, FivePhase.live, cand), x, y) =
      ∑ q : FiveIdx n, matU1SwapU n d ((vp, FivePhase.live, cand), x, y) q * ψ3 q := by
    simp only [execFixedH, fiveU, matU1, mul_mulVec_apply, ψ3, ψ2, ψ1]
  rw [hexec2]; unfold matU1SwapU
  cases hblk : blockU1SwapU n d ((vp, FivePhase.live, cand), x, y) with
  | none =>
    rw [blockDiffMat_mulVec_none _ _ ψ3 hblk, hψ3_dl _ _ _ _ _ (Or.inr rfl)]
    unfold liveBasisState; dsimp only
    by_cases hcond : vp = v0 ∧ cand = anchor0 n ∧ inPool d x
    · rcases hcond with ⟨hvp, hcand, hxp⟩
      have hny0 : ¬ (y = zeroY n ∨ y = v0) := fun hy => by
        unfold blockU1SwapU at hblk; simp [hvp, hcand, hv0_ne, hxp, hy] at hblk
      simp only [v0] at hny0
      simp only [hvp, hcand, hxp, hny0, v0, true_and, reduceCtorEq, ↓reduceIte]
      by_cases hxs : x = xStar
      · simp [hxs]
      · simp only [hxs, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
        by_cases hyH : y = H x ∨ y = xorVec (H x) v0
        · simp only [v0] at hyH
          simp only [hyH, ↓reduceIte, hb_eq]
          congr 1; simp only [q0]; field_simp [hsd_ne, hsd1_ne, hs2_ne, hs34_ne]; ring
        · simp only [v0] at hyH
          simp [hyH]
    · rw [if_neg hcond, if_neg (fun h => hcond ⟨h.1, h.2.2.1, h.2.2.2⟩)]
  | some g =>
    rw [blockDiffMat_mulVec_some _ _ (vecU1SwapU_supp n d) ψ3 hblk, hψ3_dl _ _ _ _ _ (Or.inr rfl)]
    have hg : vp = g ∧ vp ≠ zeroY n ∧ cand = anchor0 n ∧ inPool d x ∧ (y = zeroY n ∨ y = vp) := by
      unfold blockU1SwapU at hblk; dsimp only at hblk
      by_cases h : vp ≠ zeroY n ∧ (FivePhase.live = FivePhase.dummy ∨ FivePhase.live = FivePhase.live) ∧
          cand = anchor0 n ∧ inPool d x ∧ (y = zeroY n ∨ y = vp)
      · rw [if_pos h] at hblk
        exact ⟨Option.some.inj hblk, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
      · rw [if_neg h] at hblk; cases hblk
    rcases hg with ⟨hg_eq, hvp_ne, rfl, hxp, hy0⟩
    rw [← hg_eq]
    by_cases hvp : vp = v0
    · rw [hvp] at hy0 ⊢
      have hinner_swap : ∑ q : FiveIdx n, ((vecU1SwapU n d v0 q : ℝ) : ℂ) * ψ3 q =
          (((3 / Real.sqrt 34 - (5 / Real.sqrt 34) / (d : ℝ)) / Real.sqrt 2 : ℝ) : ℂ) := by
        rw [sum_fiveIdx]
        have hf1 : ∀ qv, (∑ qph : FivePhase, ∑ qc : Fin (2 ^ n), ∑ qx : Fin (2 ^ n), ∑ qy : Fin n → Bool,
            ((vecU1SwapU n d v0 ((qv, qph, qc), qx, qy) : ℝ) : ℂ) * ψ3 ((qv, qph, qc), qx, qy)) =
            if qv = v0 then
              (∑ qx : Fin (2 ^ n), ∑ qy : Fin n → Bool,
                ((vecU1SwapU n d v0 ((v0, FivePhase.dummy, anchor0 n), qx, qy) : ℝ) : ℂ) *
                  ψ3 ((v0, FivePhase.dummy, anchor0 n), qx, qy)) +
              (∑ qx : Fin (2 ^ n), ∑ qy : Fin n → Bool,
                ((vecU1SwapU n d v0 ((v0, FivePhase.live, anchor0 n), qx, qy) : ℝ) : ℂ) *
                  ψ3 ((v0, FivePhase.live, anchor0 n), qx, qy))
            else 0 := by
          intro qv; by_cases h1 : qv = v0
          · rw [h1, if_pos rfl, sum_fivePhase]
            have hz_ph : ∀ qph : FivePhase, qph ≠ FivePhase.dummy → qph ≠ FivePhase.live →
                ∑ qc : Fin (2 ^ n), ∑ qx : Fin (2 ^ n), ∑ qy : Fin n → Bool,
                  ((vecU1SwapU n d v0 ((v0, qph, qc), qx, qy) : ℝ) : ℂ) *
                    ψ3 ((v0, qph, qc), qx, qy) = 0 := by
              intro qph hne1 hne2; apply Finset.sum_eq_zero; intro qc _; apply Finset.sum_eq_zero; intro qx _
              apply Finset.sum_eq_zero; intro qy _; unfold vecU1SwapU; simp [hne1, hne2]
            rw [hz_ph .init (by decide) (by decide), hz_ph .push (by decide) (by decide)]
            simp only [zero_add, add_zero]
            have hcol : ∀ qph : FivePhase,
                (∑ qc : Fin (2 ^ n), ∑ qx : Fin (2 ^ n), ∑ qy : Fin n → Bool,
                  ((vecU1SwapU n d v0 ((v0, qph, qc), qx, qy) : ℝ) : ℂ) * ψ3 ((v0, qph, qc), qx, qy)) =
                ∑ qx : Fin (2 ^ n), ∑ qy : Fin n → Bool,
                  ((vecU1SwapU n d v0 ((v0, qph, anchor0 n), qx, qy) : ℝ) : ℂ) *
                    ψ3 ((v0, qph, anchor0 n), qx, qy) := by
              intro qph
              have hc : ∀ qc, (∑ qx : Fin (2 ^ n), ∑ qy : Fin n → Bool,
                  ((vecU1SwapU n d v0 ((v0, qph, qc), qx, qy) : ℝ) : ℂ) * ψ3 ((v0, qph, qc), qx, qy)) =
                  if qc = anchor0 n then ∑ qx : Fin (2 ^ n), ∑ qy : Fin n → Bool,
                    ((vecU1SwapU n d v0 ((v0, qph, anchor0 n), qx, qy) : ℝ) : ℂ) *
                      ψ3 ((v0, qph, anchor0 n), qx, qy) else 0 := by
                intro qc; by_cases h2 : qc = anchor0 n
                · subst h2; rw [if_pos rfl]
                · rw [if_neg h2]; apply Finset.sum_eq_zero; intro qx _; apply Finset.sum_eq_zero; intro qy _
                  unfold vecU1SwapU; simp [h2]
              rw [Finset.sum_congr rfl (fun cand _ => hc cand)]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [hcol .dummy, hcol .live]
          · rw [if_neg h1]; apply Finset.sum_eq_zero; intro qph _; apply Finset.sum_eq_zero; intro qc _
            apply Finset.sum_eq_zero; intro qx _; apply Finset.sum_eq_zero; intro qy _
            unfold vecU1SwapU; simp [h1]
        simp_rw [hf1]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have h_du : (∑ qx : Fin (2 ^ n), ∑ qy : Fin n → Bool,
            ((vecU1SwapU n d v0 ((v0, FivePhase.dummy, anchor0 n), qx, qy) : ℝ) : ℂ) *
              ψ3 ((v0, FivePhase.dummy, anchor0 n), qx, qy)) =
            (((3 / Real.sqrt 34) / Real.sqrt 2 : ℝ) : ℂ) := by
          have hx_t : ∀ qx : Fin (2 ^ n),
              (∑ qy : Fin n → Bool,
                ((vecU1SwapU n d v0 ((v0, FivePhase.dummy, anchor0 n), qx, qy) : ℝ) : ℂ) *
                  ψ3 ((v0, FivePhase.dummy, anchor0 n), qx, qy)) =
              if inPool d qx then (((3 / Real.sqrt 34) / ((d : ℝ) * Real.sqrt 2) : ℝ) : ℂ) else 0 := by
            intro qx; by_cases hqxp : inPool d qx
            · rw [if_pos hqxp]
              have hy_t : ∀ qy : Fin n → Bool,
                  ((vecU1SwapU n d v0 ((v0, FivePhase.dummy, anchor0 n), qx, qy) : ℝ) : ℂ) *
                    ψ3 ((v0, FivePhase.dummy, anchor0 n), qx, qy) =
                  if qy = zeroY n ∨ qy = v0 then
                    (((3 / Real.sqrt 34) / (2 * (d : ℝ) * Real.sqrt 2) : ℝ) : ℂ) else 0 := by
                intro qy; rw [hψ3_dl _ _ _ _ _ (Or.inl rfl)]
                by_cases hqy : qy = zeroY n ∨ qy = v0
                · rw [if_pos hqy]
                  have hve : vecU1SwapU n d v0 ((v0, FivePhase.dummy, anchor0 n), qx, qy) =
                      1 / (2 * Real.sqrt (d : ℝ)) := by unfold vecU1SwapU; simp [hv0_ne, hqxp, hqy]
                  rw [hve, if_pos ⟨rfl, rfl, hqxp⟩, if_pos rfl, if_pos hqy, ← Complex.ofReal_mul]; congr 1
                  calc (1 / (2 * Real.sqrt (d : ℝ))) * ((3 / Real.sqrt 34) / (Real.sqrt (d : ℝ) * Real.sqrt 2))
                      = (3 / Real.sqrt 34) / (2 * Real.sqrt (d : ℝ) ^ 2 * Real.sqrt 2) := by ring
                    _ = (3 / Real.sqrt 34) / (2 * (d : ℝ) * Real.sqrt 2) := by rw [hsd_sq]
                · rw [if_neg hqy]; unfold vecU1SwapU; simp [hqy]
              simp_rw [hy_t, sum_two_points_YC hv0_ne]; congr 1; ring
            · rw [if_neg hqxp]; apply Finset.sum_eq_zero; intro qy _; unfold vecU1SwapU; simp [hqxp]
          simp_rw [hx_t, ← Finset.sum_filter]
          change ∑ _qx ∈ poolSet n d, _ = _
          rw [Finset.sum_const, card_poolSet hdN, nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
          congr 1; field_simp [hd_ne, hs2_ne, hs34_ne]; ring
        have h_li : (∑ qx : Fin (2 ^ n), ∑ qy : Fin n → Bool,
            ((vecU1SwapU n d v0 ((v0, FivePhase.live, anchor0 n), qx, qy) : ℝ) : ℂ) *
              ψ3 ((v0, FivePhase.live, anchor0 n), qx, qy)) =
            (((-(5 / Real.sqrt 34) / (d : ℝ)) / Real.sqrt 2 : ℝ) : ℂ) := by
          have hx_t : ∀ qx : Fin (2 ^ n),
              (∑ qy : Fin n → Bool,
                ((vecU1SwapU n d v0 ((v0, FivePhase.live, anchor0 n), qx, qy) : ℝ) : ℂ) *
                  ψ3 ((v0, FivePhase.live, anchor0 n), qx, qy)) =
              if qx = xStar then (((-(5 / Real.sqrt 34) / (d : ℝ)) / Real.sqrt 2 : ℝ) : ℂ) else 0 := by
            intro qx; by_cases hqxs : qx = xStar
            · rw [hqxs, if_pos rfl]
              have hy_t : ∀ qy : Fin n → Bool,
                  ((vecU1SwapU n d v0 ((v0, FivePhase.live, anchor0 n), xStar, qy) : ℝ) : ℂ) *
                    ψ3 ((v0, FivePhase.live, anchor0 n), xStar, qy) =
                  if qy = zeroY n ∨ qy = v0 then
                    ((-(5 / Real.sqrt 34) / (2 * (d : ℝ) * Real.sqrt 2) : ℝ) : ℂ) else 0 := by
                intro qy; rw [hψ3_dl _ _ _ _ _ (Or.inr rfl)]
                by_cases hqy : qy = zeroY n ∨ qy = v0
                · have hve : vecU1SwapU n d v0 ((v0, FivePhase.live, anchor0 n), xStar, qy) =
                      1 / (2 * Real.sqrt (d : ℝ)) := by unfold vecU1SwapU; simp [hv0_ne, hxS, hqy]
                  simp only [hve, hxS, hqy, true_and, reduceCtorEq, ↓reduceIte, ← Complex.ofReal_mul]; congr 1
                  calc (1 / (2 * Real.sqrt (d : ℝ))) * (-(5 / Real.sqrt 34) / (Real.sqrt (d : ℝ) * Real.sqrt 2))
                      = -(5 / Real.sqrt 34) / (2 * Real.sqrt (d : ℝ) ^ 2 * Real.sqrt 2) := by ring
                    _ = -(5 / Real.sqrt 34) / (2 * (d : ℝ) * Real.sqrt 2) := by rw [hsd_sq]
                · rw [if_neg hqy]; unfold vecU1SwapU; simp [hqy]
              simp_rw [hy_t, sum_two_points_YC hv0_ne]; congr 1; ring
            · rw [if_neg hqxs]; apply Finset.sum_eq_zero; intro qy _
              by_cases hqxp : inPool d qx
              · rw [hψ3_dl _ _ _ _ _ (Or.inr rfl)]
                by_cases hqy : qy = zeroY n ∨ qy = v0
                · have ⟨hHx0, hHxv⟩ := hother qx hqxp hqxs
                  have hnyH : ¬ (qy = H qx ∨ qy = xorVec (H qx) v0) :=
                    fun h => two_cosets_disjoint hHx0 hHxv ⟨hqy, h⟩
                  simp [hqxp, hqxs, hnyH]
                · unfold vecU1SwapU; simp [hqy]
              · unfold vecU1SwapU; simp [hqxp]
          simp_rw [hx_t]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [h_du, h_li, ← Complex.ofReal_add]; congr 1; ring
      rw [hinner_swap]
      have hvec : vecU1SwapU n d v0 ((v0, FivePhase.live, anchor0 n), x, y) =
          1 / (2 * Real.sqrt (d : ℝ)) := by unfold vecU1SwapU; simp [hv0_ne, hxp, hy0]
      unfold liveBasisState; dsimp only
      simp only [v0] at hy0
      simp only [hvec, hxp, hy0, v0, true_and, reduceCtorEq, ↓reduceIte]
      by_cases hxs : x = xStar
      · simp only [hxs, ↓reduceIte, ha_eq, hb_eq, Real.sqrt_div (le_of_lt hd1_pos),
            ← Complex.ofReal_mul, ← Complex.ofReal_sub]; congr 1
        simp only [p0, q0]
        have hprod_b : (Real.sqrt ((d : ℝ) - 1) / Real.sqrt (d : ℝ)) *
            (Real.sqrt ((d : ℝ) - 1) / Real.sqrt (d : ℝ)) = ((d : ℝ) - 1) / (d : ℝ) := by
          rw [← sq, div_pow, hsd1_sq, hsd_sq]
        rw [mul_assoc (5 / Real.sqrt 34 * (1 / Real.sqrt (d : ℝ))), hprod_b]
        field_simp [hd_ne, hsd_ne, hs2_ne, hs34_ne]; ring
      · have ⟨hHx0, hHxv⟩ := hother x hxp hxs
        have hnyH : ¬ (y = H x ∨ y = xorVec (H x) v0) := fun h => two_cosets_disjoint hHx0 hHxv ⟨hy0, h⟩
        simp only [v0] at hnyH
        simp only [hxs, hnyH, ↓reduceIte, sub_zero, ha_eq, hb_eq, ← Complex.ofReal_mul]; congr 1
        simp only [p0, q0]
        have hterm_c : (5 / Real.sqrt 34 * (1 / Real.sqrt (d : ℝ)) * (Real.sqrt ((d : ℝ) - 1) / Real.sqrt (d : ℝ))) /
            (Real.sqrt (d : ℝ) * Real.sqrt ((d : ℝ) - 1)) =
            5 / (Real.sqrt 34 * (d : ℝ) * Real.sqrt (d : ℝ)) := by
          calc (5 / Real.sqrt 34 * (1 / Real.sqrt (d : ℝ)) * (Real.sqrt ((d : ℝ) - 1) / Real.sqrt (d : ℝ))) /
                (Real.sqrt (d : ℝ) * Real.sqrt ((d : ℝ) - 1))
              = (5 / (Real.sqrt 34 * Real.sqrt (d : ℝ) ^ 2 * Real.sqrt (d : ℝ))) *
                  (Real.sqrt ((d : ℝ) - 1) / Real.sqrt ((d : ℝ) - 1)) := by ring
            _ = 5 / (Real.sqrt 34 * (d : ℝ) * Real.sqrt (d : ℝ)) := by
                  rw [div_self hsd1_ne, mul_one, hsd_sq]
        rw [hterm_c]
        field_simp [hd_ne, hsd_ne, hs2_ne, hs34_ne]; ring
    · have hsum0 : ∑ q : FiveIdx n, ((vecU1SwapU n d vp q : ℝ) : ℂ) * ψ3 q = 0 := by
        apply Finset.sum_eq_zero; intro q _
        rcases q with ⟨⟨qv, qph, qc⟩, qx, qy⟩
        by_cases hq : qv = vp ∧ (qph = FivePhase.dummy ∨ qph = FivePhase.live)
        · rw [hq.1, hψ3_dl _ _ _ _ _ hq.2, if_neg (fun h => hvp h.1), mul_zero]
        · have hvec0 : vecU1SwapU n d vp ((qv, qph, qc), qx, qy) = 0 := by
            unfold vecU1SwapU; dsimp only; split_ifs with h
            · exfalso; exact hq ⟨h.1, h.2.2.1⟩
            · rfl
          rw [hvec0]; simp
      rw [hsum0, mul_zero, zero_sub, if_neg (fun h => hvp h.1), neg_zero]
      unfold liveBasisState; dsimp only; rw [if_neg (fun h => hvp h.1)]

/-- **Exact 3-Iteration Algebraic Amplification Polynomial (`34 - 193 δ + 320 δ² - 204 δ³ + 40 δ⁴`):**
    Clean 3-step algebraic tracking of `step3D` with ZERO nested blowup! -/
theorem step3D_three_iters_exact {d : Nat} (hd : 2 ≤ d) :
    let δ : ℝ := 1 / (d : ℝ)
    let a : ℝ := Real.sqrt δ
    let b : ℝ := Real.sqrt (1 - δ)
    let p0 : ℝ := 3 / Real.sqrt 34
    let q0 : ℝ := 5 / Real.sqrt 34
    let s1 := step3D d p0 (-q0 * b) (q0 * a * b)
    let s2 := step3D d s1.1 s1.2.1 s1.2.2
    let s3 := step3D d s2.1 s2.2.1 s2.2.2
    a * s3.1 + b * s3.2.2 =
      (a / Real.sqrt 34) * (34 - 193 * δ + 320 * δ ^ 2 - 204 * δ ^ 3 + 40 * δ ^ 4) := by
  intro δ a b p0 q0 s1 s2 s3
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hδ0 : 0 ≤ δ := by simp only [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    simp only [δ]; rw [div_le_one hd_pos]; exact_mod_cast (by omega : 1 ≤ d)
  have ha2 : a ^ 2 = δ := Real.sq_sqrt hδ0
  have hb2 : b ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hab2 : (a * b) ^ 2 = δ * (1 - δ) := by rw [mul_pow, ha2, hb2]
  set r : ℝ := 1 / Real.sqrt 34
  have hs1 : s1 = (r * (5 - 13 * δ + 5 * δ ^ 2),
                   r * b * (-3 + 5 * δ),
                   r * a * b * (13 - 5 * δ)) := by
    simp only [s1, step3D, p0, q0]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · linear_combination (5 * r) * hb2 - (5 * r) * hab2
    · linear_combination (5 * r * b) * ha2
    · ring
  have hs2 : s2 = (r * (3 - 26 * δ + 36 * δ ^ 2 - 10 * δ ^ 3),
                   r * b * (-5 + 26 * δ - 10 * δ ^ 2),
                   r * a * b * (21 - 36 * δ + 10 * δ ^ 2)) := by
    simp only [s2, hs1, step3D]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · linear_combination (-r * (-3 + 5 * δ)) * hb2 - (r * (13 - 5 * δ)) * hab2
    · linear_combination (r * (13 - 5 * δ) * b) * ha2
    · ring
  have hs3 : s3.1 = r * (5 - 55 * δ + 119 * δ ^ 2 - 92 * δ ^ 3 + 20 * δ ^ 4) ∧
      s3.2.2 = r * a * b * (29 - 109 * δ + 92 * δ ^ 2 - 20 * δ ^ 3) := by
    simp only [s3, hs2, step3D]
    constructor
    · linear_combination (-r * (-5 + 26 * δ - 10 * δ ^ 2)) * hb2 -
        (r * (21 - 36 * δ + 10 * δ ^ 2)) * hab2
    · ring
  rw [hs3.1, hs3.2]
  have htarget : (a / Real.sqrt 34) * (34 - 193 * δ + 320 * δ ^ 2 - 204 * δ ^ 3 + 40 * δ ^ 4) =
      a * r * (34 - 193 * δ + 320 * δ ^ 2 - 204 * δ ^ 3 + 40 * δ ^ 4) := by simp only [r]; ring
  rw [htarget]
  linear_combination (a * r * (29 - 109 * δ + 92 * δ ^ 2 - 20 * δ ^ 3)) * hb2

/-- Per-favorable-oracle collision success lower bound at `T = 5`. -/
theorem fixedH_five_query_collProb_ge {n d : Nat} (hd : 2 ≤ d) (hdN : d + 1 ≤ 2 ^ n)
    (hd193 : 193 ≤ 34 * d)
    {H : Fin (2 ^ n) → (Fin n → Bool)} {xStar : Fin (2 ^ n)}
    (hfav : IsFavOracleAt n d xStar H) :
    ((34 - 193 / (d : ℝ)) ^ 2 / (34 * (d : ℝ))) ≤
      ∑ a : FiveAnc n, ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
        if (fiveOut n a).1 ≠ (fiveOut n a).2 ∧ H (fiveOut n a).1 = H (fiveOut n a).2 then
          ‖execFixedH n d H 5 (a, x, y)‖ ^ 2
        else 0 := by
  have ⟨hxS, hv0_ne, hxStar_eq, _⟩ := hfav
  set v0 := H (anchor0 n)
  let δ : ℝ := 1 / (d : ℝ)
  let a0 : ℝ := Real.sqrt δ
  let b0 : ℝ := Real.sqrt (1 - δ)
  let p0 : ℝ := 3 / Real.sqrt 34
  let q0 : ℝ := 5 / Real.sqrt 34
  let s1 := step3D d p0 (-q0 * b0) (q0 * a0 * b0)
  let s2 := step3D d s1.1 s1.2.1 s1.2.2
  let s3 := step3D d s2.1 s2.2.1 s2.2.2
  have h2 := execFixedH_2_live_exact hd hdN hfav
  have h3 : ∀ p : FiveIdx n, p.1.2.1 = FivePhase.live →
      execFixedH n d H 3 p = liveBasisState n d H xStar s1.1 s1.2.1 s1.2.2 p :=
    live_grover_step_exact hd hdN hfav (execFixedH n d H 2) p0 (-q0 * b0) (q0 * a0 * b0) h2
  have h4 : ∀ p : FiveIdx n, p.1.2.1 = FivePhase.live →
      execFixedH n d H 4 p = liveBasisState n d H xStar s2.1 s2.2.1 s2.2.2 p :=
    live_grover_step_exact hd hdN hfav (execFixedH n d H 3) s1.1 s1.2.1 s1.2.2 h3
  have h5_pre : ∀ p : FiveIdx n, p.1.2.1 = FivePhase.live →
      ∑ q : FiveIdx n, matGrover n d p q *
        execFixedH n d H 4 (q.1, q.2.1, xorVec q.2.2 (H q.2.1)) =
      liveBasisState n d H xStar s3.1 s3.2.1 s3.2.2 p :=
    live_grover_step_exact hd hdN hfav (execFixedH n d H 4) s2.1 s2.2.1 s2.2.2 h4
  have h5_at : ∀ y : Fin n → Bool, y = zeroY n ∨ y = v0 →
      execFixedH n d H 5 ((v0, FivePhase.live, xStar), anchor0 n, y) =
        (((a0 * s3.1 + b0 * s3.2.2) / Real.sqrt 2 : ℝ) : ℂ) := by
    intro y hy
    simp only [execFixedH, fiveU, mul_mulVec_apply]
    unfold matOutSwap
    rw [permMat_mulVec _ (sigmaOutSwap_invol n)]
    change ∑ q : FiveIdx n, matGrover n d ((v0, FivePhase.live, anchor0 n), xStar, y) q *
      execFixedH n d H 4 (q.1, q.2.1, xorVec q.2.2 (H q.2.1)) = _
    rw [h5_pre _ rfl]
    unfold liveBasisState; dsimp only
    rw [if_pos ⟨rfl, rfl, rfl, hxS⟩, if_pos hy, if_pos rfl]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have ha_eq : a0 = 1 / Real.sqrt (d : ℝ) := by
      simp only [a0, δ]; rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hb_eq : b0 = Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) := by
      simp only [b0, δ]; congr 1; field_simp [ne_of_gt hd_pos]
    rw [ha_eq, hb_eq]; congr 1; ring
  have hvalid : (fiveOut n (v0, FivePhase.live, xStar)).1 ≠ (fiveOut n (v0, FivePhase.live, xStar)).2 ∧
      H (fiveOut n (v0, FivePhase.live, xStar)).1 = H (fiveOut n (v0, FivePhase.live, xStar)).2 := by
    unfold fiveOut; dsimp only
    refine ⟨fun h => ?_, hxStar_eq.symm⟩
    have hv := congrArg Fin.val h; simp only [anchor0] at hv; have := hxS.1; omega
  have h_le_a : ∑ y : Fin n → Bool,
        ‖execFixedH n d H 5 ((v0, FivePhase.live, xStar), anchor0 n, y)‖ ^ 2 ≤
      ∑ a : FiveAnc n, ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
        if (fiveOut n a).1 ≠ (fiveOut n a).2 ∧ H (fiveOut n a).1 = H (fiveOut n a).2 then
          ‖execFixedH n d H 5 (a, x, y)‖ ^ 2
        else 0 := by
    have hstep1 : (∑ y : Fin n → Bool,
          ‖execFixedH n d H 5 ((v0, FivePhase.live, xStar), anchor0 n, y)‖ ^ 2) =
        ∑ y : Fin n → Bool,
          if (fiveOut n (v0, FivePhase.live, xStar)).1 ≠ (fiveOut n (v0, FivePhase.live, xStar)).2 ∧
              H (fiveOut n (v0, FivePhase.live, xStar)).1 = H (fiveOut n (v0, FivePhase.live, xStar)).2 then
            ‖execFixedH n d H 5 ((v0, FivePhase.live, xStar), anchor0 n, y)‖ ^ 2
          else 0 := by
      apply Finset.sum_congr rfl; intro y _; rw [if_pos hvalid]
    rw [hstep1]
    have hstep2 : (∑ y : Fin n → Bool,
          if (fiveOut n (v0, FivePhase.live, xStar)).1 ≠ (fiveOut n (v0, FivePhase.live, xStar)).2 ∧
              H (fiveOut n (v0, FivePhase.live, xStar)).1 = H (fiveOut n (v0, FivePhase.live, xStar)).2 then
            ‖execFixedH n d H 5 ((v0, FivePhase.live, xStar), anchor0 n, y)‖ ^ 2
          else 0) ≤
        ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
          if (fiveOut n (v0, FivePhase.live, xStar)).1 ≠ (fiveOut n (v0, FivePhase.live, xStar)).2 ∧
              H (fiveOut n (v0, FivePhase.live, xStar)).1 = H (fiveOut n (v0, FivePhase.live, xStar)).2 then
            ‖execFixedH n d H 5 ((v0, FivePhase.live, xStar), x, y)‖ ^ 2
          else 0 :=
      Finset.single_le_sum
        (f := fun x : Fin (2 ^ n) => ∑ y : Fin n → Bool,
          if (fiveOut n (v0, FivePhase.live, xStar)).1 ≠ (fiveOut n (v0, FivePhase.live, xStar)).2 ∧
              H (fiveOut n (v0, FivePhase.live, xStar)).1 = H (fiveOut n (v0, FivePhase.live, xStar)).2 then
            ‖execFixedH n d H 5 ((v0, FivePhase.live, xStar), x, y)‖ ^ 2 else 0)
        (fun x _ => Finset.sum_nonneg (fun y _ => by rw [if_pos hvalid]; positivity))
        (Finset.mem_univ (anchor0 n))
    refine le_trans hstep2 ?_
    exact Finset.single_le_sum
      (f := fun a : FiveAnc n => ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
        if (fiveOut n a).1 ≠ (fiveOut n a).2 ∧ H (fiveOut n a).1 = H (fiveOut n a).2 then
          ‖execFixedH n d H 5 (a, x, y)‖ ^ 2 else 0)
      (fun a _ => Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => by split_ifs <;> positivity)))
      (Finset.mem_univ (v0, FivePhase.live, xStar))
  have h_two_y : (a0 * s3.1 + b0 * s3.2.2) ^ 2 ≤
      ∑ y : Fin n → Bool, ‖execFixedH n d H 5 ((v0, FivePhase.live, xStar), anchor0 n, y)‖ ^ 2 := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun y : Fin n → Bool => ‖execFixedH n d H 5 ((v0, FivePhase.live, xStar), anchor0 n, y)‖ ^ 2)
      (Finset.subset_univ ({zeroY n, v0} : Finset (Fin n → Bool))) (fun y _ _ => sq_nonneg _)
    rw [Finset.sum_pair (Ne.symm hv0_ne), h5_at (zeroY n) (Or.inl rfl), h5_at v0 (Or.inr rfl)] at hsub
    have hnorm : ‖((((a0 * s3.1 + b0 * s3.2.2) / Real.sqrt 2 : ℝ)) : ℂ)‖ ^ 2 =
        (a0 * s3.1 + b0 * s3.2.2) ^ 2 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, _root_.sq_abs, div_pow, Real.sq_sqrt (by norm_num)]
    rw [hnorm] at hsub; linarith
  have hamp := step3D_three_iters_exact hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hδ0 : 0 ≤ δ := by simp only [δ]; positivity
  have htail_nn : 0 ≤ 320 * δ ^ 2 - 204 * δ ^ 3 + 40 * δ ^ 4 := by
    have h1 : 320 * δ ^ 2 - 204 * δ ^ 3 + 40 * δ ^ 4 =
        δ ^ 2 * (40 * (δ - 51 / 20) ^ 2 + 599 / 10) := by ring
    rw [h1]; positivity
  have hlin_nn : 0 ≤ 34 - 193 * δ := by
    simp only [δ]
    have h1 : (193 : ℝ) ≤ 34 * (d : ℝ) := by exact_mod_cast hd193
    rw [sub_nonneg, mul_one_div, div_le_iff₀ hd_pos]; linarith
  have hsq_ge : ((34 - 193 / (d : ℝ)) ^ 2 / (34 * (d : ℝ))) ≤ (a0 * s3.1 + b0 * s3.2.2) ^ 2 := by
    rw [hamp, mul_pow, div_pow, Real.sq_sqrt hδ0, Real.sq_sqrt (by norm_num)]
    have hcomp : (34 - 193 * δ) ^ 2 ≤ (34 - 193 * δ + 320 * δ ^ 2 - 204 * δ ^ 3 + 40 * δ ^ 4) ^ 2 := by
      nlinarith [htail_nn, hlin_nn]
    have hmul : δ / 34 * (34 - 193 * δ) ^ 2 ≤
        δ / 34 * (34 - 193 * δ + 320 * δ ^ 2 - 204 * δ ^ 3 + 40 * δ ^ 4) ^ 2 :=
      mul_le_mul_of_nonneg_left hcomp (by positivity)
    have hlhs : (34 - 193 / (d : ℝ)) ^ 2 / (34 * (d : ℝ)) = δ / 34 * (34 - 193 * δ) ^ 2 := by
      simp only [δ]; ring
    linarith
  exact le_trans hsq_ge (le_trans h_two_y h_le_a)

/-! ### Part 4: Exact Combinatorial Count of Favorable Oracles & Master Unconditional Theorem -/

lemma card_favAt_fixed_v {n d : Nat} (hd : 2 ≤ d) (hdN : d + 1 ≤ 2 ^ n)
    (xStar : Fin (2 ^ n)) (hxS : inPool d xStar) (v : Fin n → Bool) (hv : v ≠ zeroY n) :
    (Finset.univ.filter (fun H : Fin (2 ^ n) → (Fin n → Bool) =>
      IsFavOracleAt n d xStar H ∧ H (anchor0 n) = v)).card =
      (2 ^ n - 2) ^ (d - 1) * (2 ^ n) ^ (2 ^ n - d - 1) := by
  let allowed : Fin (2 ^ n) → Finset (Fin n → Bool) := fun x =>
    if x = anchor0 n ∨ x = xStar then {v}
    else if inPool d x then (Finset.univ.erase (zeroY n)).erase v
    else Finset.univ
  have heq : Finset.univ.filter (fun H : Fin (2 ^ n) → (Fin n → Bool) =>
      IsFavOracleAt n d xStar H ∧ H (anchor0 n) = v) = Fintype.piFinset allowed := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, IsFavOracleAt]
    constructor
    · rintro ⟨⟨_, _, hxStar_eq, hother⟩, h0⟩ x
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
          have ⟨h1, h2⟩ := hother x hxp hne
          rw [h0] at h2; simp [h1, h2]
        · rw [if_neg hxp]; exact Finset.mem_univ _
    · intro hall
      have h0 : H (anchor0 n) = v := by have := hall (anchor0 n); unfold allowed at this; simpa using this
      have hxs : H xStar = v := by have := hall xStar; unfold allowed at this; simpa using this
      refine ⟨⟨hxS, by rwa [h0], by rw [hxs, h0], ?_⟩, h0⟩
      intro x hxp hne
      have hx0 : x ≠ anchor0 n := fun h => by subst h; unfold inPool anchor0 at hxp; dsimp only at hxp; omega
      have hmem := hall x; unfold allowed at hmem
      rw [if_neg (by tauto), if_pos hxp] at hmem
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hmem
      rw [h0]; exact ⟨hmem.2, hmem.1⟩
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
        hcardA, hcardB, Finset.card_univ, Fintype.card_fin] at htot
    omega
  rw [← hunion, Finset.prod_union hdisj_ABC, Finset.prod_union hdisj_AB]
  have hpA : ∏ x ∈ A, (allowed x).card = 1 := by
    apply Finset.prod_eq_one; intro x hx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    unfold allowed; rw [if_pos hx]; simp
  have hpB : ∏ x ∈ B, (allowed x).card = (2 ^ n - 2) ^ (d - 1) := by
    have hterm : ∀ x ∈ B, (allowed x).card = 2 ^ n - 2 := by
      intro x hx
      simp only [B, poolSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hx0 : x ≠ anchor0 n := fun h => by subst h; unfold inPool anchor0 at hx; dsimp only at hx; omega
      unfold allowed; rw [if_neg (by tauto), if_pos hx.2]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have hcardY : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
      rw [hcardY]; omega
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, hcardB]
  have hpC : ∏ x ∈ C, (allowed x).card = (2 ^ n) ^ (2 ^ n - d - 1) := by
    have hterm : ∀ x ∈ C, (allowed x).card = 2 ^ n := by
      intro x hx
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxs : x ≠ xStar := fun h => hx.2 (h ▸ hxS)
      unfold allowed; rw [if_neg (by tauto), if_neg hx.2]; simp
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, hcardC]
  rw [hpA, hpB, hpC, one_mul]

/-- Bernoulli inequality `(1 - ε)^k ≥ 1 - k * ε` for `ε ≤ 1`. -/
lemma bernoulli_pow_ge {ε : ℝ} (h1 : ε ≤ 1) (k : Nat) :
    1 - (k : ℝ) * ε ≤ (1 - ε) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1m : 0 ≤ 1 - ε := by linarith
    have hstep : (1 - (k : ℝ) * ε) * (1 - ε) ≤ (1 - ε) ^ k * (1 - ε) :=
      mul_le_mul_of_nonneg_right ih h1m
    nlinarith [sq_nonneg ε, (by positivity : (0 : ℝ) ≤ (k : ℝ) * ε ^ 2)]

/-- **Master Unconditional Literal Standard Bitstring XOR-QROM 5-Query Theorem:**
    For EVERY `n ≥ 2` and `d ≥ 2` with `d + 1 ≤ 2 ^ n` and `193 ≤ 34 * d`, our explicit
    H-independent 5-query unitary circuit `fiveU n d` on `X = Fin (2^n)` satisfies:
      `2^n · stdCollisionFindProb (fiveOut n) (execStdBitstringXorQROM n (fiveU n d) (applyAlgUnitary 1 (uniformInitState (fiveV0 n))) 5)`
      `  ≥ (1 - (2 * d - 1) / 2^n) * (34 - 193 / d)² / 34`. -/
theorem literal_five_query_collision_find_master_lb (n d : Nat)
    (hd : 2 ≤ d) (hdN : d + 1 ≤ 2 ^ n) (hd193 : 193 ≤ 34 * d) :
    (1 - ((2 * d - 1 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) *
        ((34 - 193 / (d : ℝ)) ^ 2 / 34) ≤
      ((2 ^ n : Nat) : ℝ) *
        stdCollisionFindProb (fiveOut n)
          (execStdBitstringXorQROM n (fiveU n d)
            (applyAlgUnitary (1 : Matrix (FiveIdx n) (FiveIdx n) ℂ) (uniformInitState (fiveV0 n))) 5) := by
  set M : ℝ := ((2 ^ n : Nat) : ℝ)
  have hM_pos : 0 < M := by dsimp only [M]; exact_mod_cast Nat.two_pow_pos n
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have h2n_ge3 : 3 ≤ 2 ^ n := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hcardH_pos : (0 : ℝ) < (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin (2 ^ n) → (Fin n → Bool))
  have hcardH_eq : (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ) = M ^ (2 ^ n) := by
    simp [M]
  have hprob_eq :
      stdCollisionFindProb (fiveOut n)
        (execStdBitstringXorQROM n (fiveU n d)
          (applyAlgUnitary (1 : Matrix (FiveIdx n) (FiveIdx n) ℂ) (uniformInitState (fiveV0 n))) 5) =
      (1 / (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ)) *
        ∑ H : Fin (2 ^ n) → (Fin n → Bool),
          ∑ a : FiveAnc n, ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
            if (fiveOut n a).1 ≠ (fiveOut n a).2 ∧ H (fiveOut n a).1 = H (fiveOut n a).2 then
              ‖execFixedH n d H 5 (a, x, y)‖ ^ 2
            else 0 := by
    unfold stdCollisionFindProb
    have hnorm_fac : ∀ a x y H,
        ‖execStdBitstringXorQROM n (fiveU n d)
          (applyAlgUnitary (1 : Matrix (FiveIdx n) (FiveIdx n) ℂ) (uniformInitState (fiveV0 n))) 5
          ⟨a, x, y, H⟩‖ ^ 2 =
        (1 / (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ)) * ‖execFixedH n d H 5 (a, x, y)‖ ^ 2 := by
      intro a x y H
      rw [execStdBitstringXorQROM_eq_fixedH, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          _root_.sq_abs, div_pow, one_pow, Real.sq_sqrt (le_of_lt hcardH_pos)]
    have hrew : ∀ a x y H,
        (if (fiveOut n a).1 ≠ (fiveOut n a).2 ∧ H (fiveOut n a).1 = H (fiveOut n a).2 then
          ‖execStdBitstringXorQROM n (fiveU n d)
            (applyAlgUnitary (1 : Matrix (FiveIdx n) (FiveIdx n) ℂ) (uniformInitState (fiveV0 n))) 5
            ⟨a, x, y, H⟩‖ ^ 2
        else 0) =
        (1 / (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ)) *
          (if (fiveOut n a).1 ≠ (fiveOut n a).2 ∧ H (fiveOut n a).1 = H (fiveOut n a).2 then
            ‖execFixedH n d H 5 (a, x, y)‖ ^ 2
          else 0) := by
      intro a x y H; split_ifs with h
      · exact hnorm_fac a x y H
      · simp
    simp_rw [hrew, ← Finset.mul_sum]; congr 1
    calc ∑ a, ∑ x, ∑ y, ∑ H,
          (if (fiveOut n a).1 ≠ (fiveOut n a).2 ∧ H (fiveOut n a).1 = H (fiveOut n a).2 then
            ‖execFixedH n d H 5 (a, x, y)‖ ^ 2 else 0)
        = ∑ a, ∑ x, ∑ H, ∑ y,
            (if (fiveOut n a).1 ≠ (fiveOut n a).2 ∧ H (fiveOut n a).1 = H (fiveOut n a).2 then
              ‖execFixedH n d H 5 (a, x, y)‖ ^ 2 else 0) := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
      _ = ∑ a, ∑ H, ∑ x, ∑ y,
            (if (fiveOut n a).1 ≠ (fiveOut n a).2 ∧ H (fiveOut n a).1 = H (fiveOut n a).2 then
              ‖execFixedH n d H 5 (a, x, y)‖ ^ 2 else 0) := by
          apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
      _ = ∑ H, ∑ a, ∑ x, ∑ y,
            (if (fiveOut n a).1 ≠ (fiveOut n a).2 ∧ H (fiveOut n a).1 = H (fiveOut n a).2 then
              ‖execFixedH n d H 5 (a, x, y)‖ ^ 2 else 0) := Finset.sum_comm
  rw [hprob_eq]
  let Fset : Finset (Fin (2 ^ n) → (Fin n → Bool)) :=
    (poolSet n d).biUnion (fun xStar =>
      (Finset.univ.erase (zeroY n)).biUnion (fun v =>
        Finset.univ.filter (fun H => IsFavOracleAt n d xStar H ∧ H (anchor0 n) = v)))
  have hsub :
      (∑ H ∈ Fset, ((34 - 193 / (d : ℝ)) ^ 2 / (34 * (d : ℝ)))) ≤
      ∑ H : Fin (2 ^ n) → (Fin n → Bool),
        ∑ a : FiveAnc n, ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
          if (fiveOut n a).1 ≠ (fiveOut n a).2 ∧ H (fiveOut n a).1 = H (fiveOut n a).2 then
            ‖execFixedH n d H 5 (a, x, y)‖ ^ 2
          else 0 := by
    have h1 : (∑ H ∈ Fset, ((34 - 193 / (d : ℝ)) ^ 2 / (34 * (d : ℝ)))) ≤
        ∑ H ∈ Fset,
          ∑ a : FiveAnc n, ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
            if (fiveOut n a).1 ≠ (fiveOut n a).2 ∧ H (fiveOut n a).1 = H (fiveOut n a).2 then
              ‖execFixedH n d H 5 (a, x, y)‖ ^ 2
            else 0 := by
      apply Finset.sum_le_sum; intro H hH
      simp only [Fset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hH
      rcases hH with ⟨xStar, _, v, _, hfav, _⟩
      exact fixedH_five_query_collProb_ge hd hdN hd193 hfav
    refine le_trans h1 ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Fset)
      (fun H _ _ => Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun x _ =>
        Finset.sum_nonneg (fun y _ => by split_ifs <;> positivity))))
  have hFcard : Fset.card = d * (2 ^ n - 1) * (2 ^ n - 2) ^ (d - 1) * (2 ^ n) ^ (2 ^ n - d - 1) := by
    have hdisj_x : Set.PairwiseDisjoint (poolSet n d : Set (Fin (2 ^ n)))
        (fun xStar => (Finset.univ.erase (zeroY n)).biUnion (fun v =>
          Finset.univ.filter (fun H => IsFavOracleAt n d xStar H ∧ H (anchor0 n) = v))) := by
      intro x₁ hx₁ x₂ hx₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro H h1 h2
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨v₁, _, ⟨_, _, hx1_eq, _⟩, _⟩
      rcases h2 with ⟨v₂, _, ⟨_, _, _, hoth2⟩, _⟩
      have hx1_pool : inPool d x₁ := by simpa [poolSet] using hx₁
      exact (hoth2 x₁ hx1_pool hne).2 hx1_eq
    rw [Finset.card_biUnion hdisj_x]
    have hinner_card : ∀ xStar ∈ poolSet n d,
        ((Finset.univ.erase (zeroY n)).biUnion (fun v =>
          Finset.univ.filter (fun H => IsFavOracleAt n d xStar H ∧ H (anchor0 n) = v))).card =
        (2 ^ n - 1) * (2 ^ n - 2) ^ (d - 1) * (2 ^ n) ^ (2 ^ n - d - 1) := by
      intro xStar hxStar
      have hdisj_v : Set.PairwiseDisjoint (Finset.univ.erase (zeroY n) : Set (Fin n → Bool))
          (fun v => Finset.univ.filter (fun H => IsFavOracleAt n d xStar H ∧ H (anchor0 n) = v)) := by
        intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro H h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
      rw [Finset.card_biUnion hdisj_v]
      have hxS : inPool d xStar := by simpa [poolSet] using hxStar
      have hterm : ∀ v ∈ Finset.univ.erase (zeroY n),
          (Finset.univ.filter (fun H => IsFavOracleAt n d xStar H ∧ H (anchor0 n) = v)).card =
          (2 ^ n - 2) ^ (d - 1) * (2 ^ n) ^ (2 ^ n - d - 1) := by
        intro v hv; exact card_favAt_fixed_v hd hdN xStar hxS v (Finset.ne_of_mem_erase hv)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ]
      have hcardY : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
      rw [hcardY, smul_eq_mul]; ring
    rw [Finset.sum_congr rfl hinner_card, Finset.sum_const, card_poolSet hdN, smul_eq_mul]; ring
  rw [Finset.sum_const, hFcard, nsmul_eq_mul] at hsub
  have hprob_lb :
      M * ((1 / M ^ (2 ^ n)) *
        (((d * (2 ^ n - 1) * (2 ^ n - 2) ^ (d - 1) * (2 ^ n) ^ (2 ^ n - d - 1) : Nat) : ℝ) *
          ((34 - 193 / (d : ℝ)) ^ 2 / (34 * (d : ℝ))))) ≤
      M * ((1 / (Fintype.card (Fin (2 ^ n) → (Fin n → Bool)) : ℝ)) *
        ∑ H : Fin (2 ^ n) → (Fin n → Bool),
          ∑ a : FiveAnc n, ∑ x : Fin (2 ^ n), ∑ y : Fin n → Bool,
            if (fiveOut n a).1 ≠ (fiveOut n a).2 ∧ H (fiveOut n a).1 = H (fiveOut n a).2 then
              ‖execFixedH n d H 5 (a, x, y)‖ ^ 2
            else 0) := by
    rw [hcardH_eq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (by positivity)) (le_of_lt hM_pos)
  refine le_trans ?_ hprob_lb
  have hpow_split : M ^ (2 ^ n) = M ^ (d + 1) * M ^ (2 ^ n - d - 1) := by
    rw [← pow_add]; congr 1; omega
  have hcast1 : ((2 ^ n - 1 : Nat) : ℝ) = M - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ n)]; simp [M]
  have hcast2 : ((2 ^ n - 2 : Nat) : ℝ) = M - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 ^ n)]; simp [M]
  have hcastM : (((2 ^ n : Nat) : ℝ)) = M := rfl
  have hfac_eq :
      M * ((1 / M ^ (2 ^ n)) *
        (((d * (2 ^ n - 1) * (2 ^ n - 2) ^ (d - 1) * (2 ^ n) ^ (2 ^ n - d - 1) : Nat) : ℝ) *
          ((34 - 193 / (d : ℝ)) ^ 2 / (34 * (d : ℝ))))) =
      ((1 - 1 / M) * (1 - 2 / M) ^ (d - 1)) * ((34 - 193 / (d : ℝ)) ^ 2 / 34) := by
    push_cast [hcast1, hcast2]
    rw [show ((2 : ℝ) ^ n) = M by simp [M]]
    rw [hpow_split]
    have hM_d1 : M ^ (d + 1) = M * M * M ^ (d - 1) := by
      have hexp : d + 1 = 1 + 1 + (d - 1) := by omega
      rw [hexp, pow_add, pow_add, pow_one]
    rw [hM_d1]
    have h1m : 1 - 1 / M = (M - 1) / M := by field_simp [hM_ne]
    have h2m : (1 - 2 / M) ^ (d - 1) = (M - 2) ^ (d - 1) / M ^ (d - 1) := by
      rw [show 1 - 2 / M = (M - 2) / M by field_simp [hM_ne], div_pow]
    rw [h1m, h2m]
    have hMp1 : M ^ (2 ^ n - d - 1) ≠ 0 := pow_ne_zero _ hM_ne
    have hMp2 : M ^ (d - 1) ≠ 0 := pow_ne_zero _ hM_ne
    field_simp [hM_ne, ne_of_gt hd_pos, hMp1, hMp2]; ring
  rw [hfac_eq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hε1 : 2 / M ≤ 1 := by
    rw [div_le_one hM_pos]; dsimp only [M]; exact_mod_cast (by omega : 2 ≤ 2 ^ n)
  have hbern := bernoulli_pow_ge hε1 (d - 1)
  have h1m_nn : 0 ≤ 1 - 1 / M := by
    rw [sub_nonneg, div_le_one hM_pos]; dsimp only [M]; exact_mod_cast (by omega : 1 ≤ 2 ^ n)
  have hprod : (1 - 1 / M) * (1 - ((d - 1 : Nat) : ℝ) * (2 / M)) ≤ (1 - 1 / M) * (1 - 2 / M) ^ (d - 1) :=
    mul_le_mul_of_nonneg_left hbern h1m_nn
  refine le_trans ?_ hprod
  have hcast_d1 : ((d - 1 : Nat) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
  have hcast_2d1 : ((2 * d - 1 : Nat) : ℝ) = 2 * (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * d)]; simp
  rw [hcast_d1, hcast_2d1]
  have hdiff : (1 - 1 / M) * (1 - ((d : ℝ) - 1) * (2 / M)) - (1 - (2 * (d : ℝ) - 1) / M) =
      2 * ((d : ℝ) - 1) / M ^ 2 := by
    field_simp [hM_ne]; ring
  have hdm1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hnn : 0 ≤ 2 * ((d : ℝ) - 1) / M ^ 2 := by positivity
  linarith [hdiff, hnn]

/-! ### Part 5: Headline Concrete & Asymptotic Corollaries (`> 33` at `n = 30`, Limit `34`) -/

/-- **HEADLINE CONCRETE THEOREM (Literal `execStdBitstringXorQROM` on `Fin (2^30)` Beats `33`):**
    There exists an explicit H-independent 5-query unitary circuit on the literal standard bitstring
    XOR-QROM `X = Fin (2^30), Y = {0,1}^30` achieving `2^30 · stdCollisionFindProb > 33`
    (in fact `≥ 33.624`), strictly separating 5-query collision finding `P_find` from the
    compressed-oracle scalar DRO ceiling `30.05406` via zero-readout uniform-candidate interference! -/
theorem unconditional_literal_T5_n30_beats_33 :
    (33 : ℝ) <
      ((2 ^ 30 : Nat) : ℝ) *
        stdCollisionFindProb (fiveOut 30)
          (execStdBitstringXorQROM 30 (fiveU 30 1024)
            (applyAlgUnitary (1 : Matrix (FiveIdx 30) (FiveIdx 30) ℂ) (uniformInitState (fiveV0 30))) 5) := by
  have hlb := literal_five_query_collision_find_master_lb 30 1024 (by omega) (by norm_num) (by omega)
  have hnum : (33 : ℝ) <
      (1 - ((2 * 1024 - 1 : Nat) : ℝ) / ((2 ^ 30 : Nat) : ℝ)) *
        ((34 - 193 / (1024 : ℝ)) ^ 2 / 34) := by
    norm_num
  exact lt_of_lt_of_le hnum hlb

/-- **HEADLINE ASYMPTOTIC THEOREM (`lim sup_{n → ∞} 2^n · P_find*(5) ≥ 34`):**
    For EVERY `ε > 0`, there exist `n` and `d` (`2 ≤ d`, `d + 1 ≤ 2^n`) such that our explicit
    5-query literal standard bitstring XOR-QROM circuit achieves `2^n · stdCollisionFindProb > 34 - ε`! -/
theorem unconditional_literal_T5_approaches_34 (ε : ℝ) (hε : 0 < ε) :
    ∃ (n d : Nat), 2 ≤ d ∧ d + 1 ≤ 2 ^ n ∧
      (34 - ε : ℝ) <
        ((2 ^ n : Nat) : ℝ) *
          stdCollisionFindProb (fiveOut n)
            (execStdBitstringXorQROM n (fiveU n d)
              (applyAlgUnitary (1 : Matrix (FiveIdx n) (FiveIdx n) ℂ) (uniformInitState (fiveV0 n))) 5) := by
  obtain ⟨d, hd_gt⟩ := exists_nat_gt (max (1000 : ℝ) (800 / ε))
  have hd_ge1000 : (1000 : ℝ) < (d : ℝ) := lt_of_le_of_lt (le_max_left _ _) hd_gt
  have hd_ge_eps : 800 / ε < (d : ℝ) := lt_of_le_of_lt (le_max_right _ _) hd_gt
  have hd_nat : 1000 < d := by exact_mod_cast hd_ge1000
  have hd2 : 2 ≤ d := by omega
  have hd193 : 193 ≤ 34 * d := by omega
  obtain ⟨M0, hM0_gt⟩ := exists_nat_gt (max ((2 * d : ℝ)) (200 * (d : ℝ) / ε))
  let n : Nat := M0 + 1
  have h2n_gt : (M0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by
    have hnat : M0 < 2 ^ n := by
      have := Nat.lt_two_pow_self (n := M0)
      have hmono : 2 ^ M0 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact_mod_cast hnat
  have h2n_ge2d : (2 * d : ℝ) < ((2 ^ n : Nat) : ℝ) :=
    lt_trans (lt_of_le_of_lt (le_max_left _ _) hM0_gt) h2n_gt
  have h2n_ge_eps : 200 * (d : ℝ) / ε < ((2 ^ n : Nat) : ℝ) :=
    lt_trans (lt_of_le_of_lt (le_max_right _ _) hM0_gt) h2n_gt
  have hdN : d + 1 ≤ 2 ^ n := by
    have hnat : 2 * d < 2 ^ n := by exact_mod_cast h2n_ge2d
    omega
  refine ⟨n, d, hd2, hdN, ?_⟩
  have hlb := literal_five_query_collision_find_master_lb n d hd2 hdN hd193
  refine lt_of_lt_of_le ?_ hlb
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by exact_mod_cast Nat.two_pow_pos n
  have hpart1 : 34 - ε / 2 < (34 - 193 / (d : ℝ)) ^ 2 / 34 := by
    have h386 : 386 / (d : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hd_pos]; have := (div_lt_iff₀ hε).mp hd_ge_eps; linarith
    have hsq : (34 - 193 / (d : ℝ)) ^ 2 / 34 = 34 - 386 / (d : ℝ) + (193 / (d : ℝ)) ^ 2 / 34 := by ring
    rw [hsq]
    have hnn : 0 ≤ (193 / (d : ℝ)) ^ 2 / 34 := by positivity
    linarith
  have hpart2 : 1 - ε / 100 < 1 - ((2 * d - 1 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) := by
    have hcast : ((2 * d - 1 : Nat) : ℝ) ≤ 2 * (d : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * d)]; simp
    have hfrac : ((2 * d - 1 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) ≤ 2 * (d : ℝ) / ((2 ^ n : Nat) : ℝ) :=
      div_le_div_of_nonneg_right hcast (le_of_lt h2n_pos)
    have hsmall : 2 * (d : ℝ) / ((2 ^ n : Nat) : ℝ) < ε / 100 := by
      rw [div_lt_iff₀ h2n_pos]; have := (div_lt_iff₀ hε).mp h2n_ge_eps; linarith
    linarith
  by_cases hε_big : 34 ≤ ε
  · have hpos1_st : 0 < 1 - ((2 * d - 1 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ) := by
      rw [sub_pos, div_lt_one h2n_pos]
      have : ((2 * d - 1 : Nat) : ℝ) ≤ 2 * (d : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * d)]; simp
      linarith
    have hpos2_st : 0 < (34 - 193 / (d : ℝ)) ^ 2 / 34 := by
      have hgt : (0 : ℝ) < 34 - 193 / (d : ℝ) := by rw [sub_pos, div_lt_iff₀ hd_pos]; linarith
      positivity
    have := mul_pos hpos1_st hpos2_st
    linarith
  · push_neg at hε_big
    have h1_nn : 0 ≤ 1 - ε / 100 := by linarith
    have h2_nn : 0 ≤ 34 - ε / 2 := by linarith
    have hprod_lt : (1 - ε / 100) * (34 - ε / 2) <
        (1 - ((2 * d - 1 : Nat) : ℝ) / ((2 ^ n : Nat) : ℝ)) * ((34 - 193 / (d : ℝ)) ^ 2 / 34) :=
      mul_lt_mul'' hpart2 hpart1 h1_nn h2_nn
    have halg : 34 - ε < (1 - ε / 100) * (34 - ε / 2) := by nlinarith [hε]
    linarith

end QROMExactConstants.LiteralFiveQuery34Witness
