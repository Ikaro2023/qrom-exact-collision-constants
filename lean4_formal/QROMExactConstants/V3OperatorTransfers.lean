/-
V3OperatorTransfers.lean
Round 14 Module 3a — Per-Oracle-Slice Complex Euclidean Calculus, Pointwise Symmetric-Subspace
Embedding (`v3Embed`, `v3EmbedV`), and Exact 1-Step Operator Transfer Bounds for:
  1. `xorSlice H` (literal standard bitstring XOR query on slice `H`): `≤ 3 √(12 T M δ)`
  2. `v3BufUnitary` (`|+^n⟩` collision-buffer reflection): EXACT (`= 0` error)
  3. `v3DiffUnitary` (Grover fresh-input diffusion): EXACT (`= 0` error)
  4. `v3RotUnitary` (brickwork dynamic-table insertion): `≤ 2 √(12 T M δ)` via `v3EmbedV`
  5. `v3ReadoutUnitary` (final collision readout involution): exact lower bound `≥ v3FiniteMCollProb`.

Proved exclusively in pure standard axioms (`[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `Lean.ofReduceBool`, zero `native_decide`).
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import QROMExactConstants.V3BalancedEmbedding

namespace QROMExactConstants.V3OperatorTransfers

open Matrix BigOperators Real
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.StandardOracleCollisionFinding
  QROMExactConstants.CoherentDynamicTableBHT
  QROMExactConstants.V3CircuitUnitary
  QROMExactConstants.V3BalancedEmbedding

/-! ### Part 1: Complex Euclidean Calculus & Per-`H` Slice Representation -/

section EuclideanSlice

variable {ι : Type*} [Fintype ι]

noncomputable def vecNormSq (v : ι → ℂ) : ℝ :=
  ∑ p : ι, ‖v p‖ ^ 2

noncomputable def vecNorm (v : ι → ℂ) : ℝ :=
  Real.sqrt (vecNormSq v)

noncomputable def vecDist (u v : ι → ℂ) : ℝ :=
  vecNorm (fun p => u p - v p)

noncomputable def matMulVec (U : Matrix ι ι ℂ) (v : ι → ℂ) : ι → ℂ :=
  fun p => ∑ q : ι, U p q * v q

lemma vecNormSq_nonneg (v : ι → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma vecNorm_nonneg (v : ι → ℂ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

lemma vecNorm_sq (v : ι → ℂ) : vecNorm v ^ 2 = vecNormSq v :=
  Real.sq_sqrt (vecNormSq_nonneg v)

lemma vecDist_self (u : ι → ℂ) : vecDist u u = 0 := by
  unfold vecDist vecNorm vecNormSq; simp

lemma vecDist_symm (u v : ι → ℂ) : vecDist u v = vecDist v u := by
  unfold vecDist vecNorm vecNormSq
  congr 1; apply Finset.sum_congr rfl; intro p _
  rw [norm_sub_rev]

lemma vecNorm_add_le (u v : ι → ℂ) :
    vecNorm (fun p => u p + v p) ≤ vecNorm u + vecNorm v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun p => ‖u p‖) (fun p => ‖v p‖)
  have hcross : ∑ p : ι, ‖u p‖ * ‖v p‖ ≤ vecNorm u * vecNorm v := by
    have hnn : 0 ≤ ∑ p : ι, ‖u p‖ * ‖v p‖ := Finset.sum_nonneg (fun _ _ => by positivity)
    have hsq : (∑ p : ι, ‖u p‖ * ‖v p‖) ^ 2 ≤ (vecNorm u * vecNorm v) ^ 2 := by
      rw [mul_pow, vecNorm_sq, vecNorm_sq]; exact hcs
    calc ∑ p : ι, ‖u p‖ * ‖v p‖
        = Real.sqrt ((∑ p : ι, ‖u p‖ * ‖v p‖) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt ((vecNorm u * vecNorm v) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = vecNorm u * vecNorm v := Real.sqrt_sq (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))
  have hpt : ∀ p : ι, ‖u p + v p‖ ^ 2 ≤ ‖u p‖ ^ 2 + 2 * (‖u p‖ * ‖v p‖) + ‖v p‖ ^ 2 := fun p => by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u p) (v p)) 2
    linarith
  have hsum : vecNormSq (fun p => u p + v p) ≤ (vecNorm u + vecNorm v) ^ 2 := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun p _ => hpt p)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have h2 : (vecNorm u + vecNorm v) ^ 2 = vecNormSq u + 2 * (vecNorm u * vecNorm v) + vecNormSq v := by
      have hu := vecNorm_sq u; have hv := vecNorm_sq v; nlinarith only [hu, hv]
    unfold vecNormSq at h2 ⊢
    linarith only [h1, h2, hcross]
  calc vecNorm (fun p => u p + v p)
      ≤ Real.sqrt ((vecNorm u + vecNorm v) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = vecNorm u + vecNorm v := Real.sqrt_sq (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))

lemma vecDist_triangle (u v w : ι → ℂ) :
    vecDist u w ≤ vecDist u v + vecDist v w := by
  have heq : (fun p => u p - w p) = (fun p => (u p - v p) + (v p - w p)) := by
    funext p; ring
  unfold vecDist; rw [heq]; exact vecNorm_add_le _ _

lemma vecNormSq_matMulVec_unitary [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (v : ι → ℂ) :
    vecNormSq (matMulVec U v) = vecNormSq v :=
  unitary_mulVec_norm_sq U hU v

lemma matMulVec_sub (U : Matrix ι ι ℂ) (u v : ι → ℂ) :
    (fun p => matMulVec U u p - matMulVec U v p) = matMulVec U (fun p => u p - v p) := by
  funext p; unfold matMulVec; rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro q _; ring

lemma vecDist_matMulVec_unitary [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (u v : ι → ℂ) :
    vecDist (matMulVec U u) (matMulVec U v) = vecDist u v := by
  unfold vecDist vecNorm
  rw [matMulVec_sub, vecNormSq_matMulVec_unitary U hU]

lemma matMulVec_mul (U V : Matrix ι ι ℂ) (v : ι → ℂ) :
    matMulVec (U * V) v = matMulVec U (matMulVec V v) := by
  funext p; unfold matMulVec; simp only [Matrix.mul_apply]
  have h1 : ∀ r : ι, U p r * ∑ q : ι, V r q * v q = ∑ q : ι, (U p r * V r q) * v q := by
    intro r; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
  simp_rw [h1]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro q _; rw [Finset.sum_mul]

end EuclideanSlice

/-! ### Per-`H` XOR-Slice, `realSlice`, and Exact `stdCollisionFindProb` Representation -/

section PerOracleSlice

variable {T N n : Nat}

/-- Single-oracle slice action of `stdBitstringXorOracle n` on `V3Idx T N n → ℂ`. -/
def xorSlice (H : Fin N → (Fin n → Bool)) (v : V3Idx T N n → ℂ) : V3Idx T N n → ℂ :=
  fun ⟨a, x, y⟩ => v (a, x, fun k => xor (y k) (H x k))

lemma vecNormSq_xorSlice (H : Fin N → (Fin n → Bool)) (v : V3Idx T N n → ℂ) :
    vecNormSq (xorSlice H v) = vecNormSq v := by
  unfold vecNormSq xorSlice
  rw [Fintype.sum_prod_type]; conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  rw [Fintype.sum_prod_type]; conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x _
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun y k => xor (y k) (H x k)
      invFun := fun y k => xor (y k) (H x k)
      left_inv := fun y => by funext k; dsimp only; cases y k <;> cases H x k <;> rfl
      right_inv := fun y => by funext k; dsimp only; cases y k <;> cases H x k <;> rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma vecDist_xorSlice (H : Fin N → (Fin n → Bool)) (u v : V3Idx T N n → ℂ) :
    vecDist (xorSlice H u) (xorSlice H v) = vecDist u v := by
  unfold vecDist vecNorm
  have hsub : (fun p => xorSlice H u p - xorSlice H v p) = xorSlice H (fun p => u p - v p) := by
    funext ⟨a, x, y⟩; rfl
  rw [hsub, vecNormSq_xorSlice]

/-- Exact uniform-oracle amplitude normalization factor `(2^n)^{-N/2}`. -/
noncomputable def scaleFactor (N n : Nat) : ℝ :=
  ∏ _k : Fin N, (1 / Real.sqrt (Fintype.card (Fin n → Bool)) : ℝ)

lemma scaleFactor_sq (N n : Nat) :
    scaleFactor N n ^ 2 = 1 / (((2 ^ n : Nat) ^ N : Nat) : ℝ) := by
  unfold scaleFactor
  rw [← Finset.prod_pow]
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = ((2 ^ n : Nat) : ℝ) := by simp
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
  have hpt : ∀ _k : Fin N, ((1 / Real.sqrt (Fintype.card (Fin n → Bool)) : ℝ) ^ 2) =
      1 / ((2 ^ n : Nat) : ℝ) := fun _ => by
    rw [hcard, div_pow, one_pow, Real.sq_sqrt (le_of_lt h2n_pos)]
  rw [Finset.prod_congr rfl (fun k _ => hpt k), Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      div_pow, one_pow, Nat.cast_pow]; push_cast; rfl

/-- Exact per-`H` state evolution of the concrete V3 circuit inside `execStdBitstringXorQROM`. -/
noncomputable def realSlice (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat) (θ : Nat → Nat → ℝ)
    (H : Fin N → (Fin n → Bool)) : Nat → (V3Idx T N n → ℂ)
  | 0 => v3InitVec T hN n
  | k + 1 => matMulVec (v3AlgUnitary T hN n θ k) (xorSlice H (realSlice T hN n θ H k))

/-- Exact slice factorization of literal `execStdBitstringXorQROM`! -/
theorem execStd_eq_scaled_realSlice (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat)
    (θ : Nat → Nat → ℝ) (k : Nat) (a : V3Anc T N n) (x : Fin N) (y : Fin n → Bool)
    (H : Fin N → (Fin n → Bool)) :
    execStdBitstringXorQROM n (v3AlgUnitary T hN n θ)
        (applyAlgUnitary 1 (uniformInitState (v3InitVec T hN n))) k ⟨a, x, y, H⟩ =
      realSlice T hN n θ H k (a, x, y) * Complex.ofReal (scaleFactor N n) := by
  induction k generalizing a x y with
  | zero =>
    change applyAlgUnitary 1 (uniformInitState (v3InitVec T hN n)) ⟨a, x, y, H⟩ = _
    unfold applyAlgUnitary uniformInitState realSlice scaleFactor
    simp only [one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | succ k ih =>
    simp only [execStdBitstringXorQROM, realSlice, applyAlgUnitary, matMulVec, stdBitstringXorOracle, xorSlice]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro p _
    rw [ih p.1 p.2.1 (fun j => xor (p.2.2 j) (H p.2.1 j))]
    ring

/-- Per-`H` collision-finding probability of a slice vector `v : V3Idx T N n → ℂ`. -/
noncomputable def sliceCollProb {T N n : Nat} (hN : 1 ≤ N) (H : Fin N → (Fin n → Bool))
    (v : V3Idx T N n → ℂ) : ℝ :=
  ∑ p : V3Idx T N n,
    if (v3Out hN p.1).1 ≠ (v3Out hN p.1).2 ∧ H (v3Out hN p.1).1 = H (v3Out hN p.1).2 then
      ‖v p‖ ^ 2
    else 0

lemma sliceCollProb_nonneg {T N n : Nat} (hN : 1 ≤ N) (H : Fin N → (Fin n → Bool))
    (v : V3Idx T N n → ℂ) : 0 ≤ sliceCollProb hN H v :=
  Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)

/-- Exact uniform-average identity relating `stdCollisionFindProb` and `sliceCollProb`! -/
theorem stdCollisionFindProb_eq_avg_realSlice (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat)
    (θ : Nat → Nat → ℝ) (k : Nat) :
    stdCollisionFindProb (v3Out hN)
        (execStdBitstringXorQROM n (v3AlgUnitary T hN n θ)
          (applyAlgUnitary 1 (uniformInitState (v3InitVec T hN n))) k) =
      (1 / (((2 ^ n : Nat) ^ N : Nat) : ℝ)) *
        ∑ H : Fin N → (Fin n → Bool), sliceCollProb hN H (realSlice T hN n θ H k) := by
  unfold stdCollisionFindProb
  have hswap : ∀ (f : V3Anc T N n → Fin N → (Fin n → Bool) → (Fin N → (Fin n → Bool)) → ℝ),
      (∑ a, ∑ x, ∑ y, ∑ H, f a x y H) = ∑ H, ∑ p : V3Idx T N n, f p.1 p.2.1 p.2.2 H := by
    intro f
    have h1 : (∑ a : V3Anc T N n, ∑ x : Fin N, ∑ y : Fin n → Bool, ∑ H : Fin N → (Fin n → Bool), f a x y H) =
        ∑ a : V3Anc T N n, ∑ x : Fin N, ∑ H : Fin N → (Fin n → Bool), ∑ y : Fin n → Bool, f a x y H := by
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
    have h2 : (∑ a : V3Anc T N n, ∑ x : Fin N, ∑ H : Fin N → (Fin n → Bool), ∑ y : Fin n → Bool, f a x y H) =
        ∑ a : V3Anc T N n, ∑ H : Fin N → (Fin n → Bool), ∑ x : Fin N, ∑ y : Fin n → Bool, f a x y H := by
      apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    rw [h1, h2, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro H _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    rw [Fintype.sum_prod_type]
  rw [hswap, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro H _
  unfold sliceCollProb
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [execStd_eq_scaled_realSlice]
  split_ifs
  · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, scaleFactor_sq, mul_comm]
  · ring

/-- Per-`H` reverse-triangle lower bound on `√(sliceCollProb)` from `vecDist`! -/
lemma sliceCollProb_sqrt_sub_dist_le {T N n : Nat} (hN : 1 ≤ N) (H : Fin N → (Fin n → Bool))
    (u v : V3Idx T N n → ℂ) :
    Real.sqrt (sliceCollProb hN H v) - vecDist u v ≤ Real.sqrt (sliceCollProb hN H u) := by
  let mask : V3Idx T N n → ℂ → ℂ := fun p z =>
    if (v3Out hN p.1).1 ≠ (v3Out hN p.1).2 ∧ H (v3Out hN p.1).1 = H (v3Out hN p.1).2 then z else 0
  have hmv : sliceCollProb hN H v = vecNormSq (fun p => mask p (v p)) := by
    unfold sliceCollProb vecNormSq; apply Finset.sum_congr rfl; intro p _
    dsimp only [mask]; split_ifs <;> simp
  have hmu : sliceCollProb hN H u = vecNormSq (fun p => mask p (u p)) := by
    unfold sliceCollProb vecNormSq; apply Finset.sum_congr rfl; intro p _
    dsimp only [mask]; split_ifs <;> simp
  have hadd : (fun p => mask p (v p)) = (fun p => mask p (u p) + mask p (v p - u p)) := by
    funext p; dsimp only [mask]; split_ifs <;> ring
  have htri : vecNorm (fun p => mask p (v p)) ≤
      vecNorm (fun p => mask p (u p)) + vecNorm (fun p => mask p (v p - u p)) := by
    rw [hadd]; exact vecNorm_add_le _ _
  have hmask_le : vecNorm (fun p => mask p (v p - u p)) ≤ vecDist v u := by
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum; intro p _
    dsimp only [mask]; split_ifs
    · exact le_refl _
    · simp [sq_nonneg]
  rw [hmv, hmu]
  change vecNorm (fun p => mask p (v p)) - vecDist u v ≤ vecNorm (fun p => mask p (u p))
  rw [vecDist_symm u v]
  linarith only [htri, hmask_le]

end PerOracleSlice

/-! ### Part 2: Pointwise Symmetric-Subspace Basis, `v3Embed`, `v3EmbedV`, and `evVec`–`eVVec` Bound -/

section SymmetricEmbedding

variable {T N n : Nat}

/-- Pointwise symmetric unqueried basis vector `|e_u(r)⟩` (`r < T`). -/
noncomputable def euVecR (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat)
    (H : Fin N → (Fin n → Bool)) (r : Nat) (p : V3Idx T N n) : ℝ :=
  if p.1.mode = V3Mode.active ∧ p.1.tab ∈ TR T hN n H r ∧
     ¬ memTabX p.1.tab p.2.1 ∧ p.2.2 = zeroY n then
    1 / Real.sqrt (((TR T hN n H r).card : ℝ) * ((N - r : Nat) : ℝ))
  else 0

/-- Pointwise symmetric queried non-colliding basis vector `|e_v(r)⟩` (`r < T`). -/
noncomputable def evVecR (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat)
    (H : Fin N → (Fin n → Bool)) (r : Nat) (p : V3Idx T N n) : ℝ :=
  if p.1.mode = V3Mode.active ∧ p.1.tab ∈ TR T hN n H r ∧
     p.2.1 ∈ ncSet H p.1.tab ∧ p.2.2 = H p.2.1 then
    1 / Real.sqrt (((TR T hN n H r).card : ℝ) * ((ncSet H p.1.tab).card : ℝ))
  else 0

/-- Pointwise symmetric active colliding basis vector `|e_{c1}(r)⟩` (`1 ≤ r < T`). -/
noncomputable def ec1VecR (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat)
    (H : Fin N → (Fin n → Bool)) (r : Nat) (p : V3Idx T N n) : ℝ :=
  if p.1.mode = V3Mode.active ∧ p.1.tab ∈ TR T hN n H r ∧
     p.2.1 ∈ collSet H p.1.tab ∧ p.2.2 = H p.2.1 then
    1 / Real.sqrt (((TR T hN n H r).card : ℝ) * ((collSet H p.1.tab).card : ℝ))
  else 0

/-- Pointwise symmetric orthogonal unqueried basis vector `|e_{c0}(r)⟩` (`1 ≤ r < T`). -/
noncomputable def ec0VecR (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat)
    (H : Fin N → (Fin n → Bool)) (r : Nat) (p : V3Idx T N n) : ℝ :=
  if p.1.mode = V3Mode.active ∧ p.1.tab ∈ TR T hN n H r ∧ p.2.2 = zeroY n then
    if p.2.1 ∈ ncSet H p.1.tab then
      Real.sqrt (pTab H p.1.tab) / Real.sqrt (((TR T hN n H r).card : ℝ) * ((ncSet H p.1.tab).card : ℝ))
    else if p.2.1 ∈ collSet H p.1.tab then
      -Real.sqrt (1 - pTab H p.1.tab) / Real.sqrt (((TR T hN n H r).card : ℝ) * ((collSet H p.1.tab).card : ℝ))
    else 0
  else 0

/-- Pointwise symmetric idle `|+^n⟩` collision-buffer basis vector `|e_{ic}(r)⟩` (`1 ≤ r < T`). -/
noncomputable def eicVecR (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat)
    (H : Fin N → (Fin n → Bool)) (r : Nat) (p : V3Idx T N n) : ℝ :=
  match p.1.mode with
  | V3Mode.idle x_star y_star =>
    if p.1.tab ∈ TR T hN n H r ∧ x_star ∈ collSet H p.1.tab ∧
       y_star = H x_star ∧ p.2.1 = zeroX hN then
      1 / Real.sqrt (((TR T hN n H r).card : ℝ) * ((collSet H p.1.tab).card : ℝ) * ((2 ^ n : Nat) : ℝ))
    else 0
  | _ => 0

/-- Pointwise uniform-over-extensions vector `|e_V(r)⟩` (`r < T`), exact pre-image of `v3RotUnitary`! -/
noncomputable def eVVecR (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat)
    (H : Fin N → (Fin n → Bool)) (r : Nat) (p : V3Idx T N n) : ℝ :=
  if p.1.mode = V3Mode.active ∧ p.1.tab ∈ TR T hN n H r ∧
     p.2.1 ∈ ncSet H p.1.tab ∧ p.2.2 = H p.2.1 then
    1 / Real.sqrt ((TR T hN n H (r + 1)).card : ℝ)
  else 0

/-- Real-valued symmetric-subspace embedding of a `V3State` (`r < T`). -/
noncomputable def v3EmbedR (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat)
    (H : Fin N → (Fin n → Bool)) (st : V3State) (p : V3Idx T N n) : ℝ :=
  let r := p.1.tab.r.val
  if r < T then
    st.u r * euVecR T hN n H r p + st.v r * evVecR T hN n H r p +
    st.c1 r * ec1VecR T hN n H r p + st.c0 r * ec0VecR T hN n H r p +
    st.ic r * eicVecR T hN n H r p
  else 0

/-- Complex-valued symmetric-subspace embedding `v3Embed H st : V3Idx T N n → ℂ`. -/
noncomputable def v3Embed (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat)
    (H : Fin N → (Fin n → Bool)) (st : V3State) : V3Idx T N n → ℂ :=
  fun p => Complex.ofReal (v3EmbedR T hN n H st p)

/-- Modified embedding `v3EmbedVR` replacing `evVecR r` with `eVVecR r` on active rotation levels
    `r < t_alg ∧ (r + 1) % 2 = t_alg % 2`, on which `v3RotUnitary` acts with ZERO error! -/
noncomputable def v3EmbedVR (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat)
    (H : Fin N → (Fin n → Bool)) (t_alg : Nat) (st : V3State) (p : V3Idx T N n) : ℝ :=
  let r := p.1.tab.r.val
  if r < T then
    st.u r * euVecR T hN n H r p +
    st.v r * (if r < t_alg ∧ (r + 1) % 2 = t_alg % 2 then eVVecR T hN n H r p else evVecR T hN n H r p) +
    st.c1 r * ec1VecR T hN n H r p + st.c0 r * ec0VecR T hN n H r p +
    st.ic r * eicVecR T hN n H r p
  else 0

noncomputable def v3EmbedV (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat)
    (H : Fin N → (Fin n → Bool)) (t_alg : Nat) (st : V3State) : V3Idx T N n → ℂ :=
  fun p => Complex.ofReal (v3EmbedVR T hN n H t_alg st p)

/-- Exact singleton characterization of `TR H 0 = {emptyTab}`! -/
lemma TR_zero_eq_singleton (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat)
    (H : Fin N → (Fin n → Bool)) :
    TR T hN n H 0 = {emptyTab T hN n} := by
  ext τ
  simp only [TR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hv, hr0, _⟩
    cases τ with
    | mk r xs ys =>
      simp only at hr0
      have hr_eq : r = ⟨0, Nat.zero_lt_succ T⟩ := Fin.ext hr0
      have hxs_eq : xs = fun _ => zeroX hN := by
        funext i; exact (hv.1 i (by change r.val ≤ i.val; omega)).1
      have hys_eq : ys = fun _ => zeroY n := by
        funext i; exact (hv.1 i (by change r.val ≤ i.val; omega)).2
      simp [emptyTab, hr_eq, hxs_eq, hys_eq]
  · intro heq; subst heq
    refine ⟨validTab_emptyTab T hN n, rfl, fun i hi => ?_⟩
    simp [emptyTab] at hi

/-- Exact initial-state match at `t = 0`: `v3InitVec = v3Embed H v3Init` identically! -/
theorem v3InitVec_eq_v3Embed {T N n : Nat} (hT : 1 ≤ T) (hN : 1 ≤ N)
    (H : Fin N → (Fin n → Bool)) :
    v3InitVec T hN n = v3Embed T hN n H v3Init := by
  funext ⟨a, x, y⟩
  unfold v3InitVec v3Embed v3EmbedR v3Init euVecR
  dsimp only
  have hTR0 := TR_zero_eq_singleton T hN n H
  have hTR0_mem : emptyTab T hN n ∈ TR T hN n H 0 := by rw [hTR0]; exact Finset.mem_singleton_self _
  by_cases ha : a = ⟨emptyTab T hN n, V3Mode.active⟩
  · subst ha
    have h0lt : (emptyTab T hN n).r.val < T := by simp [emptyTab]; omega
    have h0eq : (emptyTab T hN n).r.val = 0 := rfl
    have hnotmem : ¬ memTabX (emptyTab T hN n) x := by
      rintro ⟨i, hi, _⟩; simp [emptyTab] at hi
    rw [if_pos h0lt, h0eq, if_pos rfl]
    by_cases hy : y = zeroY n
    · rw [if_pos ⟨rfl, hy⟩, if_pos ⟨rfl, hTR0_mem, hnotmem, hy⟩, hTR0, Finset.card_singleton]; simp
    · rw [if_neg (by tauto), if_neg (by tauto)]; simp
  · rw [if_neg (by tauto)]
    by_cases hr : a.tab.r.val < T
    · rw [if_pos hr]
      by_cases hr0 : a.tab.r.val = 0
      · rw [if_pos hr0, one_mul]
        have hnot : ¬ (a.mode = V3Mode.active ∧ a.tab ∈ TR T hN n H 0 ∧
            ¬ memTabX a.tab x ∧ y = zeroY n) := by
          rintro ⟨hm, hmem, _, _⟩
          rw [hTR0, Finset.mem_singleton] at hmem
          apply ha; cases a; simp only at hm hmem; rw [hm, hmem]
        simp [hr0, hnot]
      · simp [hr0]
    · rw [if_neg hr]; simp

private lemma real_ev_eV_pt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    c * (1 / Real.sqrt (a * c) - 1 / Real.sqrt b) ^ 2 =
      1 / a + c / b - 2 * Real.sqrt c / Real.sqrt (a * b) := by
  have h1 : (1 / Real.sqrt (a * c)) ^ 2 = 1 / (a * c) := by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have h2 : (1 / Real.sqrt b) ^ 2 = 1 / b := by rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hb)]
  have h3 : Real.sqrt (a * c) = Real.sqrt a * Real.sqrt c := Real.sqrt_mul (le_of_lt ha) _
  have h4 : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul (le_of_lt ha) _
  have hsc : Real.sqrt c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  have hca : c * (1 / (a * c)) = 1 / a := by
    rw [mul_one_div, mul_comm a c, div_mul_eq_div_div, div_self (ne_of_gt hc)]
  have hcsq : c / Real.sqrt c = Real.sqrt c := by
    rw [div_eq_iff hsc, Real.mul_self_sqrt (le_of_lt hc)]
  have hcross : c * (2 * (1 / (Real.sqrt a * Real.sqrt c)) * (1 / Real.sqrt b)) =
      2 * Real.sqrt c / (Real.sqrt a * Real.sqrt b) := by
    calc c * (2 * (1 / (Real.sqrt a * Real.sqrt c)) * (1 / Real.sqrt b))
        = 2 * (c / Real.sqrt c) / (Real.sqrt a * Real.sqrt b) := by ring
      _ = 2 * Real.sqrt c / (Real.sqrt a * Real.sqrt b) := by rw [hcsq]
  rw [sub_sq, h1, h2, h3, h4]
  calc c * (1 / (a * c) - 2 * (1 / (Real.sqrt a * Real.sqrt c)) * (1 / Real.sqrt b) + 1 / b)
      = c * (1 / (a * c)) + c * (1 / b) - c * (2 * (1 / (Real.sqrt a * Real.sqrt c)) * (1 / Real.sqrt b)) := by ring
    _ = 1 / a + c / b - 2 * Real.sqrt c / (Real.sqrt a * Real.sqrt b) := by rw [hca, mul_one_div, hcross]

private lemma real_diff_u_eq {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 / Real.sqrt b) * (u * (1 / Real.sqrt (a * b))) = u / (Real.sqrt a * b) := by
  rw [Real.sqrt_mul (le_of_lt ha)]
  have hsq : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt (le_of_lt hb)
  calc (1 / Real.sqrt b) * (u * (1 / (Real.sqrt a * Real.sqrt b)))
      = u / (Real.sqrt a * (Real.sqrt b * Real.sqrt b)) := by ring
    _ = u / (Real.sqrt a * b) := by rw [hsq]

private lemma real_diff_c0_cancel {a b c d s : ℝ} (ha : 0 < a) (_hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (_hsum : c + d = b) :
    d * (s * Real.sqrt (c / b) / (Real.sqrt b * Real.sqrt (a * d))) +
    c * (-s * Real.sqrt (d / b) / (Real.sqrt b * Real.sqrt (a * c))) = 0 := by
  rw [Real.sqrt_div (le_of_lt hc), Real.sqrt_div (le_of_lt hd),
      Real.sqrt_mul (le_of_lt ha), Real.sqrt_mul (le_of_lt ha)]
  have hsc : Real.sqrt c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  have hsd : Real.sqrt d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have h1 : d / Real.sqrt d = Real.sqrt d := by
    rw [div_eq_iff hsd, Real.mul_self_sqrt (le_of_lt hd)]
  have h2 : c / Real.sqrt c = Real.sqrt c := by
    rw [div_eq_iff hsc, Real.mul_self_sqrt (le_of_lt hc)]
  calc d * (s * (Real.sqrt c / Real.sqrt b) / (Real.sqrt b * (Real.sqrt a * Real.sqrt d))) +
       c * (-s * (Real.sqrt d / Real.sqrt b) / (Real.sqrt b * (Real.sqrt a * Real.sqrt c)))
      = (d / Real.sqrt d) * (s * Real.sqrt c / (Real.sqrt b * Real.sqrt b * Real.sqrt a)) -
        (c / Real.sqrt c) * (s * Real.sqrt d / (Real.sqrt b * Real.sqrt b * Real.sqrt a)) := by ring
    _ = Real.sqrt d * (s * Real.sqrt c / (Real.sqrt b * Real.sqrt b * Real.sqrt a)) -
        Real.sqrt c * (s * Real.sqrt d / (Real.sqrt b * Real.sqrt b * Real.sqrt a)) := by rw [h1, h2]
    _ = 0 := by ring

private lemma real_idle_cancel {a b c s : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    b * (c * (s / (a * b * c))) = s / a := by
  field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hc]; ring

/-- Exact bound on `‖evVecR H r - eVVecR H r‖² ≤ 12 * T * 2^n * δ` for any `δ`-balanced `H`! -/
theorem evVecR_dist_eVVecR_sq {T N n : Nat} (hT : 2 ≤ T) (hN : 1 ≤ N) (h2TN : 2 * T < N)
    {δ : ℝ} (hδ_pos : 0 < δ) (H : Fin N → (Fin n → Bool)) (hbal : isBalanced H δ)
    (hTM : T < 2 ^ n) (hδM : 12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ ≤ 1)
    (hδN : 4 * ((2 ^ n : Nat) : ℝ) ≤ δ * (N : ℝ))
    {r : Nat} (hr : r < T) :
    ∑ p : V3Idx T N n, (evVecR T hN n H r p - eVVecR T hN n H r p) ^ 2 ≤
      12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ := by
  have hbd := balanced_table_bounds hT hN hTM h2TN hδ_pos hδM hδN hbal
  rcases hbd with ⟨_, hTR_pos, hper_tau, hTR_ratio⟩
  set M : Nat := 2 ^ n
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hTRr_pos : (0 : ℝ) < ((TR T hN n H r).card : ℝ) := by exact_mod_cast hTR_pos r (by omega)
  have hTRr1_pos : (0 : ℝ) < ((TR T hN n H (r + 1)).card : ℝ) := by exact_mod_cast hTR_pos (r + 1) (by omega)
  -- Step 1: Collapse sum over `p : V3Idx` to `∑ τ ∈ TR H r, ∑ x ∈ ncSet H τ`:
  have hcollapse :
      ∑ p : V3Idx T N n, (evVecR T hN n H r p - eVVecR T hN n H r p) ^ 2 =
        ∑ τ ∈ TR T hN n H r, ∑ _x ∈ ncSet H τ,
          (1 / Real.sqrt (((TR T hN n H r).card : ℝ) * ((ncSet H τ).card : ℝ)) -
           1 / Real.sqrt ((TR T hN n H (r + 1)).card : ℝ)) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have ha : ∀ a : V3Anc T N n,
        ∑ xy : Fin N × (Fin n → Bool), (evVecR T hN n H r (a, xy) - eVVecR T hN n H r (a, xy)) ^ 2 =
        if a.mode = V3Mode.active ∧ a.tab ∈ TR T hN n H r then
          ∑ _x ∈ ncSet H a.tab,
            (1 / Real.sqrt (((TR T hN n H r).card : ℝ) * ((ncSet H a.tab).card : ℝ)) -
             1 / Real.sqrt ((TR T hN n H (r + 1)).card : ℝ)) ^ 2
        else 0 := by
      intro a; rw [Fintype.sum_prod_type]
      by_cases hcond : a.mode = V3Mode.active ∧ a.tab ∈ TR T hN n H r
      · rw [if_pos hcond]
        have hx : ∀ x : Fin N,
            ∑ y : Fin n → Bool, (evVecR T hN n H r (a, x, y) - eVVecR T hN n H r (a, x, y)) ^ 2 =
            if x ∈ ncSet H a.tab then
              (1 / Real.sqrt (((TR T hN n H r).card : ℝ) * ((ncSet H a.tab).card : ℝ)) -
               1 / Real.sqrt ((TR T hN n H (r + 1)).card : ℝ)) ^ 2
            else 0 := by
          intro x
          by_cases hxnc : x ∈ ncSet H a.tab
          · rw [if_pos hxnc]
            rw [Finset.sum_eq_single (H x)]
            · unfold evVecR eVVecR; rw [if_pos ⟨hcond.1, hcond.2, hxnc, rfl⟩, if_pos ⟨hcond.1, hcond.2, hxnc, rfl⟩]
            · intro y _ hy; unfold evVecR eVVecR
              rw [if_neg (by tauto), if_neg (by tauto)]; ring
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hxnc]
            apply Finset.sum_eq_zero; intro y _
            unfold evVecR eVVecR; rw [if_neg (by tauto), if_neg (by tauto)]; ring
        simp_rw [hx, ← Finset.sum_filter]
        have hf : Finset.univ.filter (fun x : Fin N => x ∈ ncSet H a.tab) = ncSet H a.tab := by
          ext x; simp
        rw [hf]
      · rw [if_neg hcond]
        apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
        unfold evVecR eVVecR; rw [if_neg (by tauto), if_neg (by tauto)]; ring
    simp_rw [ha]
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_bij (fun τ _ => ⟨τ, V3Mode.active⟩)
    · intro τ hτ; simp [hτ]
    · intro τ₁ _ τ₂ _ h; exact congrArg V3Anc.tab h
    · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ⟨a.tab, ha.2, by cases a; simp only at ha; rw [ha.1]⟩
    · intro τ _; rfl
  -- Step 2: Expand to `2 - 2 * (∑ τ, √|ncSet τ|) / √(|TR r| * |TR (r+1)|)`:
  have hexp :
      ∑ τ ∈ TR T hN n H r, ∑ _x ∈ ncSet H τ,
        (1 / Real.sqrt (((TR T hN n H r).card : ℝ) * ((ncSet H τ).card : ℝ)) -
         1 / Real.sqrt ((TR T hN n H (r + 1)).card : ℝ)) ^ 2 =
      2 - 2 * (∑ τ ∈ TR T hN n H r, Real.sqrt ((ncSet H τ).card : ℝ)) /
        Real.sqrt (((TR T hN n H r).card : ℝ) * ((TR T hN n H (r + 1)).card : ℝ)) := by
    have hpt : ∀ τ ∈ TR T hN n H r,
        ∑ _x ∈ ncSet H τ,
          (1 / Real.sqrt (((TR T hN n H r).card : ℝ) * ((ncSet H τ).card : ℝ)) -
           1 / Real.sqrt ((TR T hN n H (r + 1)).card : ℝ)) ^ 2 =
        1 / ((TR T hN n H r).card : ℝ) + ((ncSet H τ).card : ℝ) / ((TR T hN n H (r + 1)).card : ℝ) -
        2 * Real.sqrt ((ncSet H τ).card : ℝ) /
          Real.sqrt (((TR T hN n H r).card : ℝ) * ((TR T hN n H (r + 1)).card : ℝ)) := by
      intro τ hτ
      have hnc_pos : (0 : ℝ) < ((ncSet H τ).card : ℝ) := by exact_mod_cast (hper_tau r (by omega) τ hτ).2.1
      rw [Finset.sum_const, nsmul_eq_mul]
      exact real_ev_eV_pt hTRr_pos hTRr1_pos hnc_pos
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsum1 : ∑ _τ ∈ TR T hN n H r, (1 / ((TR T hN n H r).card : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hTRr_pos)]
    have hsum2 : ∑ τ ∈ TR T hN n H r, ((ncSet H τ).card : ℝ) / ((TR T hN n H (r + 1)).card : ℝ) = 1 := by
      rw [← Finset.sum_div, ← Nat.cast_sum, ← TR_succ_card hN H hr, div_self (ne_of_gt hTRr1_pos)]
    have hsum3 : ∑ τ ∈ TR T hN n H r,
        2 * Real.sqrt ((ncSet H τ).card : ℝ) /
          Real.sqrt (((TR T hN n H r).card : ℝ) * ((TR T hN n H (r + 1)).card : ℝ)) =
        2 * (∑ τ ∈ TR T hN n H r, Real.sqrt ((ncSet H τ).card : ℝ)) /
          Real.sqrt (((TR T hN n H r).card : ℝ) * ((TR T hN n H (r + 1)).card : ℝ)) := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    rw [hsum1, hsum2, hsum3]; ring
  rw [hcollapse, hexp]
  -- Step 3: Lower-bound the overlap using `μ = N * (1 - r / M)` and `ε_nc = 3 * T * δ * N`:
  set μ : ℝ := (N : ℝ) * (1 - (r : ℝ) / (M : ℝ))
  set ε_nc : ℝ := 3 * (T : ℝ) * δ * (N : ℝ)
  have h1mr_ge : 1 / (M : ℝ) ≤ 1 - (r : ℝ) / (M : ℝ) := by
    have hrm : (r : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ M)
    rw [le_sub_iff_add_le, ← add_div, div_le_one hM_pos]; linarith only [hrm]
  have hμ_ge : (N : ℝ) / (M : ℝ) ≤ μ := by
    have hm := mul_le_mul_of_nonneg_left h1mr_ge (le_of_lt hN_pos)
    simpa only [μ, mul_one_div] using hm
  have hμ_pos : 0 < μ := lt_of_lt_of_le (div_pos hN_pos hM_pos) hμ_ge
  have hε_le_μ4 : ε_nc ≤ μ / 4 := by
    have h1 : 12 * (T : ℝ) * (M : ℝ) * δ * (N : ℝ) ≤ 1 * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hδM (le_of_lt hN_pos)
    have h2 : ε_nc ≤ ((N : ℝ) / (M : ℝ)) / 4 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      simp only [ε_nc]; linarith only [h1]
    linarith only [h2, hμ_ge]
  have hlo_pos : 0 < μ - ε_nc := by linarith only [hμ_pos, hε_le_μ4]
  have hhi_pos : 0 < μ + ε_nc := by linarith only [hμ_pos, show (0 : ℝ) ≤ ε_nc by positivity]
  have hsum_sqrt_ge : ((TR T hN n H r).card : ℝ) * Real.sqrt (μ - ε_nc) ≤
      ∑ τ ∈ TR T hN n H r, Real.sqrt ((ncSet H τ).card : ℝ) := by
    calc ((TR T hN n H r).card : ℝ) * Real.sqrt (μ - ε_nc)
        = ∑ _τ ∈ TR T hN n H r, Real.sqrt (μ - ε_nc) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ τ ∈ TR T hN n H r, Real.sqrt ((ncSet H τ).card : ℝ) := by
          apply Finset.sum_le_sum; intro τ hτ
          apply Real.sqrt_le_sqrt
          have hb := (abs_le.mp (hper_tau r (by omega) τ hτ).2.2.2.2.2).1
          change -(ε_nc) ≤ ((ncSet H τ).card : ℝ) - μ at hb
          linarith only [hb]
  have hratio_le : ((TR T hN n H (r + 1)).card : ℝ) ≤ ((TR T hN n H r).card : ℝ) * (μ + ε_nc) := by
    have hb := (abs_le.mp (hTR_ratio r hr)).2
    change ((TR T hN n H (r + 1)).card : ℝ) / ((TR T hN n H r).card : ℝ) - μ ≤ ε_nc at hb
    have h1 : ((TR T hN n H (r + 1)).card : ℝ) / ((TR T hN n H r).card : ℝ) ≤ μ + ε_nc := by linarith only [hb]
    rwa [div_le_iff₀ hTRr_pos, mul_comm] at h1
  have hden_le : Real.sqrt (((TR T hN n H r).card : ℝ) * ((TR T hN n H (r + 1)).card : ℝ)) ≤
      ((TR T hN n H r).card : ℝ) * Real.sqrt (μ + ε_nc) := by
    calc Real.sqrt (((TR T hN n H r).card : ℝ) * ((TR T hN n H (r + 1)).card : ℝ))
        ≤ Real.sqrt (((TR T hN n H r).card : ℝ) * (((TR T hN n H r).card : ℝ) * (μ + ε_nc))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hratio_le (le_of_lt hTRr_pos))
      _ = Real.sqrt (((TR T hN n H r).card : ℝ) ^ 2 * (μ + ε_nc)) := by congr 1; ring
      _ = ((TR T hN n H r).card : ℝ) * Real.sqrt (μ + ε_nc) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hTRr_pos)]
  have hoverlap_ge : (μ - ε_nc) / (μ + ε_nc) ≤
      (∑ τ ∈ TR T hN n H r, Real.sqrt ((ncSet H τ).card : ℝ)) /
        Real.sqrt (((TR T hN n H r).card : ℝ) * ((TR T hN n H (r + 1)).card : ℝ)) := by
    have hq_le1 : (μ - ε_nc) / (μ + ε_nc) ≤ 1 :=
      (div_le_one hhi_pos).mpr (by linarith only [show (0 : ℝ) ≤ ε_nc by positivity])
    have hq_nn : 0 ≤ (μ - ε_nc) / (μ + ε_nc) := div_nonneg (le_of_lt hlo_pos) (le_of_lt hhi_pos)
    have hq_le_sqrt : (μ - ε_nc) / (μ + ε_nc) ≤ Real.sqrt ((μ - ε_nc) / (μ + ε_nc)) := by
      have hsq : ((μ - ε_nc) / (μ + ε_nc)) ^ 2 ≤ (μ - ε_nc) / (μ + ε_nc) := by nlinarith only [hq_nn, hq_le1]
      calc (μ - ε_nc) / (μ + ε_nc) = Real.sqrt (((μ - ε_nc) / (μ + ε_nc)) ^ 2) := (Real.sqrt_sq hq_nn).symm
        _ ≤ Real.sqrt ((μ - ε_nc) / (μ + ε_nc)) := Real.sqrt_le_sqrt hsq
    have hdiv_ge : Real.sqrt ((μ - ε_nc) / (μ + ε_nc)) ≤
        (∑ τ ∈ TR T hN n H r, Real.sqrt ((ncSet H τ).card : ℝ)) /
          Real.sqrt (((TR T hN n H r).card : ℝ) * ((TR T hN n H (r + 1)).card : ℝ)) := by
      rw [Real.sqrt_div (le_of_lt hlo_pos)]
      have hcancel : Real.sqrt (μ - ε_nc) / Real.sqrt (μ + ε_nc) =
          (((TR T hN n H r).card : ℝ) * Real.sqrt (μ - ε_nc)) /
          (((TR T hN n H r).card : ℝ) * Real.sqrt (μ + ε_nc)) := by
        rw [mul_div_mul_left _ _ (ne_of_gt hTRr_pos)]
      rw [hcancel]
      exact div_le_div₀ (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)) hsum_sqrt_ge
        (Real.sqrt_pos.mpr (mul_pos hTRr_pos hTRr1_pos)) hden_le
    exact le_trans hq_le_sqrt hdiv_ge
  have h2sub : 2 - 2 * ((μ - ε_nc) / (μ + ε_nc)) = 4 * ε_nc / (μ + ε_nc) := by
    rw [eq_div_iff (ne_of_gt hhi_pos)]
    have hc : (μ - ε_nc) / (μ + ε_nc) * (μ + ε_nc) = μ - ε_nc := div_mul_cancel₀ _ (ne_of_gt hhi_pos)
    linear_combination -2 * hc
  have h4e_le : 4 * ε_nc / (μ + ε_nc) ≤ 12 * (T : ℝ) * (M : ℝ) * δ := by
    have h1 : 4 * ε_nc / (μ + ε_nc) ≤ 4 * ε_nc / ((N : ℝ) / (M : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (div_pos hN_pos hM_pos)
        (by linarith only [hμ_ge, show (0 : ℝ) ≤ ε_nc by positivity])
    have h2 : 4 * ε_nc / ((N : ℝ) / (M : ℝ)) = 12 * (T : ℝ) * (M : ℝ) * δ := by
      calc 4 * ε_nc / ((N : ℝ) / (M : ℝ))
          = (12 * (T : ℝ) * (M : ℝ) * δ) * (N : ℝ) / (N : ℝ) := by
            simp only [ε_nc]; rw [div_div_eq_mul_div]; ring
        _ = 12 * (T : ℝ) * (M : ℝ) * δ := mul_div_cancel_right₀ _ (ne_of_gt hN_pos)
    linarith only [h1, h2]
  rw [mul_div_assoc]
  linarith only [hoverlap_ge, h2sub, h4e_le]

/-- Global `L²` distance between `v3Embed H st` and `v3EmbedV H t_alg st` is `≤ √(12 T M δ)`! -/
theorem v3Embed_dist_v3EmbedV_le {T N n : Nat} (hT : 2 ≤ T) (hN : 1 ≤ N) (h2TN : 2 * T < N)
    {δ : ℝ} (hδ_pos : 0 < δ) (H : Fin N → (Fin n → Bool)) (hbal : isBalanced H δ)
    (hTM : T < 2 ^ n) (hδM : 12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ ≤ 1)
    (hδN : 4 * ((2 ^ n : Nat) : ℝ) ≤ δ * (N : ℝ))
    (t_alg : Nat) (st : V3State) (hnorm : v3NormSq T st ≤ 1) :
    vecDist (v3Embed T hN n H st) (v3EmbedV T hN n H t_alg st) ≤
      Real.sqrt (12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ) := by
  apply Real.sqrt_le_sqrt
  unfold vecNormSq v3Embed v3EmbedV
  have hpt : ∀ p : V3Idx T N n,
      ‖Complex.ofReal (v3EmbedR T hN n H st p) - Complex.ofReal (v3EmbedVR T hN n H t_alg st p)‖ ^ 2 ≤
      ∑ r ∈ Finset.range T, st.v r ^ 2 * (evVecR T hN n H r p - eVVecR T hN n H r p) ^ 2 := by
    intro p
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold v3EmbedR v3EmbedVR; dsimp only
    by_cases hrT : p.1.tab.r.val < T
    · rw [if_pos hrT, if_pos hrT]
      by_cases hact : p.1.tab.r.val < t_alg ∧ (p.1.tab.r.val + 1) % 2 = t_alg % 2
      · rw [if_pos hact]
        have hdiff :
            (st.u p.1.tab.r.val * euVecR T hN n H p.1.tab.r.val p +
             st.v p.1.tab.r.val * evVecR T hN n H p.1.tab.r.val p +
             st.c1 p.1.tab.r.val * ec1VecR T hN n H p.1.tab.r.val p +
             st.c0 p.1.tab.r.val * ec0VecR T hN n H p.1.tab.r.val p +
             st.ic p.1.tab.r.val * eicVecR T hN n H p.1.tab.r.val p) -
            (st.u p.1.tab.r.val * euVecR T hN n H p.1.tab.r.val p +
             st.v p.1.tab.r.val * eVVecR T hN n H p.1.tab.r.val p +
             st.c1 p.1.tab.r.val * ec1VecR T hN n H p.1.tab.r.val p +
             st.c0 p.1.tab.r.val * ec0VecR T hN n H p.1.tab.r.val p +
             st.ic p.1.tab.r.val * eicVecR T hN n H p.1.tab.r.val p) =
            st.v p.1.tab.r.val * (evVecR T hN n H p.1.tab.r.val p - eVVecR T hN n H p.1.tab.r.val p) := by ring
        rw [hdiff, mul_pow]
        exact Finset.single_le_sum (f := fun r => st.v r ^ 2 * (evVecR T hN n H r p - eVVecR T hN n H r p) ^ 2)
          (fun _ _ => by positivity) (Finset.mem_range.mpr hrT)
      · rw [if_neg hact, sub_self, zero_pow (by norm_num)]
        exact Finset.sum_nonneg (fun _ _ => by positivity)
    · rw [if_neg hrT, if_neg hrT, sub_self, zero_pow (by norm_num)]
      exact Finset.sum_nonneg (fun _ _ => by positivity)
  calc ∑ p : V3Idx T N n,
          ‖Complex.ofReal (v3EmbedR T hN n H st p) - Complex.ofReal (v3EmbedVR T hN n H t_alg st p)‖ ^ 2
      ≤ ∑ p : V3Idx T N n, ∑ r ∈ Finset.range T, st.v r ^ 2 * (evVecR T hN n H r p - eVVecR T hN n H r p) ^ 2 :=
        Finset.sum_le_sum (fun p _ => hpt p)
    _ = ∑ r ∈ Finset.range T, st.v r ^ 2 * ∑ p : V3Idx T N n, (evVecR T hN n H r p - eVVecR T hN n H r p) ^ 2 := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _; rw [Finset.mul_sum]
    _ ≤ ∑ r ∈ Finset.range T, st.v r ^ 2 * (12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ) := by
        apply Finset.sum_le_sum; intro r hr
        exact mul_le_mul_of_nonneg_left
          (evVecR_dist_eVVecR_sq hT hN h2TN hδ_pos H hbal hTM hδM hδN (Finset.mem_range.mp hr)) (sq_nonneg _)
    _ = (∑ r ∈ Finset.range T, st.v r ^ 2) * (12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ) := by rw [← Finset.sum_mul]
    _ ≤ 1 * (12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hsub : ∑ r ∈ Finset.range T, st.v r ^ 2 ≤ v3NormSq T st := by
          unfold v3NormSq
          have h1 : Finset.range T ⊆ Finset.range (T + 1) := Finset.range_mono (Nat.le_succ T)
          calc ∑ r ∈ Finset.range T, st.v r ^ 2
              ≤ ∑ r ∈ Finset.range T, (st.u r ^ 2 + st.v r ^ 2 + st.c1 r ^ 2 + st.c0 r ^ 2 + st.ic r ^ 2) :=
                Finset.sum_le_sum (fun r _ => by nlinarith [sq_nonneg (st.u r), sq_nonneg (st.c1 r), sq_nonneg (st.c0 r), sq_nonneg (st.ic r)])
            _ ≤ ∑ r ∈ Finset.range (T + 1), (st.u r ^ 2 + st.v r ^ 2 + st.c1 r ^ 2 + st.c0 r ^ 2 + st.ic r ^ 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg h1 (fun r _ _ => by positivity)
        exact le_trans hsub hnorm
    _ = 12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ := one_mul _

end SymmetricEmbedding

/-! ### Part 3: Clean `V3State` Step Decomposition & 5 Operator Transfer Theorems -/

section OperatorTransfers

variable {T N n : Nat}

/-- Step 1a of `v3Step`: collision-buffer reflection on `(c1 r, ic r)` for `1 ≤ r ≤ t_alg`. -/
noncomputable def bufV3State (η : Nat → Nat → ℝ) (t_alg : Nat) (st : V3State) : V3State where
  u  := st.u
  v  := st.v
  c0 := st.c0
  c1 := fun r => if 1 ≤ r ∧ r ≤ t_alg then -Real.cos (η t_alg r) * st.c1 r + Real.sin (η t_alg r) * st.ic r else st.c1 r
  ic := fun r => if 1 ≤ r ∧ r ≤ t_alg then Real.sin (η t_alg r) * st.c1 r + Real.cos (η t_alg r) * st.ic r else st.ic r

/-- Step 1b of `v3Step`: Grover diffusion flipping `c0 r ↦ -c0 r`. -/
def diffV3State (st : V3State) : V3State where
  u  := st.u
  v  := st.v
  c1 := st.c1
  c0 := fun r => -st.c0 r
  ic := st.ic

/-- Step 1c of `v3Step`: brickwork rotation on `(v (r-1), u r)` for `1 ≤ r ≤ t_alg`. -/
noncomputable def rotV3State (θ : Nat → Nat → ℝ) (t_alg : Nat) (st : V3State) : V3State where
  u  := fun r => if 1 ≤ r ∧ r ≤ t_alg then Real.sin (θ t_alg r) * st.v (r - 1) + Real.cos (θ t_alg r) * st.u r else st.u r
  v  := fun r => if r < t_alg then Real.cos (θ t_alg (r + 1)) * st.v r - Real.sin (θ t_alg (r + 1)) * st.u (r + 1) else st.v r
  c1 := st.c1
  c0 := st.c0
  ic := st.ic

/-- Step 2 of `v3Step`: exact 4x4 `O_XOR` oracle action at each level `r`. -/
noncomputable def oracleV3State (p : Nat → ℝ) (st : V3State) : V3State where
  u  := fun r => Real.sqrt (1 - p r) * st.v r + Real.sqrt (p r) * st.c1 r
  v  := fun r => Real.sqrt (1 - p r) * st.u r + Real.sqrt (p r) * st.c0 r
  c1 := fun r => Real.sqrt (p r) * st.u r - Real.sqrt (1 - p r) * st.c0 r
  c0 := fun r => Real.sqrt (p r) * st.v r - Real.sqrt (1 - p r) * st.c1 r
  ic := st.ic

lemma v3Step_zero_eq (p : Nat → ℝ) (θ η : Nat → Nat → ℝ) (st : V3State) :
    v3Step p θ η 0 st = oracleV3State p st := by
  unfold v3Step oracleV3State; simp

lemma v3Step_pos_eq (p : Nat → ℝ) (θ η : Nat → Nat → ℝ) {t_alg : Nat} (ht : 1 ≤ t_alg) (st : V3State) :
    v3Step p θ η t_alg st = oracleV3State p (rotV3State θ t_alg (diffV3State (bufV3State η t_alg st))) := by
  have ht0 : t_alg ≠ 0 := by omega
  unfold v3Step oracleV3State rotV3State diffV3State bufV3State
  simp [ht0]

/-- Norm conservation of the algorithm sub-steps `bufV3State`, `diffV3State`, `rotV3State`! -/
lemma algV3State_norm_sq {T t_alg : Nat} (ht : t_alg ≤ T) (θ η : Nat → Nat → ℝ) (st : V3State) :
    v3NormSq T (rotV3State θ t_alg (diffV3State (bufV3State η t_alg st))) = v3NormSq T st := by
  by_cases ht0 : t_alg = 0
  · subst ht0; unfold v3NormSq rotV3State diffV3State bufV3State
    apply Finset.sum_congr rfl; intro r _
    have hfalse : ¬ (1 ≤ r ∧ r = 0) := by omega
    simp [hfalse]
  · have hstep := v3Step_norm_sq (K := T) (t := t_alg) ht
      (p := fun _ => 0) (fun _ => ⟨le_refl _, zero_le_one⟩) θ η st
    rw [v3Step_pos_eq _ _ _ (by omega)] at hstep
    have hor : v3NormSq T (oracleV3State (fun _ => 0) (rotV3State θ t_alg (diffV3State (bufV3State η t_alg st)))) =
        v3NormSq T (rotV3State θ t_alg (diffV3State (bufV3State η t_alg st))) := by
      unfold v3NormSq oracleV3State; apply Finset.sum_congr rfl; intro r _; simp; ring
    linarith only [hstep, hor]

/-- Parity invariant extended to `t = T` (including `u, c0` on `r % 2 = T % 2` and `v, c1` on `r % 2 ≠ T % 2`). -/
theorem v3Run_T_parity {T M : Nat} (hT : 2 ≤ T) (θ : Nat → Nat → ℝ) :
    let st := v3Run (v3Prob M) θ (singleSwapEta T) T
    (∀ r, r % 2 ≠ T % 2 → st.u r = 0 ∧ st.c0 r = 0) ∧
    (∀ r, r % 2 = T % 2 → st.v r = 0 ∧ st.c1 r = 0) := by
  have hprev := v3Run_parity_support (T := T) (M := M) hT θ (T - 1) (by omega)
  rcases hprev.2.2 (by omega) with ⟨hu_p, hv_p, hic_z⟩
  set st0 := v3Run (v3Prob M) θ (singleSwapEta T) (T - 1)
  have hT_eq : v3Run (v3Prob M) θ (singleSwapEta T) T = v3Step (v3Prob M) θ (singleSwapEta T) (T - 1) st0 := by
    conv_lhs => arg 4; rw [show T = (T - 1) + 1 by omega]
    rfl
  rw [hT_eq, v3Step_pos_eq _ _ _ (by omega)]
  unfold oracleV3State rotV3State diffV3State bufV3State
  dsimp only
  constructor
  · intro r hr
    have hv1 : (if r < T - 1 then Real.cos (θ (T - 1) (r + 1)) * st0.v r -
        Real.sin (θ (T - 1) (r + 1)) * st0.u (r + 1) else st0.v r) = 0 := by
      split_ifs
      · rw [(hv_p r (by omega)).1, (hu_p (r + 1) (by omega)).1]; ring
      · exact (hv_p r (by omega)).1
    have hc1 : (if 1 ≤ r ∧ r ≤ T - 1 then -Real.cos (singleSwapEta T (T - 1) r) * st0.c1 r +
        Real.sin (singleSwapEta T (T - 1) r) * st0.ic r else st0.c1 r) = 0 := by
      split_ifs
      · rw [(hv_p r (by omega)).2, hic_z r]; ring
      · exact (hv_p r (by omega)).2
    rw [hv1, hc1]; simp
  · intro r hr
    have hu1 : (if 1 ≤ r ∧ r ≤ T - 1 then Real.sin (θ (T - 1) r) * st0.v (r - 1) +
        Real.cos (θ (T - 1) r) * st0.u r else st0.u r) = 0 := by
      split_ifs
      · rw [(hv_p (r - 1) (by omega)).1, (hu_p r (by omega)).1]; ring
      · exact (hu_p r (by omega)).1
    have hc0 : -st0.c0 r = 0 := by rw [(hu_p r (by omega)).2]; ring
    rw [hu1, hc0]; simp

/-! #### Transfer 1: `xorSlice H` on `v3Embed H st` (`≤ 3 √(12 T M δ)`) -/

private lemma xor_eq_zeroY_iff (y z : Fin n → Bool) :
    (fun k => xor (y k) (z k)) = zeroY n ↔ y = z := by
  constructor
  · intro h; funext k
    have hk := congrFun h k
    simp only [zeroY] at hk
    cases hy : y k <;> cases hz : z k <;> simp [hy, hz] at hk ⊢
  · intro h; subst h; funext k; simp only [zeroY]; cases y k <;> rfl

private lemma xor_eq_self_iff (y z : Fin n → Bool) :
    (fun k => xor (y k) (z k)) = z ↔ y = zeroY n := by
  constructor
  · intro h; funext k
    have hk := congrFun h k
    simp only [zeroY]
    cases hy : y k <;> cases hz : z k <;> simp [hy, hz] at hk ⊢
  · intro h; subst h; funext k; simp only [zeroY]; cases z k <;> rfl

/-- Pointwise exact local `O_XOR` action on all 5 symmetric basis vectors at a balanced `H`! -/
private lemma xorSlice_basis_pointwise {T N n : Nat} (hT : 2 ≤ T) (hN : 1 ≤ N) (h2TN : 2 * T < N)
    {δ : ℝ} (hδ_pos : 0 < δ) (H : Fin N → (Fin n → Bool)) (hbal : isBalanced H δ)
    (hTM : T < 2 ^ n) (hδM : 12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ ≤ 1)
    (hδN : 4 * ((2 ^ n : Nat) : ℝ) ≤ δ * (N : ℝ))
    (r : Nat) (hr : r < T) (a : V3Anc T N n) (x : Fin N) (y : Fin n → Bool)
    (hτ : a.tab ∈ TR T hN n H r) :
    let p : V3Idx T N n := (a, x, y)
    let p' : V3Idx T N n := (a, x, fun k => xor (y k) (H x k))
    let pt := pTab H a.tab
    euVecR T hN n H r p' = Real.sqrt (1 - pt) * evVecR T hN n H r p + Real.sqrt pt * ec1VecR T hN n H r p ∧
    evVecR T hN n H r p' = Real.sqrt (1 - pt) * euVecR T hN n H r p + Real.sqrt pt * ec0VecR T hN n H r p ∧
    (1 ≤ r → ec1VecR T hN n H r p' = Real.sqrt pt * euVecR T hN n H r p - Real.sqrt (1 - pt) * ec0VecR T hN n H r p) ∧
    (1 ≤ r → ec0VecR T hN n H r p' = Real.sqrt pt * evVecR T hN n H r p - Real.sqrt (1 - pt) * ec1VecR T hN n H r p) ∧
    eicVecR T hN n H r p' = eicVecR T hN n H r p := by
  have hbd := balanced_table_bounds hT hN hTM h2TN hδ_pos hδM hδN hbal
  rcases hbd with ⟨_, hTR_pos, hper_tau, _⟩
  rcases (Finset.mem_filter.mp hτ).2 with ⟨hv, hreq, _⟩
  have hnc_add := ncSet_add_collSet_card H hv
  have hNr_pos : (0 : ℝ) < ((N - r : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < N - r)
  have hTR_pos_r : (0 : ℝ) < ((TR T hN n H r).card : ℝ) := by exact_mod_cast hTR_pos r (by omega)
  have hnc_pos : (0 : ℝ) < ((ncSet H a.tab).card : ℝ) := by exact_mod_cast (hper_tau r (by omega) a.tab hτ).2.1
  have hpt_eq : pTab H a.tab = ((collSet H a.tab).card : ℝ) / ((N - r : Nat) : ℝ) := by unfold pTab; rw [hreq]
  have h1mpt_eq : 1 - pTab H a.tab = ((ncSet H a.tab).card : ℝ) / ((N - r : Nat) : ℝ) := by
    rw [hpt_eq]
    have hsum : ((collSet H a.tab).card : ℝ) + ((ncSet H a.tab).card : ℝ) = ((N - r : Nat) : ℝ) := by
      have : (collSet H a.tab).card + (ncSet H a.tab).card = N - r := by rw [← hreq]; exact hnc_add
      exact_mod_cast this
    field_simp [ne_of_gt hNr_pos]; linarith only [hsum]
  have hnc_disj : ∀ z : Fin N, z ∈ ncSet H a.tab → z ∉ collSet H a.tab := by
    intro z hz; simp only [ncSet, collSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; tauto
  have hpart : ∀ z : Fin N, ¬ memTabX a.tab z ↔ (z ∈ ncSet H a.tab ∨ z ∈ collSet H a.tab) := by
    intro z; simp only [ncSet, collSet, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hrat_nc : Real.sqrt (1 - pTab H a.tab) / Real.sqrt (((TR T hN n H r).card : ℝ) * ((ncSet H a.tab).card : ℝ)) =
      1 / Real.sqrt (((TR T hN n H r).card : ℝ) * ((N - r : Nat) : ℝ)) := by
    rw [h1mpt_eq, Real.sqrt_div (le_of_lt hnc_pos), Real.sqrt_mul (le_of_lt hTR_pos_r),
        Real.sqrt_mul (le_of_lt hTR_pos_r)]
    have hs1 : Real.sqrt ((ncSet H a.tab).card : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hnc_pos)
    have hs2 : Real.sqrt ((TR T hN n H r).card : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hTR_pos_r)
    have hs3 : Real.sqrt ((N - r : Nat) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNr_pos)
    field_simp [hs1, hs2, hs3]; ring
  have hrat_coll : 1 ≤ r →
      Real.sqrt (pTab H a.tab) / Real.sqrt (((TR T hN n H r).card : ℝ) * ((collSet H a.tab).card : ℝ)) =
      1 / Real.sqrt (((TR T hN n H r).card : ℝ) * ((N - r : Nat) : ℝ)) := by
    intro hr1
    have hc_pos : (0 : ℝ) < ((collSet H a.tab).card : ℝ) := by exact_mod_cast (hper_tau r (by omega) a.tab hτ).1 hr1
    rw [hpt_eq, Real.sqrt_div (le_of_lt hc_pos), Real.sqrt_mul (le_of_lt hTR_pos_r),
        Real.sqrt_mul (le_of_lt hTR_pos_r)]
    have hs1 : Real.sqrt ((collSet H a.tab).card : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc_pos)
    have hs2 : Real.sqrt ((TR T hN n H r).card : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hTR_pos_r)
    have hs3 : Real.sqrt ((N - r : Nat) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNr_pos)
    field_simp [hs1, hs2, hs3]; ring
  have hsq_p_add : pTab H a.tab + (1 - pTab H a.tab) = 1 := by ring
  have hp_nn : 0 ≤ pTab H a.tab := by unfold pTab; positivity
  have h1mp_nn : 0 ≤ 1 - pTab H a.tab := by rw [h1mpt_eq]; positivity
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · -- (1) `euVecR p'`
    unfold euVecR evVecR ec1VecR; dsimp only
    simp only [xor_eq_zeroY_iff]
    by_cases hm : a.mode = V3Mode.active ∧ y = H x
    · by_cases hxnc : x ∈ ncSet H a.tab
      · have hnx : ¬ memTabX a.tab x := (hpart x).mpr (Or.inl hxnc)
        have hnco : x ∉ collSet H a.tab := hnc_disj x hxnc
        rw [if_pos ⟨hm.1, hτ, hnx, hm.2⟩, if_pos ⟨hm.1, hτ, hxnc, hm.2⟩, if_neg (by tauto), mul_zero, add_zero]
        rw [mul_one_div, hrat_nc]
      · by_cases hxco : x ∈ collSet H a.tab
        · have hnx : ¬ memTabX a.tab x := (hpart x).mpr (Or.inr hxco)
          have hr1 : 1 ≤ r := by
            by_contra hr0; push_neg at hr0
            have : r = 0 := by omega
            subst this; simp only [collSet, memTabY, Finset.mem_filter, Finset.mem_univ, true_and] at hxco
            rcases hxco.2 with ⟨i, hi, _⟩; omega
          rw [if_pos ⟨hm.1, hτ, hnx, hm.2⟩, if_neg (by tauto), if_pos ⟨hm.1, hτ, hxco, hm.2⟩, mul_zero, zero_add]
          rw [mul_one_div, hrat_coll hr1]
        · have hmx : ¬ (¬ memTabX a.tab x) := fun h => by rcases (hpart x).mp h with h1 | h2 <;> tauto
          rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto)]; ring
    · rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto)]; ring
  · -- (2) `evVecR p'`
    unfold evVecR euVecR ec0VecR; dsimp only
    simp only [xor_eq_self_iff]
    by_cases hm : a.mode = V3Mode.active ∧ y = zeroY n
    · by_cases hxnc : x ∈ ncSet H a.tab
      · have hnx : ¬ memTabX a.tab x := (hpart x).mpr (Or.inl hxnc)
        rw [if_pos ⟨hm.1, hτ, hxnc, hm.2⟩, if_pos ⟨hm.1, hτ, hnx, hm.2⟩, if_pos ⟨hm.1, hτ, hm.2⟩, if_pos hxnc]
        rw [← hrat_nc]
        have h1 : Real.sqrt (1 - pTab H a.tab) * (Real.sqrt (1 - pTab H a.tab) /
            Real.sqrt (((TR T hN n H r).card : ℝ) * ((ncSet H a.tab).card : ℝ))) =
            (1 - pTab H a.tab) / Real.sqrt (((TR T hN n H r).card : ℝ) * ((ncSet H a.tab).card : ℝ)) := by
          rw [← mul_div_assoc, Real.mul_self_sqrt h1mp_nn]
        have h2 : Real.sqrt (pTab H a.tab) * (Real.sqrt (pTab H a.tab) /
            Real.sqrt (((TR T hN n H r).card : ℝ) * ((ncSet H a.tab).card : ℝ))) =
            pTab H a.tab / Real.sqrt (((TR T hN n H r).card : ℝ) * ((ncSet H a.tab).card : ℝ)) := by
          rw [← mul_div_assoc, Real.mul_self_sqrt hp_nn]
        rw [h1, h2, ← add_div]; congr 1; ring
      · by_cases hxco : x ∈ collSet H a.tab
        · have hnx : ¬ memTabX a.tab x := (hpart x).mpr (Or.inr hxco)
          have hr1 : 1 ≤ r := by
            by_contra hr0; push_neg at hr0
            have : r = 0 := by omega
            subst this; simp only [collSet, memTabY, Finset.mem_filter, Finset.mem_univ, true_and] at hxco
            rcases hxco.2 with ⟨i, hi, _⟩; omega
          rw [if_neg (by tauto), if_pos ⟨hm.1, hτ, hnx, hm.2⟩, if_pos ⟨hm.1, hτ, hm.2⟩, if_neg hxnc, if_pos hxco]
          rw [← hrat_coll hr1]; ring
        · have hmx : ¬ (¬ memTabX a.tab x) := fun h => by rcases (hpart x).mp h with h1 | h2 <;> tauto
          rw [if_neg (by tauto), if_neg (by tauto), if_pos ⟨hm.1, hτ, hm.2⟩, if_neg hxnc, if_neg hxco]; ring
    · rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto)]; ring
  · -- (3) `ec1VecR p'` (for `1 ≤ r`)
    intro hr1
    unfold ec1VecR euVecR ec0VecR; dsimp only
    simp only [xor_eq_self_iff]
    by_cases hm : a.mode = V3Mode.active ∧ y = zeroY n
    · by_cases hxnc : x ∈ ncSet H a.tab
      · have hnx : ¬ memTabX a.tab x := (hpart x).mpr (Or.inl hxnc)
        have hnco : x ∉ collSet H a.tab := hnc_disj x hxnc
        rw [if_neg (by tauto), if_pos ⟨hm.1, hτ, hnx, hm.2⟩, if_pos ⟨hm.1, hτ, hm.2⟩, if_pos hxnc]
        rw [← hrat_nc]; ring
      · by_cases hxco : x ∈ collSet H a.tab
        · have hnx : ¬ memTabX a.tab x := (hpart x).mpr (Or.inr hxco)
          rw [if_pos ⟨hm.1, hτ, hxco, hm.2⟩, if_pos ⟨hm.1, hτ, hnx, hm.2⟩, if_pos ⟨hm.1, hτ, hm.2⟩,
              if_neg hxnc, if_pos hxco]
          rw [← hrat_coll hr1]
          have h1 : Real.sqrt (pTab H a.tab) * (Real.sqrt (pTab H a.tab) /
              Real.sqrt (((TR T hN n H r).card : ℝ) * ((collSet H a.tab).card : ℝ))) =
              pTab H a.tab / Real.sqrt (((TR T hN n H r).card : ℝ) * ((collSet H a.tab).card : ℝ)) := by
            rw [← mul_div_assoc, Real.mul_self_sqrt hp_nn]
          have h2 : Real.sqrt (1 - pTab H a.tab) * (-Real.sqrt (1 - pTab H a.tab) /
              Real.sqrt (((TR T hN n H r).card : ℝ) * ((collSet H a.tab).card : ℝ))) =
              -(1 - pTab H a.tab) / Real.sqrt (((TR T hN n H r).card : ℝ) * ((collSet H a.tab).card : ℝ)) := by
            rw [mul_div_assoc', neg_div, mul_neg, Real.mul_self_sqrt h1mp_nn, neg_div]
          rw [h1, h2, sub_eq_add_neg, neg_div, neg_neg, ← add_div]; congr 1; ring
        · have hmx : ¬ (¬ memTabX a.tab x) := fun h => by rcases (hpart x).mp h with h1 | h2 <;> tauto
          rw [if_neg (fun h => hxco h.2.2.1), if_neg (fun h => hmx h.2.2.1),
              if_pos ⟨hm.1, hτ, hm.2⟩, if_neg hxnc, if_neg hxco]; ring
    · rw [if_neg (fun h => hm ⟨h.1, h.2.2.2⟩), if_neg (fun h => hm ⟨h.1, h.2.2.2⟩),
          if_neg (fun h => hm ⟨h.1, h.2.2⟩)]; ring
  · -- (4) `ec0VecR p'` (for `1 ≤ r`)
    intro _
    unfold ec0VecR evVecR ec1VecR; dsimp only
    simp only [xor_eq_zeroY_iff]
    by_cases hm : a.mode = V3Mode.active ∧ y = H x
    · by_cases hxnc : x ∈ ncSet H a.tab
      · have hnco : x ∉ collSet H a.tab := hnc_disj x hxnc
        rw [if_pos ⟨hm.1, hτ, hm.2⟩, if_pos hxnc, if_pos ⟨hm.1, hτ, hxnc, hm.2⟩,
            if_neg (fun h => hnco h.2.2.1)]; ring
      · by_cases hxco : x ∈ collSet H a.tab
        · rw [if_pos ⟨hm.1, hτ, hm.2⟩, if_neg hxnc, if_pos hxco,
              if_neg (fun h => hxnc h.2.2.1), if_pos ⟨hm.1, hτ, hxco, hm.2⟩]; ring
        · rw [if_pos ⟨hm.1, hτ, hm.2⟩, if_neg hxnc, if_neg hxco,
              if_neg (fun h => hxnc h.2.2.1), if_neg (fun h => hxco h.2.2.1)]; ring
    · rw [if_neg (fun h => hm ⟨h.1, h.2.2⟩), if_neg (fun h => hm ⟨h.1, h.2.2.2⟩),
          if_neg (fun h => hm ⟨h.1, h.2.2.2⟩)]; ring

/-- Exact per-table `L²` norms of `euVecR, evVecR, ec1VecR, ec0VecR` (each `= 1 / |TR H r|`!). -/
private lemma table_local_norms {T N n : Nat} (hT : 2 ≤ T) (hN : 1 ≤ N) (h2TN : 2 * T < N)
    {δ : ℝ} (hδ_pos : 0 < δ) (H : Fin N → (Fin n → Bool)) (hbal : isBalanced H δ)
    (hTM : T < 2 ^ n) (hδM : 12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ ≤ 1)
    (hδN : 4 * ((2 ^ n : Nat) : ℝ) ≤ δ * (N : ℝ))
    {r : Nat} (hr : r < T) {τ : RawTab T N n} (hτ : τ ∈ TR T hN n H r) :
    (∑ xy : Fin N × (Fin n → Bool), euVecR T hN n H r (⟨τ, V3Mode.active⟩, xy) ^ 2 = 1 / ((TR T hN n H r).card : ℝ)) ∧
    (∑ xy : Fin N × (Fin n → Bool), evVecR T hN n H r (⟨τ, V3Mode.active⟩, xy) ^ 2 = 1 / ((TR T hN n H r).card : ℝ)) ∧
    (1 ≤ r → ∑ xy : Fin N × (Fin n → Bool), ec1VecR T hN n H r (⟨τ, V3Mode.active⟩, xy) ^ 2 = 1 / ((TR T hN n H r).card : ℝ)) ∧
    (1 ≤ r → ∑ xy : Fin N × (Fin n → Bool), ec0VecR T hN n H r (⟨τ, V3Mode.active⟩, xy) ^ 2 = 1 / ((TR T hN n H r).card : ℝ)) := by
  have hbd := balanced_table_bounds hT hN hTM h2TN hδ_pos hδM hδN hbal
  rcases hbd with ⟨_, hTR_pos, hper_tau, _⟩
  rcases (Finset.mem_filter.mp hτ).2 with ⟨hv, hreq, _⟩
  have hTR_pos_r : (0 : ℝ) < ((TR T hN n H r).card : ℝ) := by exact_mod_cast hTR_pos r (by omega)
  have hNr_pos : (0 : ℝ) < ((N - r : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < N - r)
  have hnc_pos : (0 : ℝ) < ((ncSet H τ).card : ℝ) := by exact_mod_cast (hper_tau r (by omega) τ hτ).2.1
  have hnc_add := ncSet_add_collSet_card H hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `euVecR`
    rw [Fintype.sum_prod_type]
    have hx : ∀ x : Fin N, ∑ y : Fin n → Bool, euVecR T hN n H r (⟨τ, V3Mode.active⟩, x, y) ^ 2 =
        if ¬ memTabX τ x then 1 / (((TR T hN n H r).card : ℝ) * ((N - r : Nat) : ℝ)) else 0 := by
      intro x; by_cases hnx : ¬ memTabX τ x
      · rw [if_pos hnx, Finset.sum_eq_single (zeroY n)]
        · unfold euVecR; rw [if_pos ⟨rfl, hτ, hnx, rfl⟩, div_pow, one_pow, Real.sq_sqrt (by positivity)]
        · intro y _ hy; unfold euVecR; rw [if_neg (by tauto)]; ring
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hnx]; apply Finset.sum_eq_zero; intro y _
        unfold euVecR; rw [if_neg (by tauto)]; ring
    simp_rw [hx, ← Finset.sum_filter, Finset.sum_const, card_unqueried_eq hv, hreq, nsmul_eq_mul]
    field_simp [ne_of_gt hTR_pos_r, ne_of_gt hNr_pos]; ring
  · -- `evVecR`
    rw [Fintype.sum_prod_type]
    have hx : ∀ x : Fin N, ∑ y : Fin n → Bool, evVecR T hN n H r (⟨τ, V3Mode.active⟩, x, y) ^ 2 =
        if x ∈ ncSet H τ then 1 / (((TR T hN n H r).card : ℝ) * ((ncSet H τ).card : ℝ)) else 0 := by
      intro x; by_cases hxnc : x ∈ ncSet H τ
      · rw [if_pos hxnc, Finset.sum_eq_single (H x)]
        · unfold evVecR; rw [if_pos ⟨rfl, hτ, hxnc, rfl⟩, div_pow, one_pow, Real.sq_sqrt (by positivity)]
        · intro y _ hy; unfold evVecR; rw [if_neg (by tauto)]; ring
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hxnc]; apply Finset.sum_eq_zero; intro y _
        unfold evVecR; rw [if_neg (by tauto)]; ring
    simp_rw [hx, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun x : Fin N => x ∈ ncSet H τ) = ncSet H τ := by ext x; simp
    rw [hf, Finset.sum_const, nsmul_eq_mul]; field_simp [ne_of_gt hTR_pos_r, ne_of_gt hnc_pos]; ring
  · -- `ec1VecR`
    intro hr1
    have hc_pos : (0 : ℝ) < ((collSet H τ).card : ℝ) := by exact_mod_cast (hper_tau r (by omega) τ hτ).1 hr1
    rw [Fintype.sum_prod_type]
    have hx : ∀ x : Fin N, ∑ y : Fin n → Bool, ec1VecR T hN n H r (⟨τ, V3Mode.active⟩, x, y) ^ 2 =
        if x ∈ collSet H τ then 1 / (((TR T hN n H r).card : ℝ) * ((collSet H τ).card : ℝ)) else 0 := by
      intro x; by_cases hxco : x ∈ collSet H τ
      · rw [if_pos hxco, Finset.sum_eq_single (H x)]
        · unfold ec1VecR; rw [if_pos ⟨rfl, hτ, hxco, rfl⟩, div_pow, one_pow, Real.sq_sqrt (by positivity)]
        · intro y _ hy; unfold ec1VecR; rw [if_neg (by tauto)]; ring
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hxco]; apply Finset.sum_eq_zero; intro y _
        unfold ec1VecR; rw [if_neg (by tauto)]; ring
    simp_rw [hx, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun x : Fin N => x ∈ collSet H τ) = collSet H τ := by ext x; simp
    rw [hf, Finset.sum_const, nsmul_eq_mul]; field_simp [ne_of_gt hTR_pos_r, ne_of_gt hc_pos]; ring
  · -- `ec0VecR`
    intro hr1
    have hc_pos : (0 : ℝ) < ((collSet H τ).card : ℝ) := by exact_mod_cast (hper_tau r (by omega) τ hτ).1 hr1
    have hp_nn : 0 ≤ pTab H τ := by unfold pTab; positivity
    have h1mp_nn : 0 ≤ 1 - pTab H τ := by
      unfold pTab; rw [sub_nonneg, hreq, div_le_one hNr_pos]
      have : (collSet H τ).card ≤ N - r := by rw [← hreq]; omega
      exact_mod_cast this
    rw [Fintype.sum_prod_type]
    have hx : ∀ x : Fin N, ∑ y : Fin n → Bool, ec0VecR T hN n H r (⟨τ, V3Mode.active⟩, x, y) ^ 2 =
        (if x ∈ ncSet H τ then pTab H τ / (((TR T hN n H r).card : ℝ) * ((ncSet H τ).card : ℝ)) else 0) +
        (if x ∈ collSet H τ then (1 - pTab H τ) / (((TR T hN n H r).card : ℝ) * ((collSet H τ).card : ℝ)) else 0) := by
      intro x
      have hdisj : x ∈ ncSet H τ → x ∉ collSet H τ := by
        intro h; simp only [ncSet, collSet, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; tauto
      rw [Finset.sum_eq_single (zeroY n)]
      · unfold ec0VecR; rw [if_pos ⟨rfl, hτ, rfl⟩]
        by_cases hxnc : x ∈ ncSet H τ
        · rw [if_pos hxnc, if_pos hxnc, if_neg (hdisj hxnc), add_zero, div_pow, Real.sq_sqrt hp_nn, Real.sq_sqrt (by positivity)]
        · by_cases hxco : x ∈ collSet H τ
          · rw [if_neg hxnc, if_pos hxco, if_neg hxnc, if_pos hxco, zero_add, div_pow, neg_sq,
                Real.sq_sqrt h1mp_nn, Real.sq_sqrt (by positivity)]
          · rw [if_neg hxnc, if_neg hxco, if_neg hxnc, if_neg hxco]; ring
      · intro y _ hy; unfold ec0VecR; rw [if_neg (by tauto)]; ring
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hx, Finset.sum_add_distrib, ← Finset.sum_filter]
    have hf1 : Finset.univ.filter (fun x : Fin N => x ∈ ncSet H τ) = ncSet H τ := by ext x; simp
    have hf2 : Finset.univ.filter (fun x : Fin N => x ∈ collSet H τ) = collSet H τ := by ext x; simp
    rw [hf1, hf2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    field_simp [ne_of_gt hTR_pos_r, ne_of_gt hnc_pos, ne_of_gt hc_pos]; ring

/-- **Transfer 1 (`xorSlice H`):** For any `δ`-balanced `H` and normalized `V3State` with
    `st.c1 0 = st.c0 0 = st.ic 0 = 0`, `xorSlice H` matches `oracleV3State (v3Prob (2^n))`
    within `L²` distance `3 * √(12 * T * 2^n * δ)`! -/
theorem xorSlice_v3Embed_dist_le {T N n : Nat} (hT : 2 ≤ T) (hN : 1 ≤ N) (h2TN : 2 * T < N)
    {δ : ℝ} (hδ_pos : 0 < δ) (H : Fin N → (Fin n → Bool)) (hbal : isBalanced H δ)
    (hTM : T < 2 ^ n) (hδM : 12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ ≤ 1)
    (hδN : 4 * ((2 ^ n : Nat) : ℝ) ≤ δ * (N : ℝ))
    (st : V3State) (h0 : st.c1 0 = 0 ∧ st.c0 0 = 0 ∧ st.ic 0 = 0) (hnorm : v3NormSq T st ≤ 1) :
    vecDist (xorSlice H (v3Embed T hN n H st))
        (v3Embed T hN n H (oracleV3State (v3Prob (2 ^ n)) st)) ≤
      3 * Real.sqrt (12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ) := by
  have hbd := balanced_table_bounds hT hN hTM h2TN hδ_pos hδM hδN hbal
  rcases hbd with ⟨_, _, hper_tau, _⟩
  set M : Nat := 2 ^ n
  set ε : ℝ := 6 * (T : ℝ) * (M : ℝ) * δ
  have hε_nn : 0 ≤ ε := by positivity
  let Δc : RawTab T N n → ℝ := fun τ => Real.sqrt (1 - pTab H τ) - Real.sqrt (1 - v3Prob M τ.r.val)
  let Δs : RawTab T N n → ℝ := fun τ => Real.sqrt (pTab H τ) - Real.sqrt (v3Prob M τ.r.val)
  let eU : V3Idx T N n → ℂ := fun p =>
    Complex.ofReal (if p.1.tab.r.val < T then (Δc p.1.tab * st.v p.1.tab.r.val + Δs p.1.tab * st.c1 p.1.tab.r.val) * euVecR T hN n H p.1.tab.r.val p else 0)
  let eV : V3Idx T N n → ℂ := fun p =>
    Complex.ofReal (if p.1.tab.r.val < T then (Δc p.1.tab * st.u p.1.tab.r.val + Δs p.1.tab * st.c0 p.1.tab.r.val) * evVecR T hN n H p.1.tab.r.val p else 0)
  let eC1 : V3Idx T N n → ℂ := fun p =>
    Complex.ofReal (if p.1.tab.r.val < T then (Δs p.1.tab * st.u p.1.tab.r.val - Δc p.1.tab * st.c0 p.1.tab.r.val) * ec1VecR T hN n H p.1.tab.r.val p else 0)
  let eC0 : V3Idx T N n → ℂ := fun p =>
    Complex.ofReal (if p.1.tab.r.val < T then (Δs p.1.tab * st.v p.1.tab.r.val - Δc p.1.tab * st.c1 p.1.tab.r.val) * ec0VecR T hN n H p.1.tab.r.val p else 0)
  -- Step 1: Exact pointwise decomposition of `xorSlice H (v3Embed st) - v3Embed (oracleV3State st)`:
  have hdecomp : (fun p => xorSlice H (v3Embed T hN n H st) p -
      v3Embed T hN n H (oracleV3State (v3Prob M) st) p) =
      (fun p => (eU p + eV p) + (eC1 p + eC0 p)) := by
    funext ⟨a, x, y⟩
    simp only [xorSlice, v3Embed, eU, eV, eC1, eC0, ← Complex.ofReal_sub, ← Complex.ofReal_add]
    congr 1
    unfold v3EmbedR oracleV3State; dsimp only
    set r := a.tab.r.val
    by_cases hr : r < T
    · rw [if_pos hr, if_pos hr, if_pos hr, if_pos hr, if_pos hr, if_pos hr]
      by_cases hτ : a.tab ∈ TR T hN n H r
      · have hloc := xorSlice_basis_pointwise hT hN h2TN hδ_pos H hbal hTM hδM hδN r hr a x y hτ
        dsimp only at hloc
        by_cases hr0 : r = 0
        · have hTR0 := TR_zero_eq_singleton T hN n H
          have hcoll0 : (collSet H a.tab).card = 0 := by
            rcases (Finset.mem_filter.mp hτ).2 with ⟨hv, hreq, hH⟩
            rw [collSet_card_eq H hv hH]
            apply Finset.sum_eq_zero; intro i hi; simp [hreq, hr0] at hi
          have hpt0 : pTab H a.tab = 0 := by unfold pTab; rw [hcoll0]; simp
          have hvp0 : v3Prob M 0 = 0 := by unfold v3Prob; simp
          have hΔc0 : Δc a.tab = 0 := by simp [Δc, r, hr0, hpt0, hvp0]
          have hΔs0 : Δs a.tab = 0 := by simp [Δs, r, hr0, hpt0, hvp0]
          rw [hloc.1, hloc.2.1, hloc.2.2.2.2]
          simp only [hr0, h0.1, h0.2.1, h0.2.2, hpt0, hvp0, Real.sqrt_zero, sub_zero, Real.sqrt_one]
          simp only [Δc, Δs, show a.tab.r.val = 0 from hr0, hpt0, hvp0, Real.sqrt_zero, sub_zero, Real.sqrt_one]
          ring
        · have hr1 : 1 ≤ r := by omega
          rw [hloc.1, hloc.2.1, hloc.2.2.1 hr1, hloc.2.2.2.1 hr1, hloc.2.2.2.2]
          simp only [Δc, Δs]; ring
      · have h0b : ∀ y0 : Fin n → Bool,
            euVecR T hN n H r (a, x, y0) = 0 ∧ evVecR T hN n H r (a, x, y0) = 0 ∧
            ec1VecR T hN n H r (a, x, y0) = 0 ∧ ec0VecR T hN n H r (a, x, y0) = 0 ∧
            eicVecR T hN n H r (a, x, y0) = 0 := by
          intro y0; refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · unfold euVecR; rw [if_neg (by tauto)]
          · unfold evVecR; rw [if_neg (by tauto)]
          · unfold ec1VecR; rw [if_neg (by tauto)]
          · unfold ec0VecR; rw [if_neg (by tauto)]
          · unfold eicVecR; cases a.mode <;> simp [hτ]
        rcases h0b y with ⟨b1, b2, b3, b4, b5⟩
        rcases h0b (fun k => xor (y k) (H x k)) with ⟨c1, c2, c3, c4, c5⟩
        rw [b1, b2, b3, b4, b5, c1, c2, c3, c4, c5]; ring
    · rw [if_neg hr, if_neg hr, if_neg hr, if_neg hr, if_neg hr, if_neg hr]; ring
  -- Step 2: Generic helper bounding `vecNormSq` of any `a_τ * basisVec` error term:
  have hΔ_bd : ∀ r < T, ∀ τ ∈ TR T hN n H r, |Δc τ| ≤ ε ∧ |Δs τ| ≤ ε := by
    intro r hr τ hτ
    have hreq : τ.r.val = r := (Finset.mem_filter.mp hτ).2.2.1
    have hrM : r ≤ M := le_of_lt (lt_trans hr hTM)
    have hvp : v3Prob M r = (r : ℝ) / (M : ℝ) := by
      unfold v3Prob
      exact min_eq_left ((div_le_one (by positivity : (0 : ℝ) < (M : ℝ))).mpr (by exact_mod_cast hrM))
    have hp := hper_tau r (by omega) τ hτ
    refine ⟨?_, ?_⟩
    · simp only [Δc, hreq, hvp]; exact hp.2.2.2.2.1
    · simp only [Δs, hreq, hvp]; exact hp.2.2.2.1
  have hsum_active : ∀ (coeff : RawTab T N n → ℝ) (basis : Nat → V3Idx T N n → ℝ)
      (hzero_mode : ∀ r p, p.1.mode ≠ V3Mode.active → basis r p = 0)
      (hzero_notTR : ∀ r p, p.1.tab ∉ TR T hN n H r → basis r p = 0)
      (hsq_bound : ∀ r < T, ∀ τ ∈ TR T hN n H r,
        coeff τ ^ 2 * (∑ xy : Fin N × (Fin n → Bool), basis r (⟨τ, V3Mode.active⟩, xy) ^ 2) ≤
          2 * ε ^ 2 * (st.u r ^ 2 + st.v r ^ 2 + st.c1 r ^ 2 + st.c0 r ^ 2) / ((TR T hN n H r).card : ℝ)),
      vecNormSq (fun p => Complex.ofReal (if p.1.tab.r.val < T then coeff p.1.tab * basis p.1.tab.r.val p else 0)) ≤
        2 * ε ^ 2 * v3NormSq T st := by
    intro coeff basis hzm hzn hsb
    unfold vecNormSq
    have hpt : ∀ p : V3Idx T N n,
        ‖Complex.ofReal (if p.1.tab.r.val < T then coeff p.1.tab * basis p.1.tab.r.val p else 0)‖ ^ 2 =
        if p.1.tab.r.val < T ∧ p.1.mode = V3Mode.active ∧ p.1.tab ∈ TR T hN n H p.1.tab.r.val then
          coeff p.1.tab ^ 2 * basis p.1.tab.r.val p ^ 2
        else 0 := by
      intro p
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      by_cases hr : p.1.tab.r.val < T
      · rw [if_pos hr]
        by_cases hm : p.1.mode = V3Mode.active
        · by_cases htr : p.1.tab ∈ TR T hN n H p.1.tab.r.val
          · rw [if_pos ⟨hr, hm, htr⟩, mul_pow]
          · rw [if_neg (by tauto), hzn _ _ htr]; ring
        · rw [if_neg (by tauto), hzm _ _ hm]; ring
      · rw [if_neg hr, if_neg (by tauto)]; ring
    simp_rw [hpt]
    rw [Fintype.sum_prod_type]
    have ha : ∀ a : V3Anc T N n,
        ∑ xy : Fin N × (Fin n → Bool),
          (if a.tab.r.val < T ∧ a.mode = V3Mode.active ∧ a.tab ∈ TR T hN n H a.tab.r.val then
            coeff a.tab ^ 2 * basis a.tab.r.val (a, xy) ^ 2 else 0) =
        if a.tab.r.val < T ∧ a.mode = V3Mode.active ∧ a.tab ∈ TR T hN n H a.tab.r.val then
          coeff a.tab ^ 2 * ∑ xy : Fin N × (Fin n → Bool), basis a.tab.r.val (⟨a.tab, V3Mode.active⟩, xy) ^ 2
        else 0 := by
      intro a
      split_ifs with hc
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro xy _
        cases a; simp only at hc ⊢; rw [hc.2.1]
      · simp
    simp_rw [ha, ← Finset.sum_filter]
    -- Re-index over `(r ∈ range T, τ ∈ TR H r)`:
    have hreidx :
        ∑ a ∈ Finset.univ.filter (fun a : V3Anc T N n => a.tab.r.val < T ∧ a.mode = V3Mode.active ∧ a.tab ∈ TR T hN n H a.tab.r.val),
          coeff a.tab ^ 2 * ∑ xy : Fin N × (Fin n → Bool), basis a.tab.r.val (⟨a.tab, V3Mode.active⟩, xy) ^ 2 =
        ∑ r ∈ Finset.range T, ∑ τ ∈ TR T hN n H r,
          coeff τ ^ 2 * ∑ xy : Fin N × (Fin n → Bool), basis r (⟨τ, V3Mode.active⟩, xy) ^ 2 := by
      rw [← Finset.sum_sigma (Finset.range T) (fun r => TR T hN n H r)
        (fun q => coeff q.2 ^ 2 * ∑ xy : Fin N × (Fin n → Bool), basis q.1 (⟨q.2, V3Mode.active⟩, xy) ^ 2)]
      symm
      apply Finset.sum_bij (fun (q : (_ : Nat) × RawTab T N n) _ => ⟨q.2, V3Mode.active⟩)
      · intro q hq; rcases Finset.mem_sigma.mp hq with ⟨h1, h2⟩
        have hreq : q.2.r.val = q.1 := (Finset.mem_filter.mp h2).2.2.1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact ⟨by rw [hreq]; exact Finset.mem_range.mp h1, by rw [hreq]; exact h2⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        have hτ : q₁.2 = q₂.2 := congrArg V3Anc.tab heq
        have hr1 : q₁.2.r.val = q₁.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq₁).2).2.2.1
        have hr2 : q₂.2.r.val = q₂.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq₂).2).2.2.1
        cases q₁; cases q₂; simp only at hτ hr1 hr2
        have hr : _ = _ := hr1.symm.trans (congrArg (fun τ : RawTab T N n => τ.r.val) hτ |>.trans hr2)
        subst hr; subst hτ; rfl
      · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ⟨⟨a.tab.r.val, a.tab⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ha.1, ha.2.2⟩,
          by cases a; simp only at ha; rw [ha.2.1]⟩
      · intro q hq
        have hreq : q.2.r.val = q.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2.2.1
        simp only [hreq]
    rw [hreidx]
    calc ∑ r ∈ Finset.range T, ∑ τ ∈ TR T hN n H r,
            coeff τ ^ 2 * ∑ xy : Fin N × (Fin n → Bool), basis r (⟨τ, V3Mode.active⟩, xy) ^ 2
        ≤ ∑ r ∈ Finset.range T, ∑ _τ ∈ TR T hN n H r,
            (2 * ε ^ 2 * (st.u r ^ 2 + st.v r ^ 2 + st.c1 r ^ 2 + st.c0 r ^ 2) / ((TR T hN n H r).card : ℝ)) := by
          apply Finset.sum_le_sum; intro r hr
          exact Finset.sum_le_sum (fun τ hτ => hsb r (Finset.mem_range.mp hr) τ hτ)
      _ = ∑ r ∈ Finset.range T, 2 * ε ^ 2 * (st.u r ^ 2 + st.v r ^ 2 + st.c1 r ^ 2 + st.c0 r ^ 2) := by
          apply Finset.sum_congr rfl; intro r hr
          rw [Finset.sum_const, nsmul_eq_mul]
          have hpos : (0 : ℝ) < ((TR T hN n H r).card : ℝ) := by
            have := (balanced_table_bounds hT hN hTM h2TN hδ_pos hδM hδN hbal).2.1 r (by have := Finset.mem_range.mp hr; omega)
            exact_mod_cast this
          exact mul_div_cancel₀ _ (ne_of_gt hpos)
      _ = 2 * ε ^ 2 * ∑ r ∈ Finset.range T, (st.u r ^ 2 + st.v r ^ 2 + st.c1 r ^ 2 + st.c0 r ^ 2) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * ε ^ 2 * v3NormSq T st := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          unfold v3NormSq
          have h1 : Finset.range T ⊆ Finset.range (T + 1) := Finset.range_mono (Nat.le_succ T)
          calc ∑ r ∈ Finset.range T, (st.u r ^ 2 + st.v r ^ 2 + st.c1 r ^ 2 + st.c0 r ^ 2)
              ≤ ∑ r ∈ Finset.range T, (st.u r ^ 2 + st.v r ^ 2 + st.c1 r ^ 2 + st.c0 r ^ 2 + st.ic r ^ 2) :=
                Finset.sum_le_sum (fun r _ => by linarith [sq_nonneg (st.ic r)])
            _ ≤ ∑ r ∈ Finset.range (T + 1), (st.u r ^ 2 + st.v r ^ 2 + st.c1 r ^ 2 + st.c0 r ^ 2 + st.ic r ^ 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg h1 (fun r _ _ => by positivity)
  have h2ab : ∀ a b x y : ℝ, |a| ≤ ε → |b| ≤ ε → (a * x + b * y) ^ 2 ≤ 2 * ε ^ 2 * (x ^ 2 + y ^ 2) := by
    intro a b x y ha hb
    have ha2 : a ^ 2 ≤ ε ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hb2 : b ^ 2 ≤ ε ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have h1 : (a * x + b * y) ^ 2 ≤ 2 * (a ^ 2 * x ^ 2 + b ^ 2 * y ^ 2) := by nlinarith [sq_nonneg (a * x - b * y)]
    have h2 : a ^ 2 * x ^ 2 ≤ ε ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right ha2 (sq_nonneg _)
    have h3 : b ^ 2 * y ^ 2 ≤ ε ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_right hb2 (sq_nonneg _)
    linarith only [h1, h2, h3]
  have h2ab_sub : ∀ a b x y : ℝ, |a| ≤ ε → |b| ≤ ε → (a * x - b * y) ^ 2 ≤ 2 * ε ^ 2 * (x ^ 2 + y ^ 2) := by
    intro a b x y ha hb
    simpa [sub_eq_add_neg, neg_mul] using h2ab a (-b) x y ha (by rwa [abs_neg])
  -- Bound each of the 4 error norms `≤ √(2 ε² * 1)`:
  have hbd_eU : vecNormSq eU ≤ 2 * ε ^ 2 := by
    refine le_trans (hsum_active (fun τ => Δc τ * st.v τ.r.val + Δs τ * st.c1 τ.r.val)
      (euVecR T hN n H) (fun _ _ h => by unfold euVecR; rw [if_neg (fun c => h c.1)])
      (fun _ _ h => by unfold euVecR; rw [if_neg (fun c => h c.2.1)]) ?_) (by nlinarith only [hnorm, sq_nonneg ε])
    intro r hr τ hτ; dsimp only
    have hreq : τ.r.val = r := (Finset.mem_filter.mp hτ).2.2.1
    rw [(table_local_norms hT hN h2TN hδ_pos H hbal hTM hδM hδN hr hτ).1, mul_one_div, hreq]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hΔ := hΔ_bd r hr τ hτ
    have h1 := h2ab (Δc τ) (Δs τ) (st.v r) (st.c1 r) hΔ.1 hΔ.2
    have hnn : 0 ≤ 2 * ε ^ 2 * (st.u r ^ 2 + st.c0 r ^ 2) :=
      mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith only [h1, hnn]
  have hbd_eV : vecNormSq eV ≤ 2 * ε ^ 2 := by
    refine le_trans (hsum_active (fun τ => Δc τ * st.u τ.r.val + Δs τ * st.c0 τ.r.val)
      (evVecR T hN n H) (fun _ _ h => by unfold evVecR; rw [if_neg (fun c => h c.1)])
      (fun _ _ h => by unfold evVecR; rw [if_neg (fun c => h c.2.1)]) ?_) (by nlinarith only [hnorm, sq_nonneg ε])
    intro r hr τ hτ; dsimp only
    have hreq : τ.r.val = r := (Finset.mem_filter.mp hτ).2.2.1
    rw [(table_local_norms hT hN h2TN hδ_pos H hbal hTM hδM hδN hr hτ).2.1, mul_one_div, hreq]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hΔ := hΔ_bd r hr τ hτ
    have h1 := h2ab (Δc τ) (Δs τ) (st.u r) (st.c0 r) hΔ.1 hΔ.2
    have hnn : 0 ≤ 2 * ε ^ 2 * (st.v r ^ 2 + st.c1 r ^ 2) :=
      mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith only [h1, hnn]
  have hbd_eC1 : vecNormSq eC1 ≤ 2 * ε ^ 2 := by
    refine le_trans (hsum_active (fun τ => Δs τ * st.u τ.r.val - Δc τ * st.c0 τ.r.val)
      (ec1VecR T hN n H) (fun _ _ h => by unfold ec1VecR; rw [if_neg (fun c => h c.1)])
      (fun _ _ h => by unfold ec1VecR; rw [if_neg (fun c => h c.2.1)]) ?_) (by nlinarith only [hnorm, sq_nonneg ε])
    intro r hr τ hτ; dsimp only
    have hreq : τ.r.val = r := (Finset.mem_filter.mp hτ).2.2.1
    by_cases hr0 : r = 0
    · subst hr0
      have hcoll0 : (collSet H τ).card = 0 := by
        rcases (Finset.mem_filter.mp hτ).2 with ⟨hv, _, hH⟩
        rw [collSet_card_eq H hv hH]; apply Finset.sum_eq_zero; intro i hi; simp [hreq] at hi
      have hpt0 : pTab H τ = 0 := by unfold pTab; rw [hcoll0]; simp
      have hvp0 : v3Prob M 0 = 0 := by unfold v3Prob; simp
      have hcoef0 : Δs τ * st.u τ.r.val - Δc τ * st.c0 τ.r.val = 0 := by
        simp [Δs, Δc, hreq, hpt0, hvp0, h0.2.1]
      rw [hcoef0, zero_pow (by norm_num), zero_mul]
      exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
        (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)))
        (Nat.cast_nonneg _)
    · rw [(table_local_norms hT hN h2TN hδ_pos H hbal hTM hδM hδN hr hτ).2.2.1 (by omega), mul_one_div, hreq]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hΔ := hΔ_bd r hr τ hτ
      have h1 := h2ab_sub (Δs τ) (Δc τ) (st.u r) (st.c0 r) hΔ.2 hΔ.1
      have hnn : 0 ≤ 2 * ε ^ 2 * (st.v r ^ 2 + st.c1 r ^ 2) :=
        mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      linarith only [h1, hnn]
  have hbd_eC0 : vecNormSq eC0 ≤ 2 * ε ^ 2 := by
    refine le_trans (hsum_active (fun τ => Δs τ * st.v τ.r.val - Δc τ * st.c1 τ.r.val)
      (ec0VecR T hN n H) (fun _ _ h => by unfold ec0VecR; rw [if_neg (fun c => h c.1)])
      (fun _ _ h => by unfold ec0VecR; rw [if_neg (fun c => h c.2.1)]) ?_) (by nlinarith only [hnorm, sq_nonneg ε])
    intro r hr τ hτ; dsimp only
    have hreq : τ.r.val = r := (Finset.mem_filter.mp hτ).2.2.1
    by_cases hr0 : r = 0
    · subst hr0
      have hcoll0 : (collSet H τ).card = 0 := by
        rcases (Finset.mem_filter.mp hτ).2 with ⟨hv, _, hH⟩
        rw [collSet_card_eq H hv hH]; apply Finset.sum_eq_zero; intro i hi; simp [hreq] at hi
      have hpt0 : pTab H τ = 0 := by unfold pTab; rw [hcoll0]; simp
      have hvp0 : v3Prob M 0 = 0 := by unfold v3Prob; simp
      have hcoef0 : Δs τ * st.v τ.r.val - Δc τ * st.c1 τ.r.val = 0 := by
        simp [Δs, Δc, hreq, hpt0, hvp0, h0.1]
      rw [hcoef0, zero_pow (by norm_num), zero_mul]
      exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
        (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)))
        (Nat.cast_nonneg _)
    · rw [(table_local_norms hT hN h2TN hδ_pos H hbal hTM hδM hδN hr hτ).2.2.2 (by omega), mul_one_div, hreq]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hΔ := hΔ_bd r hr τ hτ
      have h1 := h2ab_sub (Δs τ) (Δc τ) (st.v r) (st.c1 r) hΔ.2 hΔ.1
      have hnn : 0 ≤ 2 * ε ^ 2 * (st.u r ^ 2 + st.c0 r ^ 2) :=
        mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      linarith only [h1, hnn]
  -- Combine 4 error norms via triangle inequality: `4 * √(2 ε²) ≤ 3 * √(12 * T * M * δ)`:
  have h1 : vecNorm eU ≤ Real.sqrt (2 * ε ^ 2) := Real.sqrt_le_sqrt hbd_eU
  have h2 : vecNorm eV ≤ Real.sqrt (2 * ε ^ 2) := Real.sqrt_le_sqrt hbd_eV
  have h3 : vecNorm eC1 ≤ Real.sqrt (2 * ε ^ 2) := Real.sqrt_le_sqrt hbd_eC1
  have h4 : vecNorm eC0 ≤ Real.sqrt (2 * ε ^ 2) := Real.sqrt_le_sqrt hbd_eC0
  have htri : vecDist (xorSlice H (v3Embed T hN n H st))
      (v3Embed T hN n H (oracleV3State (v3Prob M) st)) ≤ 4 * Real.sqrt (2 * ε ^ 2) := by
    unfold vecDist; rw [hdecomp]
    have ha := vecNorm_add_le (fun p => eU p + eV p) (fun p => eC1 p + eC0 p)
    have hb := vecNorm_add_le eU eV
    have hc := vecNorm_add_le eC1 eC0
    linarith only [ha, hb, hc, h1, h2, h3, h4]
  set z : ℝ := 12 * (T : ℝ) * (M : ℝ) * δ
  have hz_nn : 0 ≤ z := by positivity
  have hsq_le : (4 * Real.sqrt (2 * ε ^ 2)) ^ 2 ≤ (3 * Real.sqrt z) ^ 2 := by
    rw [mul_pow (4 : ℝ), Real.sq_sqrt (by positivity), mul_pow (3 : ℝ), Real.sq_sqrt hz_nn]
    have hεz : 2 * ε = z := by simp only [ε, z]; ring
    have hz2 : z ^ 2 ≤ z := by nlinarith only [hz_nn, hδM]
    nlinarith only [hεz, hz2, hz_nn]
  have h4_le : 4 * Real.sqrt (2 * ε ^ 2) ≤ 3 * Real.sqrt z := by
    calc 4 * Real.sqrt (2 * ε ^ 2)
        = Real.sqrt ((4 * Real.sqrt (2 * ε ^ 2)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((3 * Real.sqrt z) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = 3 * Real.sqrt z := Real.sqrt_sq (by positivity)
  exact le_trans htri h4_le

/-! #### Transfer 2: `v3BufUnitary` on `v3Embed H st` (EXACT `= 0` error!) -/

theorem v3BufUnitary_v3Embed_eq {T N n : Nat} (_hT : 2 ≤ T) (hN : 1 ≤ N) (_h2TN : 2 * T < N)
    {δ : ℝ} (_hδ_pos : 0 < δ) (H : Fin N → (Fin n → Bool)) (_hbal : isBalanced H δ)
    (_hTM : T < 2 ^ n) (_hδM : 12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ ≤ 1)
    (_hδN : 4 * ((2 ^ n : Nat) : ℝ) ≤ δ * (N : ℝ))
    {t_alg : Nat} (_ht1 : 1 ≤ t_alg) (htT : t_alg < T) (η : Nat → Nat → ℝ) (st : V3State)
    (hsupp : ∀ r, t_alg ≤ r → st.u r = 0 ∧ st.v r = 0 ∧ st.c1 r = 0 ∧ st.c0 r = 0 ∧ st.ic r = 0)
    (h0 : st.c1 0 = 0 ∧ st.c0 0 = 0 ∧ st.ic 0 = 0)
    (hu_par : ∀ r, r % 2 ≠ t_alg % 2 → st.u r = 0 ∧ st.c0 r = 0)
    (hv_par : ∀ r, r % 2 = t_alg % 2 → st.v r = 0 ∧ st.c1 r = 0)
    (hic_z : ∀ r, st.ic r = 0) :
    matMulVec (v3BufUnitary T hN n η t_alg) (v3Embed T hN n H st) =
      v3Embed T hN n H (bufV3State η t_alg st) := by
  funext p
  unfold matMulVec v3BufUnitary
  rw [ortho2DMat_mulVec]
  -- Evaluate inner products `⟨bufVecA k, v3Embed st⟩` and `⟨bufVecB k, v3Embed st⟩` for every `k : BufKey`:
  have hinnerB : ∀ k : BufKey T N n hN t_alg,
      ∑ q : V3Idx T N n, (bufVecB hN t_alg k q : ℂ) * v3Embed T hN n H st q = 0 := by
    intro k; apply Finset.sum_eq_zero; intro q _
    unfold bufVecB
    split_ifs with hq
    · have hv0 : v3Embed T hN n H st q = 0 := by
        unfold v3Embed v3EmbedR; simp only [Complex.ofReal_eq_zero]
        split_ifs with hr
        · have hm : q.1.mode = V3Mode.idle k.val.2.1 k.val.2.2 := by rw [hq.1]
          have h1 : euVecR T hN n H q.1.tab.r.val q = 0 := by unfold euVecR; simp [hm]
          have h2 : evVecR T hN n H q.1.tab.r.val q = 0 := by unfold evVecR; simp [hm]
          have h3 : ec1VecR T hN n H q.1.tab.r.val q = 0 := by unfold ec1VecR; simp [hm]
          have h4 : ec0VecR T hN n H q.1.tab.r.val q = 0 := by unfold ec0VecR; simp [hm]
          rw [h1, h2, h3, h4, hic_z]; ring
        · rfl
      rw [hv0, mul_zero]
    · simp
  have hinnerA : ∀ k : BufKey T N n hN t_alg,
      ∑ q : V3Idx T N n, (bufVecA hN t_alg k q : ℂ) * v3Embed T hN n H st q =
        Complex.ofReal (if k.val.1 ∈ TR T hN n H k.val.1.r.val ∧ k.val.2.1 ∈ collSet H k.val.1 ∧ k.val.2.2 = H k.val.2.1 then
          st.c1 k.val.1.r.val / Real.sqrt (((TR T hN n H k.val.1.r.val).card : ℝ) * ((collSet H k.val.1).card : ℝ))
        else 0) := by
    intro k
    let p₀ : V3Idx T N n := (⟨k.val.1, V3Mode.active⟩, k.val.2.1, k.val.2.2)
    rw [Finset.sum_eq_single p₀]
    · unfold bufVecA; rw [if_pos rfl, Complex.ofReal_one, one_mul]
      unfold v3Embed; congr 1
      unfold v3EmbedR; dsimp only [p₀]
      have hrT : k.val.1.r.val < T := by have := k.property.2.2.1; omega
      have hpar : k.val.1.r.val % 2 ≠ t_alg % 2 := k.property.2.2.2.1
      rw [if_pos hrT, (hu_par _ hpar).1, (hu_par _ hpar).2, hic_z]
      have hev0 : evVecR T hN n H k.val.1.r.val p₀ = 0 := by
        unfold evVecR; dsimp only [p₀]
        rw [if_neg]; rintro ⟨_, _, hxnc, hy⟩
        simp only [ncSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxnc
        exact hxnc.2 (hy ▸ k.property.2.2.2.2.2)
      rw [hev0]
      unfold ec1VecR; dsimp only [p₀]
      by_cases hcond : k.val.1 ∈ TR T hN n H k.val.1.r.val ∧ k.val.2.1 ∈ collSet H k.val.1 ∧ k.val.2.2 = H k.val.2.1
      · rw [if_pos ⟨rfl, hcond.1, hcond.2.1, hcond.2.2⟩, if_pos hcond]; ring
      · rw [if_neg (by tauto), if_neg hcond]; ring
    · intro q _ hq; unfold bufVecA; rw [if_neg hq]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinnerB, hinnerA, mul_zero, add_zero]
  -- Now evaluate at `p`: case split on `p.1.mode` (`active`, `idle`, `readout`)!
  rcases p with ⟨⟨τ, m⟩, x, y⟩
  cases m with
  | active =>
    have hB0 : ∀ k : BufKey T N n hN t_alg, bufVecB hN t_alg k (⟨τ, V3Mode.active⟩, x, y) = 0 := by
      intro k; unfold bufVecB; rw [if_neg]; intro h; have := congrArg V3Anc.mode h.1; cases this
    simp_rw [hB0, Complex.ofReal_zero, mul_zero, add_zero]
    by_cases hkey : validTab hN τ ∧ 1 ≤ τ.r.val ∧ τ.r.val ≤ t_alg ∧ τ.r.val % 2 ≠ t_alg % 2 ∧
        ¬ memTabX τ x ∧ memTabY τ y
    · let k₀ : BufKey T N n hN t_alg := ⟨(τ, x, y), hkey⟩
      rw [Finset.sum_eq_single k₀]
      · unfold bufVecA; dsimp only [k₀]; rw [if_pos rfl, Complex.ofReal_one, mul_one]
        unfold v3Embed; rw [← Complex.ofReal_mul, ← Complex.ofReal_add]; congr 1
        unfold v3EmbedR bufV3State; dsimp only
        have hrT : τ.r.val < T := by omega
        rw [if_pos hrT, if_pos hrT]
        have hact : 1 ≤ τ.r.val ∧ τ.r.val ≤ t_alg := ⟨hkey.2.1, hkey.2.2.1⟩
        have heic0 : eicVecR T hN n H τ.r.val (⟨τ, V3Mode.active⟩, x, y) = 0 := rfl
        simp only [if_pos hact, hic_z, heic0]
        unfold ec1VecR; dsimp only
        by_cases hc : τ ∈ TR T hN n H τ.r.val ∧ x ∈ collSet H τ ∧ y = H x
        · rw [if_pos hc, if_pos ⟨rfl, hc.1, hc.2.1, hc.2.2⟩]; ring
        · rw [if_neg hc, if_neg (by tauto)]; ring
      · intro k _ hk
        have hA0 : bufVecA hN t_alg k (⟨τ, V3Mode.active⟩, x, y) = 0 := by
          unfold bufVecA; rw [if_neg]
          intro heq; apply hk; apply Subtype.ext
          simp only [k₀, Prod.mk.injEq, V3Anc.mk.injEq] at heq
          exact Prod.ext heq.1.1.symm (Prod.ext heq.2.1.symm heq.2.2.symm)
        rw [hA0, Complex.ofReal_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hsum0 : ∑ k : BufKey T N n hN t_alg,
          ((-Real.cos (η t_alg k.val.1.r.val) - 1 : ℝ) : ℂ) *
            Complex.ofReal (if k.val.1 ∈ TR T hN n H k.val.1.r.val ∧ k.val.2.1 ∈ collSet H k.val.1 ∧ k.val.2.2 = H k.val.2.1 then
              st.c1 k.val.1.r.val / Real.sqrt (((TR T hN n H k.val.1.r.val).card : ℝ) * ((collSet H k.val.1).card : ℝ)) else 0) *
            (bufVecA hN t_alg k (⟨τ, V3Mode.active⟩, x, y) : ℂ) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        have hA0 : bufVecA hN t_alg k (⟨τ, V3Mode.active⟩, x, y) = 0 := by
          unfold bufVecA; rw [if_neg]
          intro heq; apply hkey
          simp only [Prod.mk.injEq, V3Anc.mk.injEq] at heq
          rw [heq.1.1, heq.2.1, heq.2.2]; exact k.property
        rw [hA0, Complex.ofReal_zero, mul_zero]
      rw [hsum0, add_zero]
      unfold v3Embed; congr 1; unfold v3EmbedR bufV3State; dsimp only
      by_cases hrT : τ.r.val < T
      · rw [if_pos hrT, if_pos hrT]
        by_cases hcond : τ ∈ TR T hN n H τ.r.val ∧ x ∈ collSet H τ ∧ y = H x
        · have hv := (Finset.mem_filter.mp hcond.1).2.1
          have hmem := (Finset.mem_filter.mp hcond.2.1).2
          have hmy : memTabY τ y := hcond.2.2 ▸ hmem.2
          have hc1_0 : st.c1 τ.r.val = 0 := by
            by_cases hr1 : 1 ≤ τ.r.val
            · by_cases hrt : τ.r.val ≤ t_alg
              · by_cases hpar : τ.r.val % 2 ≠ t_alg % 2
                · exfalso; exact hkey ⟨hv, hr1, hrt, hpar, hmem.1, hmy⟩
                · push_neg at hpar; exact (hv_par _ hpar).2
              · exact (hsupp _ (by omega)).2.2.1
            · have : τ.r.val = 0 := by omega
              rw [this]; exact h0.1
          simp [hc1_0, hic_z]
        · have hec1 : ec1VecR T hN n H τ.r.val (⟨τ, V3Mode.active⟩, x, y) = 0 := by
            unfold ec1VecR; rw [if_neg (by tauto)]
          have heic : eicVecR T hN n H τ.r.val (⟨τ, V3Mode.active⟩, x, y) = 0 := rfl
          rw [hec1, heic]; ring
      · rw [if_neg hrT, if_neg hrT]
  | idle x_s y_s =>
    have hA0 : ∀ k : BufKey T N n hN t_alg, bufVecA hN t_alg k (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by
      intro k; unfold bufVecA; rw [if_neg]; intro h; simp at h
    simp_rw [hA0, Complex.ofReal_zero, mul_zero, zero_add]
    have hpre0 : v3Embed T hN n H st (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by
      unfold v3Embed v3EmbedR; simp only [Complex.ofReal_eq_zero]
      split_ifs
      · have h1 : euVecR T hN n H τ.r.val (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by unfold euVecR; simp
        have h2 : evVecR T hN n H τ.r.val (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by unfold evVecR; simp
        have h3 : ec1VecR T hN n H τ.r.val (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by unfold ec1VecR; simp
        have h4 : ec0VecR T hN n H τ.r.val (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by unfold ec0VecR; simp
        rw [h1, h2, h3, h4, hic_z]; ring
      · rfl
    rw [hpre0, zero_add]
    by_cases hkey : validTab hN τ ∧ 1 ≤ τ.r.val ∧ τ.r.val ≤ t_alg ∧ τ.r.val % 2 ≠ t_alg % 2 ∧
        ¬ memTabX τ x_s ∧ memTabY τ y_s
    · let k₀ : BufKey T N n hN t_alg := ⟨(τ, x_s, y_s), hkey⟩
      rw [Finset.sum_eq_single k₀]
      · unfold bufVecB; dsimp only [k₀]
        unfold v3Embed; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
        unfold v3EmbedR bufV3State; dsimp only
        have hrT : τ.r.val < T := by omega
        have hact : 1 ≤ τ.r.val ∧ τ.r.val ≤ t_alg := ⟨hkey.2.1, hkey.2.2.1⟩
        rw [if_pos hrT]; simp only [if_pos hact, hic_z]
        have h1 : euVecR T hN n H τ.r.val (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by unfold euVecR; simp
        have h2 : evVecR T hN n H τ.r.val (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by unfold evVecR; simp
        have h3 : ec1VecR T hN n H τ.r.val (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by unfold ec1VecR; simp
        have h4 : ec0VecR T hN n H τ.r.val (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by unfold ec0VecR; simp
        rw [h1, h2, h3, h4]; unfold eicVecR; dsimp only
        by_cases hx0 : x = zeroX hN
        · by_cases hc : τ ∈ TR T hN n H τ.r.val ∧ x_s ∈ collSet H τ ∧ y_s = H x_s
          · simp only [hx0, hc, true_and, and_true, ↓reduceIte]
            rw [Real.sqrt_mul (by positivity : 0 ≤ ((TR T hN n H τ.r.val).card : ℝ) * ((collSet H τ).card : ℝ))]
            ring
          · have hnc : ¬ (τ ∈ TR T hN n H τ.r.val ∧ x_s ∈ collSet H τ ∧ y_s = H x_s ∧ x = zeroX hN) := by tauto
            simp only [hnc, hx0, hc, true_and, and_true, and_false, ↓reduceIte]; ring
        · have hnc : ¬ (τ ∈ TR T hN n H τ.r.val ∧ x_s ∈ collSet H τ ∧ y_s = H x_s ∧ x = zeroX hN) := by tauto
          simp only [hnc, hx0, true_and, and_true, and_false, ↓reduceIte]; ring
      · intro k _ hk
        have hB0 : bufVecB hN t_alg k (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by
          unfold bufVecB; rw [if_neg]
          intro heq; apply hk; apply Subtype.ext
          have h1 := heq.1; simp only [k₀, V3Anc.mk.injEq, V3Mode.idle.injEq] at h1
          exact Prod.ext h1.1.symm (Prod.ext h1.2.1.symm h1.2.2.symm)
        rw [hB0, Complex.ofReal_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hsum0 : ∑ k : BufKey T N n hN t_alg,
          ((Real.sin (η t_alg k.val.1.r.val) : ℝ) : ℂ) *
            Complex.ofReal (if k.val.1 ∈ TR T hN n H k.val.1.r.val ∧ k.val.2.1 ∈ collSet H k.val.1 ∧ k.val.2.2 = H k.val.2.1 then
              st.c1 k.val.1.r.val / Real.sqrt (((TR T hN n H k.val.1.r.val).card : ℝ) * ((collSet H k.val.1).card : ℝ)) else 0) *
            (bufVecB hN t_alg k (⟨τ, V3Mode.idle x_s y_s⟩, x, y) : ℂ) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        have hB0 : bufVecB hN t_alg k (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by
          unfold bufVecB; rw [if_neg]
          intro heq; apply hkey
          have h1 := heq.1; simp only [V3Anc.mk.injEq, V3Mode.idle.injEq] at h1
          rw [h1.1, h1.2.1, h1.2.2]; exact k.property
        rw [hB0, Complex.ofReal_zero, mul_zero]
      rw [hsum0]
      symm; unfold v3Embed v3EmbedR bufV3State; simp only [Complex.ofReal_eq_zero]
      by_cases hrT : τ.r.val < T
      · rw [if_pos hrT]
        have h1 : euVecR T hN n H τ.r.val (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by unfold euVecR; simp
        have h2 : evVecR T hN n H τ.r.val (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by unfold evVecR; simp
        have h3 : ec1VecR T hN n H τ.r.val (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by unfold ec1VecR; simp
        have h4 : ec0VecR T hN n H τ.r.val (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by unfold ec0VecR; simp
        rw [h1, h2, h3, h4, hic_z]; unfold eicVecR; dsimp only
        by_cases hc : τ ∈ TR T hN n H τ.r.val ∧ x_s ∈ collSet H τ ∧ y_s = H x_s ∧ x = zeroX hN
        · have hv := (Finset.mem_filter.mp hc.1).2.1
          have hmem := (Finset.mem_filter.mp hc.2.1).2
          have hmy : memTabY τ y_s := hc.2.2.1 ▸ hmem.2
          have hc1_0 : st.c1 τ.r.val = 0 := by
            by_cases hr1 : 1 ≤ τ.r.val
            · by_cases hrt : τ.r.val ≤ t_alg
              · by_cases hpar : τ.r.val % 2 ≠ t_alg % 2
                · exfalso; exact hkey ⟨hv, hr1, hrt, hpar, hmem.1, hmy⟩
                · push_neg at hpar; exact (hv_par _ hpar).2
              · exact (hsupp _ (by omega)).2.2.1
            · have : τ.r.val = 0 := by omega
              rw [this]; exact h0.1
          simp [hc1_0]
        · rw [if_neg hc]; ring
      · rw [if_neg hrT]
  | readout x_s y_s =>
    have hA0 : ∀ k : BufKey T N n hN t_alg, bufVecA hN t_alg k (⟨τ, V3Mode.readout x_s y_s⟩, x, y) = 0 := by
      intro k; unfold bufVecA; rw [if_neg]; intro h; simp at h
    have hB0 : ∀ k : BufKey T N n hN t_alg, bufVecB hN t_alg k (⟨τ, V3Mode.readout x_s y_s⟩, x, y) = 0 := by
      intro k; unfold bufVecB; rw [if_neg]; intro h; have := congrArg V3Anc.mode h.1; cases this
    simp_rw [hA0, hB0, Complex.ofReal_zero, mul_zero, add_zero, Finset.sum_const_zero, add_zero]
    unfold v3Embed v3EmbedR; congr 1; dsimp only
    by_cases hrT : τ.r.val < T
    · rw [if_pos hrT, if_pos hrT]
      have h1 : euVecR T hN n H τ.r.val (⟨τ, V3Mode.readout x_s y_s⟩, x, y) = 0 := by unfold euVecR; simp
      have h2 : evVecR T hN n H τ.r.val (⟨τ, V3Mode.readout x_s y_s⟩, x, y) = 0 := by unfold evVecR; simp
      have h3 : ec1VecR T hN n H τ.r.val (⟨τ, V3Mode.readout x_s y_s⟩, x, y) = 0 := by unfold ec1VecR; simp
      have h4 : ec0VecR T hN n H τ.r.val (⟨τ, V3Mode.readout x_s y_s⟩, x, y) = 0 := by unfold ec0VecR; simp
      have h5 : eicVecR T hN n H τ.r.val (⟨τ, V3Mode.readout x_s y_s⟩, x, y) = 0 := rfl
      rw [h1, h2, h3, h4, h5]; ring
    · rw [if_neg hrT, if_neg hrT]

/-! #### Transfer 3: `v3DiffUnitary` on `v3Embed H st` (EXACT `= 0` error!) -/

/-- Exact inner product of the uniform fresh-input vector on `τ` with `v3EmbedR` on unqueried parity. -/
private lemma diffVec_inner_v3Embed {T N n : Nat} (hT : 2 ≤ T) (hN : 1 ≤ N) (h2TN : 2 * T < N)
    {δ : ℝ} (hδ_pos : 0 < δ) (H : Fin N → (Fin n → Bool)) (hbal : isBalanced H δ)
    (hTM : T < 2 ^ n) (hδM : 12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ ≤ 1)
    (hδN : 4 * ((2 ^ n : Nat) : ℝ) ≤ δ * (N : ℝ))
    (t_alg : Nat) (τ : RawTab T N n) (hv : validTab hN τ) (hpar : τ.r.val % 2 = t_alg % 2)
    (st : V3State) (h0 : st.c0 0 = 0)
    (hv_par : ∀ r, r % 2 = t_alg % 2 → st.v r = 0 ∧ st.c1 r = 0 ∧ st.ic r = 0) :
    ∑ q : V3Idx T N n,
        (if q.1 = ⟨τ, V3Mode.active⟩ ∧ ¬ memTabX τ q.2.1 ∧ q.2.2 = zeroY n then
          1 / Real.sqrt ((N - τ.r.val : Nat) : ℝ) else 0) * v3EmbedR T hN n H st q =
      if τ.r.val < T ∧ τ ∈ TR T hN n H τ.r.val then
        st.u τ.r.val / Real.sqrt ((TR T hN n H τ.r.val).card : ℝ)
      else 0 := by
  have hbd := balanced_table_bounds hT hN hTM h2TN hδ_pos hδM hδN hbal
  rcases hbd with ⟨_, hTR_pos, hper_tau, _⟩
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (⟨τ, V3Mode.active⟩ : V3Anc T N n)]
  · rw [Fintype.sum_prod_type]
    have hx : ∀ x : Fin N, ∑ y : Fin n → Bool,
        (if (⟨τ, V3Mode.active⟩ : V3Anc T N n) = ⟨τ, V3Mode.active⟩ ∧ ¬ memTabX τ x ∧ y = zeroY n then
          1 / Real.sqrt ((N - τ.r.val : Nat) : ℝ) else 0) * v3EmbedR T hN n H st (⟨τ, V3Mode.active⟩, x, y) =
        if ¬ memTabX τ x then
          (1 / Real.sqrt ((N - τ.r.val : Nat) : ℝ)) * v3EmbedR T hN n H st (⟨τ, V3Mode.active⟩, x, zeroY n)
        else 0 := by
      intro x; by_cases hnx : ¬ memTabX τ x
      · rw [if_pos hnx, Finset.sum_eq_single (zeroY n)]
        · rw [if_pos ⟨rfl, hnx, rfl⟩]
        · intro y _ hy; rw [if_neg (by tauto), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hnx]; apply Finset.sum_eq_zero; intro y _; rw [if_neg (by tauto), zero_mul]
    rw [Finset.sum_congr rfl (fun x _ => hx x)]
    set r := τ.r.val
    by_cases hcond : r < T ∧ τ ∈ TR T hN n H r
    · rw [if_pos hcond]
      have hTR_pos_r : (0 : ℝ) < ((TR T hN n H r).card : ℝ) := by exact_mod_cast hTR_pos r (by omega)
      have hNr_pos : (0 : ℝ) < ((N - r : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < N - r)
      have hnc_pos : (0 : ℝ) < ((ncSet H τ).card : ℝ) := by exact_mod_cast (hper_tau r (by omega) τ hcond.2).2.1
      have hvp := hv_par r hpar
      have hterm : ∀ x : Fin N,
          (if ¬ memTabX τ x then
            (1 / Real.sqrt ((N - r : Nat) : ℝ)) * v3EmbedR T hN n H st (⟨τ, V3Mode.active⟩, x, zeroY n) else 0) =
          (if ¬ memTabX τ x then st.u r / (Real.sqrt ((TR T hN n H r).card : ℝ) * ((N - r : Nat) : ℝ)) else 0) +
          (if x ∈ ncSet H τ then
            st.c0 r * Real.sqrt (pTab H τ) /
              (Real.sqrt ((N - r : Nat) : ℝ) * Real.sqrt (((TR T hN n H r).card : ℝ) * ((ncSet H τ).card : ℝ))) else 0) +
          (if x ∈ collSet H τ then
            -st.c0 r * Real.sqrt (1 - pTab H τ) /
              (Real.sqrt ((N - r : Nat) : ℝ) * Real.sqrt (((TR T hN n H r).card : ℝ) * ((collSet H τ).card : ℝ))) else 0) := by
        intro x
        have hdisj : x ∈ ncSet H τ → x ∉ collSet H τ := by
          intro h; simp only [ncSet, collSet, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; tauto
        have hpart : ¬ memTabX τ x ↔ (x ∈ ncSet H τ ∨ x ∈ collSet H τ) := by
          simp only [ncSet, collSet, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        by_cases hnx : ¬ memTabX τ x
        · rw [if_pos hnx, if_pos hnx]
          unfold v3EmbedR; dsimp only; rw [if_pos hcond.1, hvp.1, hvp.2.1, hvp.2.2]
          unfold euVecR ec0VecR; dsimp only
          rw [if_pos ⟨rfl, hcond.2, hnx, rfl⟩, if_pos ⟨rfl, hcond.2, rfl⟩]
          have hu_eq : (1 / Real.sqrt ((N - r : Nat) : ℝ)) *
              (st.u r * (1 / Real.sqrt (((TR T hN n H r).card : ℝ) * ((N - r : Nat) : ℝ)))) =
              st.u r / (Real.sqrt ((TR T hN n H r).card : ℝ) * ((N - r : Nat) : ℝ)) :=
            real_diff_u_eq hTR_pos_r hNr_pos
          by_cases hxnc : x ∈ ncSet H τ
          · rw [if_pos hxnc, if_pos hxnc, if_neg (hdisj hxnc), add_zero]
            have h0s : (1 / Real.sqrt ((N - r : Nat) : ℝ)) *
                (st.u r * (1 / Real.sqrt (((TR T hN n H r).card : ℝ) * ((N - r : Nat) : ℝ))) +
                 0 * evVecR T hN n H r (⟨τ, V3Mode.active⟩, x, zeroY n) +
                 0 * ec1VecR T hN n H r (⟨τ, V3Mode.active⟩, x, zeroY n) +
                 st.c0 r * (Real.sqrt (pTab H τ) / Real.sqrt (((TR T hN n H r).card : ℝ) * ((ncSet H τ).card : ℝ))) +
                 0 * eicVecR T hN n H r (⟨τ, V3Mode.active⟩, x, zeroY n)) =
                (1 / Real.sqrt ((N - r : Nat) : ℝ)) * (st.u r * (1 / Real.sqrt (((TR T hN n H r).card : ℝ) * ((N - r : Nat) : ℝ)))) +
                st.c0 r * Real.sqrt (pTab H τ) /
                  (Real.sqrt ((N - r : Nat) : ℝ) * Real.sqrt (((TR T hN n H r).card : ℝ) * ((ncSet H τ).card : ℝ))) := by ring
            rw [h0s, hu_eq]
          · have hxco : x ∈ collSet H τ := by rcases hpart.mp hnx with h1 | h2 <;> tauto
            rw [if_neg hxnc, if_pos hxco, if_neg hxnc, if_pos hxco, add_zero]
            have h0s : (1 / Real.sqrt ((N - r : Nat) : ℝ)) *
                (st.u r * (1 / Real.sqrt (((TR T hN n H r).card : ℝ) * ((N - r : Nat) : ℝ))) +
                 0 * evVecR T hN n H r (⟨τ, V3Mode.active⟩, x, zeroY n) +
                 0 * ec1VecR T hN n H r (⟨τ, V3Mode.active⟩, x, zeroY n) +
                 st.c0 r * (-Real.sqrt (1 - pTab H τ) / Real.sqrt (((TR T hN n H r).card : ℝ) * ((collSet H τ).card : ℝ))) +
                 0 * eicVecR T hN n H r (⟨τ, V3Mode.active⟩, x, zeroY n)) =
                (1 / Real.sqrt ((N - r : Nat) : ℝ)) * (st.u r * (1 / Real.sqrt (((TR T hN n H r).card : ℝ) * ((N - r : Nat) : ℝ)))) +
                -st.c0 r * Real.sqrt (1 - pTab H τ) /
                  (Real.sqrt ((N - r : Nat) : ℝ) * Real.sqrt (((TR T hN n H r).card : ℝ) * ((collSet H τ).card : ℝ))) := by ring
            rw [h0s, hu_eq]
        · have hxnc : x ∉ ncSet H τ := fun h => hnx (hpart.mpr (Or.inl h))
          have hxco : x ∉ collSet H τ := fun h => hnx (hpart.mpr (Or.inr h))
          rw [if_neg hnx, if_neg hnx, if_neg hxnc, if_neg hxco]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter]
      have hf1 : Finset.univ.filter (fun x : Fin N => x ∈ ncSet H τ) = ncSet H τ := by ext x; simp
      have hf2 : Finset.univ.filter (fun x : Fin N => x ∈ collSet H τ) = collSet H τ := by ext x; simp
      rw [hf1, hf2, Finset.sum_const, Finset.sum_const, Finset.sum_const,
          card_unqueried_eq hv, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
      have hterm_u : ((N - r : Nat) : ℝ) * (st.u r / (Real.sqrt ((TR T hN n H r).card : ℝ) * ((N - r : Nat) : ℝ))) =
          st.u r / Real.sqrt ((TR T hN n H r).card : ℝ) := by
        field_simp [ne_of_gt hNr_pos, ne_of_gt (Real.sqrt_pos.mpr hTR_pos_r)]; ring
      rw [hterm_u]
      have hcancel :
          ((ncSet H τ).card : ℝ) * (st.c0 r * Real.sqrt (pTab H τ) /
            (Real.sqrt ((N - r : Nat) : ℝ) * Real.sqrt (((TR T hN n H r).card : ℝ) * ((ncSet H τ).card : ℝ)))) +
          ((collSet H τ).card : ℝ) * (-st.c0 r * Real.sqrt (1 - pTab H τ) /
            (Real.sqrt ((N - r : Nat) : ℝ) * Real.sqrt (((TR T hN n H r).card : ℝ) * ((collSet H τ).card : ℝ)))) = 0 := by
        by_cases hr0 : r = 0
        · rw [hr0, h0]; ring
        · have hr1 : 1 ≤ r := by omega
          have hc_pos : (0 : ℝ) < ((collSet H τ).card : ℝ) := by exact_mod_cast (hper_tau r (by omega) τ hcond.2).1 hr1
          have hnc_add := ncSet_add_collSet_card H hv
          have hsum : ((collSet H τ).card : ℝ) + ((ncSet H τ).card : ℝ) = ((N - r : Nat) : ℝ) := by exact_mod_cast hnc_add
          have hpt : pTab H τ = ((collSet H τ).card : ℝ) / ((N - r : Nat) : ℝ) := rfl
          have h1mpt : 1 - pTab H τ = ((ncSet H τ).card : ℝ) / ((N - r : Nat) : ℝ) := by
            rw [hpt]; field_simp [ne_of_gt hNr_pos]; linarith only [hsum]
          rw [h1mpt, hpt]
          exact real_diff_c0_cancel hTR_pos_r hNr_pos hc_pos hnc_pos hsum
      linarith only [hcancel]
    · rw [if_neg hcond]
      apply Finset.sum_eq_zero; intro x _
      by_cases hnx : ¬ memTabX τ x
      · rw [if_pos hnx]
        have hv0 : v3EmbedR T hN n H st (⟨τ, V3Mode.active⟩, x, zeroY n) = 0 := by
          unfold v3EmbedR; dsimp only
          by_cases hr : r < T
          · have hntr : τ ∉ TR T hN n H r := fun h => hcond ⟨hr, h⟩
            rw [if_pos hr]
            have h1 : euVecR T hN n H r (⟨τ, V3Mode.active⟩, x, zeroY n) = 0 := by unfold euVecR; rw [if_neg (by tauto)]
            have h2 : evVecR T hN n H r (⟨τ, V3Mode.active⟩, x, zeroY n) = 0 := by unfold evVecR; rw [if_neg (by tauto)]
            have h3 : ec1VecR T hN n H r (⟨τ, V3Mode.active⟩, x, zeroY n) = 0 := by unfold ec1VecR; rw [if_neg (by tauto)]
            have h4 : ec0VecR T hN n H r (⟨τ, V3Mode.active⟩, x, zeroY n) = 0 := by unfold ec0VecR; rw [if_neg (by tauto)]
            have h5 : eicVecR T hN n H r (⟨τ, V3Mode.active⟩, x, zeroY n) = 0 := rfl
            rw [h1, h2, h3, h4, h5]; ring
          · rw [if_neg hr]
        rw [hv0, mul_zero]
      · rw [if_neg hnx]
  · intro a _ ha; rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
    rw [if_neg (by tauto), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Transfer 3 (`v3DiffUnitary`):** Exact Grover diffusion on `v3Embed H st_buf` (`= 0` error)! -/
theorem v3DiffUnitary_v3Embed_eq {T N n : Nat} (hT : 2 ≤ T) (hN : 1 ≤ N) (h2TN : 2 * T < N)
    {δ : ℝ} (hδ_pos : 0 < δ) (H : Fin N → (Fin n → Bool)) (hbal : isBalanced H δ)
    (hTM : T < 2 ^ n) (hδM : 12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ ≤ 1)
    (hδN : 4 * ((2 ^ n : Nat) : ℝ) ≤ δ * (N : ℝ))
    (t_alg : Nat) (st : V3State) (h0 : st.c0 0 = 0)
    (hu_par : ∀ r, r % 2 ≠ t_alg % 2 → st.u r = 0 ∧ st.c0 r = 0)
    (hv_par : ∀ r, r % 2 = t_alg % 2 → st.v r = 0 ∧ st.c1 r = 0 ∧ st.ic r = 0) :
    matMulVec (v3DiffUnitary T hN n t_alg) (v3Embed T hN n H st) =
      v3Embed T hN n H (diffV3State st) := by
  funext p
  unfold matMulVec v3DiffUnitary
  cases hdb : diffBlock T hN n t_alg p with
  | none =>
    rw [blockDiffMat_mulVec_none _ _ _ hdb]
    unfold v3Embed; congr 1
    unfold v3EmbedR diffV3State; dsimp only
    by_cases hrT : p.1.tab.r.val < T
    · rw [if_pos hrT, if_pos hrT]
      have hc0_zero : st.c0 p.1.tab.r.val * ec0VecR T hN n H p.1.tab.r.val p = 0 := by
        by_cases hpar : p.1.tab.r.val % 2 = t_alg % 2
        · unfold ec0VecR
          by_cases hcond : p.1.mode = V3Mode.active ∧ p.1.tab ∈ TR T hN n H p.1.tab.r.val ∧ p.2.2 = zeroY n
          · rw [if_pos hcond]
            have hv := (Finset.mem_filter.mp hcond.2.1).2.1
            have hpart : ¬ memTabX p.1.tab p.2.1 ↔ (p.2.1 ∈ ncSet H p.1.tab ∨ p.2.1 ∈ collSet H p.1.tab) := by
              simp only [ncSet, collSet, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
            by_cases hnx : ¬ memTabX p.1.tab p.2.1
            · exfalso; unfold diffBlock at hdb
              rw [if_pos ⟨hcond.1, hv, hpar, hcond.2.2, hnx⟩] at hdb; cases hdb
            · have hxnc : p.2.1 ∉ ncSet H p.1.tab := fun h => hnx (hpart.mpr (Or.inl h))
              have hxco : p.2.1 ∉ collSet H p.1.tab := fun h => hnx (hpart.mpr (Or.inr h))
              rw [if_neg hxnc, if_neg hxco, mul_zero]
          · rw [if_neg hcond, mul_zero]
        · rw [(hu_par _ hpar).2, zero_mul]
      linarith only [hc0_zero]
    · rw [if_neg hrT, if_neg hrT]
  | some τ =>
    have hsupp_dv : ∀ g q, diffBlock T hN n t_alg q ≠ some g → diffVec T hN n t_alg g q = 0 := by
      intro g q hne; unfold diffVec; rw [if_neg hne]
    rw [blockDiffMat_mulVec_some _ _ hsupp_dv _ hdb]
    unfold diffBlock at hdb
    split_ifs at hdb with hcond
    have hτ_eq : p.1.tab = τ := Option.some.inj hdb
    have hv : validTab hN τ := hτ_eq ▸ hcond.2.1
    have hpar : τ.r.val % 2 = t_alg % 2 := hτ_eq ▸ hcond.2.2.1
    have hdv_eq : ∀ q : V3Idx T N n,
        diffVec T hN n t_alg τ q =
        if q.1 = ⟨τ, V3Mode.active⟩ ∧ ¬ memTabX τ q.2.1 ∧ q.2.2 = zeroY n then
          1 / Real.sqrt ((N - τ.r.val : Nat) : ℝ) else 0 := by
      intro q; unfold diffVec
      by_cases hq : q.1 = ⟨τ, V3Mode.active⟩ ∧ ¬ memTabX τ q.2.1 ∧ q.2.2 = zeroY n
      · have hm : q.1.mode = V3Mode.active := by rw [hq.1]
        have ht : q.1.tab = τ := by rw [hq.1]
        have hdb_q : diffBlock T hN n t_alg q = some τ := by
          unfold diffBlock
          rw [if_pos ⟨hm, ht.symm ▸ hv, ht.symm ▸ hpar, hq.2.2, ht.symm ▸ hq.2.1⟩, ht]
        rw [if_pos hq, if_pos hdb_q]
      · have hdb_q : diffBlock T hN n t_alg q ≠ some τ := by
          intro h; unfold diffBlock at h; split_ifs at h with h1
          have ht : q.1.tab = τ := Option.some.inj h
          apply hq; refine ⟨?_, ht ▸ h1.2.2.2.2, h1.2.2.2.1⟩
          rcases q with ⟨⟨qt, qm⟩, qx, qy⟩; simp only at h1 ht; rw [ht, h1.1]
        rw [if_neg hq, if_neg hdb_q]
    have hinner : ∑ q : V3Idx T N n, (diffVec T hN n t_alg τ q : ℂ) * v3Embed T hN n H st q =
        Complex.ofReal (if τ.r.val < T ∧ τ ∈ TR T hN n H τ.r.val then
          st.u τ.r.val / Real.sqrt ((TR T hN n H τ.r.val).card : ℝ) else 0) := by
      unfold v3Embed
      simp_rw [hdv_eq, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      congr 1
      exact diffVec_inner_v3Embed hT hN h2TN hδ_pos H hbal hTM hδM hδN t_alg τ hv hpar st h0 hv_par
    rw [hinner, hdv_eq p]
    have hp_cond : p.1 = ⟨τ, V3Mode.active⟩ ∧ ¬ memTabX τ p.2.1 ∧ p.2.2 = zeroY n := by
      refine ⟨?_, hτ_eq ▸ hcond.2.2.2.2, hcond.2.2.2.1⟩
      rcases p with ⟨⟨pt, pm⟩, px, py⟩; simp only at hτ_eq hcond; rw [hτ_eq, hcond.1]
    rw [if_pos hp_cond]
    unfold v3Embed; rw [← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1
    unfold v3EmbedR diffV3State; dsimp only; rw [hτ_eq]
    by_cases hct : τ.r.val < T ∧ τ ∈ TR T hN n H τ.r.val
    · rw [if_pos hct, if_pos hct.1, if_pos hct.1]
      have hvp := hv_par τ.r.val hpar
      rw [hvp.1, hvp.2.1, hvp.2.2]
      unfold euVecR; rw [hτ_eq, if_pos ⟨hcond.1, hct.2, hp_cond.2.1, hp_cond.2.2⟩]
      have hTR_pos_r : (0 : ℝ) < ((TR T hN n H τ.r.val).card : ℝ) := by
        exact_mod_cast (balanced_table_bounds hT hN hTM h2TN hδ_pos hδM hδN hbal).2.1 τ.r.val (by omega)
      rw [Real.sqrt_mul (le_of_lt hTR_pos_r)]; ring
    · rw [if_neg hct]
      by_cases hrT : τ.r.val < T
      · have hntr : τ ∉ TR T hN n H τ.r.val := fun h => hct ⟨hrT, h⟩
        rw [if_pos hrT, if_pos hrT]
        have h1 : euVecR T hN n H τ.r.val p = 0 := by unfold euVecR; rw [hτ_eq, if_neg (by tauto)]
        have h2 : evVecR T hN n H τ.r.val p = 0 := by unfold evVecR; rw [hτ_eq, if_neg (by tauto)]
        have h3 : ec1VecR T hN n H τ.r.val p = 0 := by unfold ec1VecR; rw [hτ_eq, if_neg (by tauto)]
        have h4 : ec0VecR T hN n H τ.r.val p = 0 := by unfold ec0VecR; rw [hτ_eq, if_neg (by tauto)]
        have h5 : eicVecR T hN n H τ.r.val p = 0 := by unfold eicVecR; rw [hp_cond.1]
        rw [h1, h2, h3, h4, h5]; ring
      · rw [if_neg hrT, if_neg hrT]; ring

/-! #### Transfer 4: `v3RotUnitary` on `v3EmbedV H t_alg st` (EXACT `= 0` error) + `v3Embed` (`≤ 2 √(12 T M δ)`) -/

/-- Exact table-consistency equivalence between `τ'` and `(popTab τ', last_x, last_y)`! -/
private lemma mem_TR_iff_popTab {T N n : Nat} {hN : 1 ≤ N} {H : Fin N → (Fin n → Bool)}
    {τ' : RawTab T N n} (hv' : validTab hN τ') (hr1 : 1 ≤ τ'.r.val) :
    let idx : Fin T := ⟨τ'.r.val - 1, by have := τ'.r.isLt; omega⟩
    let τ := popTab hN τ' hr1
    τ' ∈ TR T hN n H τ'.r.val ↔
      (τ ∈ TR T hN n H (τ'.r.val - 1) ∧ τ'.xs idx ∈ ncSet H τ ∧ τ'.ys idx = H (τ'.xs idx)) := by
  dsimp only
  have hv_pop := validTab_popTab hv' hr1
  constructor
  · intro hmem
    have hH' : tabConsistent H τ' := (Finset.mem_filter.mp hmem).2.2.2
    have hHy : τ'.ys ⟨τ'.r.val - 1, by have := τ'.r.isLt; omega⟩ =
        H (τ'.xs ⟨τ'.r.val - 1, by have := τ'.r.isLt; omega⟩) := hH' _ (by dsimp only; omega)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_pop.1, by simp [popTab], ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_pop.2.1, by rw [← hHy]; exact hv_pop.2.2⟩, hHy⟩
    intro i hi; simp only [popTab] at hi ⊢
    have hne : i ≠ ⟨τ'.r.val - 1, by have := τ'.r.isLt; omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    rw [Function.update_of_ne hne, Function.update_of_ne hne]
    exact hH' i (by omega)
  · rintro ⟨hτ, _, hHy⟩
    have hH : tabConsistent H (popTab hN τ' hr1) := (Finset.mem_filter.mp hτ).2.2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv', rfl, ?_⟩
    intro i hi
    by_cases heq : i = ⟨τ'.r.val - 1, by have := τ'.r.isLt; omega⟩
    · rw [heq]; exact hHy
    · have hilt : i.val < (popTab hN τ' hr1).r.val := by
        simp only [popTab]; have : i.val ≠ τ'.r.val - 1 := fun h => heq (Fin.ext h); omega
      have hhi := hH i hilt
      simp only [popTab] at hhi
      rwa [Function.update_of_ne heq, Function.update_of_ne heq] at hhi

/-- Exact action of `v3RotUnitary` on `v3EmbedV H t_alg st` (`= 0` error)! -/
theorem v3RotUnitary_v3EmbedV_eq {T N n : Nat} (hT : 2 ≤ T) (hN : 1 ≤ N) (h2TN : 2 * T < N)
    {δ : ℝ} (hδ_pos : 0 < δ) (H : Fin N → (Fin n → Bool)) (hbal : isBalanced H δ)
    (hTM : T < 2 ^ n) (hδM : 12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ ≤ 1)
    (hδN : 4 * ((2 ^ n : Nat) : ℝ) ≤ δ * (N : ℝ))
    {t_alg : Nat} (_ht1 : 1 ≤ t_alg) (htT : t_alg < T) (θ : Nat → Nat → ℝ) (st : V3State)
    (h0 : st.c0 0 = 0)
    (hu_par : ∀ r, r % 2 ≠ t_alg % 2 → st.u r = 0 ∧ st.c0 r = 0)
    (hv_par : ∀ r, r % 2 = t_alg % 2 → st.v r = 0 ∧ st.c1 r = 0 ∧ st.ic r = 0) :
    matMulVec (v3RotUnitary T hN n θ t_alg) (v3EmbedV T hN n H t_alg st) =
      v3EmbedV T hN n H t_alg (rotV3State θ t_alg st) := by
  funext p
  unfold matMulVec v3RotUnitary
  rw [ortho2DMat_mulVec]
  -- Evaluate inner products `⟨rotVecA k, v3EmbedV⟩` and `⟨rotVecB k, v3EmbedV⟩`:
  have hinnerA : ∀ k : RotKey T N n hN t_alg,
      ∑ q : V3Idx T N n, (rotVecA hN t_alg k q : ℂ) * v3EmbedV T hN n H t_alg st q =
        Complex.ofReal (if k.val ∈ TR T hN n H k.val.r.val then
          st.v (k.val.r.val - 1) / Real.sqrt ((TR T hN n H k.val.r.val).card : ℝ) else 0) := by
    intro k
    have hk1 : 1 ≤ k.val.r.val := k.property.2.1
    have hkt : k.val.r.val ≤ t_alg := k.property.2.2.1
    have hkpar : k.val.r.val % 2 = t_alg % 2 := k.property.2.2.2
    let idx : Fin T := ⟨k.val.r.val - 1, by have := k.val.r.isLt; omega⟩
    let τ := popTab hN k.val hk1
    let p₀ : V3Idx T N n := (⟨τ, V3Mode.active⟩, k.val.xs idx, k.val.ys idx)
    rw [Finset.sum_eq_single p₀]
    · unfold rotVecA; rw [if_pos rfl, Complex.ofReal_one, one_mul]
      unfold v3EmbedV; congr 1
      unfold v3EmbedVR; dsimp only [p₀]
      have hτr : τ.r.val = k.val.r.val - 1 := by simp [τ, popTab]
      rw [hτr, if_pos (by omega : k.val.r.val - 1 < T)]
      have hact : k.val.r.val - 1 < t_alg ∧ ((k.val.r.val - 1) + 1) % 2 = t_alg % 2 := by omega
      rw [if_pos hact]
      have hup := hu_par (k.val.r.val - 1) (by omega)
      rw [hup.1, hup.2]
      have hec1 : ec1VecR T hN n H (k.val.r.val - 1) p₀ = 0 := by
        unfold ec1VecR; dsimp only [p₀]
        rw [if_neg]; rintro ⟨_, _, hxco, hy⟩
        simp only [collSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxco
        have hny := (validTab_popTab k.property.1 hk1).2.2
        exact hny (hy ▸ hxco.2)
      have heic : eicVecR T hN n H (k.val.r.val - 1) p₀ = 0 := rfl
      rw [hec1, heic]
      unfold eVVecR; dsimp only [p₀]
      have hiff := mem_TR_iff_popTab (H := H) k.property.1 hk1
      dsimp only at hiff
      rw [show k.val.r.val - 1 + 1 = k.val.r.val by omega]
      by_cases htr : k.val ∈ TR T hN n H k.val.r.val
      · have h3 := hiff.mp htr
        rw [if_pos htr, if_pos ⟨rfl, h3.1, h3.2.1, h3.2.2⟩]; ring
      · rw [if_neg htr, if_neg (fun h => htr (hiff.mpr ⟨h.2.1, h.2.2.1, h.2.2.2⟩))]; ring
    · intro q _ hq; unfold rotVecA; rw [if_neg hq]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hinnerB : ∀ k : RotKey T N n hN t_alg,
      ∑ q : V3Idx T N n, (rotVecB hN t_alg k q : ℂ) * v3EmbedV T hN n H t_alg st q =
        Complex.ofReal (if k.val ∈ TR T hN n H k.val.r.val then
          st.u k.val.r.val / Real.sqrt ((TR T hN n H k.val.r.val).card : ℝ) else 0) := by
    intro k
    have hkt : k.val.r.val ≤ t_alg := k.property.2.2.1
    have hkpar : k.val.r.val % 2 = t_alg % 2 := k.property.2.2.2
    have hterm : ∀ q : V3Idx T N n,
        (rotVecB hN t_alg k q : ℂ) * v3EmbedV T hN n H t_alg st q =
        Complex.ofReal ((if q.1 = ⟨k.val, V3Mode.active⟩ ∧ ¬ memTabX k.val q.2.1 ∧ q.2.2 = zeroY n then
          1 / Real.sqrt ((N - k.val.r.val : Nat) : ℝ) else 0) * v3EmbedR T hN n H st q) := by
      intro q; unfold rotVecB v3EmbedV; rw [← Complex.ofReal_mul]; congr 1
      by_cases hq : q.1 = ⟨k.val, V3Mode.active⟩ ∧ ¬ memTabX k.val q.2.1 ∧ q.2.2 = zeroY n
      · rw [if_pos hq]; congr 1
        unfold v3EmbedVR v3EmbedR; dsimp only
        have htab : q.1.tab = k.val := by rw [hq.1]
        rw [htab, (hv_par k.val.r.val hkpar).1]; simp
      · rw [if_neg hq]; ring
    simp_rw [hterm, ← Complex.ofReal_sum]
    congr 1
    rw [diffVec_inner_v3Embed hT hN h2TN hδ_pos H hbal hTM hδM hδN t_alg k.val k.property.1 hkpar st h0 hv_par]
    have hrT : k.val.r.val < T := by omega
    simp [hrT]
  simp_rw [hinnerA, hinnerB]
  -- Evaluate at `p`: notice `rotVecA k p` and `rotVecB k p` live on OPPOSITE parities of `p.1.tab.r.val`!
  rcases p with ⟨⟨τ, m⟩, x, y⟩
  cases m with
  | active =>
    by_cases hpar : τ.r.val % 2 = t_alg % 2
    · -- Parity matches `rotVecB`: `rotVecA k p = 0` for ALL `k`!
      have hA0 : ∀ k : RotKey T N n hN t_alg, rotVecA hN t_alg k (⟨τ, V3Mode.active⟩, x, y) = 0 := by
        intro k; unfold rotVecA; rw [if_neg]
        intro heq; simp only [Prod.mk.injEq, V3Anc.mk.injEq] at heq
        have hr_eq : τ.r.val = k.val.r.val - 1 := by
          have := congrArg (fun t : RawTab T N n => t.r.val) heq.1.1; simpa [popTab] using this
        have := k.property.2.1; have := k.property.2.2.2; omega
      simp_rw [hA0, Complex.ofReal_zero, mul_zero, zero_add]
      by_cases hkey : validTab hN τ ∧ 1 ≤ τ.r.val ∧ τ.r.val ≤ t_alg
      · let k₀ : RotKey T N n hN t_alg := ⟨τ, ⟨hkey.1, hkey.2.1, hkey.2.2, hpar⟩⟩
        rw [Finset.sum_eq_single k₀]
        · unfold rotVecB; dsimp only [k₀]
          unfold v3EmbedV; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
            ← Complex.ofReal_mul, ← Complex.ofReal_add]; congr 1
          unfold v3EmbedVR rotV3State; dsimp only
          have hrT : τ.r.val < T := by omega
          have hact_u : 1 ≤ τ.r.val ∧ τ.r.val ≤ t_alg := ⟨hkey.2.1, hkey.2.2⟩
          have hvp := hv_par τ.r.val hpar
          have hnot_act : ¬ (τ.r.val < t_alg ∧ (τ.r.val + 1) % 2 = t_alg % 2) := by omega
          rw [if_pos hrT, if_pos hrT]
          simp only [if_pos hact_u, if_neg hnot_act, hvp.1]
          have hnext_v : (if τ.r.val < t_alg then Real.cos (θ t_alg (τ.r.val + 1)) * 0 -
              Real.sin (θ t_alg (τ.r.val + 1)) * st.u (τ.r.val + 1) else 0) = 0 := by
            split_ifs
            · rw [(hu_par (τ.r.val + 1) (by omega)).1]; ring
            · rfl
          rw [hnext_v]
          unfold euVecR; dsimp only
          by_cases htr : τ ∈ TR T hN n H τ.r.val
          · by_cases hxy : ¬ memTabX τ x ∧ y = zeroY n
            · simp only [htr, hxy.1, hxy.2, true_and, and_true, not_false_eq_true, ↓reduceIte]
              have hTR_pos_r : (0 : ℝ) < ((TR T hN n H τ.r.val).card : ℝ) := by
                exact_mod_cast (balanced_table_bounds hT hN hTM h2TN hδ_pos hδM hδN hbal).2.1 τ.r.val (by omega)
              rw [Real.sqrt_mul (le_of_lt hTR_pos_r)]; ring
            · have hnot1 : ¬ (True ∧ ¬ memTabX τ x ∧ y = zeroY n) := by tauto
              have hnot2 : ¬ (τ ∈ TR T hN n H τ.r.val ∧ ¬ memTabX τ x ∧ y = zeroY n) := by tauto
              simp only [htr, hnot1, hnot2, true_and, and_true, false_and, ↓reduceIte]; ring
          · have hnot2 : ¬ (τ ∈ TR T hN n H τ.r.val ∧ ¬ memTabX τ x ∧ y = zeroY n) := by tauto
            simp only [htr, hnot2, true_and, false_and, ↓reduceIte]; ring
        · intro k _ hk
          have hB0 : rotVecB hN t_alg k (⟨τ, V3Mode.active⟩, x, y) = 0 := by
            unfold rotVecB; dsimp only; rw [if_neg]
            intro heq; apply hk; apply Subtype.ext
            have := congrArg V3Anc.tab heq.1; exact this.symm
          rw [hB0, Complex.ofReal_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hsum0 : ∑ k : RotKey T N n hN t_alg,
            (((Real.sin (θ t_alg k.val.r.val) : ℝ) : ℂ) *
              Complex.ofReal (if k.val ∈ TR T hN n H k.val.r.val then
                st.v (k.val.r.val - 1) / Real.sqrt ((TR T hN n H k.val.r.val).card : ℝ) else 0) +
             ((Real.cos (θ t_alg k.val.r.val) - 1 : ℝ) : ℂ) *
              Complex.ofReal (if k.val ∈ TR T hN n H k.val.r.val then
                st.u k.val.r.val / Real.sqrt ((TR T hN n H k.val.r.val).card : ℝ) else 0)) *
              (rotVecB hN t_alg k (⟨τ, V3Mode.active⟩, x, y) : ℂ) = 0 := by
          apply Finset.sum_eq_zero; intro k _
          have hB0 : rotVecB hN t_alg k (⟨τ, V3Mode.active⟩, x, y) = 0 := by
            unfold rotVecB; dsimp only; rw [if_neg]
            intro heq; apply hkey
            have ht : τ = k.val := congrArg V3Anc.tab heq.1
            rw [ht]; exact ⟨k.property.1, k.property.2.1, k.property.2.2.1⟩
          rw [hB0, Complex.ofReal_zero, mul_zero]
        rw [hsum0, add_zero]
        unfold v3EmbedV; congr 1; unfold v3EmbedVR rotV3State; dsimp only
        by_cases hrT : τ.r.val < T
        · rw [if_pos hrT, if_pos hrT]
          have hvp := hv_par τ.r.val hpar
          have hnot_act : ¬ (τ.r.val < t_alg ∧ (τ.r.val + 1) % 2 = t_alg % 2) := by omega
          simp only [if_neg hnot_act, hvp.1]
          have hnext_v : (if τ.r.val < t_alg then Real.cos (θ t_alg (τ.r.val + 1)) * 0 -
              Real.sin (θ t_alg (τ.r.val + 1)) * st.u (τ.r.val + 1) else 0) = 0 := by
            split_ifs
            · rw [(hu_par (τ.r.val + 1) (by omega)).1]; ring
            · rfl
          rw [hnext_v]
          by_cases htr : τ ∈ TR T hN n H τ.r.val
          · have hv := (Finset.mem_filter.mp htr).2.1
            have hnotr : ¬ (1 ≤ τ.r.val ∧ τ.r.val ≤ t_alg) := fun h => hkey ⟨hv, h.1, h.2⟩
            rw [if_neg hnotr]
          · have heu : euVecR T hN n H τ.r.val (⟨τ, V3Mode.active⟩, x, y) = 0 := by unfold euVecR; rw [if_neg (by tauto)]
            rw [heu]; ring
        · rw [if_neg hrT, if_neg hrT]
    · -- Parity matches `rotVecA`: `rotVecB k p = 0` for ALL `k`!
      have hB0 : ∀ k : RotKey T N n hN t_alg, rotVecB hN t_alg k (⟨τ, V3Mode.active⟩, x, y) = 0 := by
        intro k; unfold rotVecB; dsimp only; rw [if_neg]
        intro heq; have ht : τ = k.val := congrArg V3Anc.tab heq.1
        rw [ht] at hpar; exact hpar k.property.2.2.2
      simp_rw [hB0, Complex.ofReal_zero, mul_zero, add_zero]
      by_cases hkey : validTab hN τ ∧ τ.r.val < t_alg ∧ ¬ memTabX τ x ∧ ¬ memTabY τ y
      · have hr_lt_T : τ.r.val < T := by omega
        let τ' := extTab τ hr_lt_T x y
        have hv' : validTab hN τ' := validTab_extTab hkey.1 hr_lt_T hkey.2.2.1 hkey.2.2.2
        have hr' : τ'.r.val = τ.r.val + 1 := by simp [τ', extTab]
        let k₀ : RotKey T N n hN t_alg := ⟨τ', ⟨hv', by omega, by omega, by omega⟩⟩
        have hp₀ : ((⟨popTab hN k₀.val k₀.property.2.1, V3Mode.active⟩,
            k₀.val.xs ⟨k₀.val.r.val - 1, by have := k₀.val.r.isLt; omega⟩,
            k₀.val.ys ⟨k₀.val.r.val - 1, by have := k₀.val.r.isLt; omega⟩) : V3Idx T N n) =
            (⟨τ, V3Mode.active⟩, x, y) := by
          have hpop := popTab_extTab hkey.1 hr_lt_T x y
          have hidx : (⟨k₀.val.r.val - 1, by have := k₀.val.r.isLt; omega⟩ : Fin T) = ⟨τ.r.val, hr_lt_T⟩ :=
            Fin.ext (by simp [k₀, τ', extTab])
          refine Prod.ext (by simp only [V3Anc.mk.injEq, and_true]; exact hpop) (Prod.ext ?_ ?_)
          · change τ'.xs ⟨k₀.val.r.val - 1, _⟩ = x; rw [hidx]; simp [τ', extTab]
          · change τ'.ys ⟨k₀.val.r.val - 1, _⟩ = y; rw [hidx]; simp [τ', extTab]
        rw [Finset.sum_eq_single k₀]
        · unfold rotVecA; rw [if_pos hp₀.symm, Complex.ofReal_one, mul_one]
          unfold v3EmbedV; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
          congr 1
          unfold v3EmbedVR rotV3State; dsimp only
          have hact : τ.r.val < t_alg ∧ (τ.r.val + 1) % 2 = t_alg % 2 := by omega
          rw [if_pos hr_lt_T, if_pos hr_lt_T]
          simp only [if_pos hact, if_pos hkey.2.1]
          have hup := hu_par τ.r.val hpar
          rw [hup.1]
          have hnext_u : (if 1 ≤ τ.r.val ∧ τ.r.val ≤ t_alg then
              Real.sin (θ t_alg τ.r.val) * st.v (τ.r.val - 1) + Real.cos (θ t_alg τ.r.val) * 0 else 0) = 0 := by
            split_ifs
            · rw [(hv_par (τ.r.val - 1) (by omega)).1]; ring
            · rfl
          rw [hnext_u]
          have hiff := mem_TR_iff_popTab (H := H) hv' (by omega : 1 ≤ τ'.r.val)
          dsimp only at hiff
          have hpop_eq : popTab hN τ' (by omega : 1 ≤ τ'.r.val) = τ := popTab_extTab hkey.1 hr_lt_T x y
          have hidx_eq : (⟨τ'.r.val - 1, by have := τ'.r.isLt; omega⟩ : Fin T) = ⟨τ.r.val, hr_lt_T⟩ :=
            Fin.ext (by dsimp only; omega)
          have hxs_eq : τ'.xs ⟨τ'.r.val - 1, by have := τ'.r.isLt; omega⟩ = x := by rw [hidx_eq]; simp [τ', extTab]
          have hys_eq : τ'.ys ⟨τ'.r.val - 1, by have := τ'.r.isLt; omega⟩ = y := by rw [hidx_eq]; simp [τ', extTab]
          have hmem_iff : τ' ∈ TR T hN n H (τ.r.val + 1) ↔ (τ ∈ TR T hN n H τ.r.val ∧ x ∈ ncSet H τ ∧ y = H x) := by
            rw [← hr', hiff, hpop_eq, hxs_eq, hys_eq, hr']; simp
          unfold eVVecR; dsimp only [k₀]
          rw [hr', show τ.r.val + 1 - 1 = τ.r.val by omega]
          by_cases htr' : τ' ∈ TR T hN n H (τ.r.val + 1)
          · have h3 := hmem_iff.mp htr'
            simp only [htr', h3.1, h3.2.1, h3.2.2, true_and, and_true, ↓reduceIte]; ring
          · have hnot : ¬ (τ ∈ TR T hN n H τ.r.val ∧ x ∈ ncSet H τ ∧ y = H x) := fun h => htr' (hmem_iff.mpr h)
            simp only [htr', hnot, true_and, ↓reduceIte]; ring
        · intro k _ hk
          have hA0 : rotVecA hN t_alg k (⟨τ, V3Mode.active⟩, x, y) = 0 := by
            unfold rotVecA; rw [if_neg]
            intro heq; apply hk; apply Subtype.ext
            simp only [Prod.mk.injEq, V3Anc.mk.injEq] at heq
            have hpop : popTab hN k.val k.property.2.1 = τ := heq.1.1.symm
            have hx : k.val.xs ⟨k.val.r.val - 1, by have := k.val.r.isLt; omega⟩ = x := heq.2.1.symm
            have hy : k.val.ys ⟨k.val.r.val - 1, by have := k.val.r.isLt; omega⟩ = y := heq.2.2.symm
            have he := extTab_popTab (hN := hN) k.property.2.1
            rw [← he]
            change extTab (popTab hN k.val k.property.2.1) _ _ _ = extTab τ hr_lt_T x y
            have hpair : (popTab hN k.val k.property.2.1,
                k.val.xs ⟨k.val.r.val - 1, by have := k.val.r.isLt; omega⟩,
                k.val.ys ⟨k.val.r.val - 1, by have := k.val.r.isLt; omega⟩) = (τ, x, y) :=
              Prod.ext hpop (Prod.ext hx hy)
            have hcon := congrArg (fun q : RawTab T N n × Fin N × (Fin n → Bool) =>
              if hq : q.1.r.val < T then extTab q.1 hq q.2.1 q.2.2 else τ') hpair
            simpa [popTab, hr_lt_T, show k.val.r.val - 1 < T by have := k.val.r.isLt; omega] using hcon
          rw [hA0, Complex.ofReal_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hsum0 : ∑ k : RotKey T N n hN t_alg,
            (((Real.cos (θ t_alg k.val.r.val) - 1 : ℝ) : ℂ) *
              Complex.ofReal (if k.val ∈ TR T hN n H k.val.r.val then
                st.v (k.val.r.val - 1) / Real.sqrt ((TR T hN n H k.val.r.val).card : ℝ) else 0) +
             ((-Real.sin (θ t_alg k.val.r.val) : ℝ) : ℂ) *
              Complex.ofReal (if k.val ∈ TR T hN n H k.val.r.val then
                st.u k.val.r.val / Real.sqrt ((TR T hN n H k.val.r.val).card : ℝ) else 0)) *
              (rotVecA hN t_alg k (⟨τ, V3Mode.active⟩, x, y) : ℂ) = 0 := by
          apply Finset.sum_eq_zero; intro k _
          have hA0 : rotVecA hN t_alg k (⟨τ, V3Mode.active⟩, x, y) = 0 := by
            unfold rotVecA; rw [if_neg]
            intro heq; apply hkey
            simp only [Prod.mk.injEq, V3Anc.mk.injEq] at heq
            have hv_pop := validTab_popTab k.property.1 k.property.2.1
            have hr_eq : τ.r.val = k.val.r.val - 1 := by
              have := congrArg (fun t : RawTab T N n => t.r.val) heq.1.1; simpa [popTab] using this
            have := k.property.2.1; have := k.property.2.2.1
            rw [heq.1.1, heq.2.1, heq.2.2]
            exact ⟨hv_pop.1, by simp [popTab]; omega, hv_pop.2.1, hv_pop.2.2⟩
          rw [hA0, Complex.ofReal_zero, mul_zero]
        rw [hsum0, add_zero]
        unfold v3EmbedV; congr 1; unfold v3EmbedVR rotV3State; dsimp only
        by_cases hrT : τ.r.val < T
        · rw [if_pos hrT, if_pos hrT]
          have hup := hu_par τ.r.val hpar
          rw [hup.1]
          have hnext_u : (if 1 ≤ τ.r.val ∧ τ.r.val ≤ t_alg then
              Real.sin (θ t_alg τ.r.val) * st.v (τ.r.val - 1) + Real.cos (θ t_alg τ.r.val) * 0 else 0) = 0 := by
            split_ifs
            · rw [(hv_par (τ.r.val - 1) (by omega)).1]; ring
            · rfl
          rw [hnext_u]
          by_cases hrt : τ.r.val < t_alg
          · have hact : τ.r.val < t_alg ∧ (τ.r.val + 1) % 2 = t_alg % 2 := by omega
            simp only [if_pos hact]
            have heV0 : eVVecR T hN n H τ.r.val (⟨τ, V3Mode.active⟩, x, y) = 0 := by
              unfold eVVecR; rw [if_neg]; rintro ⟨_, htr, hxnc, hy⟩
              dsimp only at htr hxnc hy
              have hv := (Finset.mem_filter.mp htr).2.1
              have hmem := (Finset.mem_filter.mp hxnc).2
              exact hkey ⟨hv, hrt, hmem.1, hy ▸ hmem.2⟩
            rw [heV0]; ring
          · simp only [if_neg hrt, false_and, ↓reduceIte]
        · rw [if_neg hrT, if_neg hrT]
  | idle x_s y_s =>
    have hA0 : ∀ k : RotKey T N n hN t_alg, rotVecA hN t_alg k (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by
      intro k; unfold rotVecA; rw [if_neg]; intro h; simp at h
    have hB0 : ∀ k : RotKey T N n hN t_alg, rotVecB hN t_alg k (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by
      intro k; unfold rotVecB; dsimp only; rw [if_neg]; intro h; have := congrArg V3Anc.mode h.1; cases this
    simp_rw [hA0, hB0, Complex.ofReal_zero, mul_zero, add_zero, Finset.sum_const_zero, add_zero]
    unfold v3EmbedV; congr 1; unfold v3EmbedVR rotV3State; dsimp only
    by_cases hrT : τ.r.val < T
    · rw [if_pos hrT, if_pos hrT]
      have h1 : euVecR T hN n H τ.r.val (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by unfold euVecR; simp
      have h2 : evVecR T hN n H τ.r.val (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by unfold evVecR; simp
      have h3 : eVVecR T hN n H τ.r.val (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by unfold eVVecR; simp
      rw [h1, h2, h3]; split_ifs <;> ring
    · rw [if_neg hrT, if_neg hrT]
  | readout x_s y_s =>
    have hA0 : ∀ k : RotKey T N n hN t_alg, rotVecA hN t_alg k (⟨τ, V3Mode.readout x_s y_s⟩, x, y) = 0 := by
      intro k; unfold rotVecA; rw [if_neg]; intro h; simp at h
    have hB0 : ∀ k : RotKey T N n hN t_alg, rotVecB hN t_alg k (⟨τ, V3Mode.readout x_s y_s⟩, x, y) = 0 := by
      intro k; unfold rotVecB; dsimp only; rw [if_neg]; intro h; have := congrArg V3Anc.mode h.1; cases this
    simp_rw [hA0, hB0, Complex.ofReal_zero, mul_zero, add_zero, Finset.sum_const_zero, add_zero]
    unfold v3EmbedV; congr 1; unfold v3EmbedVR rotV3State; dsimp only
    by_cases hrT : τ.r.val < T
    · rw [if_pos hrT, if_pos hrT]
      have h1 : euVecR T hN n H τ.r.val (⟨τ, V3Mode.readout x_s y_s⟩, x, y) = 0 := by unfold euVecR; simp
      have h2 : evVecR T hN n H τ.r.val (⟨τ, V3Mode.readout x_s y_s⟩, x, y) = 0 := by unfold evVecR; simp
      have h3 : eVVecR T hN n H τ.r.val (⟨τ, V3Mode.readout x_s y_s⟩, x, y) = 0 := by unfold eVVecR; simp
      rw [h1, h2, h3]; split_ifs <;> ring
    · rw [if_neg hrT, if_neg hrT]

/-- **Transfer 4 (`v3RotUnitary` on `v3Embed`):** `≤ 2 * √(12 * T * 2^n * δ)` via `v3EmbedV`! -/
theorem v3RotUnitary_v3Embed_dist_le {T N n : Nat} (hT : 2 ≤ T) (hN : 1 ≤ N) (h2TN : 2 * T < N)
    {δ : ℝ} (hδ_pos : 0 < δ) (H : Fin N → (Fin n → Bool)) (hbal : isBalanced H δ)
    (hTM : T < 2 ^ n) (hδM : 12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ ≤ 1)
    (hδN : 4 * ((2 ^ n : Nat) : ℝ) ≤ δ * (N : ℝ))
    {t_alg : Nat} (ht1 : 1 ≤ t_alg) (htT : t_alg < T) (θ : Nat → Nat → ℝ) (st : V3State)
    (h0 : st.c0 0 = 0) (hnorm : v3NormSq T st ≤ 1)
    (hnorm_rot : v3NormSq T (rotV3State θ t_alg st) ≤ 1)
    (hu_par : ∀ r, r % 2 ≠ t_alg % 2 → st.u r = 0 ∧ st.c0 r = 0)
    (hv_par : ∀ r, r % 2 = t_alg % 2 → st.v r = 0 ∧ st.c1 r = 0 ∧ st.ic r = 0) :
    vecDist (matMulVec (v3RotUnitary T hN n θ t_alg) (v3Embed T hN n H st))
        (v3Embed T hN n H (rotV3State θ t_alg st)) ≤
      2 * Real.sqrt (12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ) := by
  have hU := v3RotUnitary_unitary T hN n (by omega) θ t_alg
  have hex := v3RotUnitary_v3EmbedV_eq hT hN h2TN hδ_pos H hbal hTM hδM hδN ht1 htT θ st h0 hu_par hv_par
  have h1 := v3Embed_dist_v3EmbedV_le hT hN h2TN hδ_pos H hbal hTM hδM hδN t_alg st hnorm
  have h2 := v3Embed_dist_v3EmbedV_le hT hN h2TN hδ_pos H hbal hTM hδM hδN t_alg (rotV3State θ t_alg st) hnorm_rot
  calc vecDist (matMulVec (v3RotUnitary T hN n θ t_alg) (v3Embed T hN n H st))
          (v3Embed T hN n H (rotV3State θ t_alg st))
      ≤ vecDist (matMulVec (v3RotUnitary T hN n θ t_alg) (v3Embed T hN n H st))
          (matMulVec (v3RotUnitary T hN n θ t_alg) (v3EmbedV T hN n H t_alg st)) +
        vecDist (matMulVec (v3RotUnitary T hN n θ t_alg) (v3EmbedV T hN n H t_alg st))
          (v3Embed T hN n H (rotV3State θ t_alg st)) := vecDist_triangle _ _ _
    _ = vecDist (v3Embed T hN n H st) (v3EmbedV T hN n H t_alg st) +
        vecDist (v3Embed T hN n H (rotV3State θ t_alg st)) (v3EmbedV T hN n H t_alg (rotV3State θ t_alg st)) := by
          rw [vecDist_matMulVec_unitary _ hU, hex, vecDist_symm (v3EmbedV T hN n H t_alg (rotV3State θ t_alg st))]
    _ ≤ Real.sqrt (12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ) +
        Real.sqrt (12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ) := add_le_add h1 h2
    _ = 2 * Real.sqrt (12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ) := by ring

/-! #### Transfer 5: `v3ReadoutUnitary` on `v3Embed H (v3Run T)` (`≥ v3FiniteMCollProb`) -/

theorem v3ReadoutUnitary_v3Embed_coll_ge {T N n : Nat} (hT : 2 ≤ T) (hN : 1 ≤ N) (h2TN : 2 * T < N)
    {δ : ℝ} (hδ_pos : 0 < δ) (H : Fin N → (Fin n → Bool)) (hbal : isBalanced H δ)
    (hTM : T < 2 ^ n) (hδM : 12 * (T : ℝ) * ((2 ^ n : Nat) : ℝ) * δ ≤ 1)
    (hδN : 4 * ((2 ^ n : Nat) : ℝ) ≤ δ * (N : ℝ))
    (θ : Nat → Nat → ℝ) :
    v3FiniteMCollProb (2 ^ n) T θ ≤
      sliceCollProb hN H
        (matMulVec (v3ReadoutUnitary T hN n)
          (v3Embed T hN n H (v3Run (v3Prob (2 ^ n)) θ (singleSwapEta T) T))) := by
  classical
  have hbd := balanced_table_bounds hT hN hTM h2TN hδ_pos hδM hδN hbal
  rcases hbd with ⟨_, hTR_pos, hper_tau, _⟩
  set st := v3Run (v3Prob (2 ^ n)) θ (singleSwapEta T) T
  have hpar := v3Run_T_parity (T := T) (M := 2 ^ n) hT θ
  -- Restrict `sliceCollProb` to the disjoint union of `readout` (`r % 2 ≠ T % 2`) and `idle` (`1 ≤ r < T`)!
  let term : V3Idx T N n → ℝ := fun p =>
    if (v3Out hN p.1).1 ≠ (v3Out hN p.1).2 ∧ H (v3Out hN p.1).1 = H (v3Out hN p.1).2 then
      ‖matMulVec (v3ReadoutUnitary T hN n) (v3Embed T hN n H st) p‖ ^ 2 else 0
  have hterm_nn : ∀ p, 0 ≤ term p := fun p => by dsimp only [term]; split_ifs <;> positivity
  let S_read : Finset (V3Idx T N n) := Finset.univ.filter fun p =>
    match p.1.mode with
    | V3Mode.readout x_s y_s =>
      1 ≤ p.1.tab.r.val ∧ p.1.tab.r.val < T ∧ p.1.tab.r.val % 2 ≠ T % 2 ∧
      p.1.tab ∈ TR T hN n H p.1.tab.r.val ∧ x_s ∈ collSet H p.1.tab ∧ y_s = H x_s ∧
      p.2.1 = zeroX hN ∧ p.2.2 = zeroY n
    | _ => False
  let S_idle : Finset (V3Idx T N n) := Finset.univ.filter fun p =>
    match p.1.mode with
    | V3Mode.idle x_s y_s =>
      1 ≤ p.1.tab.r.val ∧ p.1.tab.r.val < T ∧
      p.1.tab ∈ TR T hN n H p.1.tab.r.val ∧ x_s ∈ collSet H p.1.tab ∧ y_s = H x_s ∧
      p.2.1 = zeroX hN
    | _ => False
  have hdisj : Disjoint S_read S_idle := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S_read, S_idle, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    cases hm : p.1.mode <;> simp [hm] at h1 h2
  have hsub : ∑ p ∈ S_read, term p + ∑ p ∈ S_idle, term p ≤ sliceCollProb hN H
      (matMulVec (v3ReadoutUnitary T hN n) (v3Embed T hN n H st)) := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg hterm_nn
  -- 1. Evaluate `∑ p ∈ S_read, term p = ∑ r ∈ Ico 1 T, st.c1 r ^ 2`:
  have hsum_read : ∑ p ∈ S_read, term p = ∑ r ∈ Finset.Ico 1 T, st.c1 r ^ 2 := by
    have hpt : ∀ p ∈ S_read, term p =
        st.c1 p.1.tab.r.val ^ 2 / (((TR T hN n H p.1.tab.r.val).card : ℝ) * ((collSet H p.1.tab).card : ℝ)) := by
      intro ⟨⟨τ, m⟩, x, y⟩ hp
      simp only [S_read, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      cases m with
      | active => simp at hp
      | idle _ _ => simp at hp
      | readout x_s y_s =>
        rcases hp with ⟨hr1, hrT, hpr, htr, hxco, hys, hx0, hy0⟩
        rcases (Finset.mem_filter.mp htr).2 with ⟨hv, _, hH⟩
        rcases (Finset.mem_filter.mp hxco).2 with ⟨hnx, hmy⟩
        have hcoll_out := (v3Out_coll_of_mode (hN := hN) hH hnx hmy).2
        dsimp only [term]
        rw [if_pos (by rw [hys]; exact hcoll_out)]
        unfold matMulVec v3ReadoutUnitary
        rw [permMat_mulVec _ (readoutInvolution_invol T hN n)]
        have hinv : readoutInvolution T hN n (⟨τ, V3Mode.readout x_s y_s⟩, x, y) =
            (⟨τ, V3Mode.active⟩, x_s, y_s) := by
          unfold readoutInvolution; dsimp only
          rw [if_pos ⟨hv, hnx, hys ▸ hmy, hx0, hy0⟩]
        rw [hinv]; unfold v3Embed; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        unfold v3EmbedR; dsimp only; rw [if_pos hrT]
        have hu0 := hpar.1 τ.r.val hpr
        rw [hu0.1, hu0.2]
        have hev0 : evVecR T hN n H τ.r.val (⟨τ, V3Mode.active⟩, x_s, y_s) = 0 := by
          unfold evVecR; rw [if_neg]; rintro ⟨_, _, hxn, _⟩
          simp only [ncSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxn; exact hxn.2 hmy
        have heic0 : eicVecR T hN n H τ.r.val (⟨τ, V3Mode.active⟩, x_s, y_s) = 0 := rfl
        rw [hev0, heic0]
        unfold ec1VecR; dsimp only; rw [if_pos ⟨rfl, htr, hxco, hys⟩]
        have hTR_p : (0 : ℝ) < ((TR T hN n H τ.r.val).card : ℝ) := by exact_mod_cast hTR_pos τ.r.val (by omega)
        have hc_p : (0 : ℝ) < ((collSet H τ).card : ℝ) := by exact_mod_cast (hper_tau τ.r.val (by omega) τ htr).1 hr1
        have hsq : (st.c1 τ.r.val * (1 / Real.sqrt (((TR T hN n H τ.r.val).card : ℝ) * ((collSet H τ).card : ℝ)))) ^ 2 =
            st.c1 τ.r.val ^ 2 / (((TR T hN n H τ.r.val).card : ℝ) * ((collSet H τ).card : ℝ)) := by
          rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)]; ring
        linarith only [hsq]
    rw [Finset.sum_congr rfl hpt]
    -- Re-index `S_read` as `(r ∈ Ico 1 T with r % 2 ≠ T % 2, τ ∈ TR H r, x_s ∈ collSet H τ)`:
    let R_odd := (Finset.Ico 1 T).filter (fun r => r % 2 ≠ T % 2)
    have hbij : ∑ p ∈ S_read,
          st.c1 p.1.tab.r.val ^ 2 / (((TR T hN n H p.1.tab.r.val).card : ℝ) * ((collSet H p.1.tab).card : ℝ)) =
        ∑ r ∈ R_odd, ∑ τ ∈ TR T hN n H r, ∑ _x ∈ collSet H τ,
          st.c1 r ^ 2 / (((TR T hN n H r).card : ℝ) * ((collSet H τ).card : ℝ)) := by
      rw [← Finset.sum_sigma R_odd (fun r => TR T hN n H r)
            (fun q => ∑ _x ∈ collSet H q.2, st.c1 q.1 ^ 2 / (((TR T hN n H q.1).card : ℝ) * ((collSet H q.2).card : ℝ))),
          ← Finset.sum_sigma (R_odd.sigma (fun r => TR T hN n H r)) (fun q => collSet H q.2)
            (fun q => st.c1 q.1.1 ^ 2 / (((TR T hN n H q.1.1).card : ℝ) * ((collSet H q.1.2).card : ℝ)))]
      symm
      apply Finset.sum_bij (fun (q : (_ : (_ : Nat) × RawTab T N n) × Fin N) _ =>
        (⟨q.1.2, V3Mode.readout q.2 (H q.2)⟩, zeroX hN, zeroY n))
      · intro q hq; rcases Finset.mem_sigma.mp hq with ⟨hq1, hx⟩
        rcases Finset.mem_sigma.mp hq1 with ⟨hr, htr⟩
        simp only [R_odd, Finset.mem_filter, Finset.mem_Ico] at hr
        have hreq : q.1.2.r.val = q.1.1 := (Finset.mem_filter.mp htr).2.2.1
        simp only [S_read, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact ⟨by omega, by omega, by omega, hreq.symm ▸ htr, hx⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Prod.mk.injEq, V3Anc.mk.injEq, V3Mode.readout.injEq] at heq
        have hτ : q₁.1.2 = q₂.1.2 := heq.1.1
        have hx : q₁.2 = q₂.2 := heq.1.2.1
        have hr1 : q₁.1.2.r.val = q₁.1.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hq₁).1).2).2.2.1
        have hr2 : q₂.1.2.r.val = q₂.1.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hq₂).1).2).2.2.1
        cases q₁ with | mk a₁ x₁ => cases a₁ with | mk r₁ t₁ =>
        cases q₂ with | mk a₂ x₂ => cases a₂ with | mk r₂ t₂ =>
        simp only at hτ hx hr1 hr2
        have hr : r₁ = r₂ := hr1.symm.trans (congrArg (fun t : RawTab T N n => t.r.val) hτ |>.trans hr2)
        subst hr; subst hτ; subst hx; rfl
      · intro ⟨⟨τ, m⟩, x, y⟩ hp
        simp only [S_read, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        cases m with
        | active => simp at hp
        | idle _ _ => simp at hp
        | readout x_s y_s =>
          rcases hp with ⟨hr1, hrT, hpr, htr, hxco, hys, hx0, hy0⟩
          refine ⟨⟨⟨τ.r.val, τ⟩, x_s⟩, ?_, by simp [hys, hx0, hy0]⟩
          refine Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨?_, htr⟩, hxco⟩
          simp [R_odd, hr1, hrT, hpr]
      · intro q hq
        have hreq : q.1.2.r.val = q.1.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hq).1).2).2.2.1
        simp only [hreq]
    rw [hbij]
    have hinner : ∀ r ∈ R_odd,
        ∑ τ ∈ TR T hN n H r, ∑ _x ∈ collSet H τ,
          st.c1 r ^ 2 / (((TR T hN n H r).card : ℝ) * ((collSet H τ).card : ℝ)) = st.c1 r ^ 2 := by
      intro r hr
      simp only [R_odd, Finset.mem_filter, Finset.mem_Ico] at hr
      have hTR_p : (0 : ℝ) < ((TR T hN n H r).card : ℝ) := by exact_mod_cast hTR_pos r (by omega)
      have hτ_eq : ∀ τ ∈ TR T hN n H r,
          ∑ _x ∈ collSet H τ, st.c1 r ^ 2 / (((TR T hN n H r).card : ℝ) * ((collSet H τ).card : ℝ)) =
          st.c1 r ^ 2 / ((TR T hN n H r).card : ℝ) := by
        intro τ hτ
        have hc_p : (0 : ℝ) < ((collSet H τ).card : ℝ) := by exact_mod_cast (hper_tau r (by omega) τ hτ).1 hr.1.1
        rw [Finset.sum_const, nsmul_eq_mul, div_mul_eq_div_div, mul_div_cancel₀ _ (ne_of_gt hc_p)]
      rw [Finset.sum_congr rfl hτ_eq, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hTR_p)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro r _
    by_cases hpr : r % 2 ≠ T % 2
    · rw [if_pos hpr]
    · push_neg at hpr; rw [if_neg (by omega), (hpar.2 r hpr).2]; ring
  -- 2. Evaluate `∑ p ∈ S_idle, term p = ∑ r ∈ Ico 1 T, st.ic r ^ 2`:
  have hsum_idle : ∑ p ∈ S_idle, term p = ∑ r ∈ Finset.Ico 1 T, st.ic r ^ 2 := by
    have hpt : ∀ p ∈ S_idle, term p =
        st.ic p.1.tab.r.val ^ 2 / (((TR T hN n H p.1.tab.r.val).card : ℝ) * ((collSet H p.1.tab).card : ℝ) * ((2 ^ n : Nat) : ℝ)) := by
      intro ⟨⟨τ, m⟩, x, y⟩ hp
      simp only [S_idle, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      cases m with
      | active => simp at hp
      | readout _ _ => simp at hp
      | idle x_s y_s =>
        rcases hp with ⟨hr1, hrT, htr, hxco, hys, hx0⟩
        rcases (Finset.mem_filter.mp htr).2 with ⟨_, _, hH⟩
        rcases (Finset.mem_filter.mp hxco).2 with ⟨hnx, hmy⟩
        have hcoll_out := (v3Out_coll_of_mode (hN := hN) hH hnx hmy).1
        dsimp only [term]
        rw [if_pos (by rw [hys]; exact hcoll_out)]
        unfold matMulVec v3ReadoutUnitary
        rw [permMat_mulVec _ (readoutInvolution_invol T hN n)]
        have hinv : readoutInvolution T hN n (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = (⟨τ, V3Mode.idle x_s y_s⟩, x, y) := rfl
        rw [hinv]; unfold v3Embed; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        unfold v3EmbedR; dsimp only; rw [if_pos hrT]
        have h1 : euVecR T hN n H τ.r.val (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by unfold euVecR; simp
        have h2 : evVecR T hN n H τ.r.val (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by unfold evVecR; simp
        have h3 : ec1VecR T hN n H τ.r.val (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by unfold ec1VecR; simp
        have h4 : ec0VecR T hN n H τ.r.val (⟨τ, V3Mode.idle x_s y_s⟩, x, y) = 0 := by unfold ec0VecR; simp
        rw [h1, h2, h3, h4]
        unfold eicVecR; dsimp only; rw [if_pos ⟨htr, hxco, hys, hx0⟩]
        have hTR_p : (0 : ℝ) < ((TR T hN n H τ.r.val).card : ℝ) := by exact_mod_cast hTR_pos τ.r.val (by omega)
        have hc_p : (0 : ℝ) < ((collSet H τ).card : ℝ) := by exact_mod_cast (hper_tau τ.r.val (by omega) τ htr).1 hr1
        have hsq : (st.ic τ.r.val * (1 / Real.sqrt (((TR T hN n H τ.r.val).card : ℝ) * ((collSet H τ).card : ℝ) * ((2 ^ n : Nat) : ℝ)))) ^ 2 =
            st.ic τ.r.val ^ 2 / (((TR T hN n H τ.r.val).card : ℝ) * ((collSet H τ).card : ℝ) * ((2 ^ n : Nat) : ℝ)) := by
          rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)]; ring
        linarith only [hsq]
    rw [Finset.sum_congr rfl hpt]
    have hbij : ∑ p ∈ S_idle,
          st.ic p.1.tab.r.val ^ 2 / (((TR T hN n H p.1.tab.r.val).card : ℝ) * ((collSet H p.1.tab).card : ℝ) * ((2 ^ n : Nat) : ℝ)) =
        ∑ r ∈ Finset.Ico 1 T, ∑ τ ∈ TR T hN n H r, ∑ _x ∈ collSet H τ, ∑ _y : Fin n → Bool,
          st.ic r ^ 2 / (((TR T hN n H r).card : ℝ) * ((collSet H τ).card : ℝ) * ((2 ^ n : Nat) : ℝ)) := by
      rw [← Finset.sum_sigma (Finset.Ico 1 T) (fun r => TR T hN n H r)
            (fun q => ∑ _x ∈ collSet H q.2, ∑ _y : Fin n → Bool,
              st.ic q.1 ^ 2 / (((TR T hN n H q.1).card : ℝ) * ((collSet H q.2).card : ℝ) * ((2 ^ n : Nat) : ℝ))),
          ← Finset.sum_sigma ((Finset.Ico 1 T).sigma (fun r => TR T hN n H r)) (fun q => collSet H q.2)
            (fun q => ∑ _y : Fin n → Bool,
              st.ic q.1.1 ^ 2 / (((TR T hN n H q.1.1).card : ℝ) * ((collSet H q.1.2).card : ℝ) * ((2 ^ n : Nat) : ℝ))),
          ← Finset.sum_sigma (((Finset.Ico 1 T).sigma (fun r => TR T hN n H r)).sigma (fun q => collSet H q.2))
            (fun _ => (Finset.univ : Finset (Fin n → Bool)))
            (fun q => st.ic q.1.1.1 ^ 2 / (((TR T hN n H q.1.1.1).card : ℝ) * ((collSet H q.1.1.2).card : ℝ) * ((2 ^ n : Nat) : ℝ)))]
      symm
      apply Finset.sum_bij (fun (q : (_ : (_ : (_ : Nat) × RawTab T N n) × Fin N) × (Fin n → Bool)) _ =>
        (⟨q.1.1.2, V3Mode.idle q.1.2 (H q.1.2)⟩, zeroX hN, q.2))
      · intro q hq; rcases Finset.mem_sigma.mp hq with ⟨hq1, _⟩
        rcases Finset.mem_sigma.mp hq1 with ⟨hq2, hx⟩
        rcases Finset.mem_sigma.mp hq2 with ⟨hr, htr⟩
        simp only [Finset.mem_Ico] at hr
        have hreq : q.1.1.2.r.val = q.1.1.1 := (Finset.mem_filter.mp htr).2.2.1
        simp only [S_idle, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact ⟨by omega, by omega, hreq.symm ▸ htr, hx⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Prod.mk.injEq, V3Anc.mk.injEq, V3Mode.idle.injEq] at heq
        have hτ : q₁.1.1.2 = q₂.1.1.2 := heq.1.1
        have hx : q₁.1.2 = q₂.1.2 := heq.1.2.1
        have hy : q₁.2 = q₂.2 := heq.2.2
        have hr1 : q₁.1.1.2.r.val = q₁.1.1.1 :=
          (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hq₁).1).1).2).2.2.1
        have hr2 : q₂.1.1.2.r.val = q₂.1.1.1 :=
          (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hq₂).1).1).2).2.2.1
        cases q₁ with | mk b₁ y₁ => cases b₁ with | mk a₁ x₁ => cases a₁ with | mk r₁ t₁ =>
        cases q₂ with | mk b₂ y₂ => cases b₂ with | mk a₂ x₂ => cases a₂ with | mk r₂ t₂ =>
        simp only at hτ hx hy hr1 hr2
        have hr : r₁ = r₂ := hr1.symm.trans (congrArg (fun t : RawTab T N n => t.r.val) hτ |>.trans hr2)
        subst hr; subst hτ; subst hx; subst hy; rfl
      · intro ⟨⟨τ, m⟩, x, y⟩ hp
        simp only [S_idle, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        cases m with
        | active => simp at hp
        | readout _ _ => simp at hp
        | idle x_s y_s =>
          rcases hp with ⟨hr1, hrT, htr, hxco, hys, hx0⟩
          refine ⟨⟨⟨⟨τ.r.val, τ⟩, x_s⟩, y⟩, ?_, by simp [hys, hx0]⟩
          exact Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨hr1, hrT⟩, htr⟩, hxco⟩, Finset.mem_univ _⟩
      · intro q hq
        have hreq : q.1.1.2.r.val = q.1.1.1 :=
          (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hq).1).1).2).2.2.1
        simp only [hreq]
    rw [hbij]
    apply Finset.sum_congr rfl; intro r hr
    simp only [Finset.mem_Ico] at hr
    have hTR_p : (0 : ℝ) < ((TR T hN n H r).card : ℝ) := by exact_mod_cast hTR_pos r (by omega)
    have h2n_p : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
    have hτ_eq : ∀ τ ∈ TR T hN n H r,
        ∑ _x ∈ collSet H τ, ∑ _y : Fin n → Bool,
          st.ic r ^ 2 / (((TR T hN n H r).card : ℝ) * ((collSet H τ).card : ℝ) * ((2 ^ n : Nat) : ℝ)) =
        st.ic r ^ 2 / ((TR T hN n H r).card : ℝ) := by
      intro τ hτ
      have hc_p : (0 : ℝ) < ((collSet H τ).card : ℝ) := by exact_mod_cast (hper_tau r (by omega) τ hτ).1 hr.1
      have hcard : (Fintype.card (Fin n → Bool) : ℝ) = ((2 ^ n : Nat) : ℝ) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      exact real_idle_cancel hTR_p hc_p h2n_p
    rw [Finset.sum_congr rfl hτ_eq, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hTR_p)]
  unfold v3FiniteMCollProb
  rw [Finset.sum_add_distrib]
  linarith only [hsub, hsum_read, hsum_idle]

end OperatorTransfers

end QROMExactConstants.V3OperatorTransfers
