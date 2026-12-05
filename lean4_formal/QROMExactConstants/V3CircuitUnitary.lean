/-
V3CircuitUnitary.lean
Round 14 Module 1 — Concrete H-independent unitary circuit construction for our
Coherent Dynamic-Table + `|+^n⟩` Collision-Buffer algorithm (`V3 DTC-BHT`) directly
on the literal standard bitstring XOR-QROM register `AlgIdx (V3Anc T N n) (Fin N) (Fin n → Bool)`.

Proved exclusively in pure standard axioms (`[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `Lean.ofReduceBool`, zero `native_decide`).

Contents:
  1. Generic finite-dimensional unitary matrix builders (`permMat`, `blockDiffMat`, `ortho2DMat`)
     with exact `Uᴴ * U = 1` unitarity and explicit `mulVec` action formulas.
  2. Concrete finite ancilla type `V3Anc T N n` (`RawTab T N n × V3Mode N n`), table validity
     `validTab`, table extension/pop (`extTab`, `popTab`), and deterministic readout `v3Out`.
  3. Concrete H-independent algorithm unitaries:
     - `v3InitVec` (`v₀` with `∑ ‖v₀‖² = 1`) and `v3InitUnitary := 1`
     - `v3BufUnitary` (`F(η)` between active colliding states and `|+^n⟩` idle buffer)
     - `v3DiffUnitary` (Grover diffusion `2|u(τ)⟩⟨u(τ)| - I` on unqueried levels)
     - `v3RotUnitary` (`R(θ)` brickwork table-insertion rotation between `|A(τ')⟩` and `|B(τ')⟩`)
     - `v3ReadoutUnitary` (involution copying active colliding pairs into `readout` ancilla)
     - `v3AlgUnitary` combining them into the exact `T`-query sequence with `∀ t, Uᴴ * U = 1`!
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import QROMExactConstants.StandardOracleCollisionFinding
import QROMExactConstants.CoherentDynamicTableBHT

namespace QROMExactConstants.V3CircuitUnitary

open Matrix BigOperators Real Complex
  QROMExactConstants.LocalToGlobalQROM
  QROMExactConstants.EndToEndQROMInduction
  QROMExactConstants.StandardOracleCollisionFinding
  QROMExactConstants.CoherentDynamicTableBHT

/-! ### Part 1: Generic Finite-Dimensional Unitary Matrix Builders -/

section GenericUnitaryBuilders

variable {ι γ K : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq γ] [Fintype K] [DecidableEq K]

/-- Permutation matrix of an involution `σ : ι → ι` (`σ (σ p) = p`). -/
def permMat (σ : ι → ι) : Matrix ι ι ℂ :=
  fun p q => if σ q = p then 1 else 0

theorem permMat_unitary (σ : ι → ι) (hσ : ∀ p, σ (σ p) = p) :
    (permMat σ)ᴴ * permMat σ = 1 := by
  ext p q
  simp only [Matrix.mul_apply, conjTranspose_apply, permMat, Matrix.one_apply]
  have hterm : ∀ k : ι,
      star (if σ p = k then (1 : ℂ) else 0) * (if σ q = k then 1 else 0) =
      if k = σ p then (if σ q = σ p then (1 : ℂ) else 0) else 0 := by
    intro k
    by_cases h1 : k = σ p
    · subst h1; simp
    · have h1' : σ p ≠ k := Ne.symm h1
      simp [h1, h1']
  simp_rw [hterm]; simp
  have hiff : σ q = σ p ↔ p = q := by
    constructor
    · intro h; have := congrArg σ h; rw [hσ q, hσ p] at this; exact this.symm
    · intro h; rw [h]
  by_cases h : p = q
  · rw [if_pos h, if_pos (hiff.mpr h)]
  · rw [if_neg h, if_neg (mt hiff.mp h)]

lemma permMat_mulVec (σ : ι → ι) (hσ : ∀ p, σ (σ p) = p) (ψ : ι → ℂ) (p : ι) :
    ∑ q : ι, permMat σ p q * ψ q = ψ (σ p) := by
  have hterm : ∀ q : ι, permMat σ p q * ψ q = if q = σ p then ψ q else 0 := by
    intro q; unfold permMat
    have hiff : σ q = p ↔ q = σ p := by
      constructor
      · intro h; rw [← h, hσ q]
      · intro h; rw [h, hσ p]
    by_cases h : q = σ p
    · rw [if_pos (hiff.mpr h), if_pos h, one_mul]
    · rw [if_neg (mt hiff.mp h), if_neg h, zero_mul]
  simp_rw [hterm]; simp

/-- Blockwise Householder reflection `2 |u_g⟩⟨u_g| - I` on each block `block p = some g`,
    and identity on `block p = none`. -/
noncomputable def blockDiffMat (block : ι → Option γ) (u : γ → ι → ℝ) : Matrix ι ι ℂ :=
  fun p q =>
    match block p, block q with
    | some g₁, some g₂ =>
      if g₁ = g₂ then ((2 * u g₁ p * u g₁ q - (if p = q then 1 else 0) : ℝ) : ℂ) else 0
    | none, none => if p = q then 1 else 0
    | _, _ => 0

theorem blockDiffMat_unitary (block : ι → Option γ) (u : γ → ι → ℝ)
    (hsupp : ∀ g p, block p ≠ some g → u g p = 0)
    (hnorm : ∀ g, (∃ p, block p = some g) → ∑ p : ι, u g p ^ 2 = 1) :
    (blockDiffMat block u)ᴴ * blockDiffMat block u = 1 := by
  ext p q
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
  -- Entry `(p, q)` is real and splits by `block p`, `block q`!
  cases hp : block p with
  | none =>
    cases hq : block q with
    | none =>
      have hterm : ∀ k : ι,
          star (blockDiffMat block u k p) * blockDiffMat block u k q =
          if k = p then (if p = q then (1 : ℂ) else 0) else 0 := by
        intro k
        unfold blockDiffMat
        cases hk : block k with
        | none =>
          rw [hp, hq]
          by_cases hkp : k = p
          · subst hkp; simp
          · simp [hkp]
        | some g =>
          have hkp : k ≠ p := by intro h; subst h; rw [hk] at hp; cases hp
          rw [hp, hq]; simp [hkp]
      simp_rw [hterm]; simp
    | some g₂ =>
      have hpq : p ≠ q := by intro h; subst h; rw [hp] at hq; cases hq
      rw [if_neg hpq]
      apply Finset.sum_eq_zero; intro k _
      unfold blockDiffMat; cases hk : block k <;> rw [hp, hq] <;> simp
  | some g₁ =>
    cases hq : block q with
    | none =>
      have hpq : p ≠ q := by intro h; subst h; rw [hp] at hq; cases hq
      rw [if_neg hpq]
      apply Finset.sum_eq_zero; intro k _
      unfold blockDiffMat; cases hk : block k <;> rw [hp, hq] <;> simp
    | some g₂ =>
      by_cases hg : g₁ = g₂
      · subst hg
        have hterm : ∀ k : ι,
            star (blockDiffMat block u k p) * blockDiffMat block u k q =
            (((4 * u g₁ p * u g₁ q) * u g₁ k ^ 2 -
              2 * u g₁ p * (if k = q then u g₁ k else 0) -
              2 * u g₁ q * (if k = p then u g₁ k else 0) +
              (if k = p ∧ k = q then 1 else 0) : ℝ) : ℂ) := by
          intro k
          unfold blockDiffMat
          cases hk : block k with
          | none =>
            rw [hp, hq]
            have hu0 : u g₁ k = 0 := hsupp g₁ k (by rw [hk]; simp)
            have hkp : k ≠ p := by intro h; subst h; rw [hk] at hp; cases hp
            have hkq : k ≠ q := by intro h; subst h; rw [hk] at hq; cases hq
            simp [hu0, hkp, hkq]
          | some gk =>
            rw [hp, hq]
            by_cases hgk : gk = g₁
            · subst hgk
              simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
              congr 1
              by_cases hkp : k = p
              · subst hkp
                by_cases hpq : k = q
                · subst hpq; simp; ring
                · simp [hpq]; ring
              · by_cases hkq : k = q
                · subst hkq; simp [hkp, Ne.symm hkp]; ring
                · simp [hkp, hkq]; ring
            · have hu0 : u g₁ k = 0 := hsupp g₁ k (by rw [hk]; simp [hgk])
              have hkp : k ≠ p := by intro h; subst h; rw [hk] at hp; exact hgk (Option.some.inj hp)
              have hkq : k ≠ q := by intro h; subst h; rw [hk] at hq; exact hgk (Option.some.inj hq)
              simp [hgk, hu0, hkp, hkq]
        simp_rw [hterm, ← Complex.ofReal_sum]
        have hreal : ∑ k : ι, ((4 * u g₁ p * u g₁ q) * u g₁ k ^ 2 -
            2 * u g₁ p * (if k = q then u g₁ k else 0) -
            2 * u g₁ q * (if k = p then u g₁ k else 0) +
            (if k = p ∧ k = q then (1 : ℝ) else 0)) = if p = q then 1 else 0 := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hnorm g₁ ⟨p, hp⟩]
          have hs1 : ∑ k : ι, (if k = q then u g₁ k else 0) = u g₁ q := by simp
          have hs2 : ∑ k : ι, (if k = p then u g₁ k else 0) = u g₁ p := by simp
          have hs3 : ∑ k : ι, (if k = p ∧ k = q then (1 : ℝ) else 0) = if p = q then 1 else 0 := by
            have hrew : ∀ k : ι, (if k = p ∧ k = q then (1 : ℝ) else 0) =
                if k = p then (if p = q then 1 else 0) else 0 := fun k => by
              by_cases h1 : k = p
              · subst h1; simp
              · simp [h1]
            simp_rw [hrew]; simp
          rw [hs1, hs2, hs3]; ring
        rw [hreal]; split_ifs <;> simp
      · have hpq : p ≠ q := by intro h; subst h; rw [hp] at hq; exact hg (Option.some.inj hq)
        rw [if_neg hpq]
        apply Finset.sum_eq_zero; intro k _
        unfold blockDiffMat; cases hk : block k with
        | none => rw [hp, hq]; simp
        | some gk =>
          rw [hp, hq]
          by_cases h1 : gk = g₁
          · subst h1; simp [hg]
          · simp [h1]

lemma blockDiffMat_mulVec_none (block : ι → Option γ) (u : γ → ι → ℝ)
    (ψ : ι → ℂ) {p : ι} (hp : block p = none) :
    ∑ q : ι, blockDiffMat block u p q * ψ q = ψ p := by
  have hterm : ∀ q : ι, blockDiffMat block u p q * ψ q = if q = p then ψ q else 0 := by
    intro q; unfold blockDiffMat; rw [hp]
    cases hq : block q with
    | none =>
      by_cases hqp : q = p
      · subst hqp; simp
      · have hpq : p ≠ q := Ne.symm hqp
        simp [hqp, hpq]
    | some g =>
      have hqp : q ≠ p := by intro h; subst h; rw [hp] at hq; cases hq
      simp [hqp]
  simp_rw [hterm]; simp

lemma blockDiffMat_mulVec_some (block : ι → Option γ) (u : γ → ι → ℝ)
    (hsupp : ∀ g p, block p ≠ some g → u g p = 0)
    (ψ : ι → ℂ) {p : ι} {g : γ} (hp : block p = some g) :
    ∑ q : ι, blockDiffMat block u p q * ψ q =
      ((2 * u g p : ℝ) : ℂ) * (∑ q : ι, ((u g q : ℝ) : ℂ) * ψ q) - ψ p := by
  have hterm : ∀ q : ι, blockDiffMat block u p q * ψ q =
      ((2 * u g p : ℝ) : ℂ) * (((u g q : ℝ) : ℂ) * ψ q) - (if q = p then ψ q else 0) := by
    intro q; unfold blockDiffMat; rw [hp]
    cases hq : block q with
    | none =>
      have hu0 : u g q = 0 := hsupp g q (by rw [hq]; simp)
      have hqp : q ≠ p := by intro h; subst h; rw [hp] at hq; cases hq
      simp [hu0, hqp]
    | some g₂ =>
      by_cases hg : g = g₂
      · subst hg
        by_cases hqp : q = p
        · subst hqp; simp; ring
        · have hpq : p ≠ q := Ne.symm hqp
          simp [hqp, hpq]; ring
      · have hu0 : u g q = 0 := hsupp g q (by rw [hq]; simp [Ne.symm hg])
        have hqp : q ≠ p := by intro h; subst h; rw [hp] at hq; exact hg (Option.some.inj hq)
        simp [hg, hu0, hqp]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp

/-- Direct sum of pairwise-orthogonal 2D real orthogonal rotations/reflections
    on `span {a k, b k}` (`k : K`), acting as identity on the orthogonal complement. -/
noncomputable def ortho2DMat (a b : K → ι → ℝ) (c11 c12 c21 c22 : K → ℝ) : Matrix ι ι ℂ :=
  fun p q =>
    (if p = q then (1 : ℂ) else 0) +
    ∑ k : K,
      ((((c11 k - 1) * a k p * a k q + c12 k * a k p * b k q +
         c21 k * b k p * a k q + (c22 k - 1) * b k p * b k q : ℝ) : ℂ))

theorem ortho2DMat_unitary (a b : K → ι → ℝ) (c11 c12 c21 c22 : K → ℝ)
    (haa : ∀ k₁ k₂, ∑ p : ι, a k₁ p * a k₂ p = if k₁ = k₂ then 1 else 0)
    (hbb : ∀ k₁ k₂, ∑ p : ι, b k₁ p * b k₂ p = if k₁ = k₂ then 1 else 0)
    (hab : ∀ k₁ k₂, ∑ p : ι, a k₁ p * b k₂ p = 0)
    (hc1 : ∀ k, c11 k ^ 2 + c21 k ^ 2 = 1)
    (hc2 : ∀ k, c12 k ^ 2 + c22 k ^ 2 = 1)
    (hc12 : ∀ k, c11 k * c12 k + c21 k * c22 k = 0) :
    (ortho2DMat a b c11 c12 c21 c22)ᴴ * ortho2DMat a b c11 c12 c21 c22 = 1 := by
  let Δ : ι → ι → ℝ := fun p q =>
    ∑ k : K, ((c11 k - 1) * a k p * a k q + c12 k * a k p * b k q +
              c21 k * b k p * a k q + (c22 k - 1) * b k p * b k q)
  have hM : ∀ p q, ortho2DMat a b c11 c12 c21 c22 p q =
      (((if p = q then (1 : ℝ) else 0) + Δ p q : ℝ) : ℂ) := fun p q => by
    unfold ortho2DMat; simp only [Δ, Complex.ofReal_add, Complex.ofReal_sum]; split_ifs <;> simp
  have hba : ∀ k₁ k₂, ∑ p : ι, b k₁ p * a k₂ p = 0 := fun k₁ k₂ => by
    have h := hab k₂ k₁
    simpa [mul_comm] using h
  ext p q
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, hM,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  -- Prove the real identity `∑ r, (δ_{r,p} + Δ r p) * (δ_{r,q} + Δ r q) = δ_{p,q}`!
  have hreal : ∑ r : ι, ((if r = p then (1 : ℝ) else 0) + Δ r p) * ((if r = q then 1 else 0) + Δ r q) =
      if p = q then 1 else 0 := by
    have hexp : ∀ r : ι,
        ((if r = p then (1 : ℝ) else 0) + Δ r p) * ((if r = q then 1 else 0) + Δ r q) =
        (if r = p then (if p = q then (1 : ℝ) else 0) else 0) +
        (if r = p then Δ r q else 0) + (if r = q then Δ r p else 0) + Δ r p * Δ r q := by
      intro r; by_cases h1 : r = p <;> by_cases h2 : r = q
      · subst h1; simp [h2]; ring
      · subst h1; simp [h2]; ring
      · subst h2; simp [h1]; ring
      · simp [h1, h2]
    simp_rw [hexp, Finset.sum_add_distrib]; simp
    -- Compute `∑ r, Δ r p * Δ r q` by expanding `Δ` over `k₁, k₂ : K`!
    have hprod : ∑ r : ι, Δ r p * Δ r q = -(Δ p q + Δ q p) := by
      have hterm : ∀ r : ι, Δ r p * Δ r q =
          ∑ k₁ : K, ∑ k₂ : K,
            ((c11 k₁ - 1) * a k₁ r * a k₁ p + c12 k₁ * a k₁ r * b k₁ p +
             c21 k₁ * b k₁ r * a k₁ p + (c22 k₁ - 1) * b k₁ r * b k₁ p) *
            ((c11 k₂ - 1) * a k₂ r * a k₂ q + c12 k₂ * a k₂ r * b k₂ q +
             c21 k₂ * b k₂ r * a k₂ q + (c22 k₂ - 1) * b k₂ r * b k₂ q) := fun r => by
        simp only [Δ, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k₁ _
        rw [Finset.mul_sum]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hswap : ∀ k₁ : K,
          ∑ r : ι, ∑ k₂ : K,
            ((c11 k₁ - 1) * a k₁ r * a k₁ p + c12 k₁ * a k₁ r * b k₁ p +
             c21 k₁ * b k₁ r * a k₁ p + (c22 k₁ - 1) * b k₁ r * b k₁ p) *
            ((c11 k₂ - 1) * a k₂ r * a k₂ q + c12 k₂ * a k₂ r * b k₂ q +
             c21 k₂ * b k₂ r * a k₂ q + (c22 k₂ - 1) * b k₂ r * b k₂ q) =
          ∑ k₂ : K, ∑ r : ι,
            ((c11 k₁ - 1) * a k₁ r * a k₁ p + c12 k₁ * a k₁ r * b k₁ p +
             c21 k₁ * b k₁ r * a k₁ p + (c22 k₁ - 1) * b k₁ r * b k₁ p) *
            ((c11 k₂ - 1) * a k₂ r * a k₂ q + c12 k₂ * a k₂ r * b k₂ q +
             c21 k₂ * b k₂ r * a k₂ q + (c22 k₂ - 1) * b k₂ r * b k₂ q) := fun _ => Finset.sum_comm
      simp_rw [hswap]
      -- For fixed `k₁, k₂`, write the inner sum over `r` as a linear combo of `haa, hab, hba, hbb`!
      have hinner : ∀ k₁ k₂ : K,
          ∑ r : ι,
            ((c11 k₁ - 1) * a k₁ r * a k₁ p + c12 k₁ * a k₁ r * b k₁ p +
             c21 k₁ * b k₁ r * a k₁ p + (c22 k₁ - 1) * b k₁ r * b k₁ p) *
            ((c11 k₂ - 1) * a k₂ r * a k₂ q + c12 k₂ * a k₂ r * b k₂ q +
             c21 k₂ * b k₂ r * a k₂ q + (c22 k₂ - 1) * b k₂ r * b k₂ q) =
          if k₁ = k₂ then
            -(((c11 k₁ - 1) * a k₁ p * a k₁ q + c12 k₁ * a k₁ p * b k₁ q +
               c21 k₁ * b k₁ p * a k₁ q + (c22 k₁ - 1) * b k₁ p * b k₁ q) +
              ((c11 k₁ - 1) * a k₁ q * a k₁ p + c12 k₁ * a k₁ q * b k₁ p +
               c21 k₁ * b k₁ q * a k₁ p + (c22 k₁ - 1) * b k₁ q * b k₁ p))
          else 0 := by
        intro k₁ k₂
        set α₁ := (c11 k₁ - 1) * a k₁ p + c12 k₁ * b k₁ p
        set β₁ := c21 k₁ * a k₁ p + (c22 k₁ - 1) * b k₁ p
        set α₂ := (c11 k₂ - 1) * a k₂ q + c12 k₂ * b k₂ q
        set β₂ := c21 k₂ * a k₂ q + (c22 k₂ - 1) * b k₂ q
        have hfac : ∀ r : ι,
            ((c11 k₁ - 1) * a k₁ r * a k₁ p + c12 k₁ * a k₁ r * b k₁ p +
             c21 k₁ * b k₁ r * a k₁ p + (c22 k₁ - 1) * b k₁ r * b k₁ p) *
            ((c11 k₂ - 1) * a k₂ r * a k₂ q + c12 k₂ * a k₂ r * b k₂ q +
             c21 k₂ * b k₂ r * a k₂ q + (c22 k₂ - 1) * b k₂ r * b k₂ q) =
            (α₁ * α₂) * (a k₁ r * a k₂ r) + (α₁ * β₂) * (a k₁ r * b k₂ r) +
            (β₁ * α₂) * (b k₁ r * a k₂ r) + (β₁ * β₂) * (b k₁ r * b k₂ r) := fun r => by
          simp only [α₁, β₁, α₂, β₂]; ring
        simp_rw [hfac, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [haa k₁ k₂, hab k₁ k₂, hba k₁ k₂, hbb k₁ k₂]
        by_cases hk : k₁ = k₂
        · subst hk; simp only [↓reduceIte, mul_one, mul_zero, add_zero]
          simp only [α₁, β₁, α₂, β₂]
          have h1 := hc1 k₁; have h2 := hc2 k₁; have h12 := hc12 k₁
          have hid : ((c11 k₁ - 1) * a k₁ p + c12 k₁ * b k₁ p) * ((c11 k₁ - 1) * a k₁ q + c12 k₁ * b k₁ q) +
              (c21 k₁ * a k₁ p + (c22 k₁ - 1) * b k₁ p) * (c21 k₁ * a k₁ q + (c22 k₁ - 1) * b k₁ q) +
              (((c11 k₁ - 1) * a k₁ p * a k₁ q + c12 k₁ * a k₁ p * b k₁ q +
                c21 k₁ * b k₁ p * a k₁ q + (c22 k₁ - 1) * b k₁ p * b k₁ q) +
               ((c11 k₁ - 1) * a k₁ q * a k₁ p + c12 k₁ * a k₁ q * b k₁ p +
                c21 k₁ * b k₁ q * a k₁ p + (c22 k₁ - 1) * b k₁ q * b k₁ p)) =
              (c11 k₁ ^ 2 + c21 k₁ ^ 2 - 1) * (a k₁ p * a k₁ q) +
              (c12 k₁ ^ 2 + c22 k₁ ^ 2 - 1) * (b k₁ p * b k₁ q) +
              (c11 k₁ * c12 k₁ + c21 k₁ * c22 k₁) * (a k₁ p * b k₁ q + b k₁ p * a k₁ q) := by ring
          rw [h1, h2, h12] at hid
          linarith only [hid]
        · simp [hk]
      simp_rw [hinner]
      have hdiag : ∀ k₁ : K,
          ∑ k₂ : K, (if k₁ = k₂ then
            -(((c11 k₁ - 1) * a k₁ p * a k₁ q + c12 k₁ * a k₁ p * b k₁ q +
               c21 k₁ * b k₁ p * a k₁ q + (c22 k₁ - 1) * b k₁ p * b k₁ q) +
              ((c11 k₁ - 1) * a k₁ q * a k₁ p + c12 k₁ * a k₁ q * b k₁ p +
               c21 k₁ * b k₁ q * a k₁ p + (c22 k₁ - 1) * b k₁ q * b k₁ p)) else 0) =
          -(((c11 k₁ - 1) * a k₁ p * a k₁ q + c12 k₁ * a k₁ p * b k₁ q +
             c21 k₁ * b k₁ p * a k₁ q + (c22 k₁ - 1) * b k₁ p * b k₁ q) +
            ((c11 k₁ - 1) * a k₁ q * a k₁ p + c12 k₁ * a k₁ q * b k₁ p +
             c21 k₁ * b k₁ q * a k₁ p + (c22 k₁ - 1) * b k₁ q * b k₁ p)) := fun k₁ => by
        simp [Finset.sum_ite_eq]
      simp_rw [hdiag]
      rw [Finset.sum_neg_distrib, Finset.sum_add_distrib]
    linarith only [hprod]
  rw [hreal]; split_ifs <;> simp

omit [DecidableEq K] in
lemma ortho2DMat_mulVec (a b : K → ι → ℝ) (c11 c12 c21 c22 : K → ℝ) (ψ : ι → ℂ) (p : ι) :
    ∑ q : ι, ortho2DMat a b c11 c12 c21 c22 p q * ψ q =
      ψ p + ∑ k : K,
        ((((c11 k - 1 : ℝ) : ℂ) * (∑ q : ι, (a k q : ℂ) * ψ q) +
          ((c12 k : ℝ) : ℂ) * (∑ q : ι, (b k q : ℂ) * ψ q)) * (a k p : ℂ) +
         (((c21 k : ℝ) : ℂ) * (∑ q : ι, (a k q : ℂ) * ψ q) +
          ((c22 k - 1 : ℝ) : ℂ) * (∑ q : ι, (b k q : ℂ) * ψ q)) * (b k p : ℂ)) := by
  unfold ortho2DMat
  have hterm : ∀ q : ι,
      ((if p = q then (1 : ℂ) else 0) +
       ∑ k : K, (((c11 k - 1) * a k p * a k q + c12 k * a k p * b k q +
                  c21 k * b k p * a k q + (c22 k - 1) * b k p * b k q : ℝ) : ℂ)) * ψ q =
      (if q = p then ψ q else 0) +
      ∑ k : K, ((((c11 k - 1 : ℝ) : ℂ) * ((a k q : ℂ) * ψ q) +
                 ((c12 k : ℝ) : ℂ) * ((b k q : ℂ) * ψ q)) * (a k p : ℂ) +
                (((c21 k : ℝ) : ℂ) * ((a k q : ℂ) * ψ q) +
                 ((c22 k - 1 : ℝ) : ℂ) * ((b k q : ℂ) * ψ q)) * (b k p : ℂ)) := by
    intro q
    rw [add_mul, Finset.sum_mul]
    congr 1
    · by_cases h : q = p
      · subst h; simp
      · simp [h, Ne.symm h]
    · apply Finset.sum_congr rfl; intro k _
      push_cast; ring
  rw [Finset.sum_congr rfl (fun q _ => hterm q), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

end GenericUnitaryBuilders

/-! ### Part 2: Concrete Finite Ancilla Type `V3Anc`, Valid Tables, and Readout -/

/-- Default zero bitstring `0^n : Fin n → Bool`. -/
def zeroY (n : Nat) : Fin n → Bool := fun _ => false

/-- Default zero input `0 : Fin N` (when `1 ≤ N`). -/
def zeroX {N : Nat} (hN : 1 ≤ N) : Fin N := ⟨0, hN⟩

/-- Ancilla mode of V3: active query, `|+^n⟩` idle collision buffer, or final readout register. -/
inductive V3Mode (N n : Nat) where
  | active : V3Mode N n
  | idle (x_star : Fin N) (y_star : Fin n → Bool) : V3Mode N n
  | readout (x_star : Fin N) (y_star : Fin n → Bool) : V3Mode N n
  deriving DecidableEq

/-- Fixed-length raw ordered table `(r, xs, ys)` storing up to `T` input-output pairs. -/
structure RawTab (T N n : Nat) where
  r  : Fin (T + 1)
  xs : Fin T → Fin N
  ys : Fin T → (Fin n → Bool)
  deriving DecidableEq

/-- Concrete finite ancilla register for V3 inside `execStdBitstringXorQROM`. -/
structure V3Anc (T N n : Nat) where
  tab  : RawTab T N n
  mode : V3Mode N n
  deriving DecidableEq

noncomputable instance instFintypeV3Mode (N n : Nat) : Fintype (V3Mode N n) :=
  Fintype.ofEquiv (Unit ⊕ (Fin N × (Fin n → Bool)) ⊕ (Fin N × (Fin n → Bool)))
    { toFun := fun s => match s with
        | Sum.inl () => V3Mode.active
        | Sum.inr (Sum.inl (x, y)) => V3Mode.idle x y
        | Sum.inr (Sum.inr (x, y)) => V3Mode.readout x y
      invFun := fun m => match m with
        | V3Mode.active => Sum.inl ()
        | V3Mode.idle x y => Sum.inr (Sum.inl (x, y))
        | V3Mode.readout x y => Sum.inr (Sum.inr (x, y))
      left_inv := fun s => by rcases s with ⟨⟩ | (⟨x, y⟩ | ⟨x, y⟩) <;> rfl
      right_inv := fun m => by cases m <;> rfl }

noncomputable instance instFintypeRawTab (T N n : Nat) : Fintype (RawTab T N n) :=
  Fintype.ofEquiv (Fin (T + 1) × (Fin T → Fin N) × (Fin T → (Fin n → Bool)))
    { toFun := fun ⟨r, xs, ys⟩ => ⟨r, xs, ys⟩
      invFun := fun τ => ⟨τ.r, τ.xs, τ.ys⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

noncomputable instance instFintypeV3Anc (T N n : Nat) : Fintype (V3Anc T N n) :=
  Fintype.ofEquiv (RawTab T N n × V3Mode N n)
    { toFun := fun ⟨τ, m⟩ => ⟨τ, m⟩
      invFun := fun a => ⟨a.tab, a.mode⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Syntactic validity of an ordered collision-free table `τ : RawTab T N n`:
    canonical zeroed tail `i ≥ r`, pairwise distinct prefix inputs `xs`, and
    pairwise distinct prefix outputs `ys`. -/
def validTab {T N n : Nat} (hN : 1 ≤ N) (τ : RawTab T N n) : Prop :=
  (∀ i : Fin T, τ.r.val ≤ i.val → τ.xs i = zeroX hN ∧ τ.ys i = zeroY n) ∧
  (∀ i j : Fin T, i.val < τ.r.val → j.val < τ.r.val → i ≠ j → τ.xs i ≠ τ.xs j) ∧
  (∀ i j : Fin T, i.val < τ.r.val → j.val < τ.r.val → i ≠ j → τ.ys i ≠ τ.ys j)

instance instDecidableValidTab {T N n : Nat} (hN : 1 ≤ N) (τ : RawTab T N n) :
    Decidable (validTab hN τ) := by
  unfold validTab; infer_instance

/-- Does `x` already appear among the first `τ.r` inputs of `τ`? -/
def memTabX {T N n : Nat} (τ : RawTab T N n) (x : Fin N) : Prop :=
  ∃ i : Fin T, i.val < τ.r.val ∧ τ.xs i = x

instance instDecidableMemTabX {T N n : Nat} (τ : RawTab T N n) (x : Fin N) :
    Decidable (memTabX τ x) := by
  unfold memTabX; infer_instance

/-- Does `y` already appear among the first `τ.r` outputs of `τ`? -/
def memTabY {T N n : Nat} (τ : RawTab T N n) (y : Fin n → Bool) : Prop :=
  ∃ i : Fin T, i.val < τ.r.val ∧ τ.ys i = y

instance instDecidableMemTabY {T N n : Nat} (τ : RawTab T N n) (y : Fin n → Bool) :
    Decidable (memTabY τ y) := by
  unfold memTabY; infer_instance

/-- Empty ordered table of size `0`. -/
def emptyTab (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat) : RawTab T N n where
  r  := ⟨0, Nat.zero_lt_succ T⟩
  xs := fun _ => zeroX hN
  ys := fun _ => zeroY n

lemma validTab_emptyTab (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat) :
    validTab hN (emptyTab T hN n) := by
  refine ⟨fun i _ => ⟨rfl, rfl⟩, fun i _ hi => by simp [emptyTab] at hi, fun i _ hi => by simp [emptyTab] at hi⟩

/-- Extend a size-`r` table (`r < T`) by appending `(x, y)` at index `r`. -/
def extTab {T N n : Nat} (τ : RawTab T N n) (hr : τ.r.val < T) (x : Fin N) (y : Fin n → Bool) :
    RawTab T N n where
  r  := ⟨τ.r.val + 1, by omega⟩
  xs := Function.update τ.xs ⟨τ.r.val, hr⟩ x
  ys := Function.update τ.ys ⟨τ.r.val, hr⟩ y

/-- Pop the last entry `(xs[r-1], ys[r-1])` of a size-`r` table (`1 ≤ r`), restoring canonical zero tail. -/
def popTab {T N n : Nat} (hN : 1 ≤ N) (τ : RawTab T N n) (hr : 1 ≤ τ.r.val) : RawTab T N n where
  r  := ⟨τ.r.val - 1, by omega⟩
  xs := Function.update τ.xs ⟨τ.r.val - 1, by omega⟩ (zeroX hN)
  ys := Function.update τ.ys ⟨τ.r.val - 1, by omega⟩ (zeroY n)

lemma validTab_extTab {T N n : Nat} {hN : 1 ≤ N} {τ : RawTab T N n} (hv : validTab hN τ)
    (hr : τ.r.val < T) {x : Fin N} {y : Fin n → Bool}
    (hx : ¬ memTabX τ x) (hy : ¬ memTabY τ y) :
    validTab hN (extTab τ hr x y) := by
  rcases hv with ⟨htail, hdx, hdy⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; simp only [extTab] at hi ⊢
    have hne : i ≠ ⟨τ.r.val, hr⟩ := by intro h; subst h; simp at hi
    rw [Function.update_of_ne hne, Function.update_of_ne hne]
    exact htail i (by omega)
  · intro i j hi hj hij; simp only [extTab] at hi hj ⊢
    by_cases h1 : i = ⟨τ.r.val, hr⟩
    · have h2 : j ≠ ⟨τ.r.val, hr⟩ := by intro h; exact hij (h1.trans h.symm)
      rw [h1, Function.update_self, Function.update_of_ne h2]
      intro heq; exact hx ⟨j, by have : j.val ≠ τ.r.val := fun h => h2 (Fin.ext h); omega, heq.symm⟩
    · by_cases h2 : j = ⟨τ.r.val, hr⟩
      · rw [Function.update_of_ne h1, h2, Function.update_self]
        intro heq; exact hx ⟨i, by have : i.val ≠ τ.r.val := fun h => h1 (Fin.ext h); omega, heq⟩
      · rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hdx i j (by have : i.val ≠ τ.r.val := fun h => h1 (Fin.ext h); omega)
          (by have : j.val ≠ τ.r.val := fun h => h2 (Fin.ext h); omega) hij
  · intro i j hi hj hij; simp only [extTab] at hi hj ⊢
    by_cases h1 : i = ⟨τ.r.val, hr⟩
    · have h2 : j ≠ ⟨τ.r.val, hr⟩ := by intro h; exact hij (h1.trans h.symm)
      rw [h1, Function.update_self, Function.update_of_ne h2]
      intro heq; exact hy ⟨j, by have : j.val ≠ τ.r.val := fun h => h2 (Fin.ext h); omega, heq.symm⟩
    · by_cases h2 : j = ⟨τ.r.val, hr⟩
      · rw [Function.update_of_ne h1, h2, Function.update_self]
        intro heq; exact hy ⟨i, by have : i.val ≠ τ.r.val := fun h => h1 (Fin.ext h); omega, heq⟩
      · rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hdy i j (by have : i.val ≠ τ.r.val := fun h => h1 (Fin.ext h); omega)
          (by have : j.val ≠ τ.r.val := fun h => h2 (Fin.ext h); omega) hij

lemma popTab_extTab {T N n : Nat} {hN : 1 ≤ N} {τ : RawTab T N n} (hv : validTab hN τ)
    (hr : τ.r.val < T) (x : Fin N) (y : Fin n → Bool) :
    popTab hN (extTab τ hr x y) (by simp [extTab]) = τ := by
  cases τ with
  | mk r xs ys =>
    unfold popTab extTab; simp only [Nat.add_sub_cancel]
    congr 1
    · funext i
      by_cases hi : i = ⟨r.val, hr⟩
      · subst hi; simp [(hv.1 ⟨r.val, hr⟩ (le_refl _)).1.symm]
      · simp [Function.update_of_ne hi]
    · funext i
      by_cases hi : i = ⟨r.val, hr⟩
      · subst hi; simp [(hv.1 ⟨r.val, hr⟩ (le_refl _)).2.symm]
      · simp [Function.update_of_ne hi]

lemma extTab_popTab {T N n : Nat} {hN : 1 ≤ N} {τ : RawTab T N n} (hr : 1 ≤ τ.r.val) :
    extTab (popTab hN τ hr) (by simp [popTab]; have := τ.r.isLt; omega)
      (τ.xs ⟨τ.r.val - 1, by have := τ.r.isLt; omega⟩) (τ.ys ⟨τ.r.val - 1, by have := τ.r.isLt; omega⟩) = τ := by
  cases τ with
  | mk r xs ys =>
    dsimp only at hr
    unfold extTab popTab; simp only
    have hr_lt := r.isLt
    have hr_eq : r.val - 1 + 1 = r.val := by omega
    congr 1
    · exact Fin.ext hr_eq
    · funext i
      by_cases hi : i = ⟨r.val - 1, by omega⟩
      · rw [hi]; simp
      · simp [Function.update_of_ne hi]
    · funext i
      by_cases hi : i = ⟨r.val - 1, by omega⟩
      · rw [hi]; simp
      · simp [Function.update_of_ne hi]

lemma validTab_popTab {T N n : Nat} {hN : 1 ≤ N} {τ : RawTab T N n} (hv : validTab hN τ)
    (hr : 1 ≤ τ.r.val) :
    validTab hN (popTab hN τ hr) ∧
    ¬ memTabX (popTab hN τ hr) (τ.xs ⟨τ.r.val - 1, by have := τ.r.isLt; omega⟩) ∧
    ¬ memTabY (popTab hN τ hr) (τ.ys ⟨τ.r.val - 1, by have := τ.r.isLt; omega⟩) := by
  rcases hv with ⟨htail, hdx, hdy⟩
  have hr_lt := τ.r.isLt
  let idx : Fin T := ⟨τ.r.val - 1, by omega⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi; simp only [popTab] at hi ⊢
    by_cases heq : i = idx
    · rw [heq]; simp [idx]
    · rw [Function.update_of_ne heq, Function.update_of_ne heq]
      have : i.val ≠ τ.r.val - 1 := fun h => heq (Fin.ext h)
      exact htail i (by omega)
  · intro i j hi hj hij; simp only [popTab] at hi hj ⊢
    have h1 : i ≠ idx := by intro h; have := congrArg Fin.val h; simp [idx] at this; omega
    have h2 : j ≠ idx := by intro h; have := congrArg Fin.val h; simp [idx] at this; omega
    rw [Function.update_of_ne h1, Function.update_of_ne h2]
    exact hdx i j (by omega) (by omega) hij
  · intro i j hi hj hij; simp only [popTab] at hi hj ⊢
    have h1 : i ≠ idx := by intro h; have := congrArg Fin.val h; simp [idx] at this; omega
    have h2 : j ≠ idx := by intro h; have := congrArg Fin.val h; simp [idx] at this; omega
    rw [Function.update_of_ne h1, Function.update_of_ne h2]
    exact hdy i j (by omega) (by omega) hij
  · rintro ⟨i, hi, hxi⟩; simp only [popTab] at hi hxi
    have hne : i ≠ idx := by intro h; have := congrArg Fin.val h; simp [idx] at this; omega
    rw [Function.update_of_ne hne] at hxi
    exact hdx i idx (by omega) (by simp [idx]; omega) hne hxi
  · rintro ⟨i, hi, hyi⟩; simp only [popTab] at hi hyi
    have hne : i ≠ idx := by intro h; have := congrArg Fin.val h; simp [idx] at this; omega
    rw [Function.update_of_ne hne] at hyi
    exact hdy i idx (by omega) (by simp [idx]; omega) hne hyi

/-- Number of fresh inputs outside `τ.xs[0..τ.r-1]` equals `N - τ.r.val` whenever `validTab hN τ`. -/
lemma card_unqueried_eq {T N n : Nat} {hN : 1 ≤ N} {τ : RawTab T N n} (hv : validTab hN τ) :
    (Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x)).card = N - τ.r.val := by
  have hcomp : (Finset.univ.filter (fun x : Fin N => memTabX τ x)).card +
      (Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x)).card = N := by
    have h := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin N)))
      (p := fun x => memTabX τ x)
    simpa using h
  have hmem_card : (Finset.univ.filter (fun x : Fin N => memTabX τ x)).card = τ.r.val := by
    have hbij : (Finset.univ.filter (fun x : Fin N => memTabX τ x)) =
        (Finset.univ.filter (fun i : Fin T => i.val < τ.r.val)).image τ.xs := by
      ext x; simp [memTabX]
    rw [hbij, Finset.card_image_of_injOn]
    · have hcard_lt : (Finset.univ.filter (fun i : Fin T => i.val < τ.r.val)).card = τ.r.val := by
        have heq : (Finset.univ.filter (fun i : Fin T => i.val < τ.r.val)).card =
            (Finset.range τ.r.val).card := by
          apply Finset.card_bij (fun i _ => i.val)
          · intro i hi; simp at hi ⊢; exact hi
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro m hm; simp at hm
            exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
        rw [heq, Finset.card_range]
      exact hcard_lt
    · intro i hi j hj hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      by_contra hne
      exact hv.2.1 i j hi hj hne hxy
  omega

/-- Deterministic readout map `v3Out : V3Anc T N n → Fin N × Fin N`:
    on `idle x* y*` or `readout x* y*`, locates the matching table entry `i < r` with `ys i = y*`
    and outputs `(xs i, x*)`; otherwise outputs dummy `(0, 0)`. -/
noncomputable def v3Out {T N n : Nat} (hN : 1 ≤ N) (a : V3Anc T N n) : Fin N × Fin N :=
  match a.mode with
  | V3Mode.active => (zeroX hN, zeroX hN)
  | V3Mode.idle x_star y_star =>
    if h : memTabY a.tab y_star then (a.tab.xs (Classical.choose h), x_star) else (zeroX hN, zeroX hN)
  | V3Mode.readout x_star y_star =>
    if h : memTabY a.tab y_star then (a.tab.xs (Classical.choose h), x_star) else (zeroX hN, zeroX hN)

lemma v3Out_coll_of_mode {T N n : Nat} {hN : 1 ≤ N} {H : Fin N → (Fin n → Bool)}
    {τ : RawTab T N n} (hH : ∀ i : Fin T, i.val < τ.r.val → τ.ys i = H (τ.xs i))
    {x_star : Fin N} (hx : ¬ memTabX τ x_star) (hy : memTabY τ (H x_star)) :
    (let p := v3Out hN ⟨τ, V3Mode.idle x_star (H x_star)⟩; p.1 ≠ p.2 ∧ H p.1 = H p.2) ∧
    (let p := v3Out hN ⟨τ, V3Mode.readout x_star (H x_star)⟩; p.1 ≠ p.2 ∧ H p.1 = H p.2) := by
  have hspec := Classical.choose_spec hy
  constructor <;> dsimp only [v3Out] <;> rw [dif_pos hy]
  · exact ⟨fun heq => hx ⟨Classical.choose hy, hspec.1, heq⟩, by rw [← hH _ hspec.1, hspec.2]⟩
  · exact ⟨fun heq => hx ⟨Classical.choose hy, hspec.1, heq⟩, by rw [← hH _ hspec.1, hspec.2]⟩

/-! ### Part 3: Concrete H-Independent Algorithm Unitaries on `AlgIdx (V3Anc T N n) (Fin N) (Fin n → Bool)` -/

section ConcreteV3Unitaries

variable {T N n : Nat}

abbrev V3Idx (T N n : Nat) := AlgIdx (V3Anc T N n) (Fin N) (Fin n → Bool)

/-- Normalized initial algorithm vector `v₀ = |e_u(0)⟩`:
    uniform over all `x : Fin N` in `(emptyTab, active, x, 0^n)`. -/
noncomputable def v3InitVec (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat) : V3Idx T N n → ℂ :=
  fun ⟨a, _, y⟩ =>
    if a = ⟨emptyTab T hN n, V3Mode.active⟩ ∧ y = zeroY n then
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)
    else 0

theorem v3InitVec_norm_sq (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat) :
    ∑ p : V3Idx T N n, ‖v3InitVec T hN n p‖ ^ 2 = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [Fintype.sum_prod_type]
  have ha : ∀ a : V3Anc T N n,
      ∑ xy : Fin N × (Fin n → Bool), ‖v3InitVec T hN n (a, xy)‖ ^ 2 =
      if a = ⟨emptyTab T hN n, V3Mode.active⟩ then 1 else 0 := by
    intro a
    rw [Fintype.sum_prod_type]
    by_cases ha_eq : a = ⟨emptyTab T hN n, V3Mode.active⟩
    · rw [if_pos ha_eq]
      have hinner : ∀ x : Fin N,
          ∑ y : Fin n → Bool, ‖v3InitVec T hN n (a, x, y)‖ ^ 2 = 1 / (N : ℝ) := by
        intro x
        have hpt : ∀ y : Fin n → Bool,
            ‖v3InitVec T hN n (a, x, y)‖ ^ 2 = if y = zeroY n then 1 / (N : ℝ) else 0 := by
          intro y; unfold v3InitVec; dsimp only
          by_cases hy : y = zeroY n
          · rw [if_pos ⟨ha_eq, hy⟩, if_pos hy, Complex.norm_real, Real.norm_of_nonneg (by positivity),
                div_pow, one_pow, Real.sq_sqrt (le_of_lt hN_pos)]
          · rw [if_neg (by tauto), if_neg hy]; simp
        simp_rw [hpt]; simp
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hN_pos]
    · rw [if_neg ha_eq]
      apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro y _
      unfold v3InitVec; dsimp only; rw [if_neg (by tauto)]; simp
  simp_rw [ha]; simp

/-- Active index set for `v3BufUnitary`: colliding `(τ, x*, y*)` at queried parity `1 ≤ r ≤ t_alg, r % 2 ≠ t_alg % 2`. -/
def BufKey (T N n : Nat) (hN : 1 ≤ N) (t_alg : Nat) :=
  { q : RawTab T N n × Fin N × (Fin n → Bool) //
    validTab hN q.1 ∧ 1 ≤ q.1.r.val ∧ q.1.r.val ≤ t_alg ∧ q.1.r.val % 2 ≠ t_alg % 2 ∧
    ¬ memTabX q.1 q.2.1 ∧ memTabY q.1 q.2.2 }

noncomputable instance instFintypeBufKey (T N n : Nat) (hN : 1 ≤ N) (t_alg : Nat) :
    Fintype (BufKey T N n hN t_alg) := by
  unfold BufKey; infer_instance

instance instDecidableEqBufKey (T N n : Nat) (hN : 1 ≤ N) (t_alg : Nat) :
    DecidableEq (BufKey T N n hN t_alg) := by
  unfold BufKey; infer_instance

/-- First orthonormal basis vector `|active(τ, x*, y*)⟩` for `v3BufUnitary`. -/
def bufVecA (hN : 1 ≤ N) (t_alg : Nat) (k : BufKey T N n hN t_alg) : V3Idx T N n → ℝ :=
  fun p => if p = (⟨k.val.1, V3Mode.active⟩, k.val.2.1, k.val.2.2) then 1 else 0

/-- Second orthonormal basis vector `|idle(τ, x*, y*), 0, +^n⟩` for `v3BufUnitary`. -/
noncomputable def bufVecB (hN : 1 ≤ N) (t_alg : Nat) (k : BufKey T N n hN t_alg) : V3Idx T N n → ℝ :=
  fun p =>
    if p.1 = ⟨k.val.1, V3Mode.idle k.val.2.1 k.val.2.2⟩ ∧ p.2.1 = zeroX hN then
      1 / Real.sqrt ((2 ^ n : Nat) : ℝ)
    else 0

/-- Concrete H-independent collision-buffer reflection unitary `U_buf(t_alg)` via `ortho2DMat`. -/
noncomputable def v3BufUnitary (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat)
    (η : Nat → Nat → ℝ) (t_alg : Nat) : Matrix (V3Idx T N n) (V3Idx T N n) ℂ :=
  ortho2DMat (bufVecA hN t_alg) (bufVecB hN t_alg)
    (fun k => -Real.cos (η t_alg k.val.1.r.val))
    (fun k =>  Real.sin (η t_alg k.val.1.r.val))
    (fun k =>  Real.sin (η t_alg k.val.1.r.val))
    (fun k =>  Real.cos (η t_alg k.val.1.r.val))

theorem v3BufUnitary_unitary (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat)
    (η : Nat → Nat → ℝ) (t_alg : Nat) :
    (v3BufUnitary T hN n η t_alg)ᴴ * v3BufUnitary T hN n η t_alg = 1 := by
  apply ortho2DMat_unitary
  · -- `haa`
    intro k₁ k₂
    have hterm : ∀ p : V3Idx T N n, bufVecA hN t_alg k₁ p * bufVecA hN t_alg k₂ p =
        if p = (⟨k₁.val.1, V3Mode.active⟩, k₁.val.2.1, k₁.val.2.2) then (if k₁ = k₂ then 1 else 0) else 0 := by
      intro p; unfold bufVecA
      by_cases h1 : p = (⟨k₁.val.1, V3Mode.active⟩, k₁.val.2.1, k₁.val.2.2)
      · rw [if_pos h1, if_pos h1, one_mul]
        by_cases hk : k₁ = k₂
        · subst hk; rw [if_pos h1, if_pos rfl]
        · rw [if_neg hk, if_neg]
          intro h2; rw [h1] at h2
          apply hk; apply Subtype.ext
          rcases k₁ with ⟨⟨t1, x1, y1⟩, _⟩; rcases k₂ with ⟨⟨t2, x2, y2⟩, _⟩
          simp only [Prod.mk.injEq, V3Anc.mk.injEq] at h2
          simp [h2.1, h2.2.1, h2.2.2]
      · rw [if_neg h1, if_neg h1, zero_mul]
    simp_rw [hterm]; simp
  · -- `hbb`
    intro k₁ k₂
    by_cases hk : k₁ = k₂
    · subst hk; rw [if_pos rfl]
      have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
      rw [Fintype.sum_prod_type]
      have ha : ∀ a : V3Anc T N n,
          ∑ xy : Fin N × (Fin n → Bool), bufVecB hN t_alg k₁ (a, xy) * bufVecB hN t_alg k₁ (a, xy) =
          if a = ⟨k₁.val.1, V3Mode.idle k₁.val.2.1 k₁.val.2.2⟩ then 1 else 0 := by
        intro a; rw [Fintype.sum_prod_type]
        by_cases ha_eq : a = ⟨k₁.val.1, V3Mode.idle k₁.val.2.1 k₁.val.2.2⟩
        · rw [if_pos ha_eq]
          have hx : ∀ x : Fin N,
              ∑ y : Fin n → Bool, bufVecB hN t_alg k₁ (a, x, y) * bufVecB hN t_alg k₁ (a, x, y) =
              if x = zeroX hN then 1 else 0 := by
            intro x
            by_cases hx_eq : x = zeroX hN
            · rw [if_pos hx_eq]
              have hy : ∀ y : Fin n → Bool,
                  bufVecB hN t_alg k₁ (a, x, y) * bufVecB hN t_alg k₁ (a, x, y) = 1 / ((2 ^ n : Nat) : ℝ) := by
                intro y; unfold bufVecB
                rw [if_pos ⟨ha_eq, hx_eq⟩, ← sq, div_pow, one_pow, Real.sq_sqrt (le_of_lt h2n_pos)]
              simp_rw [hy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              have hcard : (Fintype.card (Fin n → Bool) : ℝ) = ((2 ^ n : Nat) : ℝ) := by simp
              rw [hcard]; field_simp [ne_of_gt h2n_pos]
            · rw [if_neg hx_eq]
              apply Finset.sum_eq_zero; intro y _
              unfold bufVecB; rw [if_neg (by tauto)]; ring
          simp_rw [hx]; simp
        · rw [if_neg ha_eq]
          apply Finset.sum_eq_zero; intro x _
          apply Finset.sum_eq_zero; intro y _
          unfold bufVecB; rw [if_neg (by tauto)]; ring
      simp_rw [ha]; simp
    · rw [if_neg hk]
      apply Finset.sum_eq_zero; intro p _
      unfold bufVecB
      split_ifs with h1 h2
      · exfalso; apply hk; apply Subtype.ext
        have heq := h1.1.symm.trans h2.1
        rcases k₁ with ⟨⟨t1, x1, y1⟩, _⟩; rcases k₂ with ⟨⟨t2, x2, y2⟩, _⟩
        simp only [V3Anc.mk.injEq, V3Mode.idle.injEq] at heq
        simp [heq.1, heq.2.1, heq.2.2]
      · ring
      · ring
      · ring
  · -- `hab`
    intro k₁ k₂
    apply Finset.sum_eq_zero; intro p _
    unfold bufVecA bufVecB
    split_ifs with h1 h2
    · rw [h1] at h2; have hm := congrArg V3Anc.mode h2.1; cases hm
    · ring
    · ring
    · ring
  · intro k; have := Real.sin_sq_add_cos_sq (η t_alg k.val.1.r.val); linarith [neg_sq (Real.cos (η t_alg k.val.1.r.val))]
  · intro k; exact Real.sin_sq_add_cos_sq (η t_alg k.val.1.r.val)
  · intro k; ring

/-- Block index for Grover diffusion `U_diff(t_alg)` on unqueried parity `r % 2 = t_alg % 2, y = 0^n`. -/
def diffBlock (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat) (t_alg : Nat) (p : V3Idx T N n) :
    Option (RawTab T N n) :=
  if p.1.mode = V3Mode.active ∧ validTab hN p.1.tab ∧ p.1.tab.r.val % 2 = t_alg % 2 ∧
     p.2.2 = zeroY n ∧ ¬ memTabX p.1.tab p.2.1 then
    some p.1.tab
  else none

/-- Uniform fresh-input vector `|u(τ)⟩` on block `τ` (`r ≤ T < N`). -/
noncomputable def diffVec (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat) (t_alg : Nat)
    (τ : RawTab T N n) (p : V3Idx T N n) : ℝ :=
  if diffBlock T hN n t_alg p = some τ then 1 / Real.sqrt ((N - τ.r.val : Nat) : ℝ) else 0

/-- Concrete H-independent Grover diffusion unitary `U_diff(t_alg)` via `blockDiffMat`. -/
noncomputable def v3DiffUnitary (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat) (t_alg : Nat) :
    Matrix (V3Idx T N n) (V3Idx T N n) ℂ :=
  blockDiffMat (diffBlock T hN n t_alg) (diffVec T hN n t_alg)

theorem v3DiffUnitary_unitary (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat) (hTN : T < N) (t_alg : Nat) :
    (v3DiffUnitary T hN n t_alg)ᴴ * v3DiffUnitary T hN n t_alg = 1 := by
  apply blockDiffMat_unitary
  · intro τ p hp; unfold diffVec; rw [if_neg hp]
  · intro τ ⟨p₀, hp₀⟩
    unfold diffBlock at hp₀
    split_ifs at hp₀ with hcond
    · have hτ_eq : p₀.1.tab = τ := Option.some.inj hp₀
      have hv : validTab hN τ := hτ_eq ▸ hcond.2.1
      have hpar : τ.r.val % 2 = t_alg % 2 := hτ_eq ▸ hcond.2.2.1
      have hNr_pos : (0 : ℝ) < ((N - τ.r.val : Nat) : ℝ) := by
        exact_mod_cast (by have := τ.r.isLt; omega : 0 < N - τ.r.val)
      rw [Fintype.sum_prod_type]
      have ha : ∀ a : V3Anc T N n,
          ∑ xy : Fin N × (Fin n → Bool), diffVec T hN n t_alg τ (a, xy) ^ 2 =
          if a = ⟨τ, V3Mode.active⟩ then 1 else 0 := by
        intro a; rw [Fintype.sum_prod_type]
        by_cases ha_eq : a = ⟨τ, V3Mode.active⟩
        · rw [if_pos ha_eq]
          have hx : ∀ x : Fin N,
              ∑ y : Fin n → Bool, diffVec T hN n t_alg τ (a, x, y) ^ 2 =
              if ¬ memTabX τ x then 1 / ((N - τ.r.val : Nat) : ℝ) else 0 := by
            intro x
            by_cases hmx : ¬ memTabX τ x
            · rw [if_pos hmx]
              have hy : ∀ y : Fin n → Bool,
                  diffVec T hN n t_alg τ (a, x, y) ^ 2 =
                  if y = zeroY n then 1 / ((N - τ.r.val : Nat) : ℝ) else 0 := by
                intro y
                by_cases hy0 : y = zeroY n
                · have hdb : diffBlock T hN n t_alg (a, x, y) = some τ := by
                    unfold diffBlock; rw [ha_eq]; dsimp only
                    rw [if_pos ⟨rfl, hv, hpar, hy0, hmx⟩]
                  unfold diffVec; rw [if_pos hy0, if_pos hdb, div_pow, one_pow, Real.sq_sqrt (le_of_lt hNr_pos)]
                · have hdb : diffBlock T hN n t_alg (a, x, y) ≠ some τ := by
                    unfold diffBlock; rw [ha_eq]; dsimp only
                    rw [if_neg (by tauto)]; simp
                  unfold diffVec; rw [if_neg hy0, if_neg hdb]; ring
              simp_rw [hy]; simp
            · rw [if_neg hmx]
              apply Finset.sum_eq_zero; intro y _
              have hdb : diffBlock T hN n t_alg (a, x, y) ≠ some τ := by
                unfold diffBlock; rw [ha_eq]; dsimp only
                rw [if_neg (by tauto)]; simp
              unfold diffVec; rw [if_neg hdb]; ring
          have hx_sum : ∑ x : Fin N, ∑ y : Fin n → Bool, diffVec T hN n t_alg τ (a, x, y) ^ 2 =
              ∑ _x ∈ Finset.univ.filter (fun x : Fin N => ¬ memTabX τ x), (1 / ((N - τ.r.val : Nat) : ℝ)) := by
            rw [Finset.sum_filter]; exact Finset.sum_congr rfl (fun x _ => hx x)
          rw [hx_sum, Finset.sum_const, card_unqueried_eq hv, nsmul_eq_mul]
          field_simp [ne_of_gt hNr_pos]
        · rw [if_neg ha_eq]
          apply Finset.sum_eq_zero; intro x _
          apply Finset.sum_eq_zero; intro y _
          have hdb : diffBlock T hN n t_alg (a, x, y) ≠ some τ := by
            intro h; unfold diffBlock at h; dsimp only at h
            split_ifs at h with h1
            apply ha_eq
            have htab : a.tab = τ := Option.some.inj h
            cases a; simp only at htab h1; rw [htab, h1.1]
          unfold diffVec; rw [if_neg hdb]; ring
      simp_rw [ha]; simp

/-- Active index set for `v3RotUnitary`: syntactic collision-free `k`-tables `τ'`
    with `1 ≤ k ≤ t_alg` and `k % 2 = t_alg % 2` (`t_alg ≤ T`). -/
def RotKey (T N n : Nat) (hN : 1 ≤ N) (t_alg : Nat) :=
  { τ : RawTab T N n // validTab hN τ ∧ 1 ≤ τ.r.val ∧ τ.r.val ≤ t_alg ∧ τ.r.val % 2 = t_alg % 2 }

noncomputable instance instFintypeRotKey (T N n : Nat) (hN : 1 ≤ N) (t_alg : Nat) :
    Fintype (RotKey T N n hN t_alg) := by
  unfold RotKey; infer_instance

instance instDecidableEqRotKey (T N n : Nat) (hN : 1 ≤ N) (t_alg : Nat) :
    DecidableEq (RotKey T N n hN t_alg) := by
  unfold RotKey; infer_instance

/-- First orthonormal basis vector `|A(τ')⟩ = |(pop τ', active), x_{k-1}, y_{k-1}⟩` for `v3RotUnitary`. -/
def rotVecA (hN : 1 ≤ N) (t_alg : Nat) (k : RotKey T N n hN t_alg) : V3Idx T N n → ℝ :=
  let τ := k.val
  let hr : 1 ≤ τ.r.val := k.property.2.1
  let idx : Fin T := ⟨τ.r.val - 1, by have := τ.r.isLt; omega⟩
  fun p => if p = (⟨popTab hN τ hr, V3Mode.active⟩, τ.xs idx, τ.ys idx) then 1 else 0

/-- Second orthonormal basis vector `|B(τ')⟩ = |u(τ')⟩` for `v3RotUnitary`. -/
noncomputable def rotVecB (hN : 1 ≤ N) (t_alg : Nat) (k : RotKey T N n hN t_alg) : V3Idx T N n → ℝ :=
  let τ := k.val
  fun p =>
    if p.1 = ⟨τ, V3Mode.active⟩ ∧ ¬ memTabX τ p.2.1 ∧ p.2.2 = zeroY n then
      1 / Real.sqrt ((N - τ.r.val : Nat) : ℝ)
    else 0

/-- Concrete H-independent brickwork table-insertion unitary `U_rot(t_alg)` via `ortho2DMat`. -/
noncomputable def v3RotUnitary (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat)
    (θ : Nat → Nat → ℝ) (t_alg : Nat) : Matrix (V3Idx T N n) (V3Idx T N n) ℂ :=
  ortho2DMat (rotVecA hN t_alg) (rotVecB hN t_alg)
    (fun k =>  Real.cos (θ t_alg k.val.r.val))
    (fun k => -Real.sin (θ t_alg k.val.r.val))
    (fun k =>  Real.sin (θ t_alg k.val.r.val))
    (fun k =>  Real.cos (θ t_alg k.val.r.val))

theorem v3RotUnitary_unitary (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat) (hTN : T < N)
    (θ : Nat → Nat → ℝ) (t_alg : Nat) :
    (v3RotUnitary T hN n θ t_alg)ᴴ * v3RotUnitary T hN n θ t_alg = 1 := by
  apply ortho2DMat_unitary
  · -- `haa`: `rotVecA k₁` uniquely recovers `k₁` via `extTab_popTab`!
    intro k₁ k₂
    have hk1_lt := k₁.val.r.isLt; have hk1_ge := k₁.property.2.1
    have hk2_lt := k₂.val.r.isLt; have hk2_ge := k₂.property.2.1
    let idx₁ : Fin T := ⟨k₁.val.r.val - 1, by omega⟩
    let idx₂ : Fin T := ⟨k₂.val.r.val - 1, by omega⟩
    let p₁ : V3Idx T N n := (⟨popTab hN k₁.val hk1_ge, V3Mode.active⟩, k₁.val.xs idx₁, k₁.val.ys idx₁)
    have hterm : ∀ p : V3Idx T N n, rotVecA hN t_alg k₁ p * rotVecA hN t_alg k₂ p =
        if p = p₁ then (if k₁ = k₂ then 1 else 0) else 0 := by
      intro p; unfold rotVecA
      by_cases h1 : p = p₁
      · rw [if_pos h1, if_pos h1, one_mul]
        by_cases hk : k₁ = k₂
        · subst hk; rw [if_pos h1, if_pos rfl]
        · rw [if_neg hk, if_neg]
          intro h2; rw [h1] at h2
          apply hk; apply Subtype.ext
          simp only [p₁, Prod.mk.injEq, V3Anc.mk.injEq] at h2
          have hpop : popTab hN k₁.val hk1_ge = popTab hN k₂.val hk2_ge := h2.1.1
          have hx : k₁.val.xs idx₁ = k₂.val.xs idx₂ := h2.2.1
          have hy : k₁.val.ys idx₁ = k₂.val.ys idx₂ := h2.2.2
          have he1 := extTab_popTab (hN := hN) hk1_ge
          have he2 := extTab_popTab (hN := hN) hk2_ge
          rw [← he1, ← he2]
          exact congrArg (fun q : RawTab T N n × Fin N × (Fin n → Bool) =>
            if hq : q.1.r.val < T then extTab q.1 hq q.2.1 q.2.2 else k₁.val)
            (show (popTab hN k₁.val hk1_ge, k₁.val.xs idx₁, k₁.val.ys idx₁) =
                  (popTab hN k₂.val hk2_ge, k₂.val.xs idx₂, k₂.val.ys idx₂) from
              Prod.ext hpop (Prod.ext hx hy)) |> fun h => by
            simpa [popTab, show k₁.val.r.val - 1 < T by omega, show k₂.val.r.val - 1 < T by omega] using h
      · rw [if_neg h1, if_neg h1, zero_mul]
    simp_rw [hterm]; simp
  · -- `hbb`: `rotVecB k` is a unit vector supported on `a = ⟨k.val, active⟩`!
    intro k₁ k₂
    by_cases hk : k₁ = k₂
    · subst hk; rw [if_pos rfl]
      have hNr_pos : (0 : ℝ) < ((N - k₁.val.r.val : Nat) : ℝ) := by
        exact_mod_cast (by have := k₁.val.r.isLt; omega : 0 < N - k₁.val.r.val)
      rw [Fintype.sum_prod_type]
      have ha : ∀ a : V3Anc T N n,
          ∑ xy : Fin N × (Fin n → Bool), rotVecB hN t_alg k₁ (a, xy) * rotVecB hN t_alg k₁ (a, xy) =
          if a = ⟨k₁.val, V3Mode.active⟩ then 1 else 0 := by
        intro a; rw [Fintype.sum_prod_type]
        by_cases ha_eq : a = ⟨k₁.val, V3Mode.active⟩
        · rw [if_pos ha_eq]
          have hx : ∀ x : Fin N,
              ∑ y : Fin n → Bool, rotVecB hN t_alg k₁ (a, x, y) * rotVecB hN t_alg k₁ (a, x, y) =
              if ¬ memTabX k₁.val x then 1 / ((N - k₁.val.r.val : Nat) : ℝ) else 0 := by
            intro x
            by_cases hmx : ¬ memTabX k₁.val x
            · rw [if_pos hmx]
              have hy : ∀ y : Fin n → Bool,
                  rotVecB hN t_alg k₁ (a, x, y) * rotVecB hN t_alg k₁ (a, x, y) =
                  if y = zeroY n then 1 / ((N - k₁.val.r.val : Nat) : ℝ) else 0 := by
                intro y; unfold rotVecB
                by_cases hy0 : y = zeroY n
                · rw [if_pos hy0, if_pos ⟨ha_eq, hmx, hy0⟩, ← sq, div_pow, one_pow,
                      Real.sq_sqrt (le_of_lt hNr_pos)]
                · rw [if_neg hy0, if_neg (by tauto)]; ring
              simp_rw [hy]; simp
            · rw [if_neg hmx]
              apply Finset.sum_eq_zero; intro y _
              unfold rotVecB; rw [if_neg (by tauto)]; ring
          have hx_sum : ∑ x : Fin N, ∑ y : Fin n → Bool, rotVecB hN t_alg k₁ (a, x, y) * rotVecB hN t_alg k₁ (a, x, y) =
              ∑ _x ∈ Finset.univ.filter (fun x : Fin N => ¬ memTabX k₁.val x), (1 / ((N - k₁.val.r.val : Nat) : ℝ)) := by
            rw [Finset.sum_filter]; exact Finset.sum_congr rfl (fun x _ => hx x)
          rw [hx_sum, Finset.sum_const, card_unqueried_eq k₁.property.1, nsmul_eq_mul]
          field_simp [ne_of_gt hNr_pos]
        · rw [if_neg ha_eq]
          apply Finset.sum_eq_zero; intro x _
          apply Finset.sum_eq_zero; intro y _
          unfold rotVecB; rw [if_neg (by tauto)]; ring
      simp_rw [ha]; simp
    · rw [if_neg hk]
      apply Finset.sum_eq_zero; intro p _
      unfold rotVecB
      split_ifs with h1 h2
      · exfalso; apply hk; apply Subtype.ext
        have heq := h1.1.symm.trans h2.1
        simp only [V3Anc.mk.injEq] at heq; exact heq.1
      · ring
      · ring
      · ring
  · -- `hab`: `rotVecA k₁` has table size `r₁ - 1` (`≢ t_alg (mod 2)`), while `rotVecB k₂` has `r₂` (`≡ t_alg (mod 2)`)!
    intro k₁ k₂
    apply Finset.sum_eq_zero; intro p _
    unfold rotVecA rotVecB
    split_ifs with h1 h2
    · exfalso
      rw [h1] at h2
      have htab : popTab hN k₁.val k₁.property.2.1 = k₂.val := by
        have := h2.1; simp only [V3Anc.mk.injEq] at this; exact this.1
      have hr_eq : k₁.val.r.val - 1 = k₂.val.r.val := by
        have := congrArg (fun τ => τ.r.val) htab
        simpa [popTab] using this
      have h1p := k₁.property.2.2.2
      have h2p := k₂.property.2.2.2
      have h1g := k₁.property.2.1
      omega
    · ring
    · ring
    · ring
  · intro k; have := Real.sin_sq_add_cos_sq (θ t_alg k.val.r.val); linarith
  · intro k; have := Real.sin_sq_add_cos_sq (θ t_alg k.val.r.val); linarith [neg_sq (Real.sin (θ t_alg k.val.r.val))]
  · intro k; ring

/-- Involution swapping colliding active states `(τ, active, x*, y*)` into readout ancilla
    `(τ, readout x* y*, 0, 0)` (leaving `idle` states untouched!). -/
def readoutInvolution (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat) (p : V3Idx T N n) : V3Idx T N n :=
  match p.1.mode with
  | V3Mode.active =>
    if validTab hN p.1.tab ∧ ¬ memTabX p.1.tab p.2.1 ∧ memTabY p.1.tab p.2.2 then
      (⟨p.1.tab, V3Mode.readout p.2.1 p.2.2⟩, zeroX hN, zeroY n)
    else p
  | V3Mode.readout x_star y_star =>
    if validTab hN p.1.tab ∧ ¬ memTabX p.1.tab x_star ∧ memTabY p.1.tab y_star ∧
       p.2.1 = zeroX hN ∧ p.2.2 = zeroY n then
      (⟨p.1.tab, V3Mode.active⟩, x_star, y_star)
    else p
  | V3Mode.idle _ _ => p

lemma readoutInvolution_invol (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat) (p : V3Idx T N n) :
    readoutInvolution T hN n (readoutInvolution T hN n p) = p := by
  rcases p with ⟨⟨τ, m⟩, x, y⟩
  cases m with
  | active =>
    by_cases h1 : validTab hN τ ∧ ¬ memTabX τ x ∧ memTabY τ y
    · have hstep : readoutInvolution T hN n (⟨τ, V3Mode.active⟩, x, y) =
          (⟨τ, V3Mode.readout x y⟩, zeroX hN, zeroY n) := by
        unfold readoutInvolution; dsimp only; rw [if_pos h1]
      rw [hstep]; unfold readoutInvolution; dsimp only
      rw [if_pos ⟨h1.1, h1.2.1, h1.2.2, rfl, rfl⟩]
    · have hstep : readoutInvolution T hN n (⟨τ, V3Mode.active⟩, x, y) =
          (⟨τ, V3Mode.active⟩, x, y) := by
        unfold readoutInvolution; dsimp only; rw [if_neg h1]
      rw [hstep, hstep]
  | readout x_s y_s =>
    by_cases h1 : validTab hN τ ∧ ¬ memTabX τ x_s ∧ memTabY τ y_s ∧ x = zeroX hN ∧ y = zeroY n
    · have hstep : readoutInvolution T hN n (⟨τ, V3Mode.readout x_s y_s⟩, x, y) =
          (⟨τ, V3Mode.active⟩, x_s, y_s) := by
        unfold readoutInvolution; dsimp only; rw [if_pos h1]
      rw [hstep]; unfold readoutInvolution; dsimp only
      rw [if_pos ⟨h1.1, h1.2.1, h1.2.2.1⟩, h1.2.2.2.1, h1.2.2.2.2]
    · have hstep : readoutInvolution T hN n (⟨τ, V3Mode.readout x_s y_s⟩, x, y) =
          (⟨τ, V3Mode.readout x_s y_s⟩, x, y) := by
        unfold readoutInvolution; dsimp only; rw [if_neg h1]
      rw [hstep, hstep]
  | idle x_s y_s => rfl

/-- Concrete H-independent final readout unitary `U_readout` via `permMat`. -/
def v3ReadoutUnitary (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat) :
    Matrix (V3Idx T N n) (V3Idx T N n) ℂ :=
  permMat (readoutInvolution T hN n)

theorem v3ReadoutUnitary_unitary (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat) :
    (v3ReadoutUnitary T hN n)ᴴ * v3ReadoutUnitary T hN n = 1 :=
  permMat_unitary _ (readoutInvolution_invol T hN n)

/-- Complete `T`-query H-independent algorithm unitary sequence `U t` for `execStdBitstringXorQROM`:
    - For `0 ≤ t < T - 1`: `U t = v3RotUnitary (t + 1) * v3DiffUnitary (t + 1) * v3BufUnitary (t + 1)`
    - For `t = T - 1`: `U (T - 1) = v3ReadoutUnitary` (moves active colliding states into `readout` ancilla)
    - For `t ≥ T`: `1` (identity). -/
noncomputable def v3AlgUnitary (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat)
    (θ : Nat → Nat → ℝ) (t : Nat) : Matrix (V3Idx T N n) (V3Idx T N n) ℂ :=
  if t + 1 < T then
    v3RotUnitary T hN n θ (t + 1) * v3DiffUnitary T hN n (t + 1) * v3BufUnitary T hN n (singleSwapEta T) (t + 1)
  else if t + 1 = T then
    v3ReadoutUnitary T hN n
  else 1

theorem v3AlgUnitary_unitary (T : Nat) {N : Nat} (hN : 1 ≤ N) (n : Nat) (hTN : T < N)
    (θ : Nat → Nat → ℝ) (t : Nat) :
    (v3AlgUnitary T hN n θ t)ᴴ * v3AlgUnitary T hN n θ t = 1 := by
  unfold v3AlgUnitary
  split_ifs
  · set U1 := v3RotUnitary T hN n θ (t + 1)
    set U2 := v3DiffUnitary T hN n (t + 1)
    set U3 := v3BufUnitary T hN n (singleSwapEta T) (t + 1)
    have h1 : U1ᴴ * U1 = 1 := v3RotUnitary_unitary T hN n hTN θ (t + 1)
    have h2 : U2ᴴ * U2 = 1 := v3DiffUnitary_unitary T hN n hTN (t + 1)
    have h3 : U3ᴴ * U3 = 1 := v3BufUnitary_unitary T hN n (singleSwapEta T) (t + 1)
    calc (U1 * U2 * U3)ᴴ * (U1 * U2 * U3)
        = U3ᴴ * (U2ᴴ * ((U1ᴴ * U1) * (U2 * U3))) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = U3ᴴ * ((U2ᴴ * U2) * U3) := by rw [h1, Matrix.one_mul, Matrix.mul_assoc U2ᴴ]
      _ = 1 := by rw [h2, Matrix.one_mul, h3]
  · exact v3ReadoutUnitary_unitary T hN n
  · simp

end ConcreteV3Unitaries

end QROMExactConstants.V3CircuitUnitary
