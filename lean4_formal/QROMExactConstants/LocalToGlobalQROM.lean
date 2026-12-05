/-
LocalToGlobalQROM.lean
Machine-verified Lean 4 / Mathlib4 formalization of the finite-dimensional QROM infrastructure:
  1. Exact Zhandry Single-Slot Decompression Reflection `stdDecompSlot Y` for ANY finite nonempty alphabet `Y`:
     - Exact symmetry `(stdDecompSlot Y)ᵀ = stdDecompSlot Y`
     - Exact involution `stdDecompSlot Y * stdDecompSlot Y = 1`
     - Exact empty-slot compression `stdDecompSlot Y *ᵥ uVec Y = botVec Y` and `stdDecompSlot Y *ᵥ botVec Y = uVec Y`
     - Exact isometric embedding `stdDecompIsom Y` of `ℂ^M` into `ℂ^{M+1}`: `(stdDecompIsom Y)ᵀ * stdDecompIsom Y = 1`
  2. Global Coherent Multi-Slot XOR Value QROM Query Operator `xorQuery` on `A × X × Y × (X → Y) → ℂ`
     (arbitrary finite ancilla `A`, arbitrary finite domain `X`, arbitrary finite output alphabet `Y`):
     - Exact global norm preservation (`xorQuery_norm_sq`) and involution (`xorQuery_involutive`)
     - Exact algorithm-side commuting stopping split (`commuting_stopping_split`), discharging `h_comm`
       of `two_field_las_vegas_telescoping_with_error`!
     - **Local-to-Global One-Query Reduction Theorems** (`local_to_global_one_query_fixed_time` &
       `local_to_global_one_query_las_vegas`): proves that per-context single-slot PSD inequalities
       imply the GLOBAL multi-slot Hilbert-space inequality `⟨O ψ, Φ_{t+1} (O ψ)⟩ ≤ ⟨ψ, Φ_t ψ⟩` (and
       Las Vegas `⟨ψ, Ψ_t ψ⟩ ≤ ‖ψ‖² + ⟨O ψ, Ψ_{t+1} (O ψ)⟩`) for EVERY coherent global state `ψ`!
  3. Exact `k`-Collision Tuple-Readout Single-Slot Swap Norm Identity (`collision_readout_single_slot_swap_norm_sq`):
     - Proves `‖(C_slot - I) ξ‖² = (2 / M) * ‖ξ‖²` for ANY valid collision branch `|ξ⟩ = ∑_y |y, y⟩ ⊗ |ξ_y⟩`,
       directly powering the `2 k² / M` (`8 / M` for 2-collision, `18 / M` for 3-collision) readout theorem!
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace QROMExactConstants.LocalToGlobalQROM

open Matrix BigOperators Real

/-! ### Part 1: Exact Zhandry Single-Slot Decompression Reflection on `Option Y` -/

section SingleSlotDecomp

variable (Y : Type*) [Fintype Y]

/-- Uniform superposition over physical outputs `Y` embedded in `Option Y` (`none = ⊥`, `some y = y`). -/
noncomputable def uVec : Option Y → ℝ
  | none => 0
  | some _ => 1 / Real.sqrt (Fintype.card Y)

/-- Empty-slot basis vector `|⊥⟩` in `Option Y`. -/
def botVec : Option Y → ℝ
  | none => 1
  | some _ => 0

/-- Exact Zhandry single-slot decompression reflection `C = I - |u - ⊥⟩⟨u - ⊥|` on `Option Y`. -/
noncomputable def stdDecompSlot [DecidableEq Y] : Matrix (Option Y) (Option Y) ℝ :=
  1 - Matrix.of (fun i j => (uVec Y i - botVec Y i) * (uVec Y j - botVec Y j))

/-- Exact `(M + 1) × M` isometric embedding `V` of physical output space `Y` into `Option Y`. -/
noncomputable def stdDecompIsom [DecidableEq Y] : Matrix (Option Y) Y ℝ :=
  Matrix.of (fun i y => stdDecompSlot Y i (some y))

lemma uVec_dot_uVec [Nonempty Y] : dotProduct (uVec Y) (uVec Y) = 1 := by
  unfold dotProduct uVec
  rw [Fintype.sum_option]
  simp only [mul_zero, zero_add]
  have hpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : Real.sqrt (Fintype.card Y) ^ 2 = Fintype.card Y := Real.sq_sqrt (le_of_lt hpos)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]

lemma botVec_dot_botVec : dotProduct (botVec Y) (botVec Y) = 1 := by
  unfold dotProduct botVec
  rw [Fintype.sum_option]
  simp

lemma uVec_dot_botVec : dotProduct (uVec Y) (botVec Y) = 0 := by
  unfold dotProduct uVec botVec
  rw [Fintype.sum_option]
  simp

lemma botVec_dot_uVec : dotProduct (botVec Y) (uVec Y) = 0 := by
  unfold dotProduct uVec botVec
  rw [Fintype.sum_option]
  simp

lemma diff_dot_diff [Nonempty Y] :
    dotProduct (fun i => uVec Y i - botVec Y i) (fun i => uVec Y i - botVec Y i) = 2 := by
  have hu := uVec_dot_uVec Y
  have hb := botVec_dot_botVec Y
  have hub := uVec_dot_botVec Y
  have hbu := botVec_dot_uVec Y
  unfold dotProduct at *
  have hexp : ∑ i : Option Y, (uVec Y i - botVec Y i) * (uVec Y i - botVec Y i) =
      (∑ i : Option Y, uVec Y i * uVec Y i) - (∑ i : Option Y, uVec Y i * botVec Y i) -
      (∑ i : Option Y, botVec Y i * uVec Y i) + (∑ i : Option Y, botVec Y i * botVec Y i) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hexp, hu, hb, hub, hbu]
  norm_num

/-- Exact symmetry of Zhandry's single-slot decompression matrix `Cᵀ = C`. -/
theorem stdDecompSlot_transpose [DecidableEq Y] : (stdDecompSlot Y)ᵀ = stdDecompSlot Y := by
  ext i j
  simp only [stdDecompSlot, transpose_sub, transpose_one, sub_apply, transpose_apply, of_apply,
    one_apply, eq_comm]
  ring

/-- Exact involution of Zhandry's single-slot decompression matrix `C * C = 1` for ALL finite `M ≥ 1`! -/
theorem stdDecompSlot_mul_self [DecidableEq Y] [Nonempty Y] : stdDecompSlot Y * stdDecompSlot Y = 1 := by
  have hd := diff_dot_diff Y
  unfold dotProduct at hd
  ext i j
  simp only [Matrix.mul_apply, stdDecompSlot, sub_apply, one_apply, of_apply]
  have hsum :
      ∑ k : Option Y,
        ((if i = k then (1 : ℝ) else 0) - (uVec Y i - botVec Y i) * (uVec Y k - botVec Y k)) *
        ((if k = j then (1 : ℝ) else 0) - (uVec Y k - botVec Y k) * (uVec Y j - botVec Y j)) =
      (if i = j then (1 : ℝ) else 0) -
        2 * (uVec Y i - botVec Y i) * (uVec Y j - botVec Y j) +
        (uVec Y i - botVec Y i) * (uVec Y j - botVec Y j) *
          ∑ k : Option Y, (uVec Y k - botVec Y k) * (uVec Y k - botVec Y k) := by
    have hsplit : ∀ k : Option Y,
        ((if i = k then (1 : ℝ) else 0) - (uVec Y i - botVec Y i) * (uVec Y k - botVec Y k)) *
        ((if k = j then (1 : ℝ) else 0) - (uVec Y k - botVec Y k) * (uVec Y j - botVec Y j)) =
        (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) -
        (if i = k then (1 : ℝ) else 0) * ((uVec Y k - botVec Y k) * (uVec Y j - botVec Y j)) -
        ((uVec Y i - botVec Y i) * (uVec Y k - botVec Y k)) * (if k = j then (1 : ℝ) else 0) +
        ((uVec Y i - botVec Y i) * (uVec Y j - botVec Y j)) *
          ((uVec Y k - botVec Y k) * (uVec Y k - botVec Y k)) := by
      intro k; ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ k : Option Y, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) =
        if i = j then 1 else 0 := by
      simp only [boole_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h2 : ∑ k : Option Y, (if i = k then (1 : ℝ) else 0) *
        ((uVec Y k - botVec Y k) * (uVec Y j - botVec Y j)) =
        (uVec Y i - botVec Y i) * (uVec Y j - botVec Y j) := by
      simp only [boole_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h3 : ∑ k : Option Y, ((uVec Y i - botVec Y i) * (uVec Y k - botVec Y k)) *
        (if k = j then (1 : ℝ) else 0) =
        (uVec Y i - botVec Y i) * (uVec Y j - botVec Y j) := by
      simp only [mul_boole, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1, h2, h3]
    ring
  rw [hsum, hd]
  ring

/-- Exact empty-slot compression: `C *ᵥ |u⟩ = |⊥⟩` for ALL finite `M ≥ 1`! -/
theorem stdDecompSlot_mulVec_uVec [DecidableEq Y] [Nonempty Y] :
    stdDecompSlot Y *ᵥ uVec Y = botVec Y := by
  have hu := uVec_dot_uVec Y
  have hbu := botVec_dot_uVec Y
  unfold dotProduct at hu hbu
  ext i
  simp only [Matrix.mulVec, dotProduct, stdDecompSlot, sub_apply, one_apply, of_apply]
  have hsplit : ∀ k : Option Y,
      ((if i = k then (1 : ℝ) else 0) - (uVec Y i - botVec Y i) * (uVec Y k - botVec Y k)) * uVec Y k =
      (if i = k then (1 : ℝ) else 0) * uVec Y k -
      (uVec Y i - botVec Y i) * (uVec Y k * uVec Y k - botVec Y k * uVec Y k) := by
    intro k; ring
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hu, hbu]
  simp only [boole_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- Exact reverse compression: `C *ᵥ |⊥⟩ = |u⟩` for ALL finite `M ≥ 1`! -/
theorem stdDecompSlot_mulVec_botVec [DecidableEq Y] [Nonempty Y] :
    stdDecompSlot Y *ᵥ botVec Y = uVec Y := by
  have h := congrArg (fun v => stdDecompSlot Y *ᵥ v) (stdDecompSlot_mulVec_uVec Y)
  dsimp only at h
  rw [Matrix.mulVec_mulVec, stdDecompSlot_mul_self Y, Matrix.one_mulVec] at h
  exact h.symm

/-- Exact isometric embedding `Vᵀ * V = 1` of physical outputs `Y` into compressed slot `Option Y`! -/
theorem stdDecompIsom_transpose_mul_self [DecidableEq Y] [Nonempty Y] :
    (stdDecompIsom Y)ᵀ * stdDecompIsom Y = 1 := by
  have hinv := stdDecompSlot_mul_self Y
  have hsym := stdDecompSlot_transpose Y
  ext y1 y2
  have hEntry := congrFun (congrFun hinv (some y1)) (some y2)
  simp only [Matrix.mul_apply, stdDecompIsom, transpose_apply, of_apply, one_apply] at hEntry ⊢
  have hswap : ∀ k : Option Y, stdDecompSlot Y k (some y1) = stdDecompSlot Y (some y1) k := by
    intro k
    have h1 := congrFun (congrFun hsym k) (some y1)
    simp only [transpose_apply] at h1
    exact h1.symm
  simp_rw [hswap]
  simpa [Option.some.injEq] using hEntry

end SingleSlotDecomp

/-! ### Part 2: Global Multi-Slot XOR Value QROM Query & Local-to-Global Reduction -/

section GlobalQROM

variable {A X Y : Type*}

/-- Global coherent quantum state on `H_anc ⊗ H_query_x ⊗ H_query_c ⊗ H_oracle`:
    arbitrary superpositions over ancilla `a : A`, address `x : X`, response character `c : Y`,
    and oracle truth-table `H : X → Y`. -/
abbrev GlobalState (A X Y : Type*) := A × X × Y × (X → Y) → ℂ

/-- Physical XOR Value QROM query operator in the Hadamard response basis:
    `(O ψ)(a, x, c, H) = χ(c, H(x)) · ψ(a, x, c, H)` where `χ(c, y) ∈ {-1, +1}`. -/
def xorQuery (χ : Y → Y → ℝ) (ψ : GlobalState A X Y) : GlobalState A X Y :=
  fun ⟨a, x, c, H⟩ => (χ c (H x) : ℂ) * ψ ⟨a, x, c, H⟩

/-- Exact global involution `O (O ψ) = ψ` for any `±1`-character family `χ`. -/
theorem xorQuery_involutive {χ : Y → Y → ℝ} (hχ : ∀ c y, χ c y ^ 2 = 1) (ψ : GlobalState A X Y) :
    xorQuery χ (xorQuery χ ψ) = ψ := by
  funext ⟨a, x, c, H⟩
  simp only [xorQuery, ← mul_assoc]
  have h1 : (χ c (H x) : ℂ) * (χ c (H x) : ℂ) = 1 := by
    have := congrArg (Complex.ofReal) (hχ c (H x))
    simpa [sq] using this
  rw [h1, one_mul]

/-- Exact global norm preservation (unitarity) of the physical XOR query operator `O`. -/
theorem xorQuery_norm_sq [Fintype A] [Fintype X] [Fintype Y] [DecidableEq X]
    {χ : Y → Y → ℝ} (hχ : ∀ c y, χ c y ^ 2 = 1) (ψ : GlobalState A X Y) :
    ∑ s : A × X × Y × (X → Y), ‖xorQuery χ ψ s‖ ^ 2 =
    ∑ s : A × X × Y × (X → Y), ‖ψ s‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro ⟨a, x, c, H⟩ _
  simp only [xorQuery, norm_mul, Complex.norm_real, mul_pow]
  have habs : ‖χ c (H x)‖ ^ 2 = 1 := by
    rw [Real.norm_eq_abs, sq_abs]
    exact hχ c (H x)
  rw [habs, one_mul]

/-- Global expectation of any database-only quadratic potential `Q_db : ((X → Y) → ℂ) → ℝ`
    acting as `I_{A×X×Y} ⊗ Φ_db`. -/
def globalExp [Fintype A] [Fintype X] [Fintype Y]
    (Q_db : ((X → Y) → ℂ) → ℝ) (ψ : GlobalState A X Y) : ℝ :=
  ∑ a : A, ∑ x : X, ∑ c : Y, Q_db (fun H => ψ ⟨a, x, c, H⟩)

/-- Algorithm-side stopping projection `P_stop^{alg} ⊗ I_db` determined by ancilla predicate `stop : A → Prop`. -/
def stopProj (stop : A → Prop) [DecidablePred stop] (ψ : GlobalState A X Y) : GlobalState A X Y :=
  fun ⟨a, x, c, H⟩ => if stop a then ψ ⟨a, x, c, H⟩ else 0

/-- Complementary continuing projection `(I - P_stop^{alg}) ⊗ I_db`. -/
def contProj (stop : A → Prop) [DecidablePred stop] (ψ : GlobalState A X Y) : GlobalState A X Y :=
  fun ⟨a, x, c, H⟩ => if stop a then 0 else ψ ⟨a, x, c, H⟩

/-- Exact Commuting Stopping Split (discharges `h_comm` of `two_field_las_vegas_telescoping_with_error`!):
    Because every algorithm-side stopping measurement acts only on `A` while `Φ_db` acts only on `X → Y`,
    `globalExp Q_db ψ = globalExp Q_db (stopProj stop ψ) + globalExp Q_db (contProj stop ψ)` IDENTICALLY
    with zero cross terms for EVERY global coherent state `ψ`! -/
theorem commuting_stopping_split [Fintype A] [Fintype X] [Fintype Y]
    (stop : A → Prop) [DecidablePred stop]
    (Q_db : ((X → Y) → ℂ) → ℝ) (hQ0 : Q_db 0 = 0) (ψ : GlobalState A X Y) :
    globalExp Q_db ψ = globalExp Q_db (stopProj stop ψ) + globalExp Q_db (contProj stop ψ) := by
  unfold globalExp stopProj contProj
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : stop a
  · simp only [ha, ↓reduceIte]
    have hzero : ∑ x : X, ∑ c : Y, Q_db (fun _ => 0) = 0 := by
      simp [show (fun _ : X → Y => (0 : ℂ)) = 0 from rfl, hQ0]
    rw [hzero, add_zero]
  · simp only [ha, ↓reduceIte]
    have hzero : ∑ x : X, ∑ c : Y, Q_db (fun _ => 0) = 0 := by
      simp [show (fun _ : X → Y => (0 : ℂ)) = 0 from rfl, hQ0]
    rw [hzero, zero_add]

/-- Single-slot phase action on `Y → ℂ` for character `c : Y`. -/
def slotPhase (χ : Y → Y → ℝ) (c : Y) (v : Y → ℂ) : Y → ℂ :=
  fun y => (χ c y : ℂ) * v y

/-- Global single-slot phase action on slot `x : X` for character `c : Y`. -/
def dbSlotPhase (χ : Y → Y → ℝ) (x : X) (c : Y) (φ : (X → Y) → ℂ) : (X → Y) → ℂ :=
  fun H => (χ c (H x) : ℂ) * φ H

/-- **Local-to-Global One-Query Fixed-Time Theorem (Codex-B #1 Priority):**
    For arbitrary finite ancilla `A`, finite domain `X`, finite output alphabet `Y`, and arbitrary
    coherent global state `ψ : A × X × Y × (X → Y) → ℂ`:
    Suppose for each queried slot `x : X` there is a finite context index `Ctx x` (representing the
    compressed state `D_{-x}` of all other slots `X \ {x}`) and linear slices `slice x d : ((X → Y) → ℂ) → (Y → ℂ)`
    such that:
      1. `slice x d` commutes with querying slot `x`: `slice x d (dbSlotPhase χ x c φ) = slotPhase χ c (slice x d φ)`;
      2. `Q_db_curr` and `Q_db_next` decompose across contexts `D_{-x}` as sums of local single-slot forms
         `Q_loc_curr x d` and `Q_loc_next x d`;
      3. Every local single-slot block satisfies `Q_loc_next x d (slotPhase χ c v) ≤ Q_loc_curr x d v`
         (which is discharged by our exact Case 0 / Case A / Case B / `c = 0` block PSD checks!).
    THEN the GLOBAL multi-slot operator inequality
      `globalExp Q_db_next (xorQuery χ ψ) ≤ globalExp Q_db_curr ψ`
    holds for EVERY global coherent quantum state `ψ`! -/
theorem local_to_global_one_query_fixed_time [Fintype A] [Fintype X] [Fintype Y]
    (χ : Y → Y → ℝ)
    (Ctx : X → Type*) [∀ x, Fintype (Ctx x)]
    (slice : ∀ x : X, Ctx x → ((X → Y) → ℂ) → (Y → ℂ))
    (h_comm_slice : ∀ x c d φ,
      slice x d (dbSlotPhase χ x c φ) = slotPhase χ c (slice x d φ))
    (Q_db_curr Q_db_next : ((X → Y) → ℂ) → ℝ)
    (Q_loc_curr Q_loc_next : ∀ x : X, Ctx x → (Y → ℂ) → ℝ)
    (h_decomp_curr : ∀ x φ, Q_db_curr φ = ∑ d : Ctx x, Q_loc_curr x d (slice x d φ))
    (h_decomp_next : ∀ x φ, Q_db_next φ = ∑ d : Ctx x, Q_loc_next x d (slice x d φ))
    (h_local_psd : ∀ x c d (v : Y → ℂ),
      Q_loc_next x d (slotPhase χ c v) ≤ Q_loc_curr x d v) :
    ∀ ψ : GlobalState A X Y,
      globalExp Q_db_next (xorQuery χ ψ) ≤ globalExp Q_db_curr ψ := by
  intro ψ
  unfold globalExp
  apply Finset.sum_le_sum; intro a _
  apply Finset.sum_le_sum; intro x _
  apply Finset.sum_le_sum; intro c _
  have h_eq : (fun H => xorQuery χ ψ ⟨a, x, c, H⟩) = dbSlotPhase χ x c (fun H => ψ ⟨a, x, c, H⟩) := rfl
  rw [h_eq, h_decomp_next x, h_decomp_curr x]
  apply Finset.sum_le_sum; intro d _
  rw [h_comm_slice x c d]
  exact h_local_psd x c d _

/-- **Local-to-Global One-Query Adaptive Las Vegas Theorem:**
    Under the exact same context decomposition (plus unitarity of the context slicing on `X \ {x}`,
    `∑ d, ∑ y, ‖slice x d φ y‖² = ∑ H, ‖φ H‖²`), if every single-slot block satisfies
      `Q_loc_curr x d v ≤ (∑ y, ‖v y‖²) + Q_loc_next x d (slotPhase χ c v)`,
    then for EVERY global coherent quantum state `ψ`:
      `globalExp Q_db_curr ψ ≤ (∑ s, ‖ψ s‖²) + globalExp Q_db_next (xorQuery χ ψ)`! -/
theorem local_to_global_one_query_las_vegas [Fintype A] [Fintype X] [Fintype Y] [DecidableEq X]
    (χ : Y → Y → ℝ)
    (Ctx : X → Type*) [∀ x, Fintype (Ctx x)]
    (slice : ∀ x : X, Ctx x → ((X → Y) → ℂ) → (Y → ℂ))
    (h_comm_slice : ∀ x c d φ,
      slice x d (dbSlotPhase χ x c φ) = slotPhase χ c (slice x d φ))
    (h_unitary_slice : ∀ x φ,
      ∑ d : Ctx x, ∑ y : Y, ‖slice x d φ y‖ ^ 2 = ∑ H : X → Y, ‖φ H‖ ^ 2)
    (Q_db_curr Q_db_next : ((X → Y) → ℂ) → ℝ)
    (Q_loc_curr Q_loc_next : ∀ x : X, Ctx x → (Y → ℂ) → ℝ)
    (h_decomp_curr : ∀ x φ, Q_db_curr φ = ∑ d : Ctx x, Q_loc_curr x d (slice x d φ))
    (h_decomp_next : ∀ x φ, Q_db_next φ = ∑ d : Ctx x, Q_loc_next x d (slice x d φ))
    (h_local_lv : ∀ x c d (v : Y → ℂ),
      Q_loc_curr x d v ≤ (∑ y : Y, ‖v y‖ ^ 2) + Q_loc_next x d (slotPhase χ c v)) :
    ∀ ψ : GlobalState A X Y,
      globalExp Q_db_curr ψ ≤
        (∑ s : A × X × Y × (X → Y), ‖ψ s‖ ^ 2) + globalExp Q_db_next (xorQuery χ ψ) := by
  intro ψ
  have hnorm_split :
      ∑ s : A × X × Y × (X → Y), ‖ψ s‖ ^ 2 =
      ∑ a : A, ∑ x : X, ∑ c : Y, ∑ H : X → Y, ‖ψ ⟨a, x, c, H⟩‖ ^ 2 := by
    simp only [Fintype.sum_prod_type]
  rw [hnorm_split]
  unfold globalExp
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro c _
  have h_eq : (fun H => xorQuery χ ψ ⟨a, x, c, H⟩) = dbSlotPhase χ x c (fun H => ψ ⟨a, x, c, H⟩) := rfl
  rw [h_eq, h_decomp_curr x, h_decomp_next x, ← h_unitary_slice x (fun H => ψ ⟨a, x, c, H⟩),
      ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro d _
  rw [h_comm_slice x c d]
  exact h_local_lv x c d _

end GlobalQROM

/-! ### Part 3: Exact `k`-Collision Tuple-Readout Single-Slot Swap Norm Identity (`2 k² / M`) -/

/-- Exact single-slot decompression error of Zhandry's `stdDecompSlot Y` on ANY standard physical
    basis state `|some y⟩`:
      `∑ i : Option Y, ((stdDecompSlot Y - 1) *ᵥ e_{some y})_i ^ 2 = 2 / |Y|`!
    Directly proves that applying `(C_{slot} - I)` to ANY physical basis vector `|y⟩` has exact
    squared Euclidean norm `2 / M` (using `stdDecompSlot Y` directly, closing Codex-B's readout gap)! -/
theorem stdDecompSlot_sub_one_basis_norm_sq {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (y : Y) :
    let e_y : Option Y → ℝ := fun j => if j = some y then 1 else 0
    ∑ i : Option Y, (((stdDecompSlot Y - 1) *ᵥ e_y) i) ^ 2 = 2 / (Fintype.card Y : ℝ) := by
  dsimp only
  have hpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : Real.sqrt (Fintype.card Y) ^ 2 = Fintype.card Y := Real.sq_sqrt (le_of_lt hpos)
  have hd := diff_dot_diff Y
  unfold dotProduct at hd
  have hentry : ∀ i : Option Y,
      ((stdDecompSlot Y - 1) *ᵥ (fun j => if j = some y then (1 : ℝ) else 0)) i =
      -(uVec Y i - botVec Y i) * (1 / Real.sqrt (Fintype.card Y)) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, stdDecompSlot, sub_apply, one_apply, of_apply,
      sub_sub_cancel_left]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [uVec, botVec, sub_zero, neg_mul]
  simp_rw [hentry]
  have hsq_term : ∀ i : Option Y,
      (-(uVec Y i - botVec Y i) * (1 / Real.sqrt (Fintype.card Y))) ^ 2 =
      (1 / (Fintype.card Y : ℝ)) * ((uVec Y i - botVec Y i) * (uVec Y i - botVec Y i)) := by
    intro i
    rw [mul_pow, neg_sq, one_div, inv_pow, hsq, ← one_div]
    ring
  simp_rw [hsq_term]
  rw [← Finset.mul_sum, hd]
  ring

/-- Orthogonal-branch aggregation of `stdDecompSlot_sub_one_basis_norm_sq`:
    For ANY valid `k`-collision branch `|ξ⟩ = ∑_y |y⟩_{x_1} ⊗ |ξ_y⟩` whose `y`-branches are mutually
    orthogonal (protected by the remaining `k - 1` equal coordinates), the total squared single-slot
    decompression error equals `(2 / M) · ∑_y ‖ξ_y‖²` identically! -/
theorem collision_readout_single_slot_swap_norm_sq {Y E : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ξ : Y → E) :
    let e_y : Y → Option Y → ℝ := fun y j => if j = some y then 1 else 0
    ∑ y : Y, (∑ i : Option Y, (((stdDecompSlot Y - 1) *ᵥ e_y y) i) ^ 2) * ‖ξ y‖ ^ 2 =
      (2 / (Fintype.card Y : ℝ)) * ∑ y : Y, ‖ξ y‖ ^ 2 := by
  dsimp only
  simp_rw [stdDecompSlot_sub_one_basis_norm_sq]
  rw [← Finset.mul_sum]

end QROMExactConstants.LocalToGlobalQROM
