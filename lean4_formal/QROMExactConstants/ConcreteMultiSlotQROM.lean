/-
ConcreteMultiSlotQROM.lean
Round 9 Track 2 — Full Finite-Dimensional Closure of the Multi-Slot QROM Bridge in Lean 4.16.0 + Mathlib4!
Closes Codex-B's exact remaining finite-dimensional gap in `LocalToGlobalQROM.lean`:
  1. Concretely instantiates the abstract `Ctx x` and `slice x d` of `LocalToGlobalQROM.lean` for
     ARBITRARY finite domain `X` and finite nonempty alphabet `Y`:
       - `CompCtx X Y x := {k : X // k ≠ x} → Option Y` (concrete compressed databases on `X \ {x}`)
       - `decompSlice x d φ y := ∑ g : OtherSlots X x → Y, (∏ k, stdDecompIsom Y (d k) (g k)) • φ (patch x y g)`
     and proves ALL THREE required properties in pure standard axioms (`[propext, Classical.choice, Quot.sound]`):
       - `decompSlice_linear`: explicit `ℂ`-linearity of `decompSlice x d`!
       - `decompSlice_comm_dbSlotPhase`: exact commutation with querying slot `x`!
       - `decompSlice_unitary`: exact `(N - 1)`-fold tensor-product Parseval identity
         `∑ d : CompCtx X Y x, ∑ y : Y, ‖decompSlice x d φ y‖² = ∑ H : X → Y, ‖φ H‖²`,
         proved directly from `stdDecompIsom_transpose_mul_self` (`Vᵀ * V = 1`) via `Fintype.sum_pow` / `Fintype.prod_sum`!
       - `concrete_multi_slot_one_query_fixed_time` & `concrete_multi_slot_one_query_las_vegas`:
         ZERO abstract `Ctx` or `slice` parameters remaining!
  2. Concrete `M`-dimensional physical single-slot potential `singleSlotPot A b f g v` on `Y → ℂ`
     (matching `H_t = (I - |u⟩⟨u|) diag(g on A, f on Aᶜ) (I - |u⟩⟨u|) + b |u⟩⟨u|`):
       - `singleSlotPot_eq_real_plus_imag`: proves exact complex-to-real reduction
         `singleSlotPot A b f g v = singleSlotPotReal A b f g (re ∘ v) + singleSlotPotReal A b f g (im ∘ v)`!
       - `singleSlotPot_slotPhase_reduction`: reduces the complex `M`-dimensional one-query inequality
         `Q_next (slotPhase χ c v) ≤ Q_curr v` (and LV `+ ∑ ‖v y‖²`) directly to real vectors `Y → ℝ`!
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import QROMExactConstants.LocalToGlobalQROM

namespace QROMExactConstants.ConcreteMultiSlotQROM

open Matrix BigOperators Real Complex QROMExactConstants.LocalToGlobalQROM

/-! ### Part 1: Concrete `(N - 1)`-Slot Zhandry Decompression Slice & Tensor-Product Unitarity -/

section ConcreteMultiSlot

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- All oracle slots other than the queried slot `x : X`. -/
abbrev OtherSlots (X : Type*) (x : X) := {k : X // k ≠ x}

/-- Concrete compressed-oracle context on `X \ {x}`: assigns each slot `k ≠ x` an entry in `Option Y` (`none = ⊥`, `some y = y`). -/
abbrev CompCtx (X Y : Type*) (x : X) := OtherSlots X x → Option Y

/-- Reconstruct a full truth table `H : X → Y` from value `y` at slot `x` and `g` on `X \ {x}`. -/
def patchTable (x : X) (y : Y) (g : OtherSlots X x → Y) : X → Y :=
  fun k => if hk : k = x then y else g ⟨k, hk⟩

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
lemma patchTable_self (x : X) (y : Y) (g : OtherSlots X x → Y) :
    patchTable x y g x = y := by
  simp [patchTable]

/-- Equivalence between `X → Y` and `Y × (OtherSlots X x → Y)` splitting off slot `x`. -/
def splitTableEquiv (x : X) : (Y × (OtherSlots X x → Y)) ≃ (X → Y) where
  toFun p := patchTable x p.1 p.2
  invFun H := (H x, fun k => H k.1)
  left_inv p := by
    rcases p with ⟨y, g⟩
    ext
    · simp [patchTable]
    · rename_i k
      simp [patchTable, k.2]
  right_inv H := by
    funext k
    by_cases hk : k = x
    · subst hk; simp [patchTable]
    · simp [patchTable, hk]

/-- Exact `(N - 1)`-fold tensor-product matrix entry of `stdDecompIsom Y` on `X \ {x}`. -/
noncomputable def ctxWeight (x : X) (d : CompCtx X Y x) (g : OtherSlots X x → Y) : ℝ :=
  ∏ k : OtherSlots X x, stdDecompIsom Y (d k) (g k)

/-- Concrete `(N - 1)`-slot decompressed context slice `decompSlice x d : ((X → Y) → ℂ) → (Y → ℂ)`. -/
noncomputable def decompSlice (x : X) (d : CompCtx X Y x) (φ : (X → Y) → ℂ) : Y → ℂ :=
  fun y => ∑ g : OtherSlots X x → Y, (ctxWeight x d g : ℂ) * φ (patchTable x y g)

/-- Explicit `ℂ`-linearity of the concrete `(N - 1)`-slot decompressed slice `decompSlice`. -/
theorem decompSlice_linear (x : X) (d : CompCtx X Y x) (α β : ℂ) (φ₁ φ₂ : (X → Y) → ℂ) :
    decompSlice x d (fun H => α * φ₁ H + β * φ₂ H) =
      fun y => α * decompSlice x d φ₁ y + β * decompSlice x d φ₂ y := by
  funext y
  unfold decompSlice
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  ring

/-- Concrete commutation of `decompSlice` with querying slot `x` (discharges `h_comm_slice`!). -/
theorem decompSlice_comm_dbSlotPhase (χ : Y → Y → ℝ) (x : X) (c : Y) (d : CompCtx X Y x)
    (φ : (X → Y) → ℂ) :
    decompSlice x d (dbSlotPhase χ x c φ) = slotPhase χ c (decompSlice x d φ) := by
  funext y
  unfold decompSlice dbSlotPhase slotPhase
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [patchTable_self]
  ring

/-- Exact `(N - 1)`-fold orthogonality of `ctxWeight` columns from `stdDecompIsom_transpose_mul_self`:
    `∑ d : CompCtx X Y x, ctxWeight x d g₁ * ctxWeight x d g₂ = if g₁ = g₂ then 1 else 0`! -/
theorem sum_ctxWeight_mul [Nonempty Y] (x : X) (g₁ g₂ : OtherSlots X x → Y) :
    ∑ d : CompCtx X Y x, ctxWeight x d g₁ * ctxWeight x d g₂ = if g₁ = g₂ then 1 else 0 := by
  have hterm : ∀ d : CompCtx X Y x,
      ctxWeight x d g₁ * ctxWeight x d g₂ =
        ∏ k : OtherSlots X x, (stdDecompIsom Y (d k) (g₁ k) * stdDecompIsom Y (d k) (g₂ k)) := by
    intro d
    unfold ctxWeight
    rw [← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (k : OtherSlots X x) (i : Option Y) =>
        stdDecompIsom Y i (g₁ k) * stdDecompIsom Y i (g₂ k))]
  have hcol : ∀ k : OtherSlots X x,
      ∑ i : Option Y, stdDecompIsom Y i (g₁ k) * stdDecompIsom Y i (g₂ k) =
        if g₁ k = g₂ k then 1 else 0 := by
    intro k
    have hV := congrFun (congrFun (stdDecompIsom_transpose_mul_self Y) (g₁ k)) (g₂ k)
    simpa [Matrix.mul_apply, transpose_apply, one_apply] using hV
  simp_rw [hcol]
  by_cases heq : g₁ = g₂
  · subst heq
    simp
  · rw [if_neg heq]
    have hex : ∃ k : OtherSlots X x, g₁ k ≠ g₂ k := by
      by_contra h
      push_neg at h
      exact heq (funext h)
    rcases hex with ⟨k₀, hk₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (if_neg hk₀)

/-- **Exact `(N - 1)`-Fold Tensor-Product Parseval Unitarity (discharges `h_unitary_slice` CONCRETELY!):**
    `∑ d : CompCtx X Y x, ∑ y : Y, ‖decompSlice x d φ y‖² = ∑ H : X → Y, ‖φ H‖²`
    for ALL finite domains `X`, ALL finite nonempty alphabets `Y`, and ALL complex states `φ`! -/
theorem decompSlice_unitary [Nonempty Y] (x : X) (φ : (X → Y) → ℂ) :
    ∑ d : CompCtx X Y x, ∑ y : Y, ‖decompSlice x d φ y‖ ^ 2 = ∑ H : X → Y, ‖φ H‖ ^ 2 := by
  have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (starRingEnd ℂ z * z).re := by
    intro z
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  -- Swap sums over `d` and `y`:
  rw [Finset.sum_comm]
  have hinner : ∀ y : Y,
      ∑ d : CompCtx X Y x, ‖decompSlice x d φ y‖ ^ 2 =
        ∑ g : OtherSlots X x → Y, ‖φ (patchTable x y g)‖ ^ 2 := by
    intro y
    simp_rw [hnorm_re, decompSlice]
    rw [← Complex.re_sum]
    have hexpand : ∀ d : CompCtx X Y x,
        starRingEnd ℂ (∑ g : OtherSlots X x → Y, (ctxWeight x d g : ℂ) * φ (patchTable x y g)) *
          (∑ g : OtherSlots X x → Y, (ctxWeight x d g : ℂ) * φ (patchTable x y g)) =
        ∑ g₁ : OtherSlots X x → Y, ∑ g₂ : OtherSlots X x → Y,
          ((ctxWeight x d g₁ * ctxWeight x d g₂ : ℝ) : ℂ) *
            (starRingEnd ℂ (φ (patchTable x y g₁)) * φ (patchTable x y g₂)) := by
      intro d
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro g₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro g₂ _
      rw [_root_.map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hswap : ∀ g₁ : OtherSlots X x → Y,
        ∑ d : CompCtx X Y x, ∑ g₂ : OtherSlots X x → Y,
          ((ctxWeight x d g₁ * ctxWeight x d g₂ : ℝ) : ℂ) *
            (starRingEnd ℂ (φ (patchTable x y g₁)) * φ (patchTable x y g₂)) =
        starRingEnd ℂ (φ (patchTable x y g₁)) * φ (patchTable x y g₁) := by
      intro g₁
      rw [Finset.sum_comm]
      have hfactor : ∀ g₂ : OtherSlots X x → Y,
          ∑ d : CompCtx X Y x, ((ctxWeight x d g₁ * ctxWeight x d g₂ : ℝ) : ℂ) *
            (starRingEnd ℂ (φ (patchTable x y g₁)) * φ (patchTable x y g₂)) =
          (if g₁ = g₂ then (1 : ℂ) else 0) *
            (starRingEnd ℂ (φ (patchTable x y g₁)) * φ (patchTable x y g₂)) := by
        intro g₂
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_ctxWeight_mul]
        split_ifs <;> simp
      simp_rw [hfactor]
      simp [Finset.sum_ite_eq]
    simp_rw [hswap]
    rw [Complex.re_sum]
  simp_rw [hinner]
  have hbij : ∑ y : Y, ∑ g : OtherSlots X x → Y, ‖φ (patchTable x y g)‖ ^ 2 =
      ∑ p : Y × (OtherSlots X x → Y), ‖φ (splitTableEquiv x p)‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [hbij]
  exact Fintype.sum_equiv (splitTableEquiv x) _ _ (fun _ => rfl)

/-- **Concrete Multi-Slot One-Query Fixed-Time Theorem (ZERO Abstract `Ctx` or `slice`!):**
    Instantiates `local_to_global_one_query_fixed_time` with Zhandry's concrete `(N - 1)`-slot
    compressed context `CompCtx X Y x` and tensor-product slice `decompSlice`! -/
theorem concrete_multi_slot_one_query_fixed_time {A : Type*} [Fintype A]
    (χ : Y → Y → ℝ)
    (Q_db_curr Q_db_next : ((X → Y) → ℂ) → ℝ)
    (Q_loc_curr Q_loc_next : ∀ x : X, CompCtx X Y x → (Y → ℂ) → ℝ)
    (h_decomp_curr : ∀ x φ, Q_db_curr φ = ∑ d : CompCtx X Y x, Q_loc_curr x d (decompSlice x d φ))
    (h_decomp_next : ∀ x φ, Q_db_next φ = ∑ d : CompCtx X Y x, Q_loc_next x d (decompSlice x d φ))
    (h_local_psd : ∀ x c d (v : Y → ℂ),
      Q_loc_next x d (slotPhase χ c v) ≤ Q_loc_curr x d v) :
    ∀ ψ : GlobalState A X Y,
      globalExp Q_db_next (xorQuery χ ψ) ≤ globalExp Q_db_curr ψ :=
  local_to_global_one_query_fixed_time χ (CompCtx X Y) decompSlice
    (fun x c d φ => decompSlice_comm_dbSlotPhase χ x c d φ)
    Q_db_curr Q_db_next Q_loc_curr Q_loc_next h_decomp_curr h_decomp_next h_local_psd

/-- **Concrete Multi-Slot One-Query Adaptive Las Vegas Theorem (ZERO Abstract `Ctx` or `slice`!):**
    Instantiates `local_to_global_one_query_las_vegas` with Zhandry's concrete `(N - 1)`-slot
    compressed context `CompCtx X Y x`, `decompSlice`, and proved Parseval unitarity `decompSlice_unitary`! -/
theorem concrete_multi_slot_one_query_las_vegas {A : Type*} [Fintype A] [Nonempty Y]
    (χ : Y → Y → ℝ)
    (Q_db_curr Q_db_next : ((X → Y) → ℂ) → ℝ)
    (Q_loc_curr Q_loc_next : ∀ x : X, CompCtx X Y x → (Y → ℂ) → ℝ)
    (h_decomp_curr : ∀ x φ, Q_db_curr φ = ∑ d : CompCtx X Y x, Q_loc_curr x d (decompSlice x d φ))
    (h_decomp_next : ∀ x φ, Q_db_next φ = ∑ d : CompCtx X Y x, Q_loc_next x d (decompSlice x d φ))
    (h_local_lv : ∀ x c d (v : Y → ℂ),
      Q_loc_curr x d v ≤ (∑ y : Y, ‖v y‖ ^ 2) + Q_loc_next x d (slotPhase χ c v)) :
    ∀ ψ : GlobalState A X Y,
      globalExp Q_db_curr ψ ≤
        (∑ s : A × X × Y × (X → Y), ‖ψ s‖ ^ 2) + globalExp Q_db_next (xorQuery χ ψ) :=
  local_to_global_one_query_las_vegas χ (CompCtx X Y) decompSlice
    (fun x c d φ => decompSlice_comm_dbSlotPhase χ x c d φ)
    (fun x φ => decompSlice_unitary x φ)
    Q_db_curr Q_db_next Q_loc_curr Q_loc_next h_decomp_curr h_decomp_next h_local_lv

end ConcreteMultiSlot

/-! ### Part 2: Concrete `M`-Dimensional Single-Slot Physical Potential & Complex-to-Real Reduction -/

section SingleSlotPotential

variable {Y : Type*} [Fintype Y]

/-- Exact `M`-dimensional physical single-slot potential `⟨v, H_t v⟩` on `v : Y → ℂ`,
    corresponding to `H_t = (I - |u⟩⟨u|) diag(d) (I - |u⟩⟨u|) + b |u⟩⟨u|`, where
    `d y = g` on collision set `A` and `f` on `Aᶜ`, and `⟨u, v⟩ = (1 / √M) ∑_y v y`! -/
noncomputable def singleSlotPot (d : Y → ℝ) (b : ℝ) (v : Y → ℂ) : ℝ :=
  let M : ℝ := Fintype.card Y
  let mean : ℂ := (1 / M : ℝ) • ∑ y : Y, v y
  (∑ y : Y, d y * ‖v y - mean‖ ^ 2) + b * (M * ‖mean‖ ^ 2)

/-- Exact real-vector version of the `M`-dimensional physical single-slot potential on `v : Y → ℝ`. -/
noncomputable def singleSlotPotReal (d : Y → ℝ) (b : ℝ) (v : Y → ℝ) : ℝ :=
  let M : ℝ := Fintype.card Y
  let mean : ℝ := (1 / M) * ∑ y : Y, v y
  (∑ y : Y, d y * (v y - mean) ^ 2) + b * (M * mean ^ 2)

/-- **Exact Complex-to-Real Splitting Theorem:**
    For EVERY complex single-slot state `v : Y → ℂ`, `singleSlotPot d b v` splits identically into
    real and imaginary parts: `singleSlotPot d b v = singleSlotPotReal d b (re ∘ v) + singleSlotPotReal d b (im ∘ v)`! -/
theorem singleSlotPot_eq_real_plus_imag (d : Y → ℝ) (b : ℝ) (v : Y → ℂ) :
    singleSlotPot d b v =
      singleSlotPotReal d b (fun y => (v y).re) + singleSlotPotReal d b (fun y => (v y).im) := by
  unfold singleSlotPot singleSlotPotReal
  dsimp only
  set M : ℝ := (Fintype.card Y : ℝ)
  set mean : ℂ := (1 / M : ℝ) • ∑ y : Y, v y
  have hmean_re : mean.re = (1 / M) * ∑ y : Y, (v y).re := by
    simp [mean, Complex.real_smul, Complex.re_sum]
  have hmean_im : mean.im = (1 / M) * ∑ y : Y, (v y).im := by
    simp [mean, Complex.real_smul, Complex.im_sum]
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hterm : ∀ y : Y, d y * ‖v y - mean‖ ^ 2 =
      d y * ((v y).re - (1 / M) * ∑ y' : Y, (v y').re) ^ 2 +
      d y * ((v y).im - (1 / M) * ∑ y' : Y, (v y').im) ^ 2 := by
    intro y
    rw [hnorm_sq (v y - mean), Complex.sub_re, Complex.sub_im, hmean_re, hmean_im]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [hnorm_sq mean, hmean_re, hmean_im]
  ring

/-- **Exact Complex-to-Real One-Query Reduction (Fixed-Time):**
    Since `slotPhase χ c` has real entries `χ c y ∈ ℝ`, proving the single-slot inequality on REAL
    vectors `Y → ℝ` implies it for ALL COMPLEX vectors `Y → ℂ`! -/
theorem singleSlotPot_fixed_complex_of_real (χ : Y → Y → ℝ) (c : Y)
    (d_curr d_next : Y → ℝ) (b_curr b_next : ℝ)
    (hreal : ∀ u : Y → ℝ,
      singleSlotPotReal d_next b_next (fun y => χ c y * u y) ≤ singleSlotPotReal d_curr b_curr u) :
    ∀ v : Y → ℂ,
      singleSlotPot d_next b_next (slotPhase χ c v) ≤ singleSlotPot d_curr b_curr v := by
  intro v
  rw [singleSlotPot_eq_real_plus_imag, singleSlotPot_eq_real_plus_imag]
  have hre : (fun y => (slotPhase χ c v y).re) = (fun y => χ c y * (v y).re) := by
    funext y; simp [slotPhase]
  have him : (fun y => (slotPhase χ c v y).im) = (fun y => χ c y * (v y).im) := by
    funext y; simp [slotPhase]
  rw [hre, him]
  exact add_le_add (hreal (fun y => (v y).re)) (hreal (fun y => (v y).im))

/-- **Exact Complex-to-Real One-Query Reduction (Adaptive Las Vegas):**
    Proving the single-slot Las Vegas inequality on REAL vectors `Y → ℝ` implies it for ALL
    COMPLEX vectors `Y → ℂ`! -/
theorem singleSlotPot_lv_complex_of_real (χ : Y → Y → ℝ) (c : Y)
    (d_curr d_next : Y → ℝ) (b_curr b_next : ℝ)
    (hreal : ∀ u : Y → ℝ,
      singleSlotPotReal d_curr b_curr u ≤
        (∑ y : Y, u y ^ 2) + singleSlotPotReal d_next b_next (fun y => χ c y * u y)) :
    ∀ v : Y → ℂ,
      singleSlotPot d_curr b_curr v ≤
        (∑ y : Y, ‖v y‖ ^ 2) + singleSlotPot d_next b_next (slotPhase χ c v) := by
  intro v
  rw [singleSlotPot_eq_real_plus_imag, singleSlotPot_eq_real_plus_imag]
  have hre : (fun y => (slotPhase χ c v y).re) = (fun y => χ c y * (v y).re) := by
    funext y; simp [slotPhase]
  have him : (fun y => (slotPhase χ c v y).im) = (fun y => χ c y * (v y).im) := by
    funext y; simp [slotPhase]
  have hnorm : ∑ y : Y, ‖v y‖ ^ 2 = (∑ y : Y, (v y).re ^ 2) + (∑ y : Y, (v y).im ^ 2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hre, him, hnorm]
  linarith [hreal (fun y => (v y).re), hreal (fun y => (v y).im)]

/-- **Exact Orthogonal-Complement Splitting of the `M`-Dimensional Physical Potential (4D Reduction!):**
    For ANY finite alphabet `Y`, ANY collision subset `A : Finset Y` (`d y = if y ∈ A then g else f`),
    and ANY decomposition `u = u_act + u_perp` where `u_perp` has zero sum on `A` and `Aᶜ` and is
    orthogonal to `u_act` on `A` and `Aᶜ`, the `M`-dimensional physical potential splits IDENTICALLY as:
      `singleSlotPotReal d b (u_act + u_perp) = singleSlotPotReal d b u_act + g * ∑_{y ∈ A} u_perp y ^ 2 + f * ∑_{y ∉ A} u_perp y ^ 2`!
    Applying this before AND after a `±1`-character query `χ_c` (which preserves orthogonality and
    squared norms on `A` and `Aᶜ` since `(χ_c y)^2 = 1`) reduces the full `M`-dimensional Case-A
    single-slot query inequality EXACTLY to the 4D active subspace `span{|u_A⟩, |c_A⟩, |u_Q⟩, |c_Q⟩}`
    plus the nonnegative complement `(g - g') ‖u_{A,⊥}‖² + (f - f') ‖u_{Q,⊥}‖²`! -/
theorem singleSlotPotReal_orth_split [DecidableEq Y]
    (A : Finset Y) (b f g : ℝ) (u_act u_perp : Y → ℝ)
    (hsumA : ∑ y ∈ A, u_perp y = 0)
    (hsumQ : ∑ y ∈ Aᶜ, u_perp y = 0)
    (horthA : ∑ y ∈ A, u_act y * u_perp y = 0)
    (horthQ : ∑ y ∈ Aᶜ, u_act y * u_perp y = 0) :
    let d : Y → ℝ := fun y => if y ∈ A then g else f
    singleSlotPotReal d b (fun y => u_act y + u_perp y) =
      singleSlotPotReal d b u_act + g * (∑ y ∈ A, u_perp y ^ 2) + f * (∑ y ∈ Aᶜ, u_perp y ^ 2) := by
  dsimp only
  unfold singleSlotPotReal
  dsimp only
  set M : ℝ := (Fintype.card Y : ℝ)
  have hsum_perp : ∑ y : Y, u_perp y = 0 := by
    rw [← Finset.sum_add_sum_compl A u_perp, hsumA, hsumQ, add_zero]
  have hmean_eq : (1 / M) * ∑ y : Y, (u_act y + u_perp y) = (1 / M) * ∑ y : Y, u_act y := by
    rw [Finset.sum_add_distrib, hsum_perp, add_zero]
  set μ : ℝ := (1 / M) * ∑ y : Y, u_act y
  rw [hmean_eq]
  have hsplit_sum :
      ∑ y : Y, (if y ∈ A then g else f) * (u_act y + u_perp y - μ) ^ 2 =
      (∑ y ∈ A, g * (u_act y + u_perp y - μ) ^ 2) + (∑ y ∈ Aᶜ, f * (u_act y + u_perp y - μ) ^ 2) := by
    rw [← Finset.sum_add_sum_compl A]
    congr 1
    · apply Finset.sum_congr rfl; intro y hy; simp [hy]
    · apply Finset.sum_congr rfl; intro y hy
      have hna : y ∉ A := Finset.mem_compl.mp hy
      simp [hna]
  have hsplit_act :
      ∑ y : Y, (if y ∈ A then g else f) * (u_act y - μ) ^ 2 =
      (∑ y ∈ A, g * (u_act y - μ) ^ 2) + (∑ y ∈ Aᶜ, f * (u_act y - μ) ^ 2) := by
    rw [← Finset.sum_add_sum_compl A]
    congr 1
    · apply Finset.sum_congr rfl; intro y hy; simp [hy]
    · apply Finset.sum_congr rfl; intro y hy
      have hna : y ∉ A := Finset.mem_compl.mp hy
      simp [hna]
  have hA_exp :
      ∑ y ∈ A, g * (u_act y + u_perp y - μ) ^ 2 =
      (∑ y ∈ A, g * (u_act y - μ) ^ 2) + g * (∑ y ∈ A, u_perp y ^ 2) := by
    have hpt : ∀ y ∈ A, g * (u_act y + u_perp y - μ) ^ 2 =
        g * (u_act y - μ) ^ 2 + (2 * g) * (u_act y * u_perp y) - (2 * g * μ) * u_perp y + g * u_perp y ^ 2 := by
      intro y _; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ y ∈ A, (2 * g) * (u_act y * u_perp y) = 0 := by rw [← Finset.mul_sum, horthA, mul_zero]
    have h2 : ∑ y ∈ A, (2 * g * μ) * u_perp y = 0 := by rw [← Finset.mul_sum, hsumA, mul_zero]
    have h3 : ∑ y ∈ A, g * u_perp y ^ 2 = g * ∑ y ∈ A, u_perp y ^ 2 := (Finset.mul_sum A _ g).symm
    rw [h1, h2, h3]; ring
  have hQ_exp :
      ∑ y ∈ Aᶜ, f * (u_act y + u_perp y - μ) ^ 2 =
      (∑ y ∈ Aᶜ, f * (u_act y - μ) ^ 2) + f * (∑ y ∈ Aᶜ, u_perp y ^ 2) := by
    have hpt : ∀ y ∈ Aᶜ, f * (u_act y + u_perp y - μ) ^ 2 =
        f * (u_act y - μ) ^ 2 + (2 * f) * (u_act y * u_perp y) - (2 * f * μ) * u_perp y + f * u_perp y ^ 2 := by
      intro y _; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ y ∈ Aᶜ, (2 * f) * (u_act y * u_perp y) = 0 := by rw [← Finset.mul_sum, horthQ, mul_zero]
    have h2 : ∑ y ∈ Aᶜ, (2 * f * μ) * u_perp y = 0 := by rw [← Finset.mul_sum, hsumQ, mul_zero]
    have h3 : ∑ y ∈ Aᶜ, f * u_perp y ^ 2 = f * ∑ y ∈ Aᶜ, u_perp y ^ 2 := (Finset.mul_sum Aᶜ _ f).symm
    rw [h1, h2, h3]; ring
  rw [hsplit_sum, hsplit_act, hA_exp, hQ_exp]
  ring

/-- **Orthogonal-Complement Splitting Identity (`M`-Dim Physical Potential):**
    For ANY finite alphabet `Y`, ANY subset `A : Finset Y`, ANY `±1`-character `χ_c`, and ANY
    orthogonal split `u = u_act + u_perp` (with `u_perp` zero-sum and orthogonal to `u_act` and
    `χ_c • u_act` on both `A` and `Aᶜ`), the `M`-dimensional one-query difference splits identically
    into the `u_act` difference plus `(g - g') ‖u_{A,⊥}‖² + (f - f') ‖u_{Q,⊥}‖²`.
    (Note: constructing the explicit projection onto `span{1_A, χ_c|_A, 1_{Aᶜ}, χ_c|_{Aᶜ}}` and
    identifying its quadratic form with the certified 4×4 block remains the next step.) -/
theorem singleSlotPotReal_one_query_4D_reduction [DecidableEq Y]
    (A : Finset Y) (χ_c : Y → ℝ) (hχ : ∀ y, χ_c y ^ 2 = 1)
    (b f g b' f' g' : ℝ) (u_act u_perp : Y → ℝ)
    (hsumA : ∑ y ∈ A, u_perp y = 0) (hsumQ : ∑ y ∈ Aᶜ, u_perp y = 0)
    (hsumA_c : ∑ y ∈ A, χ_c y * u_perp y = 0) (hsumQ_c : ∑ y ∈ Aᶜ, χ_c y * u_perp y = 0)
    (horthA : ∑ y ∈ A, u_act y * u_perp y = 0) (horthQ : ∑ y ∈ Aᶜ, u_act y * u_perp y = 0) :
    let d : Y → ℝ := fun y => if y ∈ A then g else f
    let d' : Y → ℝ := fun y => if y ∈ A then g' else f'
    singleSlotPotReal d b (fun y => u_act y + u_perp y) -
      singleSlotPotReal d' b' (fun y => χ_c y * (u_act y + u_perp y)) =
    (singleSlotPotReal d b u_act - singleSlotPotReal d' b' (fun y => χ_c y * u_act y)) +
      (g - g') * (∑ y ∈ A, u_perp y ^ 2) + (f - f') * (∑ y ∈ Aᶜ, u_perp y ^ 2) := by
  dsimp only
  have hbefore := singleSlotPotReal_orth_split A b f g u_act u_perp hsumA hsumQ horthA horthQ
  have horthA' : ∑ y ∈ A, (χ_c y * u_act y) * (χ_c y * u_perp y) = 0 := by
    have hpt : ∀ y ∈ A, (χ_c y * u_act y) * (χ_c y * u_perp y) = u_act y * u_perp y := by
      intro y _; calc (χ_c y * u_act y) * (χ_c y * u_perp y)
          = (χ_c y ^ 2) * (u_act y * u_perp y) := by ring
        _ = 1 * (u_act y * u_perp y) := by rw [hχ y]
        _ = u_act y * u_perp y := one_mul _
    rw [Finset.sum_congr rfl hpt, horthA]
  have horthQ' : ∑ y ∈ Aᶜ, (χ_c y * u_act y) * (χ_c y * u_perp y) = 0 := by
    have hpt : ∀ y ∈ Aᶜ, (χ_c y * u_act y) * (χ_c y * u_perp y) = u_act y * u_perp y := by
      intro y _; calc (χ_c y * u_act y) * (χ_c y * u_perp y)
          = (χ_c y ^ 2) * (u_act y * u_perp y) := by ring
        _ = 1 * (u_act y * u_perp y) := by rw [hχ y]
        _ = u_act y * u_perp y := one_mul _
    rw [Finset.sum_congr rfl hpt, horthQ]
  have hafter := singleSlotPotReal_orth_split A b' f' g'
    (fun y => χ_c y * u_act y) (fun y => χ_c y * u_perp y) hsumA_c hsumQ_c horthA' horthQ'
  have hfun_eq : (fun y => χ_c y * (u_act y + u_perp y)) =
      (fun y => χ_c y * u_act y + χ_c y * u_perp y) := by funext y; ring
  have hsqA : ∑ y ∈ A, (χ_c y * u_perp y) ^ 2 = ∑ y ∈ A, u_perp y ^ 2 := by
    apply Finset.sum_congr rfl; intro y _
    rw [mul_pow, hχ y, one_mul]
  have hsqQ : ∑ y ∈ Aᶜ, (χ_c y * u_perp y) ^ 2 = ∑ y ∈ Aᶜ, u_perp y ^ 2 := by
    apply Finset.sum_congr rfl; intro y _
    rw [mul_pow, hχ y, one_mul]
  rw [hfun_eq]
  dsimp only at hbefore hafter
  rw [hbefore, hafter, hsqA, hsqQ]
  ring

end SingleSlotPotential

/-! ### Part 3: Query-Index-Independent Global Compressed Potential (`h_decomp` Discharged!) -/

section GlobalCompPot

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Reconstruct a full compressed database `D : X → Option Y` from slot `x`'s value `i : Option Y`
    and context `d : CompCtx X Y x`. -/
def patchOpt (x : X) (i : Option Y) (d : CompCtx X Y x) : X → Option Y :=
  fun k => if hk : k = x then i else d ⟨k, hk⟩

/-- Equivalence splitting a full compressed database `D : X → Option Y` at slot `x`. -/
def splitOptEquiv (x : X) : (Option Y × CompCtx X Y x) ≃ (X → Option Y) where
  toFun p := patchOpt x p.1 p.2
  invFun D := (D x, fun k => D k.1)
  left_inv p := by
    rcases p with ⟨i, d⟩
    exact Prod.ext (by simp [patchOpt]) (funext fun k => by simp [patchOpt, k.2])
  right_inv D := by
    funext k
    by_cases hk : k = x
    · subst hk; simp [patchOpt]
    · simp [patchOpt, hk]

/-- Query-index-independent full-`N`-slot Zhandry compressed-database amplitude:
    `(StdDecomp^{⊗ N} φ)(D) = ∑_{H : X → Y} (∏_{k : X} V_{D k, H k}) · φ(H)`! -/
noncomputable def allSlotsComp (φ : (X → Y) → ℂ) (D : X → Option Y) : ℂ :=
  ∑ H : X → Y, (∏ k : X, stdDecompIsom Y (D k) (H k) : ℂ) * φ H

/-- Query-index-independent global compressed-oracle potential for ANY database weight function
    `W : (X → Option Y) → ℝ` (e.g. `V_1(t, |D|)` if `D` has a collision, else `V_0(t, |D|)`):
      `globalCompPot W φ = ∑_{D : X → Option Y} W(D) · ‖(StdDecomp^{⊗ N} φ)(D)‖²`! -/
noncomputable def globalCompPot (W : (X → Option Y) → ℝ) (φ : (X → Y) → ℂ) : ℝ :=
  ∑ D : X → Option Y, W D * ‖allSlotsComp φ D‖ ^ 2

lemma stdDecompIsom_none (y : Y) :
    stdDecompIsom Y none y = 1 / Real.sqrt (Fintype.card Y) := by
  simp [stdDecompIsom, stdDecompSlot, uVec, botVec]

lemma stdDecompIsom_some [Nonempty Y] (y' y : Y) :
    stdDecompIsom Y (some y') y = (if y' = y then 1 else 0) - 1 / (Fintype.card Y : ℝ) := by
  have hpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : Real.sqrt (Fintype.card Y) * Real.sqrt (Fintype.card Y) = Fintype.card Y :=
    Real.mul_self_sqrt (le_of_lt hpos)
  simp only [stdDecompIsom, stdDecompSlot, of_apply, sub_apply, one_apply, uVec, botVec, sub_zero,
    Option.some.injEq]
  congr 1
  rw [one_div_mul_one_div, hsq]

lemma allSlotsComp_factor_slot (x : X) (i : Option Y) (d : CompCtx X Y x) (φ : (X → Y) → ℂ) :
    allSlotsComp φ (patchOpt x i d) =
      ∑ y : Y, (stdDecompIsom Y i y : ℂ) * decompSlice x d φ y := by
  unfold allSlotsComp decompSlice ctxWeight
  have hbij :
      ∑ H : X → Y, (∏ k : X, stdDecompIsom Y (patchOpt x i d k) (H k) : ℂ) * φ H =
      ∑ p : Y × (OtherSlots X x → Y),
        (∏ k : X, stdDecompIsom Y (patchOpt x i d k) (splitTableEquiv x p k) : ℂ) *
          φ (splitTableEquiv x p) :=
    (Fintype.sum_equiv (splitTableEquiv x) _ _ (fun _ => rfl)).symm
  rw [hbij, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro g _
  have hprod :
      ∏ k : X, stdDecompIsom Y (patchOpt x i d k) (patchTable x y g k) =
      stdDecompIsom Y i y * ∏ k : OtherSlots X x, stdDecompIsom Y (d k) (g k) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
    congr 1
    · simp [patchOpt, patchTable]
    · refine Finset.prod_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ _ a₂ _ h; exact congrArg Subtype.val h
      · intro ⟨k, hk⟩ _; exact ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, rfl⟩
      · intro k hk
        have hne : k ≠ x := (Finset.mem_erase.mp hk).1
        simp [patchOpt, patchTable, hne]
  rw [← Complex.ofReal_prod]
  change ((∏ k : X, stdDecompIsom Y (patchOpt x i d k) (patchTable x y g k) : ℝ) : ℂ) *
      φ (patchTable x y g) = _
  rw [hprod, Complex.ofReal_mul]
  ring

/-- **Query-Index-Independent Global-to-Local Decomposition Theorem (Closes Codex-B & Claude-B's #1 Next Step!):**
    For EVERY database weight function `W : (X → Option Y) → ℝ`, EVERY queried slot `x : X`, and
    EVERY complex state `φ : (X → Y) → ℂ`, the query-index-independent global compressed potential
    `globalCompPot W φ` equals the exact sum over contexts `d : CompCtx X Y x` of `singleSlotPot`
    applied to `decompSlice x d φ` with exact collision/weight-dependent local potentials!
    Discharges BOTH `h_decomp_curr` AND `h_decomp_next` simultaneously for every slot `x`! -/
theorem globalCompPot_eq_sum_singleSlotPot [Nonempty Y]
    (W : (X → Option Y) → ℝ) (x : X) (φ : (X → Y) → ℂ) :
    globalCompPot W φ =
      ∑ d : CompCtx X Y x,
        singleSlotPot (fun y => W (patchOpt x (some y) d)) (W (patchOpt x none d))
          (decompSlice x d φ) := by
  unfold globalCompPot
  have hpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hM_ne : (Fintype.card Y : ℝ) ≠ 0 := ne_of_gt hpos
  have hsq : Real.sqrt (Fintype.card Y) ^ 2 = Fintype.card Y := Real.sq_sqrt (le_of_lt hpos)
  have hbij :
      ∑ D : X → Option Y, W D * ‖allSlotsComp φ D‖ ^ 2 =
      ∑ p : Option Y × CompCtx X Y x, W (splitOptEquiv x p) * ‖allSlotsComp φ (splitOptEquiv x p)‖ ^ 2 :=
    (Fintype.sum_equiv (splitOptEquiv x) _ _ (fun _ => rfl)).symm
  rw [hbij, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d _
  rw [Fintype.sum_option]
  unfold singleSlotPot
  dsimp only
  set v : Y → ℂ := decompSlice x d φ
  set M : ℝ := (Fintype.card Y : ℝ)
  set S : ℂ := ∑ y : Y, v y
  set mean : ℂ := (1 / M : ℝ) • S
  have hnone : ‖allSlotsComp φ (patchOpt x none d)‖ ^ 2 = M * ‖mean‖ ^ 2 := by
    rw [allSlotsComp_factor_slot]
    have hsum_eq : ∑ y : Y, (stdDecompIsom Y none y : ℂ) * v y =
        ((1 / Real.sqrt M : ℝ) : ℂ) * S := by
      simp_rw [stdDecompIsom_none]
      rw [← Finset.mul_sum]
    rw [hsum_eq, norm_mul, Complex.norm_real, mul_pow, Real.norm_of_nonneg (by positivity)]
    have hmean_norm : ‖mean‖ ^ 2 = (1 / M) ^ 2 * ‖S‖ ^ 2 := by
      simp only [mean, norm_smul, mul_pow, Real.norm_of_nonneg (div_nonneg zero_le_one (le_of_lt hpos))]
    rw [hmean_norm, one_div, inv_pow, hsq]
    field_simp [hM_ne]
    ring
  have hsome : ∀ y' : Y, ‖allSlotsComp φ (patchOpt x (some y') d)‖ ^ 2 = ‖v y' - mean‖ ^ 2 := by
    intro y'
    rw [allSlotsComp_factor_slot]
    congr 2
    have hpt : ∀ y : Y, (stdDecompIsom Y (some y') y : ℂ) * v y =
        (if y' = y then v y else 0) - ((1 / M : ℝ) : ℂ) * v y := by
      intro y
      rw [stdDecompIsom_some, Complex.ofReal_sub, sub_mul]
      split_ifs <;> simp [M]
    change ∑ y : Y, (stdDecompIsom Y (some y') y : ℂ) * v y = v y' - mean
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hite : ∑ y : Y, (if y' = y then v y else 0) = v y' := by simp
    rw [hite, show mean = ((1 / M : ℝ) : ℂ) * S by simp only [mean, Complex.real_smul]]
  change W (patchOpt x none d) * ‖allSlotsComp φ (patchOpt x none d)‖ ^ 2 +
      ∑ y' : Y, W (patchOpt x (some y') d) * ‖allSlotsComp φ (patchOpt x (some y') d)‖ ^ 2 = _
  rw [hnone]
  simp_rw [hsome]
  ring

/-- **ZERO-HYPOTHESIS-GAP ONE-QUERY FIXED-TIME THEOREM FOR GLOBAL COMPRESSED POTENTIALS:**
    Combines `globalCompPot_eq_sum_singleSlotPot`, `concrete_multi_slot_one_query_fixed_time`, and
    `singleSlotPot_fixed_complex_of_real` — ZERO abstract `Ctx`, ZERO abstract `slice`, ZERO
    `h_decomp` hypotheses! Any single-slot REAL inequality implies the GLOBAL coherent multi-slot
    COMPLEX one-query inequality for arbitrary finite ancilla `A`, domain `X`, and alphabet `Y`! -/
theorem globalCompPot_one_query_fixed_time {A : Type*} [Fintype A] [Nonempty Y]
    (χ : Y → Y → ℝ)
    (W_curr W_next : (X → Option Y) → ℝ)
    (h_local_real : ∀ x : X, ∀ c : Y, ∀ d : CompCtx X Y x, ∀ u : Y → ℝ,
      singleSlotPotReal (fun y => W_next (patchOpt x (some y) d)) (W_next (patchOpt x none d))
        (fun y => χ c y * u y) ≤
      singleSlotPotReal (fun y => W_curr (patchOpt x (some y) d)) (W_curr (patchOpt x none d)) u) :
    ∀ ψ : GlobalState A X Y,
      globalExp (globalCompPot W_next) (xorQuery χ ψ) ≤ globalExp (globalCompPot W_curr) ψ :=
  concrete_multi_slot_one_query_fixed_time χ
    (globalCompPot W_curr) (globalCompPot W_next)
    (fun x d v => singleSlotPot (fun y => W_curr (patchOpt x (some y) d)) (W_curr (patchOpt x none d)) v)
    (fun x d v => singleSlotPot (fun y => W_next (patchOpt x (some y) d)) (W_next (patchOpt x none d)) v)
    (fun x φ => globalCompPot_eq_sum_singleSlotPot W_curr x φ)
    (fun x φ => globalCompPot_eq_sum_singleSlotPot W_next x φ)
    (fun x c d v => singleSlotPot_fixed_complex_of_real χ c _ _ _ _ (h_local_real x c d) v)

/-- **ZERO-HYPOTHESIS-GAP ONE-QUERY ADAPTIVE LAS VEGAS THEOREM FOR GLOBAL COMPRESSED POTENTIALS:**
    Combines `globalCompPot_eq_sum_singleSlotPot`, `concrete_multi_slot_one_query_las_vegas`, and
    `singleSlotPot_lv_complex_of_real` — ZERO abstract `Ctx`, ZERO abstract `slice`, ZERO `h_decomp`! -/
theorem globalCompPot_one_query_las_vegas {A : Type*} [Fintype A] [Nonempty Y]
    (χ : Y → Y → ℝ)
    (W_curr W_next : (X → Option Y) → ℝ)
    (h_local_real : ∀ x : X, ∀ c : Y, ∀ d : CompCtx X Y x, ∀ u : Y → ℝ,
      singleSlotPotReal (fun y => W_curr (patchOpt x (some y) d)) (W_curr (patchOpt x none d)) u ≤
      (∑ y : Y, u y ^ 2) +
      singleSlotPotReal (fun y => W_next (patchOpt x (some y) d)) (W_next (patchOpt x none d))
        (fun y => χ c y * u y)) :
    ∀ ψ : GlobalState A X Y,
      globalExp (globalCompPot W_curr) ψ ≤
        (∑ s : A × X × Y × (X → Y), ‖ψ s‖ ^ 2) + globalExp (globalCompPot W_next) (xorQuery χ ψ) :=
  concrete_multi_slot_one_query_las_vegas χ
    (globalCompPot W_curr) (globalCompPot W_next)
    (fun x d v => singleSlotPot (fun y => W_curr (patchOpt x (some y) d)) (W_curr (patchOpt x none d)) v)
    (fun x d v => singleSlotPot (fun y => W_next (patchOpt x (some y) d)) (W_next (patchOpt x none d)) v)
    (fun x φ => globalCompPot_eq_sum_singleSlotPot W_curr x φ)
    (fun x φ => globalCompPot_eq_sum_singleSlotPot W_next x φ)
    (fun x c d v => singleSlotPot_lv_complex_of_real χ c _ _ _ _ (h_local_real x c d) v)

end GlobalCompPot

end QROMExactConstants.ConcreteMultiSlotQROM
