/-
P1KernelChecker.lean
Pure core Lean 4 (zero Mathlib imports, zero `native_decide`) linear-pass row-zip checkers and
exact structural soundness theorems bridging row-level pure-kernel `decide` certificates directly
to flat-array `nodeIdx 80` indexing on `rows.flatten.toArray`.
-/
namespace QROMExactConstants.P1KernelChecker

/-- Exact integer check for a single Fixed-Time diagonal simplex (`d = 0`, `xmax_u = 1`):
    verifies both the 3x3 Sylvester margin (`δ = 1/10000`, `h = 361/16000`) and global slope bounds. -/
def checkFixedDiag (f00 f01 f10 g00 g01 g10 : Int) : Bool :=
  let dfw := f00 - f01
  let dfz := f01 - f10
  let dgw := g00 - g01
  let dgz := g01 - g10
  let P0 := 160000000 * dfw - 3610000000
  let P1 := 160000000 * dfz - 3610000000
  let gw := 160000000 * dgw - 3610000000
  let gz := 160000000 * dgz - 3610000000
  let P2 := 160000000 * (dgw + dgz) - 3610000000
  let d0 := 77 * (g00 - f00) + 200 * (g01 - f01)
  let d2 := 77 * (g10 - f10) + 200 * (g01 - f01)
  let Dmax := if d0 ≤ d2 then d2 else d0
  (0 < P0) && (0 < P1) && (0 ≤ gw) && (0 ≤ gz) && (0 < P2) &&
  (361 * 361 * 361 * 100000000 * (Dmax * Dmax) * (P0 + P1) < 2560000000 * P0 * P1 * P2) &&
  (0 ≤ dfw) && (dfw ≤ 3100000) && (0 ≤ dfz) && (dfz ≤ 3100000) &&
  (0 ≤ dgw) && (dgw ≤ 22000000) && (0 ≤ dgz) && (dgz ≤ 22000000)

/-- Exact integer check for a single Fixed-Time off-diagonal `s1` simplex (`xmax_u = d + 1`). -/
def checkFixedS1 (xmax_u f00 f01 f10 g00 g01 g10 : Int) : Bool :=
  let dfw := f00 - f01
  let dfz := f00 - f10
  let dgw := g00 - g01
  let dgz := g00 - g10
  let P0 := 160000000 * dfw - 3610000000
  let P1 := 160000000 * dfz - 3610000000
  let gw := 160000000 * dgw - 3610000000
  let gz := 160000000 * dgz - 3610000000
  let P2 := 160000000 * (dgw + dgz) - 3610000000
  let m12 := if g01 - f01 ≤ g10 - f10 then g10 - f10 else g01 - f01
  let m012 := if g00 - f00 ≤ m12 then m12 else g00 - f00
  let Dmax := 200 * m012
  (0 < P0) && (0 < P1) && (0 ≤ gw) && (0 ≤ gz) && (0 < P2) &&
  (xmax_u * (361 * 361 * 361) * 100000000 * (Dmax * Dmax) * (P0 + P1) < 2560000000 * P0 * P1 * P2) &&
  (0 ≤ dfw) && (dfw ≤ 3100000) && (0 ≤ dfz) && (dfz ≤ 3100000) &&
  (0 ≤ dgw) && (dgw ≤ 22000000) && (0 ≤ dgz) && (dgz ≤ 22000000)

/-- Exact integer check for a single Fixed-Time off-diagonal `s2` simplex (`xmax_u = d + 1`). -/
def checkFixedS2 (xmax_u f01 f10 f11 g01 g10 g11 : Int) : Bool :=
  let dfw := f10 - f11
  let dfz := f01 - f11
  let dgw := g10 - g11
  let dgz := g01 - g11
  let P0 := 160000000 * dfw - 3610000000
  let P1 := 160000000 * dfz - 3610000000
  let gw := 160000000 * dgw - 3610000000
  let gz := 160000000 * dgz - 3610000000
  let P2 := 160000000 * (dgw + dgz) - 3610000000
  let m12 := if g10 - f10 ≤ g11 - f11 then g11 - f11 else g10 - f10
  let m012 := if g01 - f01 ≤ m12 then m12 else g01 - f01
  let Dmax := 200 * m012
  (0 < P0) && (0 < P1) && (0 ≤ gw) && (0 ≤ gz) && (0 < P2) &&
  (xmax_u * (361 * 361 * 361) * 100000000 * (Dmax * Dmax) * (P0 + P1) < 2560000000 * P0 * P1 * P2) &&
  (0 ≤ dfw) && (dfw ≤ 3100000) && (0 ≤ dfz) && (dfz ≤ 3100000) &&
  (0 ≤ dgw) && (dgw ≤ 22000000) && (0 ≤ dgz) && (dgz ≤ 22000000)

def checkFixedRowLoop (d : Nat) (f0 f1 g0 g1 : List Int) : Bool :=
  match f1 with
  | [] => false
  | [f10] =>
    match f0, g0, g1 with
    | [f00, f01], [g00, g01], [g10] =>
        checkFixedS1 (Int.ofNat (d + 1)) f00 f01 f10 g00 g01 g10
    | _, _, _ => false
  | f10 :: f11 :: f1t =>
    match f0, g0, g1 with
    | f00 :: f01 :: f0t, g00 :: g01 :: g0t, g10 :: g11 :: g1t =>
        checkFixedS1 (Int.ofNat (d + 1)) f00 f01 f10 g00 g01 g10 &&
        checkFixedS2 (Int.ofNat (d + 1)) f01 f10 f11 g01 g10 g11 &&
        checkFixedRowLoop (d + 1) (f01 :: f0t) (f11 :: f1t) (g01 :: g0t) (g11 :: g1t)
    | _, _, _ => false

def checkFixedRow (f0 f1 g0 g1 : List Int) : Bool :=
  match f0, f1, g0, g1 with
  | f00 :: f01 :: f0t, f10 :: f1t, g00 :: g01 :: g0t, g10 :: g1t =>
      checkFixedDiag f00 f01 f10 g00 g01 g10 &&
      checkFixedRowLoop 1 (f01 :: f0t) (f10 :: f1t) (g01 :: g0t) (g10 :: g1t)
  | _, _, _, _ => false

def checkFixedNodes : List Int → List Int → Bool
  | [], [] => true
  | f :: ft, g :: gt =>
      (0 ≤ f) && (f ≤ 9994154) && (10000000 ≤ g) && (g ≤ 50000000) &&
      checkFixedNodes ft gt
  | _, _ => false

/-- Exact integer check for a single Adaptive Las Vegas diagonal simplex (`d = 0`, `xmax_u = 1`):
    verifies both the 3x3 Sylvester margin (`δ = 1/10000`, `h = 1/25`) and global slope bounds. -/
def checkLVDiag (f00 f01 f10 g00 g01 g10 : Int) : Bool :=
  let dfw := f01 - f00
  let dfz := f10 - f01
  let dgw := g01 - g00
  let dgz := g10 - g01
  let P0 := 100000000000 + 500000 * dfw - 20000000
  let P1 := 100000000000 + 500000 * dfz - 20000000
  let gw := 100000000000 + 500000 * dgw - 20000000
  let gz := 100000000000 + 500000 * dgz - 20000000
  let P2 := 200000000000 + 500000 * (dgw + dgz) - 20000000
  let d0 := 77 * (f00 - g00) + 200 * (f01 - g01)
  let d2 := 77 * (f10 - g10) + 200 * (f01 - g01)
  let Dmax := if d0 ≤ d2 then d2 else d0
  (0 < P0) && (0 < P1) && (0 ≤ gw) && (0 ≤ gz) && (0 < P2) &&
  (100000000 * (Dmax * Dmax) * (P0 + P1) < 1000000 * P0 * P1 * P2) &&
  (-200000 ≤ dfw) && (dfw ≤ 200000) && (-200000 ≤ dfz) && (dfz ≤ 400000) &&
  (-200000 ≤ dgw) && (dgw ≤ 180000000) && (-200000 ≤ dgz) && (dgz ≤ 56000000)

/-- Exact integer check for a single Adaptive Las Vegas `s1` simplex (`xmax_u = d + 1`). -/
def checkLVS1 (xmax_u f00 f01 f10 g00 g01 g10 : Int) : Bool :=
  let dfw := f01 - f00
  let dfz := f10 - f00
  let dgw := g01 - g00
  let dgz := g10 - g00
  let P0 := 100000000000 + 500000 * dfw - 20000000
  let P1 := 100000000000 + 500000 * dfz - 20000000
  let gw := 100000000000 + 500000 * dgw - 20000000
  let gz := 100000000000 + 500000 * dgz - 20000000
  let P2 := 200000000000 + 500000 * (dgw + dgz) - 20000000
  let m12 := if f01 - g01 ≤ f10 - g10 then f10 - g10 else f01 - g01
  let m012 := if f00 - g00 ≤ m12 then m12 else f00 - g00
  let Dmax := 200 * m012
  (0 < P0) && (0 < P1) && (0 ≤ gw) && (0 ≤ gz) && (0 < P2) &&
  (xmax_u * 100000000 * (Dmax * Dmax) * (P0 + P1) < 1000000 * P0 * P1 * P2) &&
  (-200000 ≤ dfw) && (dfw ≤ 200000) && (-200000 ≤ dfz) && (dfz ≤ 400000) &&
  (-200000 ≤ dgw) && (dgw ≤ 180000000) && (-200000 ≤ dgz) && (dgz ≤ 56000000)

/-- Exact integer check for a single Adaptive Las Vegas `s2` simplex (`xmax_u = d + 1`). -/
def checkLVS2 (xmax_u f01 f10 f11 g01 g10 g11 : Int) : Bool :=
  let dfw := f11 - f10
  let dfz := f11 - f01
  let dgw := g11 - g10
  let dgz := g11 - g01
  let P0 := 100000000000 + 500000 * dfw - 20000000
  let P1 := 100000000000 + 500000 * dfz - 20000000
  let gw := 100000000000 + 500000 * dgw - 20000000
  let gz := 100000000000 + 500000 * dgz - 20000000
  let P2 := 200000000000 + 500000 * (dgw + dgz) - 20000000
  let m12 := if f10 - g10 ≤ f11 - g11 then f11 - g11 else f10 - g10
  let m012 := if f01 - g01 ≤ m12 then m12 else f01 - g01
  let Dmax := 200 * m012
  (0 < P0) && (0 < P1) && (0 ≤ gw) && (0 ≤ gz) && (0 < P2) &&
  (xmax_u * 100000000 * (Dmax * Dmax) * (P0 + P1) < 1000000 * P0 * P1 * P2) &&
  (-200000 ≤ dfw) && (dfw ≤ 200000) && (-200000 ≤ dfz) && (dfz ≤ 400000) &&
  (-200000 ≤ dgw) && (dgw ≤ 180000000) && (-200000 ≤ dgz) && (dgz ≤ 56000000)

def checkLVRowLoop (d : Nat) (f0 f1 g0 g1 : List Int) : Bool :=
  match f1 with
  | [] => false
  | [f10] =>
    match f0, g0, g1 with
    | [f00, f01], [g00, g01], [g10] =>
        checkLVS1 (Int.ofNat (d + 1)) f00 f01 f10 g00 g01 g10
    | _, _, _ => false
  | f10 :: f11 :: f1t =>
    match f0, g0, g1 with
    | f00 :: f01 :: f0t, g00 :: g01 :: g0t, g10 :: g11 :: g1t =>
        checkLVS1 (Int.ofNat (d + 1)) f00 f01 f10 g00 g01 g10 &&
        checkLVS2 (Int.ofNat (d + 1)) f01 f10 f11 g01 g10 g11 &&
        checkLVRowLoop (d + 1) (f01 :: f0t) (f11 :: f1t) (g01 :: g0t) (g11 :: g1t)
    | _, _, _ => false

def checkLVRow (f0 f1 g0 g1 : List Int) : Bool :=
  match f0, f1, g0, g1 with
  | f00 :: f01 :: f0t, f10 :: f1t, g00 :: g01 :: g0t, g10 :: g1t =>
      checkLVDiag f00 f01 f10 g00 g01 g10 &&
      checkLVRowLoop 1 (f01 :: f0t) (f10 :: f1t) (g01 :: g0t) (g10 :: g1t)
  | _, _, _, _ => false

def checkLVNodes (fs gs : List Int) : Bool :=
  match fs, gs with
  | [f], [g] =>
      (g ≤ 0) && (g ≤ f) && (f ≤ 0) && (-1500000 ≤ f) && (f ≤ 15056747) && (-250000000 ≤ g)
  | f :: ft, g :: gt =>
      (g ≤ 0) && (g ≤ f) && (-1500000 ≤ f) && (f ≤ 15056747) && (-250000000 ≤ g) &&
      checkLVNodes ft gt
  | _, _ => false

/-! ### Exact Core Soundness Theorems (Zero Mathlib, Pure Core Lean 4) -/

private theorem getElem!_cons_zero (x : Int) (xs : List Int) : (x :: xs)[0]! = x := by
  simp [List.getElem!_eq_getElem?_getD]

private theorem getElem!_cons_succ (x : Int) (xs : List Int) (n : Nat) : (x :: xs)[n + 1]! = xs[n]! := by
  simp [List.getElem!_eq_getElem?_getD]

theorem list_getElem!_append_left (l1 l2 : List Int) (i : Nat) (hi : i < l1.length) :
    (l1 ++ l2)[i]! = l1[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi]

theorem list_getElem!_append_right (l1 l2 : List Int) (i : Nat) (hi : l1.length ≤ i) :
    (l1 ++ l2)[i]! = l2[i - l1.length]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right hi]

theorem flatten_getElem!_aux :
    ∀ (rs : List (List Int)) (off b d : Nat),
      b < rs.length →
      (∀ k, k < rs.length → (rs[k]!).length = 161 - 2 * (off + k)) →
      d < 161 - 2 * (off + b) →
      (rs.flatten)[b * (162 - 2 * off - b) + d]! = (rs[b]!)[d]!
  | [], _, _, _, hb, _, _ => by simp at hb
  | r :: rest, off, 0, d, _, hlen, hd => by
      have hr : r.length = 161 - 2 * off := by simpa using hlen 0 (by simp)
      simp only [List.flatten_cons, Nat.zero_mul, Nat.zero_add]
      rw [list_getElem!_append_left r rest.flatten d (by omega)]
      simp [List.getElem!_eq_getElem?_getD]
  | r :: rest, off, b + 1, d, hb, hlen, hd => by
      have hr : r.length = 161 - 2 * off := by simpa using hlen 0 (by simp)
      have hrest : ∀ k, k < rest.length → (rest[k]!).length = 161 - 2 * ((off + 1) + k) := by
        intro k hk
        have h1 := hlen (k + 1) (by simp; omega)
        have h2 : off + (k + 1) = (off + 1) + k := by omega
        simpa [h2] using h1
      have hidx : (b + 1) * (162 - 2 * off - (b + 1)) + d =
          r.length + (b * (162 - 2 * (off + 1) - b) + d) := by
        have hbound : 2 * (off + (b + 1)) < 161 := by omega
        have hsub1 : 162 - 2 * off - (b + 1) = (161 - 2 * off) - b := by omega
        have hsub2 : 162 - 2 * (off + 1) - b = (160 - 2 * off) - b := by omega
        rw [hr, hsub1, hsub2]
        have h1 : (b + 1) * (161 - 2 * off - b) = b * (161 - 2 * off - b) + (161 - 2 * off - b) :=
          Nat.succ_mul b _
        have h2 : 161 - 2 * off - b = (160 - 2 * off - b) + 1 := by omega
        rw [h1, h2, Nat.mul_succ]
        omega
      simp only [List.flatten_cons]
      rw [hidx, list_getElem!_append_right r rest.flatten _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      have hih := flatten_getElem!_aux rest (off + 1) b d (by simp at hb; omega) hrest (by omega)
      simpa using hih

theorem flatten_toArray_getElem!_node (rows : List (List Int))
    (hrows : rows.length = 81)
    (hlen : ∀ k, k < 81 → (rows[k]!).length = 161 - 2 * k)
    (b d : Nat) (hb : b ≤ 80) (hd : d ≤ 160 - 2 * b) :
    rows.flatten.toArray[b * (162 - b) + d]! = (rows[b]!)[d]! := by
  have h1 := flatten_getElem!_aux rows 0 b d (by omega) (fun k hk => by simpa using hlen k (by omega)) (by omega)
  simpa using h1

theorem flatten_length_aux :
    ∀ (rs : List (List Int)) (off : Nat),
      (∀ k, k < rs.length → (rs[k]!).length = 161 - 2 * (off + k)) →
      off + rs.length ≤ 81 →
      rs.flatten.length = rs.length * (162 - 2 * off - rs.length)
  | [], _, _, _ => by simp
  | r :: rest, off, hlen, hbound => by
      have hr : r.length = 161 - 2 * off := by simpa using hlen 0 (by simp)
      have hrest : ∀ k, k < rest.length → (rest[k]!).length = 161 - 2 * ((off + 1) + k) := by
        intro k hk
        have h1 := hlen (k + 1) (by simp; omega)
        have h2 : off + (k + 1) = (off + 1) + k := by omega
        simpa [h2] using h1
      have hih := flatten_length_aux rest (off + 1) hrest (by simp at hbound; omega)
      simp only [List.flatten_cons, List.length_append, List.length_cons, hr, hih]
      have hlt : off + rest.length + 1 ≤ 81 := by simp at hbound; omega
      have hA1 : 162 - 2 * off - (rest.length + 1) = (162 - 2 * (off + 1) - rest.length) + 1 := by omega
      have hA2 : 161 - 2 * off = (162 - 2 * (off + 1) - rest.length) + rest.length + 1 := by omega
      rw [hA1, hA2]
      generalize 162 - 2 * (off + 1) - rest.length = A
      rw [Nat.succ_mul, Nat.mul_succ]
      omega

theorem flatten_toArray_size_6561 (rows : List (List Int))
    (hrows : rows.length = 81)
    (hlen : ∀ k, k < 81 → (rows[k]!).length = 161 - 2 * k) :
    rows.flatten.toArray.size = 6561 := by
  have h1 := flatten_length_aux rows 0 (fun k hk => by simpa using hlen k (by omega)) (by omega)
  rw [hrows] at h1
  simpa using h1

theorem checkFixedNodes_sound :
    ∀ (fs gs : List Int),
      checkFixedNodes fs gs = true →
      ∀ d, d < fs.length →
        0 ≤ fs[d]! ∧ fs[d]! ≤ 9994154 ∧ 10000000 ≤ gs[d]! ∧ gs[d]! ≤ 50000000
  | [], [], _, _, hd => by simp at hd
  | f :: ft, g :: gt, h, 0, _ => by
      simp only [checkFixedNodes, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [getElem!_cons_zero]
      exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
  | f :: ft, g :: gt, h, d + 1, hd => by
      simp only [checkFixedNodes, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [getElem!_cons_succ]
      exact checkFixedNodes_sound ft gt h.2 d (by simp at hd; omega)
  | [], _ :: _, h, _, _ => by simp [checkFixedNodes] at h
  | _ :: _, [], h, _, _ => by simp [checkFixedNodes] at h

theorem checkLVNodes_sound :
    ∀ (fs gs : List Int),
      checkLVNodes fs gs = true →
      ∀ d, d < fs.length →
        gs[d]! ≤ 0 ∧ gs[d]! ≤ fs[d]! ∧ -1500000 ≤ fs[d]! ∧ fs[d]! ≤ 15056747 ∧ -250000000 ≤ gs[d]! ∧
        (d + 1 = fs.length → fs[d]! ≤ 0)
  | [], _, h, _, _ => by simp [checkLVNodes] at h
  | [f], gs, h, d, hd => by
      cases gs with
      | nil => simp [checkLVNodes] at h
      | cons g gt =>
        cases gt with
        | nil =>
          have hd0 : d = 0 := by simp at hd; omega
          subst hd0
          simp only [checkLVNodes, Bool.and_eq_true, decide_eq_true_eq] at h
          simp only [getElem!_cons_zero]
          exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.2, h.1.2, h.2, fun _ => h.1.1.1.2⟩
        | cons _ _ => simp [checkLVNodes] at h
  | f :: f2 :: ft, gs, h, d, hd => by
      cases gs with
      | nil => simp [checkLVNodes] at h
      | cons g gt =>
        cases gt with
        | nil => simp [checkLVNodes] at h
        | cons g2 gt2 =>
          simp only [checkLVNodes, Bool.and_eq_true, decide_eq_true_eq] at h
          cases d with
          | zero =>
            simp only [getElem!_cons_zero, List.length_cons]
            exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, fun heq => by omega⟩
          | succ d' =>
            simp only [getElem!_cons_succ, List.length_cons]
            have hih := checkLVNodes_sound (f2 :: ft) (g2 :: gt2) h.2 d' (by simp [List.length_cons] at hd ⊢; omega)
            refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, fun heq => hih.2.2.2.2.2 (by simp [List.length_cons] at heq ⊢; omega)⟩

theorem checkFixedRowLoop_sound :
    ∀ (f1 : List Int) (d0 : Nat) (f0 g0 g1 : List Int),
      checkFixedRowLoop d0 f0 f1 g0 g1 = true →
      ∀ k, k < f1.length →
        checkFixedS1 (Int.ofNat (d0 + k + 1)) f0[k]! f0[k + 1]! f1[k]! g0[k]! g0[k + 1]! g1[k]! = true ∧
        (k + 1 < f1.length →
          checkFixedS2 (Int.ofNat (d0 + k + 1)) f0[k + 1]! f1[k]! f1[k + 1]! g0[k + 1]! g1[k]! g1[k + 1]! = true)
  | [], _, _, _, _, h, _, _ => by simp [checkFixedRowLoop] at h
  | [f10], d0, f0, g0, g1, h, k, hk => by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      match f0, g0, g1 with
      | [f00, f01], [g00, g01], [g10] =>
        simp only [checkFixedRowLoop] at h
        simp only [getElem!_cons_zero, getElem!_cons_succ, Nat.add_zero]
        exact ⟨h, fun hlt => by simp at hlt⟩
      | [], _, _ | [_], _, _ | _ :: _ :: _ :: _, _, _
      | [_, _], [], _ | [_, _], [_], _ | [_, _], _ :: _ :: _ :: _, _
      | [_, _], [_, _], [] | [_, _], [_, _], _ :: _ :: _ =>
        simp [checkFixedRowLoop] at h
  | f10 :: f11 :: f1t, d0, f0, g0, g1, h, k, hk => by
      cases f0 with
      | nil => simp [checkFixedRowLoop] at h
      | cons f00 f0r =>
        cases f0r with
        | nil => simp [checkFixedRowLoop] at h
        | cons f01 f0t =>
          cases g0 with
          | nil => simp [checkFixedRowLoop] at h
          | cons g00 g0r =>
            cases g0r with
            | nil => simp [checkFixedRowLoop] at h
            | cons g01 g0t =>
              cases g1 with
              | nil => simp [checkFixedRowLoop] at h
              | cons g10 g1r =>
                cases g1r with
                | nil => simp [checkFixedRowLoop] at h
                | cons g11 g1t =>
                  simp only [checkFixedRowLoop, Bool.and_eq_true] at h
                  cases k with
                  | zero =>
                    simp only [getElem!_cons_zero, getElem!_cons_succ, Nat.add_zero]
                    exact ⟨h.1.1, fun _ => h.1.2⟩
                  | succ k' =>
                    simp only [getElem!_cons_succ]
                    have hih := checkFixedRowLoop_sound (f11 :: f1t) (d0 + 1) (f01 :: f0t) (g01 :: g0t) (g11 :: g1t)
                      h.2 k' (by simp [List.length_cons] at hk ⊢; omega)
                    have heq : d0 + 1 + k' + 1 = d0 + (k' + 1) + 1 := by omega
                    rw [heq] at hih
                    simp only [getElem!_cons_succ] at hih
                    exact ⟨hih.1, fun hlt => hih.2 (by simp [List.length_cons] at hlt ⊢; omega)⟩

theorem checkFixedRow_sound (f0 f1 g0 g1 : List Int)
    (h : checkFixedRow f0 f1 g0 g1 = true) :
    checkFixedDiag f0[0]! f0[1]! f1[0]! g0[0]! g0[1]! g1[0]! = true ∧
    ∀ d, 1 ≤ d → d ≤ f1.length →
      checkFixedS1 (Int.ofNat (d + 1)) f0[d]! f0[d + 1]! f1[d - 1]! g0[d]! g0[d + 1]! g1[d - 1]! = true ∧
      (d < f1.length →
        checkFixedS2 (Int.ofNat (d + 1)) f0[d + 1]! f1[d - 1]! f1[d]! g0[d + 1]! g1[d - 1]! g1[d]! = true) := by
  cases f0 with
  | nil => simp [checkFixedRow] at h
  | cons f00 f0r =>
    cases f0r with
    | nil => simp [checkFixedRow] at h
    | cons f01 f0t =>
      cases f1 with
      | nil => simp [checkFixedRow] at h
      | cons f10 f1t =>
        cases g0 with
        | nil => simp [checkFixedRow] at h
        | cons g00 g0r =>
          cases g0r with
          | nil => simp [checkFixedRow] at h
          | cons g01 g0t =>
            cases g1 with
            | nil => simp [checkFixedRow] at h
            | cons g10 g1t =>
              simp only [checkFixedRow, Bool.and_eq_true] at h
              refine ⟨by simpa [getElem!_cons_zero, getElem!_cons_succ] using h.1, fun d hd1 hdl => ?_⟩
              obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
              have hloop := checkFixedRowLoop_sound (f10 :: f1t) 1 (f01 :: f0t) (g01 :: g0t) (g10 :: g1t)
                h.2 k (by simp at hdl ⊢; omega)
              have heq : 1 + k + 1 = k + 1 + 1 := by omega
              rw [heq] at hloop
              simpa [getElem!_cons_succ] using hloop

theorem checkLVRowLoop_sound :
    ∀ (f1 : List Int) (d0 : Nat) (f0 g0 g1 : List Int),
      checkLVRowLoop d0 f0 f1 g0 g1 = true →
      ∀ k, k < f1.length →
        checkLVS1 (Int.ofNat (d0 + k + 1)) f0[k]! f0[k + 1]! f1[k]! g0[k]! g0[k + 1]! g1[k]! = true ∧
        (k + 1 < f1.length →
          checkLVS2 (Int.ofNat (d0 + k + 1)) f0[k + 1]! f1[k]! f1[k + 1]! g0[k + 1]! g1[k]! g1[k + 1]! = true)
  | [], _, _, _, _, h, _, _ => by simp [checkLVRowLoop] at h
  | [f10], d0, f0, g0, g1, h, k, hk => by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      match f0, g0, g1 with
      | [f00, f01], [g00, g01], [g10] =>
        simp only [checkLVRowLoop] at h
        simp only [getElem!_cons_zero, getElem!_cons_succ, Nat.add_zero]
        exact ⟨h, fun hlt => by simp at hlt⟩
      | [], _, _ | [_], _, _ | _ :: _ :: _ :: _, _, _
      | [_, _], [], _ | [_, _], [_], _ | [_, _], _ :: _ :: _ :: _, _
      | [_, _], [_, _], [] | [_, _], [_, _], _ :: _ :: _ =>
        simp [checkLVRowLoop] at h
  | f10 :: f11 :: f1t, d0, f0, g0, g1, h, k, hk => by
      cases f0 with
      | nil => simp [checkLVRowLoop] at h
      | cons f00 f0r =>
        cases f0r with
        | nil => simp [checkLVRowLoop] at h
        | cons f01 f0t =>
          cases g0 with
          | nil => simp [checkLVRowLoop] at h
          | cons g00 g0r =>
            cases g0r with
            | nil => simp [checkLVRowLoop] at h
            | cons g01 g0t =>
              cases g1 with
              | nil => simp [checkLVRowLoop] at h
              | cons g10 g1r =>
                cases g1r with
                | nil => simp [checkLVRowLoop] at h
                | cons g11 g1t =>
                  simp only [checkLVRowLoop, Bool.and_eq_true] at h
                  cases k with
                  | zero =>
                    simp only [getElem!_cons_zero, getElem!_cons_succ, Nat.add_zero]
                    exact ⟨h.1.1, fun _ => h.1.2⟩
                  | succ k' =>
                    simp only [getElem!_cons_succ]
                    have hih := checkLVRowLoop_sound (f11 :: f1t) (d0 + 1) (f01 :: f0t) (g01 :: g0t) (g11 :: g1t)
                      h.2 k' (by simp [List.length_cons] at hk ⊢; omega)
                    have heq : d0 + 1 + k' + 1 = d0 + (k' + 1) + 1 := by omega
                    rw [heq] at hih
                    simp only [getElem!_cons_succ] at hih
                    exact ⟨hih.1, fun hlt => hih.2 (by simp [List.length_cons] at hlt ⊢; omega)⟩

theorem checkLVRow_sound (f0 f1 g0 g1 : List Int)
    (h : checkLVRow f0 f1 g0 g1 = true) :
    checkLVDiag f0[0]! f0[1]! f1[0]! g0[0]! g0[1]! g1[0]! = true ∧
    ∀ d, 1 ≤ d → d ≤ f1.length →
      checkLVS1 (Int.ofNat (d + 1)) f0[d]! f0[d + 1]! f1[d - 1]! g0[d]! g0[d + 1]! g1[d - 1]! = true ∧
      (d < f1.length →
        checkLVS2 (Int.ofNat (d + 1)) f0[d + 1]! f1[d - 1]! f1[d]! g0[d + 1]! g1[d - 1]! g1[d]! = true) := by
  cases f0 with
  | nil => simp [checkLVRow] at h
  | cons f00 f0r =>
    cases f0r with
    | nil => simp [checkLVRow] at h
    | cons f01 f0t =>
      cases f1 with
      | nil => simp [checkLVRow] at h
      | cons f10 f1t =>
        cases g0 with
        | nil => simp [checkLVRow] at h
        | cons g00 g0r =>
          cases g0r with
          | nil => simp [checkLVRow] at h
          | cons g01 g0t =>
            cases g1 with
            | nil => simp [checkLVRow] at h
            | cons g10 g1t =>
              simp only [checkLVRow, Bool.and_eq_true] at h
              refine ⟨by simpa [getElem!_cons_zero, getElem!_cons_succ] using h.1, fun d hd1 hdl => ?_⟩
              obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
              have hloop := checkLVRowLoop_sound (f10 :: f1t) 1 (f01 :: f0t) (g01 :: g0t) (g10 :: g1t)
                h.2 k (by simp at hdl ⊢; omega)
              have heq : 1 + k + 1 = k + 1 + 1 := by omega
              rw [heq] at hloop
              simpa [getElem!_cons_succ] using hloop

end QROMExactConstants.P1KernelChecker
