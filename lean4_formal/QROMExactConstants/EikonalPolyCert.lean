/-
EikonalPolyCert.lean
Pure core Lean 4 (zero Mathlib imports, zero `native_decide`, zero `Lean.ofReduceBool`)
computational ring reflection over `ℤ[a][b][s]` verifying exact coefficientwise nonnegativity
of the two Eikonal Schur polynomials `N1(a, b, s) ≥ 0` (50 terms) and `N2(a, b, s) ≥ 0`
(356 terms) in milliseconds via pure kernel `decide`.
-/
namespace QROMExactConstants.EikonalPolyCert

abbrev P1 := List Int
abbrev P2 := List P1
abbrev P3 := List P2

def p1Add : P1 → P1 → P1
  | [], q => q
  | p, [] => p
  | c :: cs, d :: ds => (c + d) :: p1Add cs ds

def p1Neg : P1 → P1
  | [] => []
  | c :: cs => (-c) :: p1Neg cs

def p1Sub (p q : P1) : P1 := p1Add p (p1Neg q)

def p1Scale (k : Int) : P1 → P1
  | [] => []
  | c :: cs => (k * c) :: p1Scale k cs

def p1Mul : P1 → P1 → P1
  | [], _ => []
  | c :: cs, q => p1Add (p1Scale c q) (0 :: p1Mul cs q)

def p1AllNonneg : P1 → Bool
  | [] => true
  | c :: cs => decide (0 ≤ c) && p1AllNonneg cs

def p2Add : P2 → P2 → P2
  | [], q => q
  | p, [] => p
  | c :: cs, d :: ds => p1Add c d :: p2Add cs ds

def p2Neg : P2 → P2
  | [] => []
  | c :: cs => p1Neg c :: p2Neg cs

def p2Sub (p q : P2) : P2 := p2Add p (p2Neg q)

def p2Scale (k : P1) : P2 → P2
  | [] => []
  | c :: cs => p1Mul k c :: p2Scale k cs

def p2Mul : P2 → P2 → P2
  | [], _ => []
  | c :: cs, q => p2Add (p2Scale c q) ([] :: p2Mul cs q)

def p2AllNonneg : P2 → Bool
  | [] => true
  | c :: cs => p1AllNonneg c && p2AllNonneg cs

def p3Add : P3 → P3 → P3
  | [], q => q
  | p, [] => p
  | c :: cs, d :: ds => p2Add c d :: p3Add cs ds

def p3Neg : P3 → P3
  | [] => []
  | c :: cs => p2Neg c :: p3Neg cs

def p3Sub (p q : P3) : P3 := p3Add p (p3Neg q)

def p3Scale (k : P2) : P3 → P3
  | [] => []
  | c :: cs => p2Mul k c :: p3Scale k cs

def p3Mul : P3 → P3 → P3
  | [], _ => []
  | c :: cs, q => p3Add (p3Scale c q) ([] :: p3Mul cs q)

def p3AllNonneg : P3 → Bool
  | [] => true
  | c :: cs => p2AllNonneg c && p3AllNonneg cs

def p3Const (c : Int) : P3 := [[[c]]]
def p3A : P3 := [[[0, 1]]]
def p3B : P3 := [[[], [1]]]
def p3S : P3 := [[], [[1]]]

def p3Pow (p : P3) : Nat → P3
  | 0 => p3Const 1
  | n + 1 => p3Mul p (p3Pow p n)

def polyT : P3 := p3Add (p3Add p3A p3B) (p3Add p3S (p3Const 1))
def poly_t : P3 := p3Add p3A p3B
def poly_r : P3 := p3A
def poly_u0 : P3 := p3Add p3S (p3Const 1) -- T - t
def poly_u1 : P3 := p3S                   -- T - t - 1

def polyDW : P3 :=
  p3Add (p3Mul (p3Const 6) (p3Mul polyT poly_r))
    (p3Add (p3Mul (p3Const 3) polyT)
      (p3Add (p3Mul (p3Const 3) (p3Pow poly_t 2))
        (p3Add (p3Mul (p3Const 3) poly_t) (p3Const 1))))

def polyDZ : P3 :=
  p3Add (p3Mul (p3Const 12) (p3Pow polyT 2))
    (p3Add (p3Mul (p3Const 6) (p3Mul polyT poly_r))
      (p3Sub
        (p3Sub
          (p3Add (p3Mul (p3Const 3) (p3Pow poly_t 2))
            (p3Add (p3Mul (p3Const 3) poly_t) (p3Const 1)))
          (p3Mul (p3Const 12) (p3Mul polyT poly_t)))
        (p3Mul (p3Const 3) polyT)))

def polyDT : P3 :=
  p3Add (p3Mul (p3Const 6) (p3Pow polyT 2))
    (p3Add (p3Mul (p3Const 6) (p3Mul polyT poly_r))
      (p3Sub
        (p3Add (p3Mul (p3Const 3) polyT)
          (p3Add (p3Mul (p3Const 3) (p3Pow poly_t 2))
            (p3Add (p3Mul (p3Const 3) poly_t) (p3Const 1))))
        (p3Mul (p3Const 6) (p3Mul polyT poly_t))))

def polyB01 : P3 :=
  p3Sub
    (p3Sub
      (p3Sub
        (p3Add (p3Mul (p3Const 4) (p3Pow polyT 3)) (p3Mul (p3Const 12) (p3Pow polyT 2)))
        (p3Mul (p3Const 6) (p3Mul polyT (p3Mul poly_u0 (p3Add poly_r (p3Const 1))))))
      (p3Mul (p3Const 3) (p3Mul (p3Pow polyT 2) poly_u0)))
    (p3Pow poly_u0 3)

def polyB11 : P3 :=
  p3Sub
    (p3Sub
      (p3Sub
        (p3Add (p3Mul (p3Const 4) (p3Pow polyT 3)) (p3Mul (p3Const 12) (p3Pow polyT 2)))
        (p3Mul (p3Const 6) (p3Mul polyT (p3Mul poly_u1 (p3Add poly_r (p3Const 1))))))
      (p3Mul (p3Const 3) (p3Mul (p3Pow polyT 2) poly_u1)))
    (p3Pow poly_u1 3)

def polyQQ : P3 :=
  p3Add (p3Sub (p3Mul (p3Const 2) (p3Mul polyT poly_r)) (p3Mul (p3Const 2) (p3Mul polyT poly_t)))
    (p3Pow poly_t 2)

def polyT3r : P3 := p3Mul (p3Const 36) (p3Mul (p3Pow polyT 3) poly_r)

def polyN1 : P3 := p3Sub (p3Mul polyB11 polyDW) polyT3r

def polyN1_minus_one : P3 := p3Sub polyN1 (p3Const 1)

def polyN2 : P3 :=
  p3Sub
    (p3Mul (p3Const 2)
      (p3Sub
        (p3Mul (p3Mul polyDT polyN1) (p3Mul polyB01 polyDZ))
        (p3Mul polyT3r (p3Add (p3Mul (p3Pow polyB01 2) polyDZ) (p3Mul polyB11 polyN1)))))
    (p3Mul (p3Const 9) (p3Mul (p3Add polyDW polyDZ) (p3Mul polyB11 (p3Mul polyB01 (p3Pow polyQQ 2)))))

theorem polyN1_minus_one_allNonneg : p3AllNonneg polyN1_minus_one = true := by decide

theorem polyN2_allNonneg : p3AllNonneg polyN2 = true := by decide

end QROMExactConstants.EikonalPolyCert
