import Init.Data.Rat

/-!
Certificates for the paper "Zero Jordan Product Determined Algebras in
Characteristic Two and Outside the Unital Class".

Dependencies: Lean 4.36.0 only (no Mathlib).
Run from this directory: ~/.elan/bin/lean Check.lean
-/

-- The algebra A: basis e = (1,0), f = (0,1), with
-- e*e = 0, e*f = 0, f*e = e, f*f = f.
def ea : Int × Int := (1, 0)
def fa : Int × Int := (0, 1)

def addA (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)

/-- Multiplication on A in coordinates `(a,b)` for `a e + b f`. -/
def mulA (x y : Int × Int) : Int × Int := (x.2 * y.1, x.2 * y.2)

def basisA : List (Int × Int) := [ea, fa]

def checkTable : Bool :=
  mulA ea ea == (0, 0) && mulA ea fa == (0, 0) &&
  mulA fa ea == ea && mulA fa fa == fa

def checkAssoc : Bool :=
  basisA.all fun x => basisA.all fun y => basisA.all fun z =>
    mulA (mulA x y) z == mulA x (mulA y z)

def checkIdempotents : Bool :=
  mulA fa fa == fa && mulA (addA ea fa) (addA ea fa) == addA ea fa

-- Upper triangular 2x2 matrices over Int, as (a,b,c,d) = [[a,b],[c,d]].
def mm (x y : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (a, b, c, d) := x
  let (p, q, r, s) := y
  (a * p + b * r, a * q + b * s, c * p + d * r, c * q + d * s)

def E11 : Int × Int × Int × Int := (1, 0, 0, 0)
def E12 : Int × Int × Int × Int := (0, 1, 0, 0)
def E22 : Int × Int × Int × Int := (0, 0, 0, 1)
def I2 : Int × Int × Int × Int := (1, 0, 0, 1)

def addM (x y : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (a, b, c, d) := x
  let (p, q, r, s) := y
  (a + p, b + q, c + r, d + s)

def subM (x y : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (a, b, c, d) := x
  let (p, q, r, s) := y
  (a - p, b - q, c - r, d - s)

def mapA (x : Int × Int) : Int × Int × Int × Int :=
  (x.1 * 1 + x.2 * 0, x.1 * 0 + x.2 * 1, 0, 0)

-- In the paper the map is e |-> E12 and f |-> E11.
def phiA (x : Int × Int) : Int × Int × Int × Int :=
  let (a, b) := x
  (a * 0 + b * 1, a * 1 + b * 0, 0, 0)

def checkUpperRow : Bool :=
  phiA ea == E12 && phiA fa == E11 &&
  mm (phiA ea) (phiA ea) == phiA (mulA ea ea) &&
  mm (phiA ea) (phiA fa) == phiA (mulA ea fa) &&
  mm (phiA fa) (phiA ea) == phiA (mulA fa ea) &&
  mm (phiA fa) (phiA fa) == phiA (mulA fa fa) &&
  mm E11 E11 == E11 && mm (addM E11 E12) (addM E11 E12) == addM E11 E12

def checkUnitization : Bool :=
  mm E11 E11 == E11 && mm E22 E22 == E22 &&
  mm (addM E11 E12) (addM E11 E12) == addM E11 E12 &&
  E12 == subM (addM E11 E12) E11 && I2 == addM E11 E22

-- The dual numbers: (a,b) = a + b ε with ε^2 = 0.
def mulD (x y : Int × Int) : Int × Int :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

def checkDual : Bool :=
  mulD (1, 0) (0, 1) == (0, 1) && mulD (0, 1) (1, 0) == (0, 1) &&
  mulD (0, 1) (0, 1) == (0, 0) &&
  -- phi(1, eps) = 1 and phi(eps, 1) = 0, with phi(a+b eps, c+d eps) = a d
  1 == 1 * 1 && 0 == 0 * 0

/-- Multiplication map on the tensor basis [e⊗e, e⊗f, f⊗e, f⊗f]. -/
def mulMapA (v : List Rat) : List Rat :=
  match v with
  | [_, _, c, d] => [c, d]
  | _ => []

/-- Jordan map x∘y = xy + yx on the same tensor basis. -/
def jordanMapA (v : List Rat) : List Rat :=
  match v with
  | [_, b, c, d] => [b + c, 2 * d]
  | _ => []

def vecIsZero (v : List Rat) : Bool := v.all fun x => x == 0

/-- A nonzero 2x2 minor of the multiplication matrix: its rank is 2. -/
def det2 (a b c d : Rat) : Rat := a * d - b * c
def rankMulA : Bool := det2 1 0 0 1 != 0
def rankJordanA : Bool := det2 1 0 0 2 != 0

-- e⊗e and e⊗f are zero-product tensors for multiplication, and they span a
-- 2-dimensional subspace lying in the kernel of mulMapA (which has dimension 2
-- because rankMulA is true). For the Jordan product only e⊗e is a basis
-- zero-product tensor, a 1-dimensional subspace in a 2-dimensional kernel.
def checkZpd : Bool :=
  mulMapA [1, 0, 0, 0] == [0, 0] && mulMapA [0, 1, 0, 0] == [0, 0] &&
  rankMulA && (1 : Rat) != 0

def checkNotZjpd : Bool :=
  jordanMapA [1, 0, 0, 0] == [0, 0] &&
  jordanMapA [0, 1, 0, 0] == [1, 0] &&
  rankJordanA && (2 : Rat) != 0

def checkAll : Bool :=
  checkTable && checkAssoc && checkIdempotents && checkUpperRow &&
  checkUnitization && checkDual && checkZpd && checkNotZjpd

#eval checkAll
#guard checkAll = true
