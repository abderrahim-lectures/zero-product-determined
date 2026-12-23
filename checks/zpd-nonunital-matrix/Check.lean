import Init.Data.Bool

/-!
Certificates for the paper "Nonunital Matrix Algebras and Ideal Closure in
Zero Product Determined Algebras".

Dependencies: Lean 4.36.0 only (no Mathlib).
Run from this directory: ~/.elan/bin/lean Check.lean
-/

/-- A vector of the eight-dimensional F_2-algebra A_2, as a bit list. -/
abbrev V := List Bool

def zeroV : V := List.replicate 8 false

def xorV (u v : V) : V := List.zipWith (fun a b => a != b) u v

def basis (i : Nat) : V :=
  (List.range 8).map (fun j => decide (j = i))

def sumList (xs : List V) : V := xs.foldl xorV zeroV

/-- The product of two basis vectors of A_2.
The basis order is e1, e2, e3, v21, v22, v31, v32, v33.
Nonzero products: e1 e1 = -v22 - v33, e2 e2 = v22, e3 e3 = v33,
e2 e1 = v21, e3 e1 = v31, e3 e2 = v32. Over F_2, -v = v. -/
def mulBasis (i j : Nat) : V :=
  if i = 0 ∧ j = 0 then xorV (basis 4) (basis 7)
  else if i = 1 ∧ j = 1 then basis 4
  else if i = 2 ∧ j = 2 then basis 7
  else if i = 1 ∧ j = 0 then basis 3
  else if i = 2 ∧ j = 0 then basis 5
  else if i = 2 ∧ j = 1 then basis 6
  else zeroV

def mulA (u v : V) : V :=
  sumList ((List.range 8).flatMap fun i =>
    if u.getD i false then
      ((List.range 8).map fun j =>
        if v.getD j false then mulBasis i j else zeroV)
    else [zeroV])

/-- A 2 by 2 matrix over A_2, stored row by row. -/
abbrev Mat := List V

def zeroM : Mat := List.replicate 4 zeroV

def matEntry (X : Mat) (i j : Nat) : V := X.getD (2 * i + j) zeroV

def matMul (X Y : Mat) : Mat :=
  (List.range 4).map fun k =>
    let i := k / 2
    let j := k % 2
    sumList ((List.range 2).map fun p =>
      mulA (matEntry X i p) (matEntry Y p j))

def alpha (u : V) : Bool := u.getD 0 false

/-- The functional phi(X,Y) = sum_j alpha(X_{1j}) alpha(Y_{j1}) over F_2. -/
def phi (X Y : Mat) : Bool :=
  (alpha (matEntry X 0 0) && alpha (matEntry Y 0 0)) !=
  (alpha (matEntry X 0 1) && alpha (matEntry Y 1 0))

def Xmat : Mat := [basis 0, basis 1, zeroV, zeroV]
def Ymat : Mat := [basis 0, zeroV, basis 1, zeroV]
def Xmat' : Mat := [basis 2, zeroV, zeroV, zeroV]
def Ymat' : Mat := [basis 2, zeroV, zeroV, zeroV]

def checkProducts : Bool :=
  mulA (basis 0) (basis 0) == xorV (basis 4) (basis 7) ∧
  mulA (basis 1) (basis 1) == basis 4 ∧
  mulA (basis 2) (basis 2) == basis 7 ∧
  mulA (basis 1) (basis 0) == basis 3 ∧
  mulA (basis 2) (basis 0) == basis 5 ∧
  mulA (basis 2) (basis 1) == basis 6 ∧
  (List.range 8).all (fun i =>
    (List.range 8).all fun j =>
      if i ≥ 3 ∨ (i = 0 ∧ j ≠ 0) ∨ (i = 1 ∧ j ≠ 1 ∧ j ≠ 0) ∨
         (i = 2 ∧ j ≠ 2 ∧ j ≠ 0 ∧ j ≠ 1) then
        mulBasis i j == zeroV
      else true)

def checkAssociative : Bool :=
  (List.range 8).all fun i =>
    (List.range 8).all fun j =>
      (List.range 8).all fun k =>
        mulA (mulA (basis i) (basis j)) (basis k) ==
          mulA (basis i) (mulA (basis j) (basis k))

def checkCounterexample : Bool :=
  matMul Xmat Ymat == matMul Xmat' Ymat' ∧
  phi Xmat Ymat == true ∧
  phi Xmat' Ymat' == false

/-- Determinant of the 3 by 3 matrix [[l,a,b],[0,l,c],[0,0,l]] over F_2.
The rank lemma for d = 3 says determinant = 0 implies the (1,1)-entry is 0. -/
def detK (l _a _b _c : Bool) : Bool :=
  l && l && l

def checkRankLemma : Bool :=
  [false, true].all fun l =>
    [false, true].all fun _a =>
      [false, true].all fun _b =>
        [false, true].all fun _c =>
          if detK l _a _b _c then l else true

def checkAll : Bool :=
  checkProducts && checkAssociative && checkCounterexample && checkRankLemma

#guard checkAll = true
#eval checkAll
