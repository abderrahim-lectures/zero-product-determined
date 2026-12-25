/- Scalar degeneracy check for the S2 characteristic-two criterion. -/
import Mathlib

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option linter.unusedVariables false

namespace ZpdAffineRank.ScalarDeg

def dot4 (m x : Nat) : Bool :=
  ((m.testBit 0 && x.testBit 0) !=
    ((m.testBit 1 && x.testBit 1) !=
      ((m.testBit 2 && x.testBit 2) != (m.testBit 3 && x.testBit 3))))

def mul2 (x y : Nat) : Nat :=
  let a00 := x.testBit 0
  let a01 := x.testBit 1
  let a10 := x.testBit 2
  let a11 := x.testBit 3
  let b00 := y.testBit 0
  let b01 := y.testBit 1
  let b10 := y.testBit 2
  let b11 := y.testBit 3
  let c00 := ((a00 && b00) != (a01 && b10))
  let c01 := ((a00 && b01) != (a01 && b11))
  let c10 := ((a10 && b00) != (a11 && b10))
  let c11 := ((a10 && b01) != (a11 && b11))
  (if c00 then 1 else 0) + (if c01 then 2 else 0) +
    (if c10 then 4 else 0) + (if c11 then 8 else 0)

def anyGL (f : Nat → Nat → Bool) : Bool :=
  f 6 6 || f 6 7 || f 6 9 || f 6 11 || f 6 13 || f 6 14 ||
  f 7 6 || f 7 7 || f 7 9 || f 7 11 || f 7 13 || f 7 14 ||
  f 9 6 || f 9 7 || f 9 9 || f 9 11 || f 9 13 || f 9 14 ||
  f 11 6 || f 11 7 || f 11 9 || f 11 11 || f 11 13 || f 11 14 ||
  f 13 6 || f 13 7 || f 13 9 || f 13 11 || f 13 13 || f 13 14 ||
  f 14 6 || f 14 7 || f 14 9 || f 14 11 || f 14 13 || f 14 14

def allR1 (f : Nat → Bool) : Bool :=
  f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7 && f 8 &&
  f 9 && f 10 && f 11 && f 12 && f 13 && f 14 && f 15

def all16 (f : Nat → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7 &&
  f 8 && f 9 && f 10 && f 11 && f 12 && f 13 && f 14 && f 15

def okA (L M D1 D2 : Nat) : Bool :=
  anyGL (fun x y =>
    let z := mul2 x y
    (dot4 L y != dot4 D1 z) && (dot4 M x != dot4 D2 z))

def checkA : Bool :=
  allR1 (fun L => allR1 (fun M =>
    all16 (fun D1 => all16 (fun D2 => okA L M D1 D2))))

theorem checkA_true : checkA = true := rfl

def okB (L M D1 D2 : Nat) : Bool :=
  let f0 := anyGL (fun x y =>
    let z := mul2 x y
    dot4 D2 z && (!((dot4 L y != dot4 M x) != dot4 D1 z)))
  let f1 := anyGL (fun x y =>
    let z := mul2 x y
    dot4 D2 z && ((dot4 L y != dot4 M x) != dot4 D1 z))
  f0 && f1

def checkB : Bool :=
  allR1 (fun L => allR1 (fun M => allR1 (fun D2 =>
    all16 (fun D1 => okB L M D1 D2))))

theorem checkB_true : checkB = true := rfl

def okC (L D1 D2 : Nat) : Bool :=
  let f0 := anyGL (fun x y =>
    let z := mul2 x y
    dot4 D2 z && (!(dot4 L y != dot4 D1 z)))
  let f1 := anyGL (fun x y =>
    let z := mul2 x y
    dot4 D2 z && (dot4 L y != dot4 D1 z))
  f0 && f1

def checkC : Bool :=
  allR1 (fun L => allR1 (fun D2 =>
    all16 (fun D1 => okC L D1 D2)))

theorem checkC_true : checkC = true := rfl

end ZpdAffineRank.ScalarDeg
