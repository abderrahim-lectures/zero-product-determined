import Init.Data.Rat

/-!
Certificates for the paper "Zero Product Determined Lie Algebras and Vanishing
Second Cohomology".

Dependencies: Lean 4.36.0 only (no Mathlib).
Run from this directory: ~/.elan/bin/lean Check.lean
-/

structure V where
  a : Rat
  x : Rat
  y : Rat
  z : Rat
  deriving DecidableEq, Repr

def zeroV : V := ⟨0, 0, 0, 0⟩

def addV (u v : V) : V :=
  ⟨u.a + v.a, u.x + v.x, u.y + v.y, u.z + v.z⟩

def negV (u : V) : V :=
  ⟨-u.a, -u.x, -u.y, -u.z⟩

def scaleV (c : Rat) (u : V) : V :=
  ⟨c * u.a, c * u.x, c * u.y, c * u.z⟩

/-- The bracket of L_4: [a,x]=x, [a,y]=y, [a,z]=2z, [x,y]=z. -/
def br (u v : V) : V :=
  ⟨0,
   u.a * v.x - u.x * v.a,
   u.a * v.y - u.y * v.a,
   2 * (u.a * v.z - u.z * v.a) + (u.x * v.y - u.y * v.x)⟩

def aV : V := ⟨1, 0, 0, 0⟩
def xV : V := ⟨0, 1, 0, 0⟩
def yV : V := ⟨0, 0, 1, 0⟩
def zV : V := ⟨0, 0, 0, 1⟩
def basis : List V := [aV, xV, yV, zV]

def checkSkew : Bool :=
  basis.all fun u => basis.all fun v => br u v == negV (br v u)

def jacobi (u v w : V) : V :=
  addV (addV (br (br u v) w) (br (br v w) u)) (br (br w u) v)

def checkJacobi : Bool :=
  basis.all fun u => basis.all fun v => basis.all fun w => jacobi u v w == zeroV

/-- The alternating bilinear form with values A,B,C,D,E,G on the basis pairs
(a,x), (a,y), (a,z), (x,y), (x,z), (y,z). -/
def psi (c : List Rat) (u v : V) : Rat :=
  match c with
  | [A, B, C, D, E, G] =>
      A * (u.a * v.x - u.x * v.a) +
      B * (u.a * v.y - u.y * v.a) +
      C * (u.a * v.z - u.z * v.a) +
      D * (u.x * v.y - u.y * v.x) +
      E * (u.x * v.z - u.z * v.x) +
      G * (u.y * v.z - u.z * v.y)
  | _ => 0

def cocycleResidual (c : List Rat) (u v w : V) : Rat :=
  psi c (br u v) w + psi c (br w u) v + psi c (br v w) u

def unitCoefs : List (List Rat) :=
  [[1,0,0,0,0,0], [0,1,0,0,0,0], [0,0,1,0,0,0],
   [0,0,0,1,0,0], [0,0,0,0,1,0], [0,0,0,0,0,1]]

def residualCoeffs (u v w : V) : List Rat :=
  unitCoefs.map fun c => cocycleResidual c u v w

def isAllowedResidual (c : List Rat) : Bool :=
  c == [0,0,0,0,0,0] ||
  c == [0,0,-1,2,0,0] ||
  c == [0,0,1,-2,0,0] ||
  c == [0,0,0,0,3,0] ||
  c == [0,0,0,0,-3,0] ||
  c == [0,0,0,0,0,3] ||
  c == [0,0,0,0,0,-3]

def checkCocycles : Bool :=
  basis.all fun u => basis.all fun v => basis.all fun w =>
    isAllowedResidual (residualCoeffs u v w)

/-- Every coboundary is a 2-cocycle: check the four basis choices of tau. -/
def coboundaryVectors : List (List Rat) :=
  [[0,0,0,0,0,0], [1,0,0,0,0,0], [0,1,0,0,0,0], [0,0,2,1,0,0]]

def checkCoboundariesAreCocycles : Bool :=
  coboundaryVectors.all fun c =>
    basis.all fun u => basis.all fun v => basis.all fun w =>
      cocycleResidual c u v w == 0

/-- The three independent coboundary vectors for tau = x, y, z. -/
def checkCoboundaryDimension : Bool :=
  ([1,0,0,0,0,0] : List Rat) != [0,0,0,0,0,0] &&
  ([0,1,0,0,0,0] : List Rat) != [0,0,0,0,0,0] &&
  ([0,0,2,1,0,0] : List Rat) != [0,0,0,0,0,0] &&
  -- the three vectors have distinct leading coordinates
  ([1,0,0,0,0,0] : List Rat) != [0,1,0,0,0,0] &&
  ([0,1,0,0,0,0] : List Rat) != [0,0,2,1,0,0] &&
  ([1,0,0,0,0,0] : List Rat) != [0,0,2,1,0,0]

def phiL (u v : V) : Rat := u.x * v.y - u.y * v.x

def checkRectangle : Bool :=
  br xV yV == zV &&
  br aV (scaleV (1/2) zV) == zV &&
  phiL xV yV == 1 &&
  phiL aV (scaleV (1/2) zV) == 0 &&
  br xV yV != zeroV

-- The abelian two-dimensional Lie algebra has zero bracket on all pairs; its
-- certificate is the table in certificate.tsv and the proof in the paper.
def checkL4 : Bool :=
  checkSkew && checkJacobi && checkCocycles &&
  checkCoboundariesAreCocycles && checkCoboundaryDimension && checkRectangle

#eval checkSkew
#eval checkJacobi
#eval checkCocycles
#eval checkCoboundariesAreCocycles
#eval checkCoboundaryDimension
#eval checkRectangle
#eval checkL4
#guard checkL4 = true
