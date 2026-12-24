import Mathlib

/-!
# Finite census for the balanced tensor identity

This module formalizes Proposition `prop:finite-census` of
`papers/zpd-balanced-tensor-ring.tex`: the exact census of all
`ℤ`-bilinear multiplications on the six finite abelian groups
`(ℤ/2)²`, `(ℤ/3)²`, `ℤ/4⊕ℤ/2`, `ℤ/4⊕ℤ/4`,
`ℤ/8⊕ℤ/2`, `ℤ/8⊕ℤ/4`.
-/
namespace Zpd
namespace BalancedTensorRing
namespace FiniteCensus

set_option linter.unusedVariables false

def nk (n1 n2 : ℕ) : Fin 2 → ℕ
  | ⟨0, _⟩ => n1
  | ⟨1, _⟩ => n2

abbrev G (n1 n2 : ℕ) := ZMod n1 × ZMod n2

def get {n1 n2 : ℕ} (x : G n1 n2) (i : Fin 2) : ZMod (nk n1 n2 i) :=
  match i with
  | ⟨0, _⟩ => x.1
  | ⟨1, _⟩ => x.2

def basis (n1 n2 : ℕ) (i : Fin 2) : G n1 n2 :=
  if i = 0 then (1, 0) else (0, 1)

def modulus (n1 n2 : ℕ) (i j k : Fin 2) : ℕ :=
  Nat.gcd (Nat.gcd (nk n1 n2 k) (nk n1 n2 i)) (nk n1 n2 j)

lemma nk_pos {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (i : Fin 2) : 0 < nk n1 n2 i := by
  match i with
  | ⟨0, _⟩ => exact Nat.pos_of_ne_zero (NeZero.ne n1)
  | ⟨1, _⟩ => exact Nat.pos_of_ne_zero (NeZero.ne n2)

lemma modulus_pos {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (i j k : Fin 2) :
    0 < modulus n1 n2 i j k := by
  unfold modulus
  exact Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (nk_pos k))

lemma modulus_dvd_left_left {n1 n2 : ℕ} (i j k : Fin 2) :
    modulus n1 n2 i j k ∣ nk n1 n2 k := by
  unfold modulus
  exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)

lemma modulus_dvd_left_right {n1 n2 : ℕ} (i j k : Fin 2) :
    modulus n1 n2 i j k ∣ nk n1 n2 i := by
  unfold modulus
  exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)

lemma modulus_dvd_right {n1 n2 : ℕ} (i j k : Fin 2) :
    modulus n1 n2 i j k ∣ nk n1 n2 j := by
  unfold modulus
  exact Nat.gcd_dvd_right _ _

lemma mul_div_dvd_mul_div {n a g : ℕ} (hgk : g ∣ n) (hgi : g ∣ a) :
    n ∣ a * (n / g) := by
  refine ⟨a / g, ?_⟩
  calc
    a * (n / g) = (g * (a / g)) * (n / g) := by rw [Nat.mul_div_cancel' hgi]
    _ = (a / g) * (g * (n / g)) := by ring
    _ = (a / g) * n := by rw [Nat.mul_div_cancel' hgk]
    _ = n * (a / g) := by rw [Nat.mul_comm]

structure CoeffTable (n1 n2 : ℕ) where
  c000 : Fin (modulus n1 n2 0 0 0)
  c001 : Fin (modulus n1 n2 0 0 1)
  c010 : Fin (modulus n1 n2 0 1 0)
  c011 : Fin (modulus n1 n2 0 1 1)
  c100 : Fin (modulus n1 n2 1 0 0)
  c101 : Fin (modulus n1 n2 1 0 1)
  c110 : Fin (modulus n1 n2 1 1 0)
  c111 : Fin (modulus n1 n2 1 1 1)
deriving DecidableEq

def dig {n1 n2 : ℕ} (T : CoeffTable n1 n2) : (i j k : Fin 2) → Fin (modulus n1 n2 i j k)
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => T.c000
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => T.c001
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => T.c010
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => T.c011
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => T.c100
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => T.c101
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => T.c110
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => T.c111

def coeffNat {n1 n2 : ℕ} (T : CoeffTable n1 n2) (i j k : Fin 2) : ℕ :=
  (nk n1 n2 k / modulus n1 n2 i j k) * (dig T i j k).val

lemma coeffNat_lt {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2) (i j k : Fin 2) :
    coeffNat T i j k < nk n1 n2 k := by
  unfold coeffNat
  set g := modulus n1 n2 i j k
  set n := nk n1 n2 k
  have hgpos : 0 < g := modulus_pos i j k
  have hgn : g ∣ n := modulus_dvd_left_left i j k
  have hdiv : n / g * g = n := Nat.div_mul_cancel hgn
  have hlt : (dig T i j k).val < g := (dig T i j k).isLt
  calc
    n / g * (dig T i j k).val < n / g * g := by
      exact Nat.mul_lt_mul_of_pos_left hlt (Nat.div_pos (Nat.le_of_dvd (nk_pos k) hgn) hgpos)
    _ = n := hdiv

def tableCoeff {n1 n2 : ℕ} (T : CoeffTable n1 n2) (i j k : Fin 2) : ZMod (nk n1 n2 k) :=
  (coeffNat T i j k : ℕ)

lemma tableCoeff_nsmul_left {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k : Fin 2) : nk n1 n2 i • tableCoeff T i j k = 0 := by
  unfold tableCoeff
  rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  unfold coeffNat
  set g := modulus n1 n2 i j k
  set n := nk n1 n2 k
  set a := nk n1 n2 i
  have hgn : g ∣ n := modulus_dvd_left_left i j k
  have hga : g ∣ a := modulus_dvd_left_right i j k
  have hbase : n ∣ a * (n / g) := mul_div_dvd_mul_div hgn hga
  have h : n ∣ (a * (n / g)) * (dig T i j k).val := dvd_mul_of_dvd_left hbase _
  -- goal n ∣ a * (n/g * val) maybe order
  calc
    n ∣ a * (n / g * (dig T i j k).val) := by
      rw [← Nat.mul_assoc]
      exact h

lemma tableCoeff_nsmul_right {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k : Fin 2) : nk n1 n2 j • tableCoeff T i j k = 0 := by
  unfold tableCoeff
  rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  unfold coeffNat
  set g := modulus n1 n2 i j k
  set n := nk n1 n2 k
  set a := nk n1 n2 j
  have hgn : g ∣ n := modulus_dvd_left_left i j k
  have hga : g ∣ a := modulus_dvd_right i j k
  have hbase : n ∣ a * (n / g) := mul_div_dvd_mul_div hgn hga
  have h : n ∣ (a * (n / g)) * (dig T i j k).val := dvd_mul_of_dvd_left hbase _
  calc
    n ∣ a * (n / g * (dig T i j k).val) := by
      rw [← Nat.mul_assoc]
      exact h

-- actZMod
noncomputable def actZMod (n : ℕ) {A : Type*} [AddCommGroup A] (c : A) (hc : n • c = 0) :
    ZMod n →+ A :=
  (ZMod.lift n ⟨zmultiplesHom A c, by
    rw [zmultiplesHom_apply]
    rw [natCast_zsmul]
    exact hc⟩)

lemma actZMod_apply (n : ℕ) [NeZero n] {A : Type*} [AddCommGroup A] (c : A) (hc : n • c = 0)
    (x : ZMod n) : actZMod n c hc x = (x.val : ℤ) • c := by
  unfold actZMod
  have hx : ((x.val : ℤ) : ZMod n) = x := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_lhs => rw [show x = ((x.val : ℤ) : ZMod n) from hx.symm]
  rw [ZMod.lift_coe]
  exact zmultiplesHom_apply A c (x.val : ℤ)

lemma actZMod_apply_one (n : ℕ) {A : Type*} [AddCommGroup A] (c : A) (hc : n • c = 0) :
    actZMod n c hc 1 = c := by
  unfold actZMod
  have h1 : ((1 : ℤ) : ZMod n) = 1 := Int.cast_one
  rw [show (1 : ZMod n) = ((1 : ℤ) : ZMod n) from h1.symm]
  rw [ZMod.lift_coe]
  rw [zmultiplesHom_apply, one_zsmul]


instance nk_neZero {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (i : Fin 2) :
    NeZero (nk n1 n2 i) :=
  ⟨Nat.ne_of_gt (nk_pos i)⟩

lemma nsmul_actZMod_eq_zero (m n : ℕ) [NeZero n] {A : Type*} [AddCommGroup A]
    (c : A) (hc : n • c = 0) (h : m • c = 0) (y : ZMod n) :
    m • (actZMod n c hc y) = 0 := by
  rw [← natCast_zsmul (actZMod n c hc y) m, actZMod_apply, smul_smul]
  rw [mul_comm, ← smul_smul]
  have hz : (m : ℤ) • c = 0 := by
    rw [natCast_zsmul]
    exact h
  rw [hz, smul_zero]

lemma actZMod_comm (n m : ℕ) [NeZero n] [NeZero m] {A : Type*} [AddCommGroup A]
    (c : A) (hn : n • c = 0) (hm : m • c = 0) (x : ZMod n) (y : ZMod m) :
    actZMod n (actZMod m c hm y)
        (nsmul_actZMod_eq_zero n m c hm hn y) x =
      actZMod m (actZMod n c hn x)
        (nsmul_actZMod_eq_zero m n c hn hm x) y := by
  rw [actZMod_apply, actZMod_apply, actZMod_apply, actZMod_apply]
  rw [smul_smul, smul_smul, mul_comm]

noncomputable def pairTerm {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k : Fin 2) (x y : G n1 n2) : ZMod (nk n1 n2 k) :=
  let c := tableCoeff T i j k
  let d := actZMod (nk n1 n2 j) c (tableCoeff_nsmul_right T i j k) (get y j)
  actZMod (nk n1 n2 i) d
    (nsmul_actZMod_eq_zero (nk n1 n2 i) (nk n1 n2 j) c
      (tableCoeff_nsmul_right T i j k) (tableCoeff_nsmul_left T i j k) (get y j))
    (get x i)

lemma pairTerm_swap {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k : Fin 2) (x y : G n1 n2) :
    pairTerm T i j k x y =
      actZMod (nk n1 n2 j)
        (actZMod (nk n1 n2 i) (tableCoeff T i j k)
          (tableCoeff_nsmul_left T i j k) (get x i))
        (nsmul_actZMod_eq_zero (nk n1 n2 j) (nk n1 n2 i) (tableCoeff T i j k)
          (tableCoeff_nsmul_left T i j k) (tableCoeff_nsmul_right T i j k) (get x i))
        (get y j) := by
  unfold pairTerm
  exact actZMod_comm (nk n1 n2 i) (nk n1 n2 j) (tableCoeff T i j k)
    (tableCoeff_nsmul_left T i j k) (tableCoeff_nsmul_right T i j k)
    (get x i) (get y j)

lemma get_add {n1 n2 : ℕ} (x z : G n1 n2) (i : Fin 2) :
    get (x + z) i = get x i + get z i := by
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

lemma get_zero {n1 n2 : ℕ} (i : Fin 2) : get (0 : G n1 n2) i = 0 := by
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

lemma pairTerm_add_left {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k : Fin 2) (x1 x2 : G n1 n2) (y : G n1 n2) :
    pairTerm T i j k (x1 + x2) y = pairTerm T i j k x1 y + pairTerm T i j k x2 y := by
  unfold pairTerm
  rw [get_add]
  exact map_add (actZMod (nk n1 n2 i) _ _) _ _

lemma pairTerm_add_right {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k : Fin 2) (x : G n1 n2) (y1 y2 : G n1 n2) :
    pairTerm T i j k x (y1 + y2) = pairTerm T i j k x y1 + pairTerm T i j k x y2 := by
  rw [pairTerm_swap T i j k x (y1 + y2), pairTerm_swap T i j k x y1, pairTerm_swap T i j k x y2]
  rw [get_add]
  exact map_add (actZMod (nk n1 n2 j) _ _) _ _

lemma pairTerm_zero_left {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k : Fin 2) (y : G n1 n2) :
    pairTerm T i j k 0 y = 0 := by
  unfold pairTerm
  rw [get_zero]
  exact map_zero (actZMod (nk n1 n2 i) _ _)

lemma pairTerm_zero_right {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k : Fin 2) (x : G n1 n2) :
    pairTerm T i j k x 0 = 0 := by
  rw [pairTerm_swap T i j k x 0]
  rw [get_zero]
  exact map_zero (actZMod (nk n1 n2 j) _ _)

noncomputable def coord {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (k : Fin 2) (x y : G n1 n2) : ZMod (nk n1 n2 k) :=
  pairTerm T 0 0 k x y + pairTerm T 0 1 k x y +
    (pairTerm T 1 0 k x y + pairTerm T 1 1 k x y)

lemma coord_add_left {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (k : Fin 2) (x1 x2 y : G n1 n2) :
    coord T k (x1 + x2) y = coord T k x1 y + coord T k x2 y := by
  unfold coord
  rw [pairTerm_add_left, pairTerm_add_left, pairTerm_add_left, pairTerm_add_left]
  abel

lemma coord_add_right {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (k : Fin 2) (x y1 y2 : G n1 n2) :
    coord T k x (y1 + y2) = coord T k x y1 + coord T k x y2 := by
  unfold coord
  rw [pairTerm_add_right, pairTerm_add_right, pairTerm_add_right, pairTerm_add_right]
  abel

lemma coord_zero_left {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (k : Fin 2) (y : G n1 n2) : coord T k 0 y = 0 := by
  unfold coord
  rw [pairTerm_zero_left, pairTerm_zero_left, pairTerm_zero_left, pairTerm_zero_left]
  abel

lemma coord_zero_right {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (k : Fin 2) (x : G n1 n2) : coord T k x 0 = 0 := by
  unfold coord
  rw [pairTerm_zero_right, pairTerm_zero_right, pairTerm_zero_right, pairTerm_zero_right]
  abel

noncomputable def mulFun {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (x y : G n1 n2) : G n1 n2 :=
  (coord T 0 x y, coord T 1 x y)

noncomputable def mulRightHom {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (x : G n1 n2) : G n1 n2 →+ G n1 n2 where
  toFun y := mulFun T x y
  map_zero' := by
    apply Prod.ext
    · exact coord_zero_right T 0 x
    · exact coord_zero_right T 1 x
  map_add' y1 y2 := by
    apply Prod.ext
    · exact coord_add_right T 0 x y1 y2
    · exact coord_add_right T 1 x y1 y2

noncomputable def mulOfTable {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2) :
    G n1 n2 →+ (G n1 n2 →+ G n1 n2) where
  toFun x := mulRightHom T x
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    apply Prod.ext
    · exact coord_zero_left T 0 y
    · exact coord_zero_left T 1 y
  map_add' x1 x2 := by
    apply AddMonoidHom.ext
    intro y
    apply Prod.ext
    · exact coord_add_left T 0 x1 x2 y
    · exact coord_add_left T 1 x1 x2 y


lemma fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by
  intro h
  have hv : (0 : ℕ) = 1 := congrArg Fin.val h
  exact Nat.zero_ne_one hv

lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := fun h => fin2_zero_ne_one h.symm

lemma get_basis_eq {n1 n2 : ℕ} (i j : Fin 2) :
    get (basis n1 n2 i) j =
      if j = i then (1 : ZMod (nk n1 n2 j)) else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

lemma get_basis_ne {n1 n2 : ℕ} {i j : Fin 2} (h : j ≠ i) :
    get (basis n1 n2 i) j = 0 := by
  rw [get_basis_eq, if_neg h]

lemma get_basis_self {n1 n2 : ℕ} (i : Fin 2) :
    get (basis n1 n2 i) i = 1 := by
  rw [get_basis_eq, if_pos rfl]

lemma pairTerm_basis_self {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k : Fin 2) :
    pairTerm T i j k (basis n1 n2 i) (basis n1 n2 j) = tableCoeff T i j k := by
  simp only [pairTerm, get_basis_self, actZMod_apply_one]

lemma pairTerm_basis_left_ne {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    {i0 i j k : Fin 2} (h : i ≠ i0) (y : G n1 n2) :
    pairTerm T i j k (basis n1 n2 i0) y = 0 := by
  simp only [pairTerm, get_basis_ne (show i ≠ i0 from h), map_zero]

lemma pairTerm_basis_right_ne {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    {j0 i j k : Fin 2} (h : j ≠ j0) (x : G n1 n2) :
    pairTerm T i j k x (basis n1 n2 j0) = 0 := by
  rw [pairTerm_swap]
  simp only [pairTerm, get_basis_ne (show j ≠ j0 from h), map_zero]

lemma coord_basis_00 {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (k : Fin 2) :
    coord T k (basis n1 n2 0) (basis n1 n2 0) = tableCoeff T 0 0 k := by
  unfold coord
  rw [pairTerm_basis_self]
  rw [pairTerm_basis_right_ne T (j0:=0) (j:=1) fin2_one_ne_zero,
      pairTerm_basis_left_ne T (i0:=0) (i:=1) fin2_one_ne_zero,
      pairTerm_basis_left_ne T (i0:=0) (i:=1) fin2_one_ne_zero]
  abel

lemma coord_basis_01 {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (k : Fin 2) :
    coord T k (basis n1 n2 0) (basis n1 n2 1) = tableCoeff T 0 1 k := by
  unfold coord
  rw [pairTerm_basis_right_ne T (j0:=1) (j:=0) fin2_zero_ne_one,
      pairTerm_basis_self,
      pairTerm_basis_left_ne T (i0:=0) (i:=1) fin2_one_ne_zero,
      pairTerm_basis_left_ne T (i0:=0) (i:=1) fin2_one_ne_zero]
  abel

lemma coord_basis_10 {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (k : Fin 2) :
    coord T k (basis n1 n2 1) (basis n1 n2 0) = tableCoeff T 1 0 k := by
  unfold coord
  rw [pairTerm_basis_left_ne T (i0:=1) (i:=0) fin2_zero_ne_one,
      pairTerm_basis_left_ne T (i0:=1) (i:=0) fin2_zero_ne_one,
      pairTerm_basis_right_ne T (j0:=0) (j:=1) fin2_one_ne_zero,
      pairTerm_basis_self]
  abel

lemma coord_basis_11 {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (k : Fin 2) :
    coord T k (basis n1 n2 1) (basis n1 n2 1) = tableCoeff T 1 1 k := by
  unfold coord
  rw [pairTerm_basis_left_ne T (i0:=1) (i:=0) fin2_zero_ne_one,
      pairTerm_basis_left_ne T (i0:=1) (i:=0) fin2_zero_ne_one,
      pairTerm_basis_right_ne T (j0:=1) (j:=0) fin2_zero_ne_one,
      pairTerm_basis_self]
  abel

lemma coord_basis {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k : Fin 2) :
    coord T k (basis n1 n2 i) (basis n1 n2 j) = tableCoeff T i j k := by
  fin_cases i <;> fin_cases j
  · exact coord_basis_00 T k
  · exact coord_basis_01 T k
  · exact coord_basis_10 T k
  · exact coord_basis_11 T k

lemma mulOfTable_basis {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j : Fin 2) :
    mulOfTable T (basis n1 n2 i) (basis n1 n2 j) =
      (tableCoeff T i j 0, tableCoeff T i j 1) := by
  apply Prod.ext
  · exact coord_basis T i j 0
  · exact coord_basis T i j 1


lemma actZMod_zmod (n m : ℕ) [NeZero n] [NeZero m] (c : ZMod m) (h : n • c = 0)
    (x : ZMod n) :
    actZMod n c h x = ((x.val * c.val : ℕ) : ZMod m) := by
  rw [actZMod_apply, natCast_zsmul, nsmul_eq_mul]
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  rw [← Nat.cast_mul]

lemma val_tableCoeff {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k : Fin 2) : (tableCoeff T i j k).val = coeffNat T i j k := by
  unfold tableCoeff
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (coeffNat_lt T i j k)

lemma get_mulOfTable_basis {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j i' : Fin 2) :
    get (mulOfTable T (basis n1 n2 i) (basis n1 n2 j)) i' = tableCoeff T i j i' := by
  rw [mulOfTable_basis T i j]
  fin_cases i' <;> rfl

lemma pairTerm_basis_right_self {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k : Fin 2) (x : G n1 n2) :
    pairTerm T i j k x (basis n1 n2 j) =
      actZMod (nk n1 n2 i) (tableCoeff T i j k)
        (tableCoeff_nsmul_left T i j k) (get x i) := by
  simp only [pairTerm, get_basis_self, actZMod_apply_one]

lemma pairTerm_basis_right_apply {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k : Fin 2) (x : G n1 n2) :
    pairTerm T i j k x (basis n1 n2 j) =
      (((get x i).val * coeffNat T i j k : ℕ) : ZMod (nk n1 n2 k)) := by
  rw [pairTerm_basis_right_self, actZMod_zmod, val_tableCoeff]

lemma coord_basis_right_zero {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (m : Fin 2) (x : G n1 n2) :
    coord T m x (basis n1 n2 0) =
      pairTerm T 0 0 m x (basis n1 n2 0) +
      pairTerm T 1 0 m x (basis n1 n2 0) := by
  unfold coord
  rw [pairTerm_basis_right_ne T (j0:=0) (j:=1) fin2_one_ne_zero,
      pairTerm_basis_right_ne T (j0:=0) (j:=1) fin2_one_ne_zero]
  abel

lemma coord_basis_right_one {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (m : Fin 2) (x : G n1 n2) :
    coord T m x (basis n1 n2 1) =
      pairTerm T 0 1 m x (basis n1 n2 1) +
      pairTerm T 1 1 m x (basis n1 n2 1) := by
  unfold coord
  rw [pairTerm_basis_right_ne T (j0:=1) (j:=0) fin2_zero_ne_one,
      pairTerm_basis_right_ne T (j0:=1) (j:=0) fin2_zero_ne_one]
  abel

lemma coord_basis_right {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (m k : Fin 2) (x : G n1 n2) :
    coord T m x (basis n1 n2 k) =
      pairTerm T 0 k m x (basis n1 n2 k) +
      pairTerm T 1 k m x (basis n1 n2 k) := by
  fin_cases k
  · change coord T m x (basis n1 n2 0) =
      pairTerm T 0 0 m x (basis n1 n2 0) + pairTerm T 1 0 m x (basis n1 n2 0)
    exact coord_basis_right_zero T m x
  · change coord T m x (basis n1 n2 1) =
      pairTerm T 0 1 m x (basis n1 n2 1) + pairTerm T 1 1 m x (basis n1 n2 1)
    exact coord_basis_right_one T m x

lemma coord_mul_basis_basis_left {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k m : Fin 2) :
    coord T m (mulOfTable T (basis n1 n2 i) (basis n1 n2 j)) (basis n1 n2 k) =
      (((coeffNat T i j 0 * coeffNat T 0 k m +
         coeffNat T i j 1 * coeffNat T 1 k m : ℕ) : ZMod (nk n1 n2 m))) := by
  rw [coord_basis_right, pairTerm_basis_right_apply, pairTerm_basis_right_apply]
  rw [get_mulOfTable_basis, get_mulOfTable_basis]
  rw [val_tableCoeff, val_tableCoeff]
  rw [← Nat.cast_add]


lemma pairTerm_basis_left_self {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k : Fin 2) (y : G n1 n2) :
    pairTerm T i j k (basis n1 n2 i) y =
      actZMod (nk n1 n2 j) (tableCoeff T i j k)
        (tableCoeff_nsmul_right T i j k) (get y j) := by
  simp only [pairTerm, get_basis_self, actZMod_apply_one]

lemma pairTerm_basis_left_apply {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k : Fin 2) (y : G n1 n2) :
    pairTerm T i j k (basis n1 n2 i) y =
      (((get y j).val * coeffNat T i j k : ℕ) : ZMod (nk n1 n2 k)) := by
  rw [pairTerm_basis_left_self, actZMod_zmod, val_tableCoeff]

lemma coord_basis_left_zero {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (m : Fin 2) (y : G n1 n2) :
    coord T m (basis n1 n2 0) y =
      pairTerm T 0 0 m (basis n1 n2 0) y +
      pairTerm T 0 1 m (basis n1 n2 0) y := by
  unfold coord
  rw [pairTerm_basis_left_ne T (i0:=0) (i:=1) fin2_one_ne_zero,
      pairTerm_basis_left_ne T (i0:=0) (i:=1) fin2_one_ne_zero]
  abel

lemma coord_basis_left_one {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (m : Fin 2) (y : G n1 n2) :
    coord T m (basis n1 n2 1) y =
      pairTerm T 1 0 m (basis n1 n2 1) y +
      pairTerm T 1 1 m (basis n1 n2 1) y := by
  unfold coord
  rw [pairTerm_basis_left_ne T (i0:=1) (i:=0) fin2_zero_ne_one,
      pairTerm_basis_left_ne T (i0:=1) (i:=0) fin2_zero_ne_one]
  abel

lemma coord_basis_left {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (m i : Fin 2) (y : G n1 n2) :
    coord T m (basis n1 n2 i) y =
      pairTerm T i 0 m (basis n1 n2 i) y +
      pairTerm T i 1 m (basis n1 n2 i) y := by
  fin_cases i
  · change coord T m (basis n1 n2 0) y =
      pairTerm T 0 0 m (basis n1 n2 0) y + pairTerm T 0 1 m (basis n1 n2 0) y
    exact coord_basis_left_zero T m y
  · change coord T m (basis n1 n2 1) y =
      pairTerm T 1 0 m (basis n1 n2 1) y + pairTerm T 1 1 m (basis n1 n2 1) y
    exact coord_basis_left_one T m y

lemma coord_mul_basis_basis_right {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k m : Fin 2) :
    coord T m (basis n1 n2 i) (mulOfTable T (basis n1 n2 j) (basis n1 n2 k)) =
      (((coeffNat T j k 0 * coeffNat T i 0 m +
         coeffNat T j k 1 * coeffNat T i 1 m : ℕ) : ZMod (nk n1 n2 m))) := by
  rw [coord_basis_left, pairTerm_basis_left_apply, pairTerm_basis_left_apply]
  rw [get_mulOfTable_basis, get_mulOfTable_basis]
  rw [val_tableCoeff, val_tableCoeff]
  rw [← Nat.cast_add]


lemma zmod_zsmul_one {n : ℕ} [NeZero n] (z : ℤ) :
    z • (1 : ZMod n) = (z : ZMod n) := by
  rw [zsmul_eq_mul, mul_one]

lemma basis_decomp {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (x : G n1 n2) :
    ((get x 0).val : ℤ) • basis n1 n2 0 + ((get x 1).val : ℤ) • basis n1 n2 1 = x := by
  apply Prod.ext
  · change ((((get x 0).val : ℤ) • (1, 0) +
        ((get x 1).val : ℤ) • (0, 1) : ZMod n1 × ZMod n2).1) = x.1
    rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst]
    rw [zmod_zsmul_one, smul_zero, add_zero]
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val x.1
  · change ((((get x 0).val : ℤ) • (1, 0) +
        ((get x 1).val : ℤ) • (0, 1) : ZMod n1 × ZMod n2).2) = x.2
    rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd]
    rw [zmod_zsmul_one, smul_zero, zero_add]
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val x.2

lemma hom_apply_basis_decomp {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    {H : Type*} [AddCommGroup H] (f : G n1 n2 →+ H) (x : G n1 n2) :
    f x = ((get x 0).val : ℤ) • f (basis n1 n2 0) +
      ((get x 1).val : ℤ) • f (basis n1 n2 1) := by
  conv_lhs => rw [← basis_decomp x]
  rw [map_add, map_zsmul, map_zsmul]

lemma weighted_sum_eq {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    {H : Type*} [AddCommGroup H] (f g : G n1 n2 →+ H) (x : G n1 n2)
    (h0 : f (basis n1 n2 0) = g (basis n1 n2 0))
    (h1 : f (basis n1 n2 1) = g (basis n1 n2 1)) : f x = g x := by
  rw [hom_apply_basis_decomp f x, hom_apply_basis_decomp g x, h0, h1]

noncomputable def evalRight {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) (y : G n1 n2) : G n1 n2 →+ G n1 n2 where
  toFun x := μ x y
  map_zero' := by
    rw [μ.map_zero]
    rfl
  map_add' x1 x2 := by
    rw [μ.map_add]
    exact AddMonoidHom.add_apply (μ x1) (μ x2) y

lemma assoc_lift_z {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) (i j : Fin 2)
    (h : ∀ k : Fin 2,
      μ (μ (basis n1 n2 i) (basis n1 n2 j)) (basis n1 n2 k) =
      μ (basis n1 n2 i) (μ (basis n1 n2 j) (basis n1 n2 k))) :
    ∀ z : G n1 n2, μ (μ (basis n1 n2 i) (basis n1 n2 j)) z =
      μ (basis n1 n2 i) (μ (basis n1 n2 j) z) := by
  intro z
  let f : G n1 n2 →+ G n1 n2 := μ (μ (basis n1 n2 i) (basis n1 n2 j))
  let g : G n1 n2 →+ G n1 n2 := (μ (basis n1 n2 i)).comp (μ (basis n1 n2 j))
  exact weighted_sum_eq f g z (h 0) (h 1)

lemma assoc_lift_y {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) (i : Fin 2)
    (h : ∀ j z, μ (μ (basis n1 n2 i) (basis n1 n2 j)) z =
      μ (basis n1 n2 i) (μ (basis n1 n2 j) z)) :
    ∀ y z, μ (μ (basis n1 n2 i) y) z =
      μ (basis n1 n2 i) (μ y z) := by
  intro y z
  let f : G n1 n2 →+ G n1 n2 := (evalRight μ z).comp (μ (basis n1 n2 i))
  let g : G n1 n2 →+ G n1 n2 := (μ (basis n1 n2 i)).comp (evalRight μ z)
  exact weighted_sum_eq f g y (h 0 z) (h 1 z)

lemma assoc_lift_x {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2))
    (h : ∀ i y z, μ (μ (basis n1 n2 i) y) z =
      μ (basis n1 n2 i) (μ y z)) :
    ∀ x y z, μ (μ x y) z = μ x (μ y z) := by
  intro x y z
  let f : G n1 n2 →+ G n1 n2 := (evalRight μ z).comp (evalRight μ y)
  let g : G n1 n2 →+ G n1 n2 := evalRight μ (μ y z)
  exact weighted_sum_eq f g x (h 0 y z) (h 1 y z)

lemma assoc_of_basis {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2))
    (h : ∀ i j k : Fin 2,
      μ (μ (basis n1 n2 i) (basis n1 n2 j)) (basis n1 n2 k) =
      μ (basis n1 n2 i) (μ (basis n1 n2 j) (basis n1 n2 k))) :
    ∀ x y z, μ (μ x y) z = μ x (μ y z) := by
  apply assoc_lift_x μ
  intro i y z
  apply assoc_lift_y μ i
  intro j z'
  apply assoc_lift_z μ i j
  intro k
  exact h i j k


lemma get_mulOfTable {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (x y : G n1 n2) (m : Fin 2) :
    get (mulOfTable T x y) m = coord T m x y := by
  fin_cases m
  · change (mulOfTable T x y).1 = coord T 0 x y
    rfl
  · change (mulOfTable T x y).2 = coord T 1 x y
    rfl

def assocL {n1 n2 : ℕ} (T : CoeffTable n1 n2) (i j k m : Fin 2) : ℕ :=
  coeffNat T i j 0 * coeffNat T 0 k m + coeffNat T i j 1 * coeffNat T 1 k m

def assocR {n1 n2 : ℕ} (T : CoeffTable n1 n2) (i j k m : Fin 2) : ℕ :=
  coeffNat T j k 0 * coeffNat T i 0 m + coeffNat T j k 1 * coeffNat T i 1 m

def assocEq {n1 n2 : ℕ} (T : CoeffTable n1 n2) (i j k m : Fin 2) : Bool :=
  (assocL T i j k m % nk n1 n2 m == assocR T i j k m % nk n1 n2 m)

def allFin2 (f : Fin 2 → Bool) : Bool := f 0 && f 1

lemma allFin2_eq_true (f : Fin 2 → Bool) :
    allFin2 f = true ↔ ∀ i : Fin 2, f i = true := by
  rw [Fin.forall_fin_two]
  unfold allFin2
  rw [Bool.and_eq_true]

def assocOK {n1 n2 : ℕ} (T : CoeffTable n1 n2) : Bool :=
  allFin2 fun i => allFin2 fun j => allFin2 fun k => allFin2 fun m => assocEq T i j k m

lemma assocOK_eq_true {n1 n2 : ℕ} (T : CoeffTable n1 n2) :
    assocOK T = true ↔ ∀ i j k m : Fin 2, assocEq T i j k m = true := by
  unfold assocOK
  simp only [allFin2_eq_true]

lemma basis_assoc_iff {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k m : Fin 2) :
    get (mulOfTable T (mulOfTable T (basis n1 n2 i) (basis n1 n2 j)) (basis n1 n2 k)) m =
      get (mulOfTable T (basis n1 n2 i) (mulOfTable T (basis n1 n2 j) (basis n1 n2 k))) m ↔
      assocEq T i j k m = true := by
  rw [get_mulOfTable, get_mulOfTable]
  rw [coord_mul_basis_basis_left T i j k m, coord_mul_basis_basis_right T i j k m]
  unfold assocEq assocL assocR
  rw [ZMod.natCast_eq_natCast_iff']
  rw [Nat.beq_eq_true_eq]

lemma basis_assoc_eq_iff {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k : Fin 2) :
    mulOfTable T (mulOfTable T (basis n1 n2 i) (basis n1 n2 j)) (basis n1 n2 k) =
      mulOfTable T (basis n1 n2 i) (mulOfTable T (basis n1 n2 j) (basis n1 n2 k)) ↔
      (assocEq T i j k 0 = true ∧ assocEq T i j k 1 = true) := by
  rw [Prod.ext_iff]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨(basis_assoc_iff T i j k 0).mp h0, (basis_assoc_iff T i j k 1).mp h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨(basis_assoc_iff T i j k 0).mpr h0, (basis_assoc_iff T i j k 1).mpr h1⟩

lemma mulOfTable_assoc_iff {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2) :
    (∀ x y z, mulOfTable T (mulOfTable T x y) z =
      mulOfTable T x (mulOfTable T y z)) ↔ assocOK T = true := by
  constructor
  · intro h
    rw [assocOK_eq_true]
    intro i j k m
    have hb := h (basis n1 n2 i) (basis n1 n2 j) (basis n1 n2 k)
    have hcoords := (basis_assoc_eq_iff T i j k).mp hb
    fin_cases m
    · exact hcoords.1
    · exact hcoords.2
  · intro h
    apply assoc_of_basis
    intro i j k
    apply (basis_assoc_eq_iff T i j k).mpr
    rw [assocOK_eq_true] at h
    exact ⟨h i j k 0, h i j k 1⟩


def coordHom (n1 n2 : ℕ) (i : Fin 2) :
    G n1 n2 →+ ZMod (nk n1 n2 i) :=
  match i with
  | ⟨0, _⟩ => AddMonoidHom.fst (ZMod n1) (ZMod n2)
  | ⟨1, _⟩ => AddMonoidHom.snd (ZMod n1) (ZMod n2)

lemma coordHom_apply {n1 n2 : ℕ} (i : Fin 2) (x : G n1 n2) :
    coordHom n1 n2 i x = get x i := by
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

abbrev gcdnk (n1 n2 : ℕ) (r s : Fin 2) : ℕ :=
  Nat.gcd (nk n1 n2 r) (nk n1 n2 s)

lemma nk_neZero_basic {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (i : Fin 2) :
    NeZero (nk n1 n2 i) := nk_neZero i

lemma gcdnk_pos {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (r s : Fin 2) :
    0 < gcdnk n1 n2 r s := by
  unfold gcdnk
  exact Nat.gcd_pos_of_pos_left _ (nk_pos r)

instance gcdnkNeZero {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (r s : Fin 2) :
    NeZero (gcdnk n1 n2 r s) :=
  ⟨Nat.ne_of_gt (gcdnk_pos r s)⟩

def castCoord {n1 n2 : ℕ} (r s : Fin 2) (x : G n1 n2) : ZMod (gcdnk n1 n2 r s) :=
  ZMod.castHom (Nat.gcd_dvd_left (nk n1 n2 r) (nk n1 n2 s)) (ZMod (gcdnk n1 n2 r s))
    (get x r)

def castCoordS {n1 n2 : ℕ} (r s : Fin 2) (y : G n1 n2) : ZMod (gcdnk n1 n2 r s) :=
  ZMod.castHom (Nat.gcd_dvd_right (nk n1 n2 r) (nk n1 n2 s)) (ZMod (gcdnk n1 n2 r s))
    (get y s)

def castCoordHom {n1 n2 : ℕ} (r s : Fin 2) : G n1 n2 →+ ZMod (gcdnk n1 n2 r s) :=
  (ZMod.castHom (Nat.gcd_dvd_left (nk n1 n2 r) (nk n1 n2 s))
    (ZMod (gcdnk n1 n2 r s))).toAddMonoidHom.comp (coordHom n1 n2 r)

def castCoordSHom {n1 n2 : ℕ} (r s : Fin 2) : G n1 n2 →+ ZMod (gcdnk n1 n2 r s) :=
  (ZMod.castHom (Nat.gcd_dvd_right (nk n1 n2 r) (nk n1 n2 s))
    (ZMod (gcdnk n1 n2 r s))).toAddMonoidHom.comp (coordHom n1 n2 s)

lemma castCoordHom_apply {n1 n2 : ℕ} (r s : Fin 2) (x : G n1 n2) :
    castCoordHom r s x = castCoord r s x := by
  unfold castCoordHom castCoord
  rw [AddMonoidHom.comp_apply, coordHom_apply]
  rfl

lemma castCoordSHom_apply {n1 n2 : ℕ} (r s : Fin 2) (y : G n1 n2) :
    castCoordSHom r s y = castCoordS r s y := by
  unfold castCoordSHom castCoordS
  rw [AddMonoidHom.comp_apply, coordHom_apply]
  rfl

lemma mulLeft_apply {R : Type*} [NonUnitalNonAssocSemiring R] (a x : R) :
    AddMonoidHom.mulLeft a x = a * x := rfl

noncomputable def pairTensorHom {n1 n2 : ℕ} (r s : Fin 2) :
    G n1 n2 →+ (G n1 n2 →+ ZMod (gcdnk n1 n2 r s)) where
  toFun x := (AddMonoidHom.mulLeft (castCoord r s x)).comp (castCoordSHom r s)
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    simp only [AddMonoidHom.comp_apply, mulLeft_apply, castCoordSHom_apply]
    change castCoord r s 0 * castCoordS r s y = 0
    rw [show castCoord r s 0 = 0 from by
      unfold castCoord
      rw [show get (0 : G n1 n2) r = 0 from get_zero r, map_zero]]
    rw [zero_mul]
  map_add' x1 x2 := by
    apply AddMonoidHom.ext
    intro y
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, mulLeft_apply,
      castCoordSHom_apply]
    rw [show castCoord r s (x1 + x2) = castCoord r s x1 + castCoord r s x2 from by
      unfold castCoord
      rw [get_add, map_add]]
    rw [add_mul]


lemma get_zsmul {n1 n2 : ℕ} (z : ℤ) (x : G n1 n2) (i : Fin 2) :
    get (z • x) i = z • get x i := by
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

lemma get_nsmul {n1 n2 : ℕ} (k : ℕ) (x : G n1 n2) (i : Fin 2) :
    get (k • x) i = k • get x i := by
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

lemma castCoord_zsmul {n1 n2 : ℕ} (r s : Fin 2) (z : ℤ) (x : G n1 n2) :
    castCoord r s (z • x) = z • castCoord r s x := by
  unfold castCoord
  rw [get_zsmul]
  exact map_zsmul (ZMod.castHom (Nat.gcd_dvd_left (nk n1 n2 r) (nk n1 n2 s))
    (ZMod (gcdnk n1 n2 r s))) z (get x r)

lemma castCoordS_zsmul {n1 n2 : ℕ} (r s : Fin 2) (z : ℤ) (y : G n1 n2) :
    castCoordS r s (z • y) = z • castCoordS r s y := by
  unfold castCoordS
  rw [get_zsmul]
  exact map_zsmul (ZMod.castHom (Nat.gcd_dvd_right (nk n1 n2 r) (nk n1 n2 s))
    (ZMod (gcdnk n1 n2 r s))) z (get y s)

lemma pairTensorHom_apply {n1 n2 : ℕ} (r s : Fin 2) (x y : G n1 n2) :
    pairTensorHom r s x y = castCoord r s x * castCoordS r s y := by
  unfold pairTensorHom
  change ((AddMonoidHom.mulLeft (castCoord r s x)).comp (castCoordSHom r s)) y = _
  rw [AddMonoidHom.comp_apply, castCoordSHom_apply]
  change AddMonoidHom.mulLeft (castCoord r s x) (castCoordS r s y) = _
  rw [mulLeft_apply]

lemma pairTensorHom_compat {n1 n2 : ℕ} (r s : Fin 2) :
    ∀ (z : ℤ) (x y : G n1 n2),
      pairTensorHom r s (z • x) y = pairTensorHom r s x (z • y) := by
  intro z x y
  rw [pairTensorHom_apply, pairTensorHom_apply, castCoord_zsmul, castCoordS_zsmul]
  rw [zsmul_eq_mul, zsmul_eq_mul]
  ring

noncomputable def pairTensorMap {n1 n2 : ℕ} (r s : Fin 2) :
    TensorProduct ℤ (G n1 n2) (G n1 n2) →+ ZMod (gcdnk n1 n2 r s) :=
  TensorProduct.liftAddHom (pairTensorHom r s) (pairTensorHom_compat r s)

lemma pairTensorMap_tmul {n1 n2 : ℕ} (r s : Fin 2) (x y : G n1 n2) :
    pairTensorMap r s (x ⊗ₜ[ℤ] y) = castCoord r s x * castCoordS r s y := by
  unfold pairTensorMap
  rw [TensorProduct.liftAddHom_tmul]
  exact pairTensorHom_apply r s x y


lemma nsmul_basis_self {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (i : Fin 2) :
    nk n1 n2 i • basis n1 n2 i = 0 := by
  fin_cases i
  · apply Prod.ext
    · change n1 • (1 : ZMod n1) = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · change n1 • (0 : ZMod n2) = 0
      rw [smul_zero]
  · apply Prod.ext
    · change n2 • (0 : ZMod n1) = 0
      rw [smul_zero]
    · change n2 • (1 : ZMod n2) = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

lemma zsmul_basis_tensor_left {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (r s : Fin 2) :
    ((nk n1 n2 r : ℕ) : ℤ) • (basis n1 n2 r ⊗ₜ[ℤ] basis n1 n2 s) = 0 := by
  rw [TensorProduct.smul_tmul']
  rw [natCast_zsmul, nsmul_basis_self, TensorProduct.zero_tmul]

lemma zsmul_basis_tensor_right {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (r s : Fin 2) :
    ((nk n1 n2 s : ℕ) : ℤ) • (basis n1 n2 r ⊗ₜ[ℤ] basis n1 n2 s) = 0 := by
  rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]
  rw [natCast_zsmul, nsmul_basis_self, TensorProduct.tmul_zero]

lemma gcd_zsmul_basis_tensor {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (r s : Fin 2) :
    ((gcdnk n1 n2 r s : ℕ) : ℤ) • (basis n1 n2 r ⊗ₜ[ℤ] basis n1 n2 s) = 0 := by
  have hbez : ((gcdnk n1 n2 r s : ℕ) : ℤ) =
      ((nk n1 n2 r : ℕ) : ℤ) * Nat.gcdA (nk n1 n2 r) (nk n1 n2 s) +
      ((nk n1 n2 s : ℕ) : ℤ) * Nat.gcdB (nk n1 n2 r) (nk n1 n2 s) :=
    Nat.gcd_eq_gcd_ab (nk n1 n2 r) (nk n1 n2 s)
  rw [hbez, add_zsmul]
  have h1 : (((nk n1 n2 r : ℕ) : ℤ) * Nat.gcdA (nk n1 n2 r) (nk n1 n2 s)) •
      (basis n1 n2 r ⊗ₜ[ℤ] basis n1 n2 s) = 0 := by
    rw [mul_comm, ← smul_smul, zsmul_basis_tensor_left, smul_zero]
  have h2 : (((nk n1 n2 s : ℕ) : ℤ) * Nat.gcdB (nk n1 n2 r) (nk n1 n2 s)) •
      (basis n1 n2 r ⊗ₜ[ℤ] basis n1 n2 s) = 0 := by
    rw [mul_comm, ← smul_smul, zsmul_basis_tensor_right, smul_zero]
  rw [h1, h2, add_zero]


lemma tensor_smul_smul (M N : Type*) [AddCommGroup M] [AddCommGroup N]
    (a b : ℤ) (m : M) (n : N) :
    ((a • m) ⊗ₜ[ℤ] (b • n)) = (a * b) • (m ⊗ₜ[ℤ] n) := by
  rw [TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul]

lemma tensor_eq_sum_basis {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (x y : G n1 n2) :
    x ⊗ₜ[ℤ] y =
      (((get x 0).val : ℤ) * ((get y 0).val : ℤ)) •
        (basis n1 n2 0 ⊗ₜ[ℤ] basis n1 n2 0) +
      (((get x 0).val : ℤ) * ((get y 1).val : ℤ)) •
        (basis n1 n2 0 ⊗ₜ[ℤ] basis n1 n2 1) +
      (((get x 1).val : ℤ) * ((get y 0).val : ℤ)) •
        (basis n1 n2 1 ⊗ₜ[ℤ] basis n1 n2 0) +
      (((get x 1).val : ℤ) * ((get y 1).val : ℤ)) •
        (basis n1 n2 1 ⊗ₜ[ℤ] basis n1 n2 1) := by
  conv_lhs => rw [← basis_decomp x]
  conv_lhs => rw [← basis_decomp y]
  rw [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add]
  rw [tensor_smul_smul, tensor_smul_smul, tensor_smul_smul, tensor_smul_smul]
  abel


lemma castCoord_basis {n1 n2 : ℕ} (r s i : Fin 2) :
    castCoord r s (basis n1 n2 i) =
      if i = r then (1 : ZMod (gcdnk n1 n2 r s)) else 0 := by
  by_cases h : i = r
  · subst i
    unfold castCoord
    rw [get_basis_self, map_one]
    rw [if_pos rfl]
  · have h' : r ≠ i := fun hr => h hr.symm
    unfold castCoord
    rw [get_basis_ne h', map_zero]
    rw [if_neg h]

lemma castCoordS_basis {n1 n2 : ℕ} (r s j : Fin 2) :
    castCoordS r s (basis n1 n2 j) =
      if j = s then (1 : ZMod (gcdnk n1 n2 r s)) else 0 := by
  by_cases h : j = s
  · subst j
    unfold castCoordS
    rw [get_basis_self, map_one]
    rw [if_pos rfl]
  · have h' : s ≠ j := fun hs => h hs.symm
    unfold castCoordS
    rw [get_basis_ne h', map_zero]
    rw [if_neg h]

lemma pairTensorMap_basis_tensor {n1 n2 : ℕ} (r s i j : Fin 2) :
    pairTensorMap r s (basis n1 n2 i ⊗ₜ[ℤ] basis n1 n2 j) =
      if i = r ∧ j = s then (1 : ZMod (gcdnk n1 n2 r s)) else 0 := by
  rw [pairTensorMap_tmul, castCoord_basis, castCoordS_basis]
  by_cases h : i = r ∧ j = s
  · rw [if_pos h]
    rcases h with ⟨hir, hjs⟩
    rw [if_pos hir, if_pos hjs, mul_one]
  · rw [if_neg h]
    by_cases hir : i = r
    · have hjs : j ≠ s := fun hjs => h ⟨hir, hjs⟩
      rw [if_pos hir, if_neg hjs, mul_zero]
    · rw [if_neg hir, zero_mul]


lemma coord_of_tensor_expand {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (r s : Fin 2) (x y : G n1 n2) :
    pairTensorMap r s (x ⊗ₜ[ℤ] y) =
      ((((get x r).val : ℤ) * ((get y s).val : ℤ)) : ZMod (gcdnk n1 n2 r s)) := by
  rw [tensor_eq_sum_basis]
  fin_cases r <;> fin_cases s <;>
    (simp only [map_add, map_zsmul, pairTensorMap_basis_tensor]
     norm_num [zsmul_eq_mul, mul_one]
     rfl)

lemma pure_tensor_eq_zero_of_coords {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (x y : G n1 n2)
    (h : ∀ r s : Fin 2, pairTensorMap r s (x ⊗ₜ[ℤ] y) = 0) :
    x ⊗ₜ[ℤ] y = 0 := by
  rw [tensor_eq_sum_basis x y]
  have h00div : ((gcdnk n1 n2 0 0 : ℕ) : ℤ) ∣
      (((get x 0).val : ℤ) * ((get y 0).val : ℤ)) := by
    have hm := h 0 0
    rw [coord_of_tensor_expand] at hm
    rw [← Int.cast_mul] at hm
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
  have h01div : ((gcdnk n1 n2 0 1 : ℕ) : ℤ) ∣
      (((get x 0).val : ℤ) * ((get y 1).val : ℤ)) := by
    have hm := h 0 1
    rw [coord_of_tensor_expand] at hm
    rw [← Int.cast_mul] at hm
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
  have h10div : ((gcdnk n1 n2 1 0 : ℕ) : ℤ) ∣
      (((get x 1).val : ℤ) * ((get y 0).val : ℤ)) := by
    have hm := h 1 0
    rw [coord_of_tensor_expand] at hm
    rw [← Int.cast_mul] at hm
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
  have h11div : ((gcdnk n1 n2 1 1 : ℕ) : ℤ) ∣
      (((get x 1).val : ℤ) * ((get y 1).val : ℤ)) := by
    have hm := h 1 1
    rw [coord_of_tensor_expand] at hm
    rw [← Int.cast_mul] at hm
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
  rcases h00div with ⟨q00, hq00⟩
  rcases h01div with ⟨q01, hq01⟩
  rcases h10div with ⟨q10, hq10⟩
  rcases h11div with ⟨q11, hq11⟩
  have hz00 : ((((get x 0).val : ℤ) * ((get y 0).val : ℤ)) •
      (basis n1 n2 0 ⊗ₜ[ℤ] basis n1 n2 0)) = 0 := by
    rw [hq00, mul_comm, ← smul_smul, gcd_zsmul_basis_tensor, smul_zero]
  have hz01 : ((((get x 0).val : ℤ) * ((get y 1).val : ℤ)) •
      (basis n1 n2 0 ⊗ₜ[ℤ] basis n1 n2 1)) = 0 := by
    rw [hq01, mul_comm, ← smul_smul, gcd_zsmul_basis_tensor, smul_zero]
  have hz10 : ((((get x 1).val : ℤ) * ((get y 0).val : ℤ)) •
      (basis n1 n2 1 ⊗ₜ[ℤ] basis n1 n2 0)) = 0 := by
    rw [hq10, mul_comm, ← smul_smul, gcd_zsmul_basis_tensor, smul_zero]
  have hz11 : ((((get x 1).val : ℤ) * ((get y 1).val : ℤ)) •
      (basis n1 n2 1 ⊗ₜ[ℤ] basis n1 n2 1)) = 0 := by
    rw [hq11, mul_comm, ← smul_smul, gcd_zsmul_basis_tensor, smul_zero]
  rw [hz00, hz01, hz10, hz11]
  abel


structure TensorCoeffs where
  c00 : ℤ
  c01 : ℤ
  c10 : ℤ
  c11 : ℤ

noncomputable def tensorComb {n1 n2 : ℕ} (c : TensorCoeffs) :
    TensorProduct ℤ (G n1 n2) (G n1 n2) :=
  c.c00 • (basis n1 n2 0 ⊗ₜ[ℤ] basis n1 n2 0) +
  c.c01 • (basis n1 n2 0 ⊗ₜ[ℤ] basis n1 n2 1) +
  c.c10 • (basis n1 n2 1 ⊗ₜ[ℤ] basis n1 n2 0) +
  c.c11 • (basis n1 n2 1 ⊗ₜ[ℤ] basis n1 n2 1)

lemma exists_tensorComb {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (t : TensorProduct ℤ (G n1 n2) (G n1 n2)) :
    ∃ c : TensorCoeffs, t = tensorComb c := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
      refine ⟨⟨((get x 0).val : ℤ) * ((get y 0).val : ℤ),
               ((get x 0).val : ℤ) * ((get y 1).val : ℤ),
               ((get x 1).val : ℤ) * ((get y 0).val : ℤ),
               ((get x 1).val : ℤ) * ((get y 1).val : ℤ)⟩, ?_⟩
      exact tensor_eq_sum_basis x y
  | add x y hx hy =>
      rcases hx with ⟨⟨a00, a01, a10, a11⟩, hx⟩
      rcases hy with ⟨⟨b00, b01, b10, b11⟩, hy⟩
      refine ⟨⟨a00 + b00, a01 + b01, a10 + b10, a11 + b11⟩, ?_⟩
      rw [hx, hy]
      unfold tensorComb
      simp only [add_smul]
      abel

def tensorCoeffAt (c : TensorCoeffs) : Fin 2 → Fin 2 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩ => c.c00
  | ⟨0, _⟩, ⟨1, _⟩ => c.c01
  | ⟨1, _⟩, ⟨0, _⟩ => c.c10
  | ⟨1, _⟩, ⟨1, _⟩ => c.c11

lemma pairTensorMap_tensorComb {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (r s : Fin 2) (c : TensorCoeffs) :
    pairTensorMap r s (tensorComb (n1:=n1) (n2:=n2) c) =
      ((tensorCoeffAt c r s : ℤ) : ZMod (gcdnk n1 n2 r s)) := by
  unfold tensorComb
  rw [map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
  rw [pairTensorMap_basis_tensor, pairTensorMap_basis_tensor,
      pairTensorMap_basis_tensor, pairTensorMap_basis_tensor]
  fin_cases r <;> fin_cases s <;>
    (simp only [tensorCoeffAt]
     norm_num [zsmul_eq_mul, mul_one])


lemma castCoord_mul_basis {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (r s i j : Fin 2) :
    castCoord r s (mulOfTable T (basis n1 n2 i) (basis n1 n2 j)) =
      ((coeffNat T i j r : ℕ) : ZMod (gcdnk n1 n2 r s)) := by
  unfold castCoord
  rw [get_mulOfTable_basis]
  unfold tableCoeff
  rw [ZMod.castHom_apply (n := nk n1 n2 r) (m := gcdnk n1 n2 r s)]
  exact ZMod.cast_natCast (Nat.gcd_dvd_left (nk n1 n2 r) (nk n1 n2 s)) (coeffNat T i j r)

lemma castCoordS_mul_basis {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (r s i j : Fin 2) :
    castCoordS r s (mulOfTable T (basis n1 n2 i) (basis n1 n2 j)) =
      ((coeffNat T i j s : ℕ) : ZMod (gcdnk n1 n2 r s)) := by
  unfold castCoordS
  rw [get_mulOfTable_basis]
  unfold tableCoeff
  rw [ZMod.castHom_apply (n := nk n1 n2 s) (m := gcdnk n1 n2 r s)]
  exact ZMod.cast_natCast (Nat.gcd_dvd_right (nk n1 n2 r) (nk n1 n2 s)) (coeffNat T i j s)

def idEq {n1 n2 : ℕ} (T : CoeffTable n1 n2) (i j k r s : Fin 2) : Bool :=
  ((if k = s then coeffNat T i j r else 0) % gcdnk n1 n2 r s ==
   (if i = r then coeffNat T j k s else 0) % gcdnk n1 n2 r s)

def idOK {n1 n2 : ℕ} (T : CoeffTable n1 n2) : Bool :=
  allFin2 fun i => allFin2 fun j => allFin2 fun k =>
    allFin2 fun r => allFin2 fun s => idEq T i j k r s

lemma idOK_eq_true {n1 n2 : ℕ} (T : CoeffTable n1 n2) :
    idOK T = true ↔ ∀ i j k r s : Fin 2, idEq T i j k r s = true := by
  unfold idOK
  simp only [allFin2_eq_true]

lemma basis_balanced_coord_iff {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k r s : Fin 2) :
    pairTensorMap r s (mulOfTable T (basis n1 n2 i) (basis n1 n2 j) ⊗ₜ[ℤ] basis n1 n2 k) =
      pairTensorMap r s (basis n1 n2 i ⊗ₜ[ℤ] mulOfTable T (basis n1 n2 j) (basis n1 n2 k)) ↔
      idEq T i j k r s = true := by
  rw [pairTensorMap_tmul, pairTensorMap_tmul]
  rw [castCoord_mul_basis, castCoordS_mul_basis, castCoordS_basis, castCoord_basis]
  unfold idEq
  by_cases hks : k = s <;> by_cases hir : i = r
  · rw [if_pos hks, if_pos hks, if_pos hir, if_pos hir, mul_one, one_mul]
    rw [ZMod.natCast_eq_natCast_iff', Nat.beq_eq_true_eq]
  · rw [if_pos hks, if_pos hks, if_neg hir, if_neg hir, mul_one, zero_mul]
    rw [show (0 : ZMod (gcdnk n1 n2 r s)) = ((0 : ℕ) : ZMod (gcdnk n1 n2 r s)) from
      (Nat.cast_zero).symm, ZMod.natCast_eq_natCast_iff', Nat.beq_eq_true_eq, Nat.zero_mod]
  · rw [if_neg hks, if_neg hks, if_pos hir, if_pos hir, mul_zero, one_mul]
    rw [show (0 : ZMod (gcdnk n1 n2 r s)) = ((0 : ℕ) : ZMod (gcdnk n1 n2 r s)) from
      (Nat.cast_zero).symm, ZMod.natCast_eq_natCast_iff', Nat.beq_eq_true_eq, Nat.zero_mod]
  · rw [if_neg hks, if_neg hks, if_neg hir, if_neg hir, mul_zero, zero_mul]
    rw [Nat.beq_eq_true_eq, Nat.zero_mod]
    exact ⟨fun _ => rfl, fun _ => rfl⟩


lemma tensor_eq_zero_of_pairTensorMap_eq_zero {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (t : TensorProduct ℤ (G n1 n2) (G n1 n2))
    (h : ∀ r s : Fin 2, pairTensorMap r s t = 0) : t = 0 := by
  rcases exists_tensorComb t with ⟨c, rfl⟩
  have hdiv : ∀ r s : Fin 2, ((gcdnk n1 n2 r s : ℕ) : ℤ) ∣ tensorCoeffAt c r s := by
    intro r s
    have hm := h r s
    rw [pairTensorMap_tensorComb] at hm
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
  have hterm : ∀ r s : Fin 2,
      tensorCoeffAt c r s • (basis n1 n2 r ⊗ₜ[ℤ] basis n1 n2 s) = 0 := by
    intro r s
    rcases hdiv r s with ⟨q, hq⟩
    rw [hq, mul_comm, ← smul_smul, gcd_zsmul_basis_tensor, smul_zero]
  unfold tensorComb
  rw [show c.c00 • (basis n1 n2 0 ⊗ₜ[ℤ] basis n1 n2 0) = 0 from hterm 0 0,
      show c.c01 • (basis n1 n2 0 ⊗ₜ[ℤ] basis n1 n2 1) = 0 from hterm 0 1,
      show c.c10 • (basis n1 n2 1 ⊗ₜ[ℤ] basis n1 n2 0) = 0 from hterm 1 0,
      show c.c11 • (basis n1 n2 1 ⊗ₜ[ℤ] basis n1 n2 1) = 0 from hterm 1 1]
  abel

lemma tensor_eq_iff_pairTensorMap_eq {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (t1 t2 : TensorProduct ℤ (G n1 n2) (G n1 n2)) :
    t1 = t2 ↔ ∀ r s : Fin 2, pairTensorMap r s t1 = pairTensorMap r s t2 := by
  constructor
  · intro h r s
    rw [h]
  · intro h
    have hz : t1 - t2 = 0 := by
      apply tensor_eq_zero_of_pairTensorMap_eq_zero
      intro r s
      rw [map_sub, h r s, sub_self]
    exact sub_eq_zero.mp hz

noncomputable def tensorRightHom {n1 n2 : ℕ} (z : G n1 n2) :
    G n1 n2 →+ TensorProduct ℤ (G n1 n2) (G n1 n2) where
  toFun x := x ⊗ₜ[ℤ] z
  map_zero' := TensorProduct.zero_tmul (G n1 n2) z
  map_add' x1 x2 := TensorProduct.add_tmul x1 x2 z

noncomputable def tensorLeftHom {n1 n2 : ℕ} (x : G n1 n2) :
    G n1 n2 →+ TensorProduct ℤ (G n1 n2) (G n1 n2) where
  toFun z := x ⊗ₜ[ℤ] z
  map_zero' := TensorProduct.tmul_zero (G n1 n2) x
  map_add' z1 z2 := TensorProduct.tmul_add x z1 z2

lemma tensorRightHom_apply {n1 n2 : ℕ} (z x : G n1 n2) :
    tensorRightHom z x = x ⊗ₜ[ℤ] z := rfl

lemma tensorLeftHom_apply {n1 n2 : ℕ} (x z : G n1 n2) :
    tensorLeftHom x z = x ⊗ₜ[ℤ] z := rfl

lemma evalRight_apply {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) (y x : G n1 n2) :
    evalRight μ y x = μ x y := rfl

def IsBalanced {n1 n2 : ℕ} (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) : Prop :=
  ∀ x y z : G n1 n2, (μ x y) ⊗ₜ[ℤ] z = x ⊗ₜ[ℤ] (μ y z)

lemma balanced_lift_z {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) (i j : Fin 2)
    (h : ∀ k : Fin 2, (μ (basis n1 n2 i) (basis n1 n2 j)) ⊗ₜ[ℤ] basis n1 n2 k =
      basis n1 n2 i ⊗ₜ[ℤ] (μ (basis n1 n2 j) (basis n1 n2 k))) :
    ∀ z : G n1 n2, (μ (basis n1 n2 i) (basis n1 n2 j)) ⊗ₜ[ℤ] z =
      basis n1 n2 i ⊗ₜ[ℤ] (μ (basis n1 n2 j) z) := by
  intro z
  let f : G n1 n2 →+ TensorProduct ℤ (G n1 n2) (G n1 n2) :=
    tensorLeftHom (μ (basis n1 n2 i) (basis n1 n2 j))
  let g : G n1 n2 →+ TensorProduct ℤ (G n1 n2) (G n1 n2) :=
    (tensorLeftHom (basis n1 n2 i)).comp (μ (basis n1 n2 j))
  refine weighted_sum_eq f g z ?_ ?_
  · simpa only [f, g, AddMonoidHom.comp_apply, tensorLeftHom_apply] using h 0
  · simpa only [f, g, AddMonoidHom.comp_apply, tensorLeftHom_apply] using h 1

lemma balanced_lift_y {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) (i : Fin 2)
    (h : ∀ j z, (μ (basis n1 n2 i) (basis n1 n2 j)) ⊗ₜ[ℤ] z =
      basis n1 n2 i ⊗ₜ[ℤ] (μ (basis n1 n2 j) z)) :
    ∀ y z, (μ (basis n1 n2 i) y) ⊗ₜ[ℤ] z =
      basis n1 n2 i ⊗ₜ[ℤ] (μ y z) := by
  intro y z
  let f : G n1 n2 →+ TensorProduct ℤ (G n1 n2) (G n1 n2) :=
    (tensorRightHom z).comp (μ (basis n1 n2 i))
  let g : G n1 n2 →+ TensorProduct ℤ (G n1 n2) (G n1 n2) :=
    (tensorLeftHom (basis n1 n2 i)).comp (evalRight μ z)
  refine weighted_sum_eq f g y ?_ ?_
  · simpa only [f, g, AddMonoidHom.comp_apply, tensorRightHom_apply, tensorLeftHom_apply,
      evalRight_apply] using h 0 z
  · simpa only [f, g, AddMonoidHom.comp_apply, tensorRightHom_apply, tensorLeftHom_apply,
      evalRight_apply] using h 1 z

lemma balanced_lift_x {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2))
    (h : ∀ i y z, (μ (basis n1 n2 i) y) ⊗ₜ[ℤ] z =
      basis n1 n2 i ⊗ₜ[ℤ] (μ y z)) :
    ∀ x y z, (μ x y) ⊗ₜ[ℤ] z = x ⊗ₜ[ℤ] (μ y z) := by
  intro x y z
  let f : G n1 n2 →+ TensorProduct ℤ (G n1 n2) (G n1 n2) :=
    (tensorRightHom z).comp (evalRight μ y)
  let g : G n1 n2 →+ TensorProduct ℤ (G n1 n2) (G n1 n2) :=
    tensorRightHom (μ y z)
  change f x = g x
  refine weighted_sum_eq f g x ?_ ?_
  · simpa only [f, g, AddMonoidHom.comp_apply, tensorRightHom_apply, evalRight_apply] using h 0 y z
  · simpa only [f, g, AddMonoidHom.comp_apply, tensorRightHom_apply, evalRight_apply] using h 1 y z

lemma balanced_of_basis {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2))
    (h : ∀ i j k : Fin 2, (μ (basis n1 n2 i) (basis n1 n2 j)) ⊗ₜ[ℤ] basis n1 n2 k =
      basis n1 n2 i ⊗ₜ[ℤ] (μ (basis n1 n2 j) (basis n1 n2 k))) :
    IsBalanced μ := by
  intro x y z
  apply balanced_lift_x μ
  intro i y' z'
  apply balanced_lift_y μ i
  intro j z''
  apply balanced_lift_z μ i j
  intro k
  exact h i j k

lemma mulOfTable_balanced_iff {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2) :
    IsBalanced (mulOfTable T) ↔ idOK T = true := by
  constructor
  · intro h
    rw [idOK_eq_true]
    intro i j k r s
    apply (basis_balanced_coord_iff T i j k r s).mp
    exact (tensor_eq_iff_pairTensorMap_eq _ _).mp
      (h (basis n1 n2 i) (basis n1 n2 j) (basis n1 n2 k)) r s
  · intro h
    rw [idOK_eq_true] at h
    apply balanced_of_basis
    intro i j k
    apply (tensor_eq_iff_pairTensorMap_eq _ _).mpr
    intro r s
    exact (basis_balanced_coord_iff T i j k r s).mpr (h i j k r s)


def IsComm {n1 n2 : ℕ} (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) : Prop :=
  ∀ x y : G n1 n2, μ x y = μ y x

lemma comm_lift_y {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) (i : Fin 2)
    (h : ∀ j : Fin 2, μ (basis n1 n2 i) (basis n1 n2 j) =
      μ (basis n1 n2 j) (basis n1 n2 i)) :
    ∀ y : G n1 n2, μ (basis n1 n2 i) y = μ y (basis n1 n2 i) := by
  intro y
  let f : G n1 n2 →+ G n1 n2 := μ (basis n1 n2 i)
  let g : G n1 n2 →+ G n1 n2 := evalRight μ (basis n1 n2 i)
  change f y = g y
  refine weighted_sum_eq f g y ?_ ?_
  · simpa only [f, g, evalRight_apply] using h 0
  · simpa only [f, g, evalRight_apply] using h 1

lemma comm_lift_x {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2))
    (h : ∀ i y, μ (basis n1 n2 i) y = μ y (basis n1 n2 i)) :
    ∀ x y : G n1 n2, μ x y = μ y x := by
  intro x y
  let f : G n1 n2 →+ G n1 n2 := evalRight μ y
  let g : G n1 n2 →+ G n1 n2 := μ y
  change f x = g x
  refine weighted_sum_eq f g x ?_ ?_
  · simpa only [f, g, evalRight_apply] using h 0 y
  · simpa only [f, g, evalRight_apply] using h 1 y

def commEq {n1 n2 : ℕ} (T : CoeffTable n1 n2) (i j k : Fin 2) : Bool :=
  (coeffNat T i j k == coeffNat T j i k)

def commOK {n1 n2 : ℕ} (T : CoeffTable n1 n2) : Bool :=
  allFin2 fun i => allFin2 fun j => allFin2 fun k => commEq T i j k

lemma commOK_eq_true {n1 n2 : ℕ} (T : CoeffTable n1 n2) :
    commOK T = true ↔ ∀ i j k : Fin 2, commEq T i j k = true := by
  unfold commOK
  simp only [allFin2_eq_true]

lemma basis_comm_iff {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j k : Fin 2) :
    get (mulOfTable T (basis n1 n2 i) (basis n1 n2 j)) k =
      get (mulOfTable T (basis n1 n2 j) (basis n1 n2 i)) k ↔
      commEq T i j k = true := by
  rw [get_mulOfTable_basis, get_mulOfTable_basis]
  unfold commEq tableCoeff
  rw [ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (coeffNat_lt T i j k), Nat.mod_eq_of_lt (coeffNat_lt T j i k),
    Nat.beq_eq_true_eq]

lemma basis_comm_eq_iff {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2)
    (i j : Fin 2) :
    mulOfTable T (basis n1 n2 i) (basis n1 n2 j) =
      mulOfTable T (basis n1 n2 j) (basis n1 n2 i) ↔
      (commEq T i j 0 = true ∧ commEq T i j 1 = true) := by
  rw [Prod.ext_iff]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨(basis_comm_iff T i j 0).mp h0, (basis_comm_iff T i j 1).mp h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨(basis_comm_iff T i j 0).mpr h0, (basis_comm_iff T i j 1).mpr h1⟩

lemma mulOfTable_comm_iff {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2) :
    IsComm (mulOfTable T) ↔ commOK T = true := by
  constructor
  · intro h
    rw [commOK_eq_true]
    intro i j k
    have hb := h (basis n1 n2 i) (basis n1 n2 j)
    have hcoords := (basis_comm_eq_iff T i j).mp hb
    fin_cases k
    · exact hcoords.1
    · exact hcoords.2
  · intro h
    rw [commOK_eq_true] at h
    apply comm_lift_x
    intro i y
    apply comm_lift_y (mulOfTable T) i
    intro j
    apply (basis_comm_eq_iff T i j).mpr
    exact ⟨h i j 0, h i j 1⟩


lemma zmod_nsmul_eq_zero_iff_dvd {n m : ℕ} [NeZero n] (z : ZMod n) :
    m • z = 0 ↔ n ∣ m * z.val := by
  constructor
  · intro h
    apply (ZMod.natCast_eq_zero_iff (m * z.val) n).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, h]
  · intro h
    rw [nsmul_eq_mul]
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact h

lemma gcd_dvd_mul_of_dvd_mul {n a z : ℕ} (h : n ∣ a * z) :
    n ∣ Nat.gcd n a * z := by
  have hbez := Nat.gcd_eq_gcd_ab n a
  have hInt : (n : ℤ) ∣ (a : ℤ) * (z : ℤ) := by
    rw [← Nat.cast_mul]
    exact Int.natCast_dvd_natCast.mpr h
  have hsum : (n : ℤ) ∣ (n : ℤ) * (Nat.gcdA n a) * (z : ℤ) +
      ((a : ℤ) * (z : ℤ)) * (Nat.gcdB n a) := by
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right (n : ℤ) (Nat.gcdA n a)) (z : ℤ))
      (dvd_mul_of_dvd_left hInt (Nat.gcdB n a))
  have heq : ((Nat.gcd n a : ℕ) : ℤ) * (z : ℤ) =
      (n : ℤ) * (Nat.gcdA n a) * (z : ℤ) +
        ((a : ℤ) * (z : ℤ)) * (Nat.gcdB n a) := by
    rw [hbez]
    ring
  rw [← heq] at hsum
  have hsum' : (n : ℤ) ∣ ((Nat.gcd n a * z : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact hsum
  exact Int.natCast_dvd_natCast.mp hsum' 

lemma gcd_two_dvd_mul_of_dvd {n g2 b z : ℕ} (h1 : n ∣ g2 * z) (h2 : n ∣ b * z) :
    n ∣ Nat.gcd g2 b * z := by
  have hbez := Nat.gcd_eq_gcd_ab g2 b
  have h1I : (n : ℤ) ∣ (g2 : ℤ) * (z : ℤ) := by
    rw [← Nat.cast_mul]
    exact Int.natCast_dvd_natCast.mpr h1
  have h2I : (n : ℤ) ∣ (b : ℤ) * (z : ℤ) := by
    rw [← Nat.cast_mul]
    exact Int.natCast_dvd_natCast.mpr h2
  have hsum : (n : ℤ) ∣ ((g2 : ℤ) * (z : ℤ)) * (Nat.gcdA g2 b) +
      ((b : ℤ) * (z : ℤ)) * (Nat.gcdB g2 b) := by
    exact dvd_add (dvd_mul_of_dvd_left h1I _) (dvd_mul_of_dvd_left h2I _)
  have heq : ((Nat.gcd g2 b : ℕ) : ℤ) * (z : ℤ) =
      ((g2 : ℤ) * (z : ℤ)) * (Nat.gcdA g2 b) +
        ((b : ℤ) * (z : ℤ)) * (Nat.gcdB g2 b) := by
    rw [hbez]
    ring
  rw [← heq] at hsum
  have hsum' : (n : ℤ) ∣ ((Nat.gcd g2 b * z : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact hsum
  exact Int.natCast_dvd_natCast.mp hsum' 

lemma zmod_dvd_val_of_two_kill {n a b : ℕ} [NeZero n] (z : ZMod n)
    (ha : a • z = 0) (hb : b • z = 0) :
    n / Nat.gcd (Nat.gcd n a) b ∣ z.val := by
  have h1 : n ∣ a * z.val := (zmod_nsmul_eq_zero_iff_dvd z).mp ha
  have h2 : n ∣ b * z.val := (zmod_nsmul_eq_zero_iff_dvd z).mp hb
  have h3 : n ∣ Nat.gcd n a * z.val := gcd_dvd_mul_of_dvd_mul h1
  have h4 : n ∣ Nat.gcd (Nat.gcd n a) b * z.val := gcd_two_dvd_mul_of_dvd h3 h2
  set g := Nat.gcd (Nat.gcd n a) b
  have hgn : g ∣ n := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgpos : 0 < g :=
    Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne n)))
  exact (Nat.div_dvd_iff_dvd_mul hgn hgpos).mpr h4


lemma get_mul_kill_left {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) (i j k : Fin 2) :
    nk n1 n2 i • get (μ (basis n1 n2 i) (basis n1 n2 j)) k = 0 := by
  have h0 : μ (nk n1 n2 i • basis n1 n2 i) (basis n1 n2 j) = 0 := by
    rw [nsmul_basis_self, μ.map_zero]
    rfl
  have hns : μ (nk n1 n2 i • basis n1 n2 i) (basis n1 n2 j) =
      nk n1 n2 i • μ (basis n1 n2 i) (basis n1 n2 j) := by
    have hm := μ.map_nsmul (nk n1 n2 i) (basis n1 n2 i)
    have h := congrArg (fun f : G n1 n2 →+ G n1 n2 => f (basis n1 n2 j)) hm
    simpa only [AddMonoidHom.nsmul_apply] using h
  rw [← get_nsmul, ← hns, h0]
  exact get_zero k

lemma get_mul_kill_right {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) (i j k : Fin 2) :
    nk n1 n2 j • get (μ (basis n1 n2 i) (basis n1 n2 j)) k = 0 := by
  have h0 : μ (basis n1 n2 i) (nk n1 n2 j • basis n1 n2 j) = 0 := by
    rw [nsmul_basis_self]
    exact (μ (basis n1 n2 i)).map_zero
  have hns : μ (basis n1 n2 i) (nk n1 n2 j • basis n1 n2 j) =
      nk n1 n2 j • μ (basis n1 n2 i) (basis n1 n2 j) :=
    (μ (basis n1 n2 i)).map_nsmul (nk n1 n2 j) (basis n1 n2 j)
  rw [← get_nsmul, ← hns, h0]
  exact get_zero k

lemma digit_step_dvd {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) (i j k : Fin 2) :
    (nk n1 n2 k / modulus n1 n2 i j k) ∣
      (get (μ (basis n1 n2 i) (basis n1 n2 j)) k).val :=
  zmod_dvd_val_of_two_kill _
    (get_mul_kill_left μ i j k) (get_mul_kill_right μ i j k)

lemma digit_lt {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) (i j k : Fin 2) :
    (get (μ (basis n1 n2 i) (basis n1 n2 j)) k).val /
        (nk n1 n2 k / modulus n1 n2 i j k) < modulus n1 n2 i j k := by
  have hgn : modulus n1 n2 i j k ∣ nk n1 n2 k := modulus_dvd_left_left i j k
  have hstepg : (nk n1 n2 k / modulus n1 n2 i j k) * modulus n1 n2 i j k = nk n1 n2 k :=
    Nat.div_mul_cancel hgn
  apply Nat.div_lt_of_lt_mul
  rw [hstepg]
  exact ZMod.val_lt _

noncomputable def digitOf {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) (i j k : Fin 2) :
    Fin (modulus n1 n2 i j k) :=
  ⟨(get (μ (basis n1 n2 i) (basis n1 n2 j)) k).val /
      (nk n1 n2 k / modulus n1 n2 i j k), digit_lt μ i j k⟩

lemma digitOf_val {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) (i j k : Fin 2) :
    (digitOf μ i j k).val =
      (get (μ (basis n1 n2 i) (basis n1 n2 j)) k).val /
        (nk n1 n2 k / modulus n1 n2 i j k) := rfl

lemma step_mul_digit {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) (i j k : Fin 2) :
    (nk n1 n2 k / modulus n1 n2 i j k) * (digitOf μ i j k).val =
      (get (μ (basis n1 n2 i) (basis n1 n2 j)) k).val := by
  rw [digitOf_val]
  exact Nat.mul_div_cancel' (digit_step_dvd μ i j k)

noncomputable def tableOfMul {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) : CoeffTable n1 n2 where
  c000 := digitOf μ 0 0 0
  c001 := digitOf μ 0 0 1
  c010 := digitOf μ 0 1 0
  c011 := digitOf μ 0 1 1
  c100 := digitOf μ 1 0 0
  c101 := digitOf μ 1 0 1
  c110 := digitOf μ 1 1 0
  c111 := digitOf μ 1 1 1

lemma dig_tableOfMul {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) (i j k : Fin 2) :
    dig (tableOfMul μ) i j k = digitOf μ i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

lemma coeffNat_tableOfMul {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) (i j k : Fin 2) :
    coeffNat (tableOfMul μ) i j k = (get (μ (basis n1 n2 i) (basis n1 n2 j)) k).val := by
  unfold coeffNat
  rw [dig_tableOfMul]
  exact step_mul_digit μ i j k

lemma tableCoeff_tableOfMul {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) (i j k : Fin 2) :
    tableCoeff (tableOfMul μ) i j k = get (μ (basis n1 n2 i) (basis n1 n2 j)) k := by
  unfold tableCoeff
  rw [coeffNat_tableOfMul]
  exact ZMod.natCast_zmod_val _

lemma mulOfTable_tableOfMul_basis {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) (i j : Fin 2) :
    mulOfTable (tableOfMul μ) (basis n1 n2 i) (basis n1 n2 j) =
      μ (basis n1 n2 i) (basis n1 n2 j) := by
  have h0 := get_mulOfTable_basis (tableOfMul μ) i j 0
  have h1 := get_mulOfTable_basis (tableOfMul μ) i j 1
  rw [tableCoeff_tableOfMul] at h0 h1
  exact Prod.ext h0 h1


lemma mulOfTable_tableOfMul_basis_left {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) (i : Fin 2) :
    mulOfTable (tableOfMul μ) (basis n1 n2 i) = μ (basis n1 n2 i) := by
  apply AddMonoidHom.ext
  intro y
  let f : G n1 n2 →+ G n1 n2 := mulOfTable (tableOfMul μ) (basis n1 n2 i)
  let g : G n1 n2 →+ G n1 n2 := μ (basis n1 n2 i)
  change f y = g y
  refine weighted_sum_eq f g y ?_ ?_
  · simpa only [f, g] using mulOfTable_tableOfMul_basis μ i 0
  · simpa only [f, g] using mulOfTable_tableOfMul_basis μ i 1

lemma mulOfTable_tableOfMul {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) :
    mulOfTable (tableOfMul μ) = μ := by
  apply AddMonoidHom.ext
  intro x
  refine weighted_sum_eq (f := mulOfTable (tableOfMul μ)) (g := μ) x ?_ ?_
  · exact mulOfTable_tableOfMul_basis_left μ 0
  · exact mulOfTable_tableOfMul_basis_left μ 1

lemma tableCoeff_tableOfMul_mulOfTable {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (T : CoeffTable n1 n2) (i j k : Fin 2) :
    tableCoeff (tableOfMul (mulOfTable T)) i j k = tableCoeff T i j k := by
  rw [tableCoeff_tableOfMul, get_mulOfTable_basis]

lemma coeffNat_tableOfMul_mulOfTable {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (T : CoeffTable n1 n2) (i j k : Fin 2) :
    coeffNat (tableOfMul (mulOfTable T)) i j k = coeffNat T i j k := by
  have hv := congrArg ZMod.val (tableCoeff_tableOfMul_mulOfTable T i j k)
  rw [val_tableCoeff, val_tableCoeff] at hv
  exact hv

lemma dig_eq_of_coeffNat_eq {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    {T1 T2 : CoeffTable n1 n2}
    (h : ∀ i j k : Fin 2, coeffNat T1 i j k = coeffNat T2 i j k) (i j k : Fin 2) :
    dig T1 i j k = dig T2 i j k := by
  apply Fin.ext
  have hh := h i j k
  unfold coeffNat at hh
  have hsteppos : 0 < nk n1 n2 k / modulus n1 n2 i j k := by
    apply Nat.div_pos
    · exact Nat.le_of_dvd (nk_pos k) (modulus_dvd_left_left i j k)
    · exact modulus_pos i j k
  exact Nat.mul_left_cancel hsteppos hh

lemma coeffTable_ext {n1 n2 : ℕ} {T1 T2 : CoeffTable n1 n2}
    (h000 : T1.c000 = T2.c000) (h001 : T1.c001 = T2.c001)
    (h010 : T1.c010 = T2.c010) (h011 : T1.c011 = T2.c011)
    (h100 : T1.c100 = T2.c100) (h101 : T1.c101 = T2.c101)
    (h110 : T1.c110 = T2.c110) (h111 : T1.c111 = T2.c111) :
    T1 = T2 := by
  cases T1 with
  | mk a000 a001 a010 a011 a100 a101 a110 a111 =>
    cases T2 with
    | mk b000 b001 b010 b011 b100 b101 b110 b111 =>
      dsimp only at h000 h001 h010 h011 h100 h101 h110 h111
      rw [h000, h001, h010, h011, h100, h101, h110, h111]

lemma tableOfMul_mulOfTable {n1 n2 : ℕ} [NeZero n1] [NeZero n2] (T : CoeffTable n1 n2) :
    tableOfMul (mulOfTable T) = T := by
  have hdig : ∀ i j k : Fin 2, dig (tableOfMul (mulOfTable T)) i j k = dig T i j k :=
    dig_eq_of_coeffNat_eq (coeffNat_tableOfMul_mulOfTable T)
  cases T with
  | mk c000 c001 c010 c011 c100 c101 c110 c111 =>
    have h000 := hdig 0 0 0
    have h001 := hdig 0 0 1
    have h010 := hdig 0 1 0
    have h011 := hdig 0 1 1
    have h100 := hdig 1 0 0
    have h101 := hdig 1 0 1
    have h110 := hdig 1 1 0
    have h111 := hdig 1 1 1
    dsimp only [dig] at h000 h001 h010 h011 h100 h101 h110 h111
    exact coeffTable_ext h000 h001 h010 h011 h100 h101 h110 h111

lemma mulOfTable_injective {n1 n2 : ℕ} [NeZero n1] [NeZero n2] :
    Function.Injective (mulOfTable (n1:=n1) (n2:=n2)) := by
  intro T1 T2 h
  have h1 := congrArg tableOfMul h
  rwa [tableOfMul_mulOfTable, tableOfMul_mulOfTable] at h1

lemma mulOfTable_surjective {n1 n2 : ℕ} [NeZero n1] [NeZero n2] :
    Function.Surjective (mulOfTable (n1:=n1) (n2:=n2)) := by
  intro μ
  exact ⟨tableOfMul μ, mulOfTable_tableOfMul μ⟩


def digVal (d000 d001 d010 d011 d100 d101 d110 d111 : ℕ) : Fin 2 → Fin 2 → Fin 2 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => d000
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => d001
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => d010
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => d011
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => d100
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => d101
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => d110
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => d111

def coeffVal (n1 n2 : ℕ) (d000 d001 d010 d011 d100 d101 d110 d111 : ℕ)
    (i j k : Fin 2) : ℕ :=
  (nk n1 n2 k / modulus n1 n2 i j k) *
    digVal d000 d001 d010 d011 d100 d101 d110 d111 i j k

def assocEqC (n1 n2 : ℕ) (c : Fin 2 → Fin 2 → Fin 2 → ℕ) (i j k m : Fin 2) : Bool :=
  ((c i j 0 * c 0 k m + c i j 1 * c 1 k m) % nk n1 n2 m ==
   (c j k 0 * c i 0 m + c j k 1 * c i 1 m) % nk n1 n2 m)

def assocOKC (n1 n2 : ℕ) (c : Fin 2 → Fin 2 → Fin 2 → ℕ) : Bool :=
  allFin2 fun i => allFin2 fun j => allFin2 fun k => allFin2 fun m => assocEqC n1 n2 c i j k m

def assocOKVal (n1 n2 : ℕ) (d000 d001 d010 d011 d100 d101 d110 d111 : ℕ) : Bool :=
  assocOKC n1 n2 (coeffVal n1 n2 d000 d001 d010 d011 d100 d101 d110 d111)

lemma assocOK_eq_val {n1 n2 : ℕ} (T : CoeffTable n1 n2) :
    assocOK T = assocOKVal n1 n2 T.c000.val T.c001.val T.c010.val T.c011.val
      T.c100.val T.c101.val T.c110.val T.c111.val := rfl

def idEqC (n1 n2 : ℕ) (c : Fin 2 → Fin 2 → Fin 2 → ℕ) (i j k r s : Fin 2) : Bool :=
  ((if k = s then c i j r else 0) % gcdnk n1 n2 r s ==
   (if i = r then c j k s else 0) % gcdnk n1 n2 r s)

def idOKC (n1 n2 : ℕ) (c : Fin 2 → Fin 2 → Fin 2 → ℕ) : Bool :=
  allFin2 fun i => allFin2 fun j => allFin2 fun k =>
    allFin2 fun r => allFin2 fun s => idEqC n1 n2 c i j k r s

def idOKVal (n1 n2 : ℕ) (d000 d001 d010 d011 d100 d101 d110 d111 : ℕ) : Bool :=
  idOKC n1 n2 (coeffVal n1 n2 d000 d001 d010 d011 d100 d101 d110 d111)

lemma idOK_eq_val {n1 n2 : ℕ} (T : CoeffTable n1 n2) :
    idOK T = idOKVal n1 n2 T.c000.val T.c001.val T.c010.val T.c011.val
      T.c100.val T.c101.val T.c110.val T.c111.val := rfl

def commEqC (c : Fin 2 → Fin 2 → Fin 2 → ℕ) (i j k : Fin 2) : Bool :=
  (c i j k == c j i k)

def commOKC (c : Fin 2 → Fin 2 → Fin 2 → ℕ) : Bool :=
  allFin2 fun i => allFin2 fun j => allFin2 fun k => commEqC c i j k

def commOKVal (n1 n2 : ℕ) (d000 d001 d010 d011 d100 d101 d110 d111 : ℕ) : Bool :=
  commOKC (coeffVal n1 n2 d000 d001 d010 d011 d100 d101 d110 d111)

lemma commOK_eq_val {n1 n2 : ℕ} (T : CoeffTable n1 n2) :
    commOK T = commOKVal n1 n2 T.c000.val T.c001.val T.c010.val T.c011.val
      T.c100.val T.c101.val T.c110.val T.c111.val := rfl

def sumTo (g : ℕ) (f : ℕ → ℕ) : ℕ :=
  match g with
  | 0 => 0
  | n + 1 => sumTo n f + f n

def countAssocTables (n1 n2 : ℕ) : ℕ :=
  sumTo (modulus n1 n2 0 0 0) fun d000 =>
  sumTo (modulus n1 n2 0 0 1) fun d001 =>
  sumTo (modulus n1 n2 0 1 0) fun d010 =>
  sumTo (modulus n1 n2 0 1 1) fun d011 =>
  sumTo (modulus n1 n2 1 0 0) fun d100 =>
  sumTo (modulus n1 n2 1 0 1) fun d101 =>
  sumTo (modulus n1 n2 1 1 0) fun d110 =>
  sumTo (modulus n1 n2 1 1 1) fun d111 =>
    if assocOKVal n1 n2 d000 d001 d010 d011 d100 d101 d110 d111 then 1 else 0

def countBalancedTables (n1 n2 : ℕ) : ℕ :=
  sumTo (modulus n1 n2 0 0 0) fun d000 =>
  sumTo (modulus n1 n2 0 0 1) fun d001 =>
  sumTo (modulus n1 n2 0 1 0) fun d010 =>
  sumTo (modulus n1 n2 0 1 1) fun d011 =>
  sumTo (modulus n1 n2 1 0 0) fun d100 =>
  sumTo (modulus n1 n2 1 0 1) fun d101 =>
  sumTo (modulus n1 n2 1 1 0) fun d110 =>
  sumTo (modulus n1 n2 1 1 1) fun d111 =>
    if assocOKVal n1 n2 d000 d001 d010 d011 d100 d101 d110 d111 &&
       idOKVal n1 n2 d000 d001 d010 d011 d100 d101 d110 d111 then 1 else 0

def countNoncommBalancedTables (n1 n2 : ℕ) : ℕ :=
  sumTo (modulus n1 n2 0 0 0) fun d000 =>
  sumTo (modulus n1 n2 0 0 1) fun d001 =>
  sumTo (modulus n1 n2 0 1 0) fun d010 =>
  sumTo (modulus n1 n2 0 1 1) fun d011 =>
  sumTo (modulus n1 n2 1 0 0) fun d100 =>
  sumTo (modulus n1 n2 1 0 1) fun d101 =>
  sumTo (modulus n1 n2 1 1 0) fun d110 =>
  sumTo (modulus n1 n2 1 1 1) fun d111 =>
    if assocOKVal n1 n2 d000 d001 d010 d011 d100 d101 d110 d111 &&
       idOKVal n1 n2 d000 d001 d010 d011 d100 d101 d110 d111 &&
       !commOKVal n1 n2 d000 d001 d010 d011 d100 d101 d110 d111 then 1 else 0


noncomputable def coeffTableEquiv (n1 n2 : ℕ) :
    CoeffTable n1 n2 ≃
      (Fin (modulus n1 n2 0 0 0) × Fin (modulus n1 n2 0 0 1) ×
       Fin (modulus n1 n2 0 1 0) × Fin (modulus n1 n2 0 1 1) ×
       Fin (modulus n1 n2 1 0 0) × Fin (modulus n1 n2 1 0 1) ×
       Fin (modulus n1 n2 1 1 0) × Fin (modulus n1 n2 1 1 1)) where
  toFun T := (T.c000, T.c001, T.c010, T.c011, T.c100, T.c101, T.c110, T.c111)
  invFun x :=
    { c000 := x.1, c001 := x.2.1, c010 := x.2.2.1, c011 := x.2.2.2.1,
      c100 := x.2.2.2.2.1, c101 := x.2.2.2.2.2.1, c110 := x.2.2.2.2.2.2.1,
      c111 := x.2.2.2.2.2.2.2 }
  left_inv T := by cases T; rfl
  right_inv x := by rcases x with ⟨a, b, c, d, e, f, g, h⟩; rfl

noncomputable instance coeffTableFintype (n1 n2 : ℕ) : Fintype (CoeffTable n1 n2) :=
  Fintype.ofEquiv _ (coeffTableEquiv n1 n2).symm


open scoped BigOperators

lemma sumTo_eq_range (g : ℕ) (f : ℕ → ℕ) :
    sumTo g f = ∑ i ∈ Finset.range g, f i := by
  induction g with
  | zero => rw [sumTo, Finset.sum_range_zero]
  | succ n ih => rw [sumTo, ih, Finset.sum_range_succ]

lemma sumTo_eq_fin (g : ℕ) (f : ℕ → ℕ) :
    sumTo g f = ∑ i : Fin g, f i.val := by
  rw [sumTo_eq_range, ← Fin.sum_univ_eq_sum_range f g]

lemma nested_sumTo_eq_sum_prod (n1 n2 : ℕ)
    (P : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    sumTo (modulus n1 n2 0 0 0) (fun d000 =>
    sumTo (modulus n1 n2 0 0 1) (fun d001 =>
    sumTo (modulus n1 n2 0 1 0) (fun d010 =>
    sumTo (modulus n1 n2 0 1 1) (fun d011 =>
    sumTo (modulus n1 n2 1 0 0) (fun d100 =>
    sumTo (modulus n1 n2 1 0 1) (fun d101 =>
    sumTo (modulus n1 n2 1 1 0) (fun d110 =>
    sumTo (modulus n1 n2 1 1 1) (fun d111 =>
      P d000 d001 d010 d011 d100 d101 d110 d111)))))))) =
    ∑ x : (Fin (modulus n1 n2 0 0 0) × Fin (modulus n1 n2 0 0 1) ×
       Fin (modulus n1 n2 0 1 0) × Fin (modulus n1 n2 0 1 1) ×
       Fin (modulus n1 n2 1 0 0) × Fin (modulus n1 n2 1 0 1) ×
       Fin (modulus n1 n2 1 1 0) × Fin (modulus n1 n2 1 1 1)),
      P x.1.val x.2.1.val x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.1.val
        x.2.2.2.2.2.1.val x.2.2.2.2.2.2.1.val x.2.2.2.2.2.2.2.val := by
  simp only [sumTo_eq_fin]
  simp only [Fintype.sum_prod_type]

abbrev TableDigits (n1 n2 : ℕ) :=
  Fin (modulus n1 n2 0 0 0) × Fin (modulus n1 n2 0 0 1) ×
  Fin (modulus n1 n2 0 1 0) × Fin (modulus n1 n2 0 1 1) ×
  Fin (modulus n1 n2 1 0 0) × Fin (modulus n1 n2 1 0 1) ×
  Fin (modulus n1 n2 1 1 0) × Fin (modulus n1 n2 1 1 1)

noncomputable def countPred {n1 n2 : ℕ} (P : CoeffTable n1 n2 → Bool) : ℕ :=
  ∑ T : CoeffTable n1 n2, if P T then 1 else 0

lemma countPred_eq_card {n1 n2 : ℕ} (P : CoeffTable n1 n2 → Bool) :
    countPred P = Fintype.card {T : CoeffTable n1 n2 // P T = true} := by
  unfold countPred
  rw [Fintype.card_subtype]
  have h := Finset.sum_boole (R := ℕ)
    (p := fun T : CoeffTable n1 n2 => P T = true) (Finset.univ)
  have h' : (∑ T : CoeffTable n1 n2, if P T = true then (1 : ℕ) else 0) =
      (Finset.univ.filter (fun T => P T = true)).card := by
    simpa only [Nat.cast_id] using h
  rw [← h']

lemma nested_indicator_eq_countPred {n1 n2 : ℕ}
    (P : CoeffTable n1 n2 → Bool)
    (Pv : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (hP : ∀ T : CoeffTable n1 n2,
      P T = Pv T.c000.val T.c001.val T.c010.val T.c011.val
        T.c100.val T.c101.val T.c110.val T.c111.val) :
    sumTo (modulus n1 n2 0 0 0) (fun d000 =>
    sumTo (modulus n1 n2 0 0 1) (fun d001 =>
    sumTo (modulus n1 n2 0 1 0) (fun d010 =>
    sumTo (modulus n1 n2 0 1 1) (fun d011 =>
    sumTo (modulus n1 n2 1 0 0) (fun d100 =>
    sumTo (modulus n1 n2 1 0 1) (fun d101 =>
    sumTo (modulus n1 n2 1 1 0) (fun d110 =>
    sumTo (modulus n1 n2 1 1 1) (fun d111 =>
      if Pv d000 d001 d010 d011 d100 d101 d110 d111 then 1 else 0)))))))) =
    countPred P := by
  rw [nested_sumTo_eq_sum_prod]
  unfold countPred
  let f : TableDigits n1 n2 → ℕ := fun x =>
    if Pv x.1.val x.2.1.val x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.1.val
      x.2.2.2.2.2.1.val x.2.2.2.2.2.2.1.val x.2.2.2.2.2.2.2.val then 1 else 0
  let g : CoeffTable n1 n2 → ℕ := fun T => if P T then 1 else 0
  change (∑ x : TableDigits n1 n2, f x) = ∑ T : CoeffTable n1 n2, g T
  refine Fintype.sum_equiv (coeffTableEquiv n1 n2).symm f g ?_
  intro x
  dsimp only [f, g]
  rw [hP]
  rfl


def countAllTables (n1 n2 : ℕ) : ℕ :=
  sumTo (modulus n1 n2 0 0 0) fun _ =>
  sumTo (modulus n1 n2 0 0 1) fun _ =>
  sumTo (modulus n1 n2 0 1 0) fun _ =>
  sumTo (modulus n1 n2 0 1 1) fun _ =>
  sumTo (modulus n1 n2 1 0 0) fun _ =>
  sumTo (modulus n1 n2 1 0 1) fun _ =>
  sumTo (modulus n1 n2 1 1 0) fun _ =>
  sumTo (modulus n1 n2 1 1 1) fun _ => 1

lemma countAllTables_eq_countPred {n1 n2 : ℕ} :
    countAllTables n1 n2 = countPred (fun _ : CoeffTable n1 n2 => true) := by
  unfold countAllTables
  exact nested_indicator_eq_countPred (fun _ => true)
    (fun _ _ _ _ _ _ _ _ => true) (fun _ => rfl)

lemma countAssocTables_eq_countPred {n1 n2 : ℕ} :
    countAssocTables n1 n2 = countPred (fun T : CoeffTable n1 n2 => assocOK T) := by
  unfold countAssocTables
  exact nested_indicator_eq_countPred (fun T => assocOK T)
    (assocOKVal n1 n2) (fun T => assocOK_eq_val T)

lemma countBalancedTables_eq_countPred {n1 n2 : ℕ} :
    countBalancedTables n1 n2 =
      countPred (fun T : CoeffTable n1 n2 => assocOK T && idOK T) := by
  unfold countBalancedTables
  apply nested_indicator_eq_countPred
    (fun T : CoeffTable n1 n2 => assocOK T && idOK T)
  · intro T
    rw [assocOK_eq_val, idOK_eq_val]

lemma countNoncommBalancedTables_eq_countPred {n1 n2 : ℕ} :
    countNoncommBalancedTables n1 n2 =
      countPred (fun T : CoeffTable n1 n2 => assocOK T && idOK T && !commOK T) := by
  unfold countNoncommBalancedTables
  apply nested_indicator_eq_countPred
    (fun T : CoeffTable n1 n2 => assocOK T && idOK T && !commOK T)
  · intro T
    rw [assocOK_eq_val, idOK_eq_val, commOK_eq_val]


def assocOKResidue (n1 n2 : ℕ) (c000 c001 c010 c011 c100 c101 c110 c111 : ℕ) : Bool :=
  assocOKC n1 n2 (digVal c000 c001 c010 c011 c100 c101 c110 c111)

def idOKResidue (n1 n2 : ℕ) (c000 c001 c010 c011 c100 c101 c110 c111 : ℕ) : Bool :=
  idOKC n1 n2 (digVal c000 c001 c010 c011 c100 c101 c110 c111)

def commOKResidue (n1 n2 : ℕ) (c000 c001 c010 c011 c100 c101 c110 c111 : ℕ) : Bool :=
  commOKC (digVal c000 c001 c010 c011 c100 c101 c110 c111)

lemma assocOKVal_eq_residue (n1 n2 : ℕ)
    (d000 d001 d010 d011 d100 d101 d110 d111 : ℕ) :
    assocOKVal n1 n2 d000 d001 d010 d011 d100 d101 d110 d111 =
      assocOKResidue n1 n2
        ((nk n1 n2 0 / modulus n1 n2 0 0 0) * d000)
        ((nk n1 n2 1 / modulus n1 n2 0 0 1) * d001)
        ((nk n1 n2 0 / modulus n1 n2 0 1 0) * d010)
        ((nk n1 n2 1 / modulus n1 n2 0 1 1) * d011)
        ((nk n1 n2 0 / modulus n1 n2 1 0 0) * d100)
        ((nk n1 n2 1 / modulus n1 n2 1 0 1) * d101)
        ((nk n1 n2 0 / modulus n1 n2 1 1 0) * d110)
        ((nk n1 n2 1 / modulus n1 n2 1 1 1) * d111) := by
  unfold assocOKVal assocOKResidue
  congr 1
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

lemma idOKVal_eq_residue (n1 n2 : ℕ)
    (d000 d001 d010 d011 d100 d101 d110 d111 : ℕ) :
    idOKVal n1 n2 d000 d001 d010 d011 d100 d101 d110 d111 =
      idOKResidue n1 n2
        ((nk n1 n2 0 / modulus n1 n2 0 0 0) * d000)
        ((nk n1 n2 1 / modulus n1 n2 0 0 1) * d001)
        ((nk n1 n2 0 / modulus n1 n2 0 1 0) * d010)
        ((nk n1 n2 1 / modulus n1 n2 0 1 1) * d011)
        ((nk n1 n2 0 / modulus n1 n2 1 0 0) * d100)
        ((nk n1 n2 1 / modulus n1 n2 1 0 1) * d101)
        ((nk n1 n2 0 / modulus n1 n2 1 1 0) * d110)
        ((nk n1 n2 1 / modulus n1 n2 1 1 1) * d111) := by
  unfold idOKVal idOKResidue
  congr 1
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

lemma commOKVal_eq_residue (n1 n2 : ℕ)
    (d000 d001 d010 d011 d100 d101 d110 d111 : ℕ) :
    commOKVal n1 n2 d000 d001 d010 d011 d100 d101 d110 d111 =
      commOKResidue n1 n2
        ((nk n1 n2 0 / modulus n1 n2 0 0 0) * d000)
        ((nk n1 n2 1 / modulus n1 n2 0 0 1) * d001)
        ((nk n1 n2 0 / modulus n1 n2 0 1 0) * d010)
        ((nk n1 n2 1 / modulus n1 n2 0 1 1) * d011)
        ((nk n1 n2 0 / modulus n1 n2 1 0 0) * d100)
        ((nk n1 n2 1 / modulus n1 n2 1 0 1) * d101)
        ((nk n1 n2 0 / modulus n1 n2 1 1 0) * d110)
        ((nk n1 n2 1 / modulus n1 n2 1 1 1) * d111) := by
  unfold commOKVal commOKResidue
  congr 1
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl


def countAssocFast (n1 n2 : ℕ)
    (s000 s001 s010 s011 s100 s101 s110 s111 : ℕ) : ℕ :=
  sumTo (modulus n1 n2 0 0 0) fun t000 =>
  sumTo (modulus n1 n2 0 0 1) fun t001 =>
  sumTo (modulus n1 n2 0 1 0) fun t010 =>
  sumTo (modulus n1 n2 0 1 1) fun t011 =>
  sumTo (modulus n1 n2 1 0 0) fun t100 =>
  sumTo (modulus n1 n2 1 0 1) fun t101 =>
  sumTo (modulus n1 n2 1 1 0) fun t110 =>
  sumTo (modulus n1 n2 1 1 1) fun t111 =>
    if assocOKResidue n1 n2 (s000 * t000) (s001 * t001) (s010 * t010)
      (s011 * t011) (s100 * t100) (s101 * t101) (s110 * t110) (s111 * t111)
    then 1 else 0

def countBalancedFast (n1 n2 : ℕ)
    (s000 s001 s010 s011 s100 s101 s110 s111 : ℕ) : ℕ :=
  sumTo (modulus n1 n2 0 0 0) fun t000 =>
  sumTo (modulus n1 n2 0 0 1) fun t001 =>
  sumTo (modulus n1 n2 0 1 0) fun t010 =>
  sumTo (modulus n1 n2 0 1 1) fun t011 =>
  sumTo (modulus n1 n2 1 0 0) fun t100 =>
  sumTo (modulus n1 n2 1 0 1) fun t101 =>
  sumTo (modulus n1 n2 1 1 0) fun t110 =>
  sumTo (modulus n1 n2 1 1 1) fun t111 =>
    if assocOKResidue n1 n2 (s000 * t000) (s001 * t001) (s010 * t010)
        (s011 * t011) (s100 * t100) (s101 * t101) (s110 * t110) (s111 * t111) &&
       idOKResidue n1 n2 (s000 * t000) (s001 * t001) (s010 * t010)
        (s011 * t011) (s100 * t100) (s101 * t101) (s110 * t110) (s111 * t111)
    then 1 else 0

def countNoncommFast (n1 n2 : ℕ)
    (s000 s001 s010 s011 s100 s101 s110 s111 : ℕ) : ℕ :=
  sumTo (modulus n1 n2 0 0 0) fun t000 =>
  sumTo (modulus n1 n2 0 0 1) fun t001 =>
  sumTo (modulus n1 n2 0 1 0) fun t010 =>
  sumTo (modulus n1 n2 0 1 1) fun t011 =>
  sumTo (modulus n1 n2 1 0 0) fun t100 =>
  sumTo (modulus n1 n2 1 0 1) fun t101 =>
  sumTo (modulus n1 n2 1 1 0) fun t110 =>
  sumTo (modulus n1 n2 1 1 1) fun t111 =>
    if assocOKResidue n1 n2 (s000 * t000) (s001 * t001) (s010 * t010)
        (s011 * t011) (s100 * t100) (s101 * t101) (s110 * t110) (s111 * t111) &&
       idOKResidue n1 n2 (s000 * t000) (s001 * t001) (s010 * t010)
        (s011 * t011) (s100 * t100) (s101 * t101) (s110 * t110) (s111 * t111) &&
       !commOKResidue n1 n2 (s000 * t000) (s001 * t001) (s010 * t010)
        (s011 * t011) (s100 * t100) (s101 * t101) (s110 * t110) (s111 * t111)
    then 1 else 0

lemma countAssocTables_eq_fast (n1 n2 : ℕ)
    (s000 s001 s010 s011 s100 s101 s110 s111 : ℕ)
    (hs000 : nk n1 n2 0 / modulus n1 n2 0 0 0 = s000)
    (hs001 : nk n1 n2 1 / modulus n1 n2 0 0 1 = s001)
    (hs010 : nk n1 n2 0 / modulus n1 n2 0 1 0 = s010)
    (hs011 : nk n1 n2 1 / modulus n1 n2 0 1 1 = s011)
    (hs100 : nk n1 n2 0 / modulus n1 n2 1 0 0 = s100)
    (hs101 : nk n1 n2 1 / modulus n1 n2 1 0 1 = s101)
    (hs110 : nk n1 n2 0 / modulus n1 n2 1 1 0 = s110)
    (hs111 : nk n1 n2 1 / modulus n1 n2 1 1 1 = s111) :
    countAssocTables n1 n2 = countAssocFast n1 n2 s000 s001 s010 s011 s100 s101 s110 s111 := by
  unfold countAssocTables countAssocFast
  simp only [assocOKVal_eq_residue, hs000, hs001, hs010, hs011, hs100, hs101, hs110, hs111]

lemma countBalancedTables_eq_fast (n1 n2 : ℕ)
    (s000 s001 s010 s011 s100 s101 s110 s111 : ℕ)
    (hs000 : nk n1 n2 0 / modulus n1 n2 0 0 0 = s000)
    (hs001 : nk n1 n2 1 / modulus n1 n2 0 0 1 = s001)
    (hs010 : nk n1 n2 0 / modulus n1 n2 0 1 0 = s010)
    (hs011 : nk n1 n2 1 / modulus n1 n2 0 1 1 = s011)
    (hs100 : nk n1 n2 0 / modulus n1 n2 1 0 0 = s100)
    (hs101 : nk n1 n2 1 / modulus n1 n2 1 0 1 = s101)
    (hs110 : nk n1 n2 0 / modulus n1 n2 1 1 0 = s110)
    (hs111 : nk n1 n2 1 / modulus n1 n2 1 1 1 = s111) :
    countBalancedTables n1 n2 =
      countBalancedFast n1 n2 s000 s001 s010 s011 s100 s101 s110 s111 := by
  unfold countBalancedTables countBalancedFast
  simp only [assocOKVal_eq_residue, idOKVal_eq_residue,
    hs000, hs001, hs010, hs011, hs100, hs101, hs110, hs111]

lemma countNoncommFast_compat (n1 n2 : ℕ)
    (s000 s001 s010 s011 s100 s101 s110 s111 : ℕ)
    (hs000 : nk n1 n2 0 / modulus n1 n2 0 0 0 = s000)
    (hs001 : nk n1 n2 1 / modulus n1 n2 0 0 1 = s001)
    (hs010 : nk n1 n2 0 / modulus n1 n2 0 1 0 = s010)
    (hs011 : nk n1 n2 1 / modulus n1 n2 0 1 1 = s011)
    (hs100 : nk n1 n2 0 / modulus n1 n2 1 0 0 = s100)
    (hs101 : nk n1 n2 1 / modulus n1 n2 1 0 1 = s101)
    (hs110 : nk n1 n2 0 / modulus n1 n2 1 1 0 = s110)
    (hs111 : nk n1 n2 1 / modulus n1 n2 1 1 1 = s111) :
    countNoncommBalancedTables n1 n2 =
      countNoncommFast n1 n2 s000 s001 s010 s011 s100 s101 s110 s111 := by
  unfold countNoncommBalancedTables countNoncommFast
  simp only [assocOKVal_eq_residue, idOKVal_eq_residue, commOKVal_eq_residue,
    hs000, hs001, hs010, hs011, hs100, hs101, hs110, hs111]

def assocSpec22 (c000 c001 c010 c011 c100 c101 c110 c111 : ℕ) : Bool :=
  ((((((c000*c000 + c001*c100) % 2 == (c000*c000 + c001*c010) % 2) && ((c000*c001 + c001*c101) % 2 == (c000*c001 + c001*c011) % 2)) && (((c000*c010 + c001*c110) % 2 == (c010*c000 + c011*c010) % 2) && ((c000*c011 + c001*c111) % 2 == (c010*c001 + c011*c011) % 2))) && ((((c010*c000 + c011*c100) % 2 == (c100*c000 + c101*c010) % 2) && ((c010*c001 + c011*c101) % 2 == (c100*c001 + c101*c011) % 2)) && (((c010*c010 + c011*c110) % 2 == (c110*c000 + c111*c010) % 2) && ((c010*c011 + c011*c111) % 2 == (c110*c001 + c111*c011) % 2)))) && (((((c100*c000 + c101*c100) % 2 == (c000*c100 + c001*c110) % 2) && ((c100*c001 + c101*c101) % 2 == (c000*c101 + c001*c111) % 2)) && (((c100*c010 + c101*c110) % 2 == (c010*c100 + c011*c110) % 2) && ((c100*c011 + c101*c111) % 2 == (c010*c101 + c011*c111) % 2))) && ((((c110*c000 + c111*c100) % 2 == (c100*c100 + c101*c110) % 2) && ((c110*c001 + c111*c101) % 2 == (c100*c101 + c101*c111) % 2)) && (((c110*c010 + c111*c110) % 2 == (c110*c100 + c111*c110) % 2) && ((c110*c011 + c111*c111) % 2 == (c110*c101 + c111*c111) % 2)))))

lemma assocOKResidue_eq_spec22 (c000 c001 c010 c011 c100 c101 c110 c111 : ℕ) :
    assocOKResidue 2 2 c000 c001 c010 c011 c100 c101 c110 c111 =
      assocSpec22 c000 c001 c010 c011 c100 c101 c110 c111 := rfl

def assocSpec33 (c000 c001 c010 c011 c100 c101 c110 c111 : ℕ) : Bool :=
  ((((((c000*c000 + c001*c100) % 3 == (c000*c000 + c001*c010) % 3) && ((c000*c001 + c001*c101) % 3 == (c000*c001 + c001*c011) % 3)) && (((c000*c010 + c001*c110) % 3 == (c010*c000 + c011*c010) % 3) && ((c000*c011 + c001*c111) % 3 == (c010*c001 + c011*c011) % 3))) && ((((c010*c000 + c011*c100) % 3 == (c100*c000 + c101*c010) % 3) && ((c010*c001 + c011*c101) % 3 == (c100*c001 + c101*c011) % 3)) && (((c010*c010 + c011*c110) % 3 == (c110*c000 + c111*c010) % 3) && ((c010*c011 + c011*c111) % 3 == (c110*c001 + c111*c011) % 3)))) && (((((c100*c000 + c101*c100) % 3 == (c000*c100 + c001*c110) % 3) && ((c100*c001 + c101*c101) % 3 == (c000*c101 + c001*c111) % 3)) && (((c100*c010 + c101*c110) % 3 == (c010*c100 + c011*c110) % 3) && ((c100*c011 + c101*c111) % 3 == (c010*c101 + c011*c111) % 3))) && ((((c110*c000 + c111*c100) % 3 == (c100*c100 + c101*c110) % 3) && ((c110*c001 + c111*c101) % 3 == (c100*c101 + c101*c111) % 3)) && (((c110*c010 + c111*c110) % 3 == (c110*c100 + c111*c110) % 3) && ((c110*c011 + c111*c111) % 3 == (c110*c101 + c111*c111) % 3)))))

lemma assocOKResidue_eq_spec33 (c000 c001 c010 c011 c100 c101 c110 c111 : ℕ) :
    assocOKResidue 3 3 c000 c001 c010 c011 c100 c101 c110 c111 =
      assocSpec33 c000 c001 c010 c011 c100 c101 c110 c111 := rfl

def assocSpec42 (c000 c001 c010 c011 c100 c101 c110 c111 : ℕ) : Bool :=
  ((((((c000*c000 + c001*c100) % 4 == (c000*c000 + c001*c010) % 4) && ((c000*c001 + c001*c101) % 2 == (c000*c001 + c001*c011) % 2)) && (((c000*c010 + c001*c110) % 4 == (c010*c000 + c011*c010) % 4) && ((c000*c011 + c001*c111) % 2 == (c010*c001 + c011*c011) % 2))) && ((((c010*c000 + c011*c100) % 4 == (c100*c000 + c101*c010) % 4) && ((c010*c001 + c011*c101) % 2 == (c100*c001 + c101*c011) % 2)) && (((c010*c010 + c011*c110) % 4 == (c110*c000 + c111*c010) % 4) && ((c010*c011 + c011*c111) % 2 == (c110*c001 + c111*c011) % 2)))) && (((((c100*c000 + c101*c100) % 4 == (c000*c100 + c001*c110) % 4) && ((c100*c001 + c101*c101) % 2 == (c000*c101 + c001*c111) % 2)) && (((c100*c010 + c101*c110) % 4 == (c010*c100 + c011*c110) % 4) && ((c100*c011 + c101*c111) % 2 == (c010*c101 + c011*c111) % 2))) && ((((c110*c000 + c111*c100) % 4 == (c100*c100 + c101*c110) % 4) && ((c110*c001 + c111*c101) % 2 == (c100*c101 + c101*c111) % 2)) && (((c110*c010 + c111*c110) % 4 == (c110*c100 + c111*c110) % 4) && ((c110*c011 + c111*c111) % 2 == (c110*c101 + c111*c111) % 2)))))

lemma assocOKResidue_eq_spec42 (c000 c001 c010 c011 c100 c101 c110 c111 : ℕ) :
    assocOKResidue 4 2 c000 c001 c010 c011 c100 c101 c110 c111 =
      assocSpec42 c000 c001 c010 c011 c100 c101 c110 c111 := rfl

def assocSpec44 (c000 c001 c010 c011 c100 c101 c110 c111 : ℕ) : Bool :=
  ((((((c000*c000 + c001*c100) % 4 == (c000*c000 + c001*c010) % 4) && ((c000*c001 + c001*c101) % 4 == (c000*c001 + c001*c011) % 4)) && (((c000*c010 + c001*c110) % 4 == (c010*c000 + c011*c010) % 4) && ((c000*c011 + c001*c111) % 4 == (c010*c001 + c011*c011) % 4))) && ((((c010*c000 + c011*c100) % 4 == (c100*c000 + c101*c010) % 4) && ((c010*c001 + c011*c101) % 4 == (c100*c001 + c101*c011) % 4)) && (((c010*c010 + c011*c110) % 4 == (c110*c000 + c111*c010) % 4) && ((c010*c011 + c011*c111) % 4 == (c110*c001 + c111*c011) % 4)))) && (((((c100*c000 + c101*c100) % 4 == (c000*c100 + c001*c110) % 4) && ((c100*c001 + c101*c101) % 4 == (c000*c101 + c001*c111) % 4)) && (((c100*c010 + c101*c110) % 4 == (c010*c100 + c011*c110) % 4) && ((c100*c011 + c101*c111) % 4 == (c010*c101 + c011*c111) % 4))) && ((((c110*c000 + c111*c100) % 4 == (c100*c100 + c101*c110) % 4) && ((c110*c001 + c111*c101) % 4 == (c100*c101 + c101*c111) % 4)) && (((c110*c010 + c111*c110) % 4 == (c110*c100 + c111*c110) % 4) && ((c110*c011 + c111*c111) % 4 == (c110*c101 + c111*c111) % 4)))))

lemma assocOKResidue_eq_spec44 (c000 c001 c010 c011 c100 c101 c110 c111 : ℕ) :
    assocOKResidue 4 4 c000 c001 c010 c011 c100 c101 c110 c111 =
      assocSpec44 c000 c001 c010 c011 c100 c101 c110 c111 := rfl

def assocSpec82 (c000 c001 c010 c011 c100 c101 c110 c111 : ℕ) : Bool :=
  ((((((c000*c000 + c001*c100) % 8 == (c000*c000 + c001*c010) % 8) && ((c000*c001 + c001*c101) % 2 == (c000*c001 + c001*c011) % 2)) && (((c000*c010 + c001*c110) % 8 == (c010*c000 + c011*c010) % 8) && ((c000*c011 + c001*c111) % 2 == (c010*c001 + c011*c011) % 2))) && ((((c010*c000 + c011*c100) % 8 == (c100*c000 + c101*c010) % 8) && ((c010*c001 + c011*c101) % 2 == (c100*c001 + c101*c011) % 2)) && (((c010*c010 + c011*c110) % 8 == (c110*c000 + c111*c010) % 8) && ((c010*c011 + c011*c111) % 2 == (c110*c001 + c111*c011) % 2)))) && (((((c100*c000 + c101*c100) % 8 == (c000*c100 + c001*c110) % 8) && ((c100*c001 + c101*c101) % 2 == (c000*c101 + c001*c111) % 2)) && (((c100*c010 + c101*c110) % 8 == (c010*c100 + c011*c110) % 8) && ((c100*c011 + c101*c111) % 2 == (c010*c101 + c011*c111) % 2))) && ((((c110*c000 + c111*c100) % 8 == (c100*c100 + c101*c110) % 8) && ((c110*c001 + c111*c101) % 2 == (c100*c101 + c101*c111) % 2)) && (((c110*c010 + c111*c110) % 8 == (c110*c100 + c111*c110) % 8) && ((c110*c011 + c111*c111) % 2 == (c110*c101 + c111*c111) % 2)))))

lemma assocOKResidue_eq_spec82 (c000 c001 c010 c011 c100 c101 c110 c111 : ℕ) :
    assocOKResidue 8 2 c000 c001 c010 c011 c100 c101 c110 c111 =
      assocSpec82 c000 c001 c010 c011 c100 c101 c110 c111 := rfl

def assocSpec84 (c000 c001 c010 c011 c100 c101 c110 c111 : ℕ) : Bool :=
  ((((((c000*c000 + c001*c100) % 8 == (c000*c000 + c001*c010) % 8) && ((c000*c001 + c001*c101) % 4 == (c000*c001 + c001*c011) % 4)) && (((c000*c010 + c001*c110) % 8 == (c010*c000 + c011*c010) % 8) && ((c000*c011 + c001*c111) % 4 == (c010*c001 + c011*c011) % 4))) && ((((c010*c000 + c011*c100) % 8 == (c100*c000 + c101*c010) % 8) && ((c010*c001 + c011*c101) % 4 == (c100*c001 + c101*c011) % 4)) && (((c010*c010 + c011*c110) % 8 == (c110*c000 + c111*c010) % 8) && ((c010*c011 + c011*c111) % 4 == (c110*c001 + c111*c011) % 4)))) && (((((c100*c000 + c101*c100) % 8 == (c000*c100 + c001*c110) % 8) && ((c100*c001 + c101*c101) % 4 == (c000*c101 + c001*c111) % 4)) && (((c100*c010 + c101*c110) % 8 == (c010*c100 + c011*c110) % 8) && ((c100*c011 + c101*c111) % 4 == (c010*c101 + c011*c111) % 4))) && ((((c110*c000 + c111*c100) % 8 == (c100*c100 + c101*c110) % 8) && ((c110*c001 + c111*c101) % 4 == (c100*c101 + c101*c111) % 4)) && (((c110*c010 + c111*c110) % 8 == (c110*c100 + c111*c110) % 8) && ((c110*c011 + c111*c111) % 4 == (c110*c101 + c111*c111) % 4)))))

lemma assocOKResidue_eq_spec84 (c000 c001 c010 c011 c100 c101 c110 c111 : ℕ) :
    assocOKResidue 8 4 c000 c001 c010 c011 c100 c101 c110 c111 =
      assocSpec84 c000 c001 c010 c011 c100 c101 c110 c111 := rfl

abbrev Counts := ℕ × ℕ × ℕ × ℕ

def addCounts (a b : Counts) : Counts :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

def sumStep4 (step g : ℕ) (f : ℕ → Counts) : Counts :=
  match g with
  | 0 => (0, 0, 0, 0)
  | n + 1 => addCounts (sumStep4 step n f) (f (step * n))

def census22 : Counts :=
  sumStep4 1 2 fun c000 =>
    sumStep4 1 2 fun c001 =>
      sumStep4 1 2 fun c010 =>
        sumStep4 1 2 fun c011 =>
          sumStep4 1 2 fun c100 =>
            sumStep4 1 2 fun c101 =>
              sumStep4 1 2 fun c110 =>
                sumStep4 1 2 fun c111 =>
                  let ok := assocSpec22 c000 c001 c010 c011 c100 c101 c110 c111
                  (1,
                    if ok then 1 else 0,
                    if ok && idOKResidue 2 2 c000 c001 c010 c011 c100 c101 c110 c111 then 1 else 0,
                    if ok && idOKResidue 2 2 c000 c001 c010 c011 c100 c101 c110 c111 && !commOKResidue 2 2 c000 c001 c010 c011 c100 c101 c110 c111 then 1 else 0)

def census33 : Counts :=
  sumStep4 1 3 fun c000 =>
    sumStep4 1 3 fun c001 =>
      sumStep4 1 3 fun c010 =>
        sumStep4 1 3 fun c011 =>
          sumStep4 1 3 fun c100 =>
            sumStep4 1 3 fun c101 =>
              sumStep4 1 3 fun c110 =>
                sumStep4 1 3 fun c111 =>
                  let ok := assocSpec33 c000 c001 c010 c011 c100 c101 c110 c111
                  (1,
                    if ok then 1 else 0,
                    if ok && idOKResidue 3 3 c000 c001 c010 c011 c100 c101 c110 c111 then 1 else 0,
                    if ok && idOKResidue 3 3 c000 c001 c010 c011 c100 c101 c110 c111 && !commOKResidue 3 3 c000 c001 c010 c011 c100 c101 c110 c111 then 1 else 0)

def census42 : Counts :=
  sumStep4 1 4 fun c000 =>
    sumStep4 1 2 fun c001 =>
      sumStep4 2 2 fun c010 =>
        sumStep4 1 2 fun c011 =>
          sumStep4 2 2 fun c100 =>
            sumStep4 1 2 fun c101 =>
              sumStep4 2 2 fun c110 =>
                sumStep4 1 2 fun c111 =>
                  let ok := assocSpec42 c000 c001 c010 c011 c100 c101 c110 c111
                  (1,
                    if ok then 1 else 0,
                    if ok && idOKResidue 4 2 c000 c001 c010 c011 c100 c101 c110 c111 then 1 else 0,
                    if ok && idOKResidue 4 2 c000 c001 c010 c011 c100 c101 c110 c111 && !commOKResidue 4 2 c000 c001 c010 c011 c100 c101 c110 c111 then 1 else 0)

def census44 : Counts :=
  sumStep4 1 4 fun c000 =>
    sumStep4 1 4 fun c001 =>
      sumStep4 1 4 fun c010 =>
        sumStep4 1 4 fun c011 =>
          sumStep4 1 4 fun c100 =>
            sumStep4 1 4 fun c101 =>
              sumStep4 1 4 fun c110 =>
                sumStep4 1 4 fun c111 =>
                  let ok := assocSpec44 c000 c001 c010 c011 c100 c101 c110 c111
                  (1,
                    if ok then 1 else 0,
                    if ok && idOKResidue 4 4 c000 c001 c010 c011 c100 c101 c110 c111 then 1 else 0,
                    if ok && idOKResidue 4 4 c000 c001 c010 c011 c100 c101 c110 c111 && !commOKResidue 4 4 c000 c001 c010 c011 c100 c101 c110 c111 then 1 else 0)

def census82 : Counts :=
  sumStep4 1 8 fun c000 =>
    sumStep4 1 2 fun c001 =>
      sumStep4 4 2 fun c010 =>
        sumStep4 1 2 fun c011 =>
          sumStep4 4 2 fun c100 =>
            sumStep4 1 2 fun c101 =>
              sumStep4 4 2 fun c110 =>
                sumStep4 1 2 fun c111 =>
                  let ok := assocSpec82 c000 c001 c010 c011 c100 c101 c110 c111
                  (1,
                    if ok then 1 else 0,
                    if ok && idOKResidue 8 2 c000 c001 c010 c011 c100 c101 c110 c111 then 1 else 0,
                    if ok && idOKResidue 8 2 c000 c001 c010 c011 c100 c101 c110 c111 && !commOKResidue 8 2 c000 c001 c010 c011 c100 c101 c110 c111 then 1 else 0)

def census84 : Counts :=
  sumStep4 1 8 fun c000 =>
    sumStep4 1 4 fun c001 =>
      sumStep4 2 4 fun c010 =>
        sumStep4 1 4 fun c011 =>
          sumStep4 2 4 fun c100 =>
            sumStep4 1 4 fun c101 =>
              sumStep4 2 4 fun c110 =>
                sumStep4 1 4 fun c111 =>
                  let ok := assocSpec84 c000 c001 c010 c011 c100 c101 c110 c111
                  (1,
                    if ok then 1 else 0,
                    if ok && idOKResidue 8 4 c000 c001 c010 c011 c100 c101 c110 c111 then 1 else 0,
                    if ok && idOKResidue 8 4 c000 c001 c010 c011 c100 c101 c110 c111 && !commOKResidue 8 4 c000 c001 c010 c011 c100 c101 c110 c111 then 1 else 0)
lemma sumStep4_eq_sumTo_counts (step g : ℕ) (f : ℕ → Counts) :
    sumStep4 step g f =
      (sumTo g fun n => (f (step * n)).1,
       sumTo g fun n => (f (step * n)).2.1,
       sumTo g fun n => (f (step * n)).2.2.1,
       sumTo g fun n => (f (step * n)).2.2.2) := by
  induction g with
  | zero => rfl
  | succ n ih =>
      rw [sumStep4, sumTo, sumTo, sumTo, sumTo, ih]
      rfl

theorem census22_countAll : countAllTables 2 2 = census22.1 := by
  unfold countAllTables census22
  simp only [sumStep4_eq_sumTo_counts]
  norm_num [modulus, nk]

theorem census22_countAssoc : countAssocTables 2 2 = census22.2.1 := by
  rw [countAssocTables_eq_fast 2 2 1 1 1 1 1 1 1 1 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
  unfold countAssocFast census22
  simp only [sumStep4_eq_sumTo_counts]
  simp only [← assocOKResidue_eq_spec22]
  norm_num [modulus, nk]

theorem census22_countBalanced : countBalancedTables 2 2 = census22.2.2.1 := by
  rw [countBalancedTables_eq_fast 2 2 1 1 1 1 1 1 1 1 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
  unfold countBalancedFast census22
  simp only [sumStep4_eq_sumTo_counts]
  simp only [← assocOKResidue_eq_spec22]
  norm_num [modulus, nk]

theorem census22_countNoncomm : countNoncommBalancedTables 2 2 = census22.2.2.2 := by
  rw [countNoncommFast_compat 2 2 1 1 1 1 1 1 1 1 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
  unfold countNoncommFast census22
  simp only [sumStep4_eq_sumTo_counts]
  simp only [← assocOKResidue_eq_spec22]
  norm_num [modulus, nk]

theorem census33_countAll : countAllTables 3 3 = census33.1 := by
  unfold countAllTables census33
  simp only [sumStep4_eq_sumTo_counts]
  norm_num [modulus, nk]

theorem census33_countAssoc : countAssocTables 3 3 = census33.2.1 := by
  rw [countAssocTables_eq_fast 3 3 1 1 1 1 1 1 1 1 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
  unfold countAssocFast census33
  simp only [sumStep4_eq_sumTo_counts]
  simp only [← assocOKResidue_eq_spec33]
  norm_num [modulus, nk]

theorem census33_countBalanced : countBalancedTables 3 3 = census33.2.2.1 := by
  rw [countBalancedTables_eq_fast 3 3 1 1 1 1 1 1 1 1 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
  unfold countBalancedFast census33
  simp only [sumStep4_eq_sumTo_counts]
  simp only [← assocOKResidue_eq_spec33]
  norm_num [modulus, nk]

theorem census33_countNoncomm : countNoncommBalancedTables 3 3 = census33.2.2.2 := by
  rw [countNoncommFast_compat 3 3 1 1 1 1 1 1 1 1 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
  unfold countNoncommFast census33
  simp only [sumStep4_eq_sumTo_counts]
  simp only [← assocOKResidue_eq_spec33]
  norm_num [modulus, nk]

theorem census42_countAll : countAllTables 4 2 = census42.1 := by
  unfold countAllTables census42
  simp only [sumStep4_eq_sumTo_counts]
  norm_num [modulus, nk]

theorem census42_countAssoc : countAssocTables 4 2 = census42.2.1 := by
  rw [countAssocTables_eq_fast 4 2 1 1 2 1 2 1 2 1 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
  unfold countAssocFast census42
  simp only [sumStep4_eq_sumTo_counts]
  simp only [← assocOKResidue_eq_spec42]
  norm_num [modulus, nk]

theorem census42_countBalanced : countBalancedTables 4 2 = census42.2.2.1 := by
  rw [countBalancedTables_eq_fast 4 2 1 1 2 1 2 1 2 1 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
  unfold countBalancedFast census42
  simp only [sumStep4_eq_sumTo_counts]
  simp only [← assocOKResidue_eq_spec42]
  norm_num [modulus, nk]

theorem census42_countNoncomm : countNoncommBalancedTables 4 2 = census42.2.2.2 := by
  rw [countNoncommFast_compat 4 2 1 1 2 1 2 1 2 1 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
  unfold countNoncommFast census42
  simp only [sumStep4_eq_sumTo_counts]
  simp only [← assocOKResidue_eq_spec42]
  norm_num [modulus, nk]

theorem census44_countAll : countAllTables 4 4 = census44.1 := by
  unfold countAllTables census44
  simp only [sumStep4_eq_sumTo_counts]
  norm_num [modulus, nk]

theorem census44_countAssoc : countAssocTables 4 4 = census44.2.1 := by
  rw [countAssocTables_eq_fast 4 4 1 1 1 1 1 1 1 1 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
  unfold countAssocFast census44
  simp only [sumStep4_eq_sumTo_counts]
  simp only [← assocOKResidue_eq_spec44]
  norm_num [modulus, nk]

theorem census44_countBalanced : countBalancedTables 4 4 = census44.2.2.1 := by
  rw [countBalancedTables_eq_fast 4 4 1 1 1 1 1 1 1 1 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
  unfold countBalancedFast census44
  simp only [sumStep4_eq_sumTo_counts]
  simp only [← assocOKResidue_eq_spec44]
  norm_num [modulus, nk]

theorem census44_countNoncomm : countNoncommBalancedTables 4 4 = census44.2.2.2 := by
  rw [countNoncommFast_compat 4 4 1 1 1 1 1 1 1 1 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
  unfold countNoncommFast census44
  simp only [sumStep4_eq_sumTo_counts]
  simp only [← assocOKResidue_eq_spec44]
  norm_num [modulus, nk]

theorem census82_countAll : countAllTables 8 2 = census82.1 := by
  unfold countAllTables census82
  simp only [sumStep4_eq_sumTo_counts]
  norm_num [modulus, nk]

theorem census82_countAssoc : countAssocTables 8 2 = census82.2.1 := by
  rw [countAssocTables_eq_fast 8 2 1 1 4 1 4 1 4 1 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
  unfold countAssocFast census82
  simp only [sumStep4_eq_sumTo_counts]
  simp only [← assocOKResidue_eq_spec82]
  norm_num [modulus, nk]

theorem census82_countBalanced : countBalancedTables 8 2 = census82.2.2.1 := by
  rw [countBalancedTables_eq_fast 8 2 1 1 4 1 4 1 4 1 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
  unfold countBalancedFast census82
  simp only [sumStep4_eq_sumTo_counts]
  simp only [← assocOKResidue_eq_spec82]
  norm_num [modulus, nk]

theorem census82_countNoncomm : countNoncommBalancedTables 8 2 = census82.2.2.2 := by
  rw [countNoncommFast_compat 8 2 1 1 4 1 4 1 4 1 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
  unfold countNoncommFast census82
  simp only [sumStep4_eq_sumTo_counts]
  simp only [← assocOKResidue_eq_spec82]
  norm_num [modulus, nk]

theorem census84_countAll : countAllTables 8 4 = census84.1 := by
  unfold countAllTables census84
  simp only [sumStep4_eq_sumTo_counts]
  norm_num [modulus, nk]

theorem census84_countAssoc : countAssocTables 8 4 = census84.2.1 := by
  rw [countAssocTables_eq_fast 8 4 1 1 2 1 2 1 2 1 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
  unfold countAssocFast census84
  simp only [sumStep4_eq_sumTo_counts]
  simp only [← assocOKResidue_eq_spec84]
  norm_num [modulus, nk]

theorem census84_countBalanced : countBalancedTables 8 4 = census84.2.2.1 := by
  rw [countBalancedTables_eq_fast 8 4 1 1 2 1 2 1 2 1 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
  unfold countBalancedFast census84
  simp only [sumStep4_eq_sumTo_counts]
  simp only [← assocOKResidue_eq_spec84]
  norm_num [modulus, nk]

theorem census84_countNoncomm : countNoncommBalancedTables 8 4 = census84.2.2.2 := by
  rw [countNoncommFast_compat 8 4 1 1 2 1 2 1 2 1 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
  unfold countNoncommFast census84
  simp only [sumStep4_eq_sumTo_counts]
  simp only [← assocOKResidue_eq_spec84]
  norm_num [modulus, nk]


-- Soundness: the enumeration is over all Z-bilinear multiplications.
def IsAssoc {n1 n2 : ℕ} (μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2)) : Prop :=
  ∀ x y z : G n1 n2, μ (μ x y) z = μ x (μ y z)

lemma mulOfTable_assoc_iff' {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (T : CoeffTable n1 n2) :
    IsAssoc (mulOfTable T) ↔ assocOK T = true := by
  unfold IsAssoc
  exact mulOfTable_assoc_iff T

noncomputable def mulEquivCoeffTable (n1 n2 : ℕ) [NeZero n1] [NeZero n2] :
    CoeffTable n1 n2 ≃ (G n1 n2 →+ (G n1 n2 →+ G n1 n2)) :=
  Equiv.ofBijective (mulOfTable (n1 := n1) (n2 := n2))
    ⟨mulOfTable_injective, mulOfTable_surjective⟩

noncomputable instance mulHomFintype (n1 n2 : ℕ) [NeZero n1] [NeZero n2] :
    Fintype (G n1 n2 →+ (G n1 n2 →+ G n1 n2)) :=
  Fintype.ofEquiv (CoeffTable n1 n2) (mulEquivCoeffTable n1 n2)

noncomputable def subtypeEquivAux {α β : Type*} (e : α ≃ β)
    (P : α → Prop) (Q : β → Prop) (h : ∀ a, P a ↔ Q (e a)) :
    {a // P a} ≃ {b // Q b} where
  toFun a := ⟨e a.1, (h a.1).mp a.2⟩
  invFun b := ⟨e.symm b.1, (h (e.symm b.1)).mpr (by simpa using b.2)⟩
  left_inv a := by apply Subtype.ext; exact e.symm_apply_apply a.1
  right_inv b := by apply Subtype.ext; exact e.apply_symm_apply b.1

noncomputable def subtypeTrueEquiv (α : Type*) :
    α ≃ {a : α // (fun _ : α => true) a = true} where
  toFun a := ⟨a, rfl⟩
  invFun a := a.1
  left_inv a := rfl
  right_inv a := by rcases a with ⟨a, h⟩; rfl

noncomputable def countBilinear (n1 n2 : ℕ) [NeZero n1] [NeZero n2] : ℕ :=
  Fintype.card (G n1 n2 →+ (G n1 n2 →+ G n1 n2))

noncomputable def countAssocMul (n1 n2 : ℕ) [NeZero n1] [NeZero n2] : ℕ := by
  classical
  exact Fintype.card {μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2) // IsAssoc μ}

noncomputable def countBalancedMul (n1 n2 : ℕ) [NeZero n1] [NeZero n2] : ℕ := by
  classical
  exact Fintype.card {μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2) //
    IsAssoc μ ∧ IsBalanced μ}

noncomputable def countNoncommBalancedMul (n1 n2 : ℕ) [NeZero n1] [NeZero n2] : ℕ := by
  classical
  exact Fintype.card {μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2) //
    IsAssoc μ ∧ IsBalanced μ ∧ ¬ IsComm μ}

lemma countBilinear_eq_countAllTables (n1 n2 : ℕ) [NeZero n1] [NeZero n2] :
    countBilinear n1 n2 = countAllTables n1 n2 := by
  unfold countBilinear
  rw [← Fintype.card_congr (mulEquivCoeffTable n1 n2)]
  rw [countAllTables_eq_countPred, countPred_eq_card]
  exact Fintype.card_congr (subtypeTrueEquiv (CoeffTable n1 n2))

lemma countAssocMul_eq_countAssocTables (n1 n2 : ℕ) [NeZero n1] [NeZero n2] :
    countAssocMul n1 n2 = countAssocTables n1 n2 := by
  classical
  unfold countAssocMul
  rw [countAssocTables_eq_countPred, countPred_eq_card]
  exact Fintype.card_congr (subtypeEquivAux (mulEquivCoeffTable n1 n2)
    (fun T : CoeffTable n1 n2 => assocOK T = true)
    (fun μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2) => IsAssoc μ)
    (fun T => (mulOfTable_assoc_iff' T).symm)).symm

lemma countBalancedMul_eq_countBalancedTables (n1 n2 : ℕ) [NeZero n1] [NeZero n2] :
    countBalancedMul n1 n2 = countBalancedTables n1 n2 := by
  classical
  -- subtype {assoc and balanced} is equivalent to {assocOK and idOK}
  unfold countBalancedMul
  rw [countBalancedTables_eq_countPred, countPred_eq_card]
  let e := mulEquivCoeffTable n1 n2
  refine Fintype.card_congr ?_
  refine (subtypeEquivAux e
    (fun T : CoeffTable n1 n2 => (assocOK T && idOK T) = true)
    (fun μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2) => IsAssoc μ ∧ IsBalanced μ)
    ?_).symm
  intro T
  change (assocOK T && idOK T) = true ↔
    IsAssoc (mulOfTable T) ∧ IsBalanced (mulOfTable T)
  rw [Bool.and_eq_true, mulOfTable_assoc_iff', mulOfTable_balanced_iff]

-- Boolean characterization of the noncommutative balanced predicate.
lemma noncommBool_iff {n1 n2 : ℕ} (T : CoeffTable n1 n2) :
    (assocOK T && idOK T && !commOK T) = true ↔
      (assocOK T = true ∧ idOK T = true ∧ commOK T = false) := by
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  simp only [and_assoc]

lemma countNoncommBalancedMul_eq_countNoncomm (n1 n2 : ℕ) [NeZero n1] [NeZero n2] :
    countNoncommBalancedMul n1 n2 = countNoncommBalancedTables n1 n2 := by
  classical
  unfold countNoncommBalancedMul
  rw [countNoncommBalancedTables_eq_countPred, countPred_eq_card]
  let e := mulEquivCoeffTable n1 n2
  refine Fintype.card_congr ?_
  refine (subtypeEquivAux e
    (fun T : CoeffTable n1 n2 => (assocOK T && idOK T && !commOK T) = true)
    (fun μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2) =>
      IsAssoc μ ∧ IsBalanced μ ∧ ¬ IsComm μ) ?_).symm
  intro T
  change (assocOK T && idOK T && !commOK T) = true ↔
    IsAssoc (mulOfTable T) ∧ IsBalanced (mulOfTable T) ∧ ¬ IsComm (mulOfTable T)
  rw [noncommBool_iff, mulOfTable_assoc_iff', mulOfTable_balanced_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    intro hc
    have hct : commOK T = true := (mulOfTable_comm_iff T).mp hc
    rw [h3] at hct
    exact Bool.noConfusion hct
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    cases hc : commOK T with
    | false => rfl
    | true => exact (h3 ((mulOfTable_comm_iff T).mpr hc)).elim

set_option maxHeartbeats 0 in
theorem census22_val : census22 = (256, 28, 1, 0) := rfl
set_option maxHeartbeats 0 in
theorem census33_val : census33 = (6561, 121, 1, 0) := rfl
set_option maxHeartbeats 0 in
theorem census42_val : census42 = (512, 60, 2, 0) := rfl
set_option maxHeartbeats 0 in
theorem census44_val : census44 = (65536, 616, 1, 0) := rfl
set_option maxHeartbeats 0 in
theorem census82_val : census82 = (1024, 120, 4, 0) := rfl
set_option maxHeartbeats 0 in
theorem census84_val : census84 = (131072, 1376, 2, 0) := rfl

lemma zeroNoncomm_of_count {n1 n2 : ℕ} [NeZero n1] [NeZero n2]
    (h : countNoncommBalancedTables n1 n2 = 0) :
    ∀ μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2),
      IsAssoc μ → IsBalanced μ → IsComm μ := by
  classical
  intro μ hA hB
  obtain ⟨T, rfl⟩ := mulOfTable_surjective μ
  have hAc : assocOK T = true := (mulOfTable_assoc_iff' T).mp hA
  have hBc : idOK T = true := (mulOfTable_balanced_iff T).mp hB
  by_contra hC
  have hC' : ¬ IsComm (mulOfTable T) := hC
  have hCf : commOK T = false := by
    cases h : commOK T with
    | false => rfl
    | true => exact absurd ((mulOfTable_comm_iff T).mpr h) hC'
  have hpred : (assocOK T && idOK T && !commOK T) = true := by
    rw [noncommBool_iff]
    exact ⟨hAc, hBc, hCf⟩
  have hcard : Fintype.card {T : CoeffTable n1 n2 //
      (assocOK T && idOK T && !commOK T) = true} = 0 := by
    rw [← countPred_eq_card, ← countNoncommBalancedTables_eq_countPred]
    exact h
  have hE : IsEmpty {T : CoeffTable n1 n2 //
      (assocOK T && idOK T && !commOK T) = true} :=
    Fintype.card_eq_zero_iff.mp hcard
  exact hE.false (⟨T, hpred⟩ : {T : CoeffTable n1 n2 //
      (assocOK T && idOK T && !commOK T) = true})

-- test all group count lemmas generated similarly

lemma counts22 : countBilinear 2 2 = census22.1 ∧
    countAssocMul 2 2 = census22.2.1 ∧
    countBalancedMul 2 2 = census22.2.2.1 ∧
    countNoncommBalancedMul 2 2 = census22.2.2.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [countBilinear_eq_countAllTables, census22_countAll]
  · rw [countAssocMul_eq_countAssocTables, census22_countAssoc]
  · rw [countBalancedMul_eq_countBalancedTables, census22_countBalanced]
  · rw [countNoncommBalancedMul_eq_countNoncomm, census22_countNoncomm]

lemma counts33 : countBilinear 3 3 = census33.1 ∧
    countAssocMul 3 3 = census33.2.1 ∧
    countBalancedMul 3 3 = census33.2.2.1 ∧
    countNoncommBalancedMul 3 3 = census33.2.2.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [countBilinear_eq_countAllTables, census33_countAll]
  · rw [countAssocMul_eq_countAssocTables, census33_countAssoc]
  · rw [countBalancedMul_eq_countBalancedTables, census33_countBalanced]
  · rw [countNoncommBalancedMul_eq_countNoncomm, census33_countNoncomm]

lemma counts42 : countBilinear 4 2 = census42.1 ∧
    countAssocMul 4 2 = census42.2.1 ∧
    countBalancedMul 4 2 = census42.2.2.1 ∧
    countNoncommBalancedMul 4 2 = census42.2.2.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [countBilinear_eq_countAllTables, census42_countAll]
  · rw [countAssocMul_eq_countAssocTables, census42_countAssoc]
  · rw [countBalancedMul_eq_countBalancedTables, census42_countBalanced]
  · rw [countNoncommBalancedMul_eq_countNoncomm, census42_countNoncomm]

lemma counts44 : countBilinear 4 4 = census44.1 ∧
    countAssocMul 4 4 = census44.2.1 ∧
    countBalancedMul 4 4 = census44.2.2.1 ∧
    countNoncommBalancedMul 4 4 = census44.2.2.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [countBilinear_eq_countAllTables, census44_countAll]
  · rw [countAssocMul_eq_countAssocTables, census44_countAssoc]
  · rw [countBalancedMul_eq_countBalancedTables, census44_countBalanced]
  · rw [countNoncommBalancedMul_eq_countNoncomm, census44_countNoncomm]

lemma counts82 : countBilinear 8 2 = census82.1 ∧
    countAssocMul 8 2 = census82.2.1 ∧
    countBalancedMul 8 2 = census82.2.2.1 ∧
    countNoncommBalancedMul 8 2 = census82.2.2.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [countBilinear_eq_countAllTables, census82_countAll]
  · rw [countAssocMul_eq_countAssocTables, census82_countAssoc]
  · rw [countBalancedMul_eq_countBalancedTables, census82_countBalanced]
  · rw [countNoncommBalancedMul_eq_countNoncomm, census82_countNoncomm]

lemma counts84 : countBilinear 8 4 = census84.1 ∧
    countAssocMul 8 4 = census84.2.1 ∧
    countBalancedMul 8 4 = census84.2.2.1 ∧
    countNoncommBalancedMul 8 4 = census84.2.2.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [countBilinear_eq_countAllTables, census84_countAll]
  · rw [countAssocMul_eq_countAssocTables, census84_countAssoc]
  · rw [countBalancedMul_eq_countBalancedTables, census84_countBalanced]
  · rw [countNoncommBalancedMul_eq_countNoncomm, census84_countNoncomm]


def CensusRow (n1 n2 : ℕ) [NeZero n1] [NeZero n2]
    (total assoc bal noncomm : ℕ) : Prop :=
  countBilinear n1 n2 = total ∧
    countAssocMul n1 n2 = assoc ∧
    countBalancedMul n1 n2 = bal ∧
    countNoncommBalancedMul n1 n2 = noncomm

lemma censusRow22 : CensusRow 2 2 256 28 1 0 := by
  unfold CensusRow
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [countBilinear_eq_countAllTables, census22_countAll, census22_val]
  · rw [countAssocMul_eq_countAssocTables, census22_countAssoc, census22_val]
  · rw [countBalancedMul_eq_countBalancedTables, census22_countBalanced, census22_val]
  · rw [countNoncommBalancedMul_eq_countNoncomm, census22_countNoncomm, census22_val]

lemma censusRow33 : CensusRow 3 3 6561 121 1 0 := by
  unfold CensusRow
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [countBilinear_eq_countAllTables, census33_countAll, census33_val]
  · rw [countAssocMul_eq_countAssocTables, census33_countAssoc, census33_val]
  · rw [countBalancedMul_eq_countBalancedTables, census33_countBalanced, census33_val]
  · rw [countNoncommBalancedMul_eq_countNoncomm, census33_countNoncomm, census33_val]

lemma censusRow42 : CensusRow 4 2 512 60 2 0 := by
  unfold CensusRow
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [countBilinear_eq_countAllTables, census42_countAll, census42_val]
  · rw [countAssocMul_eq_countAssocTables, census42_countAssoc, census42_val]
  · rw [countBalancedMul_eq_countBalancedTables, census42_countBalanced, census42_val]
  · rw [countNoncommBalancedMul_eq_countNoncomm, census42_countNoncomm, census42_val]

lemma censusRow44 : CensusRow 4 4 65536 616 1 0 := by
  unfold CensusRow
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [countBilinear_eq_countAllTables, census44_countAll, census44_val]
  · rw [countAssocMul_eq_countAssocTables, census44_countAssoc, census44_val]
  · rw [countBalancedMul_eq_countBalancedTables, census44_countBalanced, census44_val]
  · rw [countNoncommBalancedMul_eq_countNoncomm, census44_countNoncomm, census44_val]

lemma censusRow82 : CensusRow 8 2 1024 120 4 0 := by
  unfold CensusRow
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [countBilinear_eq_countAllTables, census82_countAll, census82_val]
  · rw [countAssocMul_eq_countAssocTables, census82_countAssoc, census82_val]
  · rw [countBalancedMul_eq_countBalancedTables, census82_countBalanced, census82_val]
  · rw [countNoncommBalancedMul_eq_countNoncomm, census82_countNoncomm, census82_val]

lemma censusRow84 : CensusRow 8 4 131072 1376 2 0 := by
  unfold CensusRow
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [countBilinear_eq_countAllTables, census84_countAll, census84_val]
  · rw [countAssocMul_eq_countAssocTables, census84_countAssoc, census84_val]
  · rw [countBalancedMul_eq_countBalancedTables, census84_countBalanced, census84_val]
  · rw [countNoncommBalancedMul_eq_countNoncomm, census84_countNoncomm, census84_val]

def CensusCommutativeSix : Prop :=
  ∀ (n1 n2 : ℕ) [NeZero n1] [NeZero n2],
    ((n1 = 2 ∧ n2 = 2) ∨ (n1 = 3 ∧ n2 = 3) ∨ (n1 = 4 ∧ n2 = 2) ∨
      (n1 = 4 ∧ n2 = 4) ∨ (n1 = 8 ∧ n2 = 2) ∨ (n1 = 8 ∧ n2 = 4)) →
    ∀ μ : G n1 n2 →+ (G n1 n2 →+ G n1 n2),
      IsAssoc μ → IsBalanced μ → IsComm μ

lemma census_commutative_six : CensusCommutativeSix := by
  unfold CensusCommutativeSix
  have h22 : countNoncommBalancedTables 2 2 = 0 := by
    rw [census22_countNoncomm, census22_val]
  have h33 : countNoncommBalancedTables 3 3 = 0 := by
    rw [census33_countNoncomm, census33_val]
  have h42 : countNoncommBalancedTables 4 2 = 0 := by
    rw [census42_countNoncomm, census42_val]
  have h44 : countNoncommBalancedTables 4 4 = 0 := by
    rw [census44_countNoncomm, census44_val]
  have h82 : countNoncommBalancedTables 8 2 = 0 := by
    rw [census82_countNoncomm, census82_val]
  have h84 : countNoncommBalancedTables 8 4 = 0 := by
    rw [census84_countNoncomm, census84_val]
  intro n1 n2 _ _ hn μ hA hB
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact zeroNoncomm_of_count h22 μ hA hB
  · exact zeroNoncomm_of_count h33 μ hA hB
  · exact zeroNoncomm_of_count h42 μ hA hB
  · exact zeroNoncomm_of_count h44 μ hA hB
  · exact zeroNoncomm_of_count h82 μ hA hB
  · exact zeroNoncomm_of_count h84 μ hA hB

/-- Proposition `prop:finite-census` of the paper. -/
theorem prop_finite_census :
    CensusRow 2 2 256 28 1 0 ∧
    CensusRow 3 3 6561 121 1 0 ∧
    CensusRow 4 2 512 60 2 0 ∧
    CensusRow 4 4 65536 616 1 0 ∧
    CensusRow 8 2 1024 120 4 0 ∧
    CensusRow 8 4 131072 1376 2 0 ∧
    (256 + 6561 + 512 + 65536 + 1024 + 131072 = 204961) ∧
    (28 + 121 + 60 + 616 + 120 + 1376 = 2321) ∧
    (1 + 1 + 2 + 1 + 4 + 2 = 11) ∧
    CensusCommutativeSix := by
  refine ⟨censusRow22, censusRow33, censusRow42, censusRow44, censusRow82,
    censusRow84, by norm_num, by norm_num, by norm_num, census_commutative_six⟩

end FiniteCensus
end BalancedTensorRing
end Zpd
