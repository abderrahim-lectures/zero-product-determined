import Research.Zpd.MultilinearNullstellensatzAllD

open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

/-!
# Degree-4 multilinear Nullstellensatz rigidity on `M_3(F)` — P30

Over an arbitrary field `F` (all characteristics), for all `f g : P4 F`
(`P4 F = Equiv.Perm (Fin 4) → F`), zero-set inclusion
`ZP4d 3 f ⊆ ZP4d 3 g` implies `g = lam • f` for some `lam : F`.
Consequences: `W_M3 F f = F f` (`W_M3_eq_span`), `PI34_eq_bot`
(`PI_{3,4} = 0`), and the constructive separator `P4d_three_separator`.
The proof follows P15 (17 integer pair templates, support graph, and
degree-3 contractions `x_j = 1` using `P3d_nullstellensatz_ZP3d`).
-/

namespace Zpd

/-! ## Integer 3x3 matrix arithmetic -/

structure IM3 where
  e00 : Int
  e01 : Int
  e02 : Int
  e10 : Int
  e11 : Int
  e12 : Int
  e20 : Int
  e21 : Int
  e22 : Int

def IM3.mul (A B : IM3) : IM3 :=
  ⟨A.e00*B.e00 + A.e01*B.e10 + A.e02*B.e20,
   A.e00*B.e01 + A.e01*B.e11 + A.e02*B.e21,
   A.e00*B.e02 + A.e01*B.e12 + A.e02*B.e22,
   A.e10*B.e00 + A.e11*B.e10 + A.e12*B.e20,
   A.e10*B.e01 + A.e11*B.e11 + A.e12*B.e21,
   A.e10*B.e02 + A.e11*B.e12 + A.e12*B.e22,
   A.e20*B.e00 + A.e21*B.e10 + A.e22*B.e20,
   A.e20*B.e01 + A.e21*B.e11 + A.e22*B.e21,
   A.e20*B.e02 + A.e21*B.e12 + A.e22*B.e22⟩

def IM3.zero : IM3 := ⟨0,0,0,0,0,0,0,0,0⟩
def IM3.neg (A : IM3) : IM3 :=
  ⟨-A.e00, -A.e01, -A.e02, -A.e10, -A.e11, -A.e12, -A.e20, -A.e21, -A.e22⟩
def IM3.sub (A B : IM3) : IM3 :=
  ⟨A.e00-B.e00, A.e01-B.e01, A.e02-B.e02, A.e10-B.e10, A.e11-B.e11,
   A.e12-B.e12, A.e20-B.e20, A.e21-B.e21, A.e22-B.e22⟩

def mk4 (a b c d : IM3) : Fin 4 → IM3 := fun i =>
  match i with
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨_, _⟩ => d

abbrev Tup4 := Fin 4 × Fin 4 × Fin 4 × Fin 4

def tupOf4 (σ : Equiv.Perm (Fin 4)) : Tup4 := (σ 0, σ 1, σ 2, σ 3)

def permList4 : List (Equiv.Perm (Fin 4)) := permsOfList (List.finRange 4)

theorem permList4_nodup : permList4.Nodup := by
  unfold permList4
  apply nodup_permsOfList
  exact List.nodup_finRange 4

theorem permList4_mem (σ : Equiv.Perm (Fin 4)) : σ ∈ permList4 := by
  unfold permList4
  rw [mem_permsOfList_iff]
  intro x _
  exact List.mem_finRange x

def e4 : Fin 24 ≃ Equiv.Perm (Fin 4) :=
  List.Nodup.getEquivOfForallMemList permList4 permList4_nodup permList4_mem

def wlist : Fin 24 → Tup4 := fun i => tupOf4 (e4 i)

def wlistE : Fin 24 → Tup4 := ![
  ((0 : Fin 4), (1 : Fin 4), (2 : Fin 4), (3 : Fin 4)),
  ((0 : Fin 4), (1 : Fin 4), (3 : Fin 4), (2 : Fin 4)),
  ((0 : Fin 4), (2 : Fin 4), (1 : Fin 4), (3 : Fin 4)),
  ((0 : Fin 4), (2 : Fin 4), (3 : Fin 4), (1 : Fin 4)),
  ((0 : Fin 4), (3 : Fin 4), (2 : Fin 4), (1 : Fin 4)),
  ((0 : Fin 4), (3 : Fin 4), (1 : Fin 4), (2 : Fin 4)),
  ((1 : Fin 4), (0 : Fin 4), (2 : Fin 4), (3 : Fin 4)),
  ((1 : Fin 4), (0 : Fin 4), (3 : Fin 4), (2 : Fin 4)),
  ((1 : Fin 4), (2 : Fin 4), (0 : Fin 4), (3 : Fin 4)),
  ((1 : Fin 4), (2 : Fin 4), (3 : Fin 4), (0 : Fin 4)),
  ((1 : Fin 4), (3 : Fin 4), (2 : Fin 4), (0 : Fin 4)),
  ((1 : Fin 4), (3 : Fin 4), (0 : Fin 4), (2 : Fin 4)),
  ((2 : Fin 4), (1 : Fin 4), (0 : Fin 4), (3 : Fin 4)),
  ((2 : Fin 4), (1 : Fin 4), (3 : Fin 4), (0 : Fin 4)),
  ((2 : Fin 4), (0 : Fin 4), (1 : Fin 4), (3 : Fin 4)),
  ((2 : Fin 4), (0 : Fin 4), (3 : Fin 4), (1 : Fin 4)),
  ((2 : Fin 4), (3 : Fin 4), (0 : Fin 4), (1 : Fin 4)),
  ((2 : Fin 4), (3 : Fin 4), (1 : Fin 4), (0 : Fin 4)),
  ((3 : Fin 4), (1 : Fin 4), (2 : Fin 4), (0 : Fin 4)),
  ((3 : Fin 4), (1 : Fin 4), (0 : Fin 4), (2 : Fin 4)),
  ((3 : Fin 4), (2 : Fin 4), (1 : Fin 4), (0 : Fin 4)),
  ((3 : Fin 4), (2 : Fin 4), (0 : Fin 4), (1 : Fin 4)),
  ((3 : Fin 4), (0 : Fin 4), (2 : Fin 4), (1 : Fin 4)),
  ((3 : Fin 4), (0 : Fin 4), (1 : Fin 4), (2 : Fin 4))
]

theorem wlist_eq_explicit : wlist = wlistE := by
  funext i
  fin_cases i <;> rfl

def idT : Tup4 := ((0 : Fin 4),(1 : Fin 4),(2 : Fin 4),(3 : Fin 4))

def wordAt (X : Fin 4 → IM3) (t : Tup4) : IM3 :=
  IM3.mul (IM3.mul (IM3.mul (X t.1) (X t.2.1)) (X t.2.2.1)) (X t.2.2.2)

def isZeroB (A : IM3) : Bool :=
  (A.e00 == 0) && (A.e01 == 0) && (A.e02 == 0) && (A.e10 == 0) && (A.e11 == 0) &&
  (A.e12 == 0) && (A.e20 == 0) && (A.e21 == 0) && (A.e22 == 0)

def eqF (a b : Fin 4) : Bool := (a.val == b.val)

def eqT (t s : Tup4) : Bool :=
  eqF t.1 s.1 && eqF t.2.1 s.2.1 && eqF t.2.2.1 s.2.2.1 && eqF t.2.2.2 s.2.2.2

def eqM (A B : IM3) : Bool :=
  (A.e00 == B.e00) && (A.e01 == B.e01) && (A.e02 == B.e02) &&
  (A.e10 == B.e10) && (A.e11 == B.e11) && (A.e12 == B.e12) &&
  (A.e20 == B.e20) && (A.e21 == B.e21) && (A.e22 == B.e22)

def IM3.entries (A : IM3) : List Int :=
  [A.e00, A.e01, A.e02, A.e10, A.e11, A.e12, A.e20, A.e21, A.e22]

def hasPMOne (A : IM3) : Bool :=
  A.entries.any fun n => n == 1 || n == -1

structure Tpl4 where
  tauIdx : Fin 24
  pivot : Fin 4
  C : Fin 4 → IM3
  Q : IM3
  P : IM3
  V : IM3

def Tpl4.XQ (T : Tpl4) : Fin 4 → IM3 :=
  fun i => if i = T.pivot then T.Q else T.C i

def Tpl4.XP (T : Tpl4) : Fin 4 → IM3 :=
  fun i => if i = T.pivot then T.P else T.C i

def tplList : List Tpl4 := [
  { tauIdx := 1, pivot := 2,
      C := mk4 ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩,
      Q := ⟨0, 0, 0, 0, 1, 0, 0, 0, 0⟩, P := ⟨0, 0, 0, 0, 0, 0, 0, 0, -1⟩, V := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩ },
  { tauIdx := 3, pivot := 1,
      C := mk4 ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩ ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩,
      Q := ⟨0, 0, 0, 0, 1, 0, 0, 0, 0⟩, P := ⟨0, 0, 0, 0, 0, 0, 0, 0, -1⟩, V := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩ },
  { tauIdx := 5, pivot := 3,
      C := mk4 ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩ ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
      Q := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩, P := ⟨0, 0, 0, 0, -1, 0, 0, 0, 0⟩, V := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩ },
  { tauIdx := 6, pivot := 0,
      C := mk4 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩,
      Q := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩, P := ⟨0, 0, 0, 0, -1, 0, 0, 0, 0⟩, V := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩ },
  { tauIdx := 8, pivot := 0,
      C := mk4 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩,
      Q := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩, P := ⟨0, 0, 0, 0, 0, 0, 0, 0, -1⟩, V := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩ },
  { tauIdx := 9, pivot := 0,
      C := mk4 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 1, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩,
      Q := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩, P := ⟨0, 0, 0, 0, 0, 0, 0, 0, -1⟩, V := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩ },
  { tauIdx := 14, pivot := 2,
      C := mk4 ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩,
      Q := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩, P := ⟨-1, 0, 0, 0, 0, 0, 0, 0, 0⟩, V := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩ },
  { tauIdx := 23, pivot := 3,
      C := mk4 ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 1, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
      Q := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩, P := ⟨-1, 0, 0, 0, 0, 0, 0, 0, 0⟩, V := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩ },
  { tauIdx := 4, pivot := 0,
      C := mk4 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩ ⟨0, 1, 0, 0, 0, 0, 0, 1, 0⟩,
      Q := ⟨0, 0, 0, 0, 0, 0, -1, 0, 1⟩, P := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩, V := ⟨0, 0, 0, 0, 0, 0, 0, -1, 0⟩ },
  { tauIdx := 7, pivot := 2,
      C := mk4 ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨1, 1, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 1, 0, 0, -1, 0, 0, 0⟩,
      Q := ⟨0, 0, 0, 0, 1, 0, 0, 0, 0⟩, P := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩, V := ⟨0, 0, -1, 0, 0, 0, 0, 0, 0⟩ },
  { tauIdx := 12, pivot := 2,
      C := mk4 ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 1, 0, 0, 1⟩,
      Q := ⟨0, 0, -1, 0, 0, 0, 0, 0, 0⟩, P := ⟨0, 1, -1, 0, 0, 0, 0, 0, 0⟩, V := ⟨0, 0, -1, 0, 0, 0, 0, 0, 0⟩ },
  { tauIdx := 17, pivot := 0,
      C := mk4 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 1, 0, 0, 0, 0, 0, 0, 1⟩ ⟨0, 0, 0, 0, 1, 0, 1, 0, 0⟩,
      Q := ⟨0, 0, 0, 0, 0, 0, 1, 0, 0⟩, P := ⟨0, -1, 0, 0, 0, 0, 0, 0, 0⟩, V := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩ },
  { tauIdx := 21, pivot := 2,
      C := mk4 ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 1, 0, 0, 1, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 1, 0, 0, 0, 0, 1, 0⟩,
      Q := ⟨0, 0, 0, 0, 0, -1, 0, 0, 0⟩, P := ⟨0, 0, 0, 0, 0, 0, 1, -1, 0⟩, V := ⟨0, -1, 0, 0, 0, 0, 0, 0, 0⟩ },
  { tauIdx := 20, pivot := 0,
      C := mk4 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 1, 0, 0, 0, 0, 1, 0, 0⟩ ⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩,
      Q := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩, P := ⟨0, 0, -1, 0, 0, 0, 0, 0, 0⟩, V := ⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩ },
  { tauIdx := 2, pivot := 2,
      C := mk4 ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 1, 0, 0, 1, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩,
      Q := ⟨0, 0, 0, 0, 1, 0, 0, 0, 0⟩, P := ⟨0, -1, 0, 0, 0, 0, 0, 0, 0⟩, V := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩ },
  { tauIdx := 11, pivot := 3,
      C := mk4 ⟨0, 0, 0, 0, 0, 1, 0, 1, 0⟩ ⟨0, 0, 0, 0, 1, 0, 0, -1, 0⟩ ⟨-1, 0, 0, 1, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
      Q := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩, P := ⟨0, 0, 0, 1, 1, 1, 0, 0, 0⟩, V := ⟨0, 0, 0, -1, 0, 0, 1, 0, 0⟩ },
  { tauIdx := 15, pivot := 1,
      C := mk4 ⟨0, 0, 0, 0, 0, -1, 0, 0, 1⟩ ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 1, 0, 1, 0⟩ ⟨1, 0, 0, 0, 0, 0, -1, 0, 0⟩,
      Q := ⟨0, 0, 0, 0, 0, 0, -1, -1, -1⟩, P := ⟨-1, 0, 0, 0, 0, 0, 0, 0, 0⟩, V := ⟨0, 0, 0, -1, 0, 0, 1, 0, 0⟩ }
]

def checkSlice (target : Tup4) (X : Fin 4 → IM3) (V : IM3) : Bool :=
  (List.finRange 24).all fun i =>
    let t := wlistE i
    if eqT t target then eqM (wordAt X t) V else isZeroB (wordAt X t)

def checkTpl (T : Tpl4) : Bool :=
  checkSlice idT (T.XQ) T.V &&
  checkSlice (wlistE T.tauIdx) (T.XP) (IM3.neg T.V) &&
  hasPMOne T.V && !eqT (wlistE T.tauIdx) idT

def checkAllTpl : Bool := tplList.all checkTpl

theorem checkAllTpl_true : checkAllTpl = true := rfl

/-! ## Soundness of the Boolean checks -/

theorem eqF_eq_true_iff (a b : Fin 4) : eqF a b = true ↔ a = b := by
  unfold eqF
  rw [beq_iff_eq]
  exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

theorem eqT_eq_true_iff (t s : Tup4) : eqT t s = true ↔ t = s := by
  rcases t with ⟨a0, a1, a2, a3⟩
  rcases s with ⟨b0, b1, b2, b3⟩
  unfold eqT
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  simp only [eqF_eq_true_iff, Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · intro h
    exact ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩

theorem eqT_self (t : Tup4) : eqT t t = true := (eqT_eq_true_iff t t).mpr rfl

theorem tupOf4_inj {σ τ : Equiv.Perm (Fin 4)} (h : tupOf4 σ = tupOf4 τ) : σ = τ := by
  apply Equiv.ext
  intro i
  fin_cases i
  · exact congrArg (fun t : Tup4 => t.1) h
  · exact congrArg (fun t : Tup4 => t.2.1) h
  · exact congrArg (fun t : Tup4 => t.2.2.1) h
  · exact congrArg (fun t : Tup4 => t.2.2.2) h

theorem tupOf4_one : tupOf4 (1 : Equiv.Perm (Fin 4)) = idT := rfl

theorem tupOf4_eq_idT_iff (σ : Equiv.Perm (Fin 4)) : tupOf4 σ = idT ↔ σ = 1 := by
  constructor
  · intro h
    apply tupOf4_inj
    rw [h, tupOf4_one]
  · intro h
    rw [h]
    rfl

theorem eqM_eq_true_iff (A B : IM3) : eqM A B = true ↔ A = B := by
  unfold eqM
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true]
  simp only [beq_iff_eq]
  cases A
  cases B
  simp only [IM3.mk.injEq]
  constructor
  · intro h
    exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2,
      h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · intro h
    rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩

theorem isZeroB_eq_true_iff (A : IM3) : isZeroB A = true ↔ A = IM3.zero := by
  unfold isZeroB
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true]
  simp only [beq_iff_eq]
  cases A
  simp only [IM3.zero, IM3.mk.injEq]
  constructor
  · intro h
    exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2,
      h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · intro h
    rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩

theorem checkSlice_spec {target : Tup4} {X : Fin 4 → IM3} {V : IM3}
    (h : checkSlice target X V = true) (σ : Equiv.Perm (Fin 4)) :
    wordAt X (tupOf4 σ) = if tupOf4 σ = target then V else IM3.zero := by
  unfold checkSlice at h
  rw [List.all_eq_true] at h
  let i : Fin 24 := e4.symm σ
  have hi : i ∈ List.finRange 24 := List.mem_finRange i
  have hspec := h i hi
  have hw : wlistE i = tupOf4 σ := by
    rw [← congrFun wlist_eq_explicit i]
    unfold wlist
    rw [Equiv.apply_symm_apply]
  rw [hw] at hspec
  by_cases ht : eqT (tupOf4 σ) target = true
  · have heq : tupOf4 σ = target := (eqT_eq_true_iff _ _).mp ht
    have htrue : (if eqT (tupOf4 σ) target then
        eqM (wordAt X (tupOf4 σ)) V else isZeroB (wordAt X (tupOf4 σ))) = true := hspec
    -- need rewrite condition
    have hcond : (if (eqT (tupOf4 σ) target = true) then
        eqM (wordAt X (tupOf4 σ)) V else isZeroB (wordAt X (tupOf4 σ))) = true := hspec
    rw [if_pos ht] at hcond
    have hM := (eqM_eq_true_iff _ _).mp hcond
    rw [if_pos heq, hM]
  · have hne : tupOf4 σ ≠ target := fun hh => ht ((eqT_eq_true_iff _ _).mpr hh)
    have hcond : (if (eqT (tupOf4 σ) target = true) then
        eqM (wordAt X (tupOf4 σ)) V else isZeroB (wordAt X (tupOf4 σ))) = true := hspec
    rw [if_neg ht] at hcond
    have hZ := (isZeroB_eq_true_iff _).mp hcond
    rw [if_neg hne, hZ]

def IM3.ent (A : IM3) (i j : Fin 3) : Int :=
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => A.e00
  | ⟨0, _⟩, ⟨1, _⟩ => A.e01
  | ⟨0, _⟩, ⟨2, _⟩ => A.e02
  | ⟨1, _⟩, ⟨0, _⟩ => A.e10
  | ⟨1, _⟩, ⟨1, _⟩ => A.e11
  | ⟨1, _⟩, ⟨2, _⟩ => A.e12
  | ⟨2, _⟩, ⟨0, _⟩ => A.e20
  | ⟨2, _⟩, ⟨1, _⟩ => A.e21
  | _, _ => A.e22

theorem IM3.ent_mul (A B : IM3) (i j : Fin 3) :
    (IM3.mul A B).ent i j =
      A.ent i 0 * B.ent 0 j + A.ent i 1 * B.ent 1 j + A.ent i 2 * B.ent 2 j := by
  fin_cases i <;> fin_cases j <;> rfl

def castIM (F : Type*) [Field F] (A : IM3) : Matrix (Fin 3) (Fin 3) F :=
  fun i j => ((A.ent i j : Int) : F)

theorem castIM_mul (F : Type*) [Field F] (A B : IM3) :
    castIM F (IM3.mul A B) = castIM F A * castIM F B := by
  ext i j
  simp only [castIM, Matrix.mul_apply, Fin.sum_univ_three, IM3.ent_mul,
    Int.cast_add, Int.cast_mul]

theorem castIM_zero (F : Type*) [Field F] : castIM F IM3.zero = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [castIM, IM3.zero, IM3.ent, Int.cast_zero, Matrix.zero_apply]

theorem castIM_neg (F : Type*) [Field F] (A : IM3) :
    castIM F (IM3.neg A) = -castIM F A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [castIM, IM3.neg, IM3.ent, Matrix.neg_apply, Int.cast_neg]

theorem castIM_sub (F : Type*) [Field F] (A B : IM3) :
    castIM F (IM3.sub A B) = castIM F A - castIM F B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [castIM, IM3.sub, IM3.ent, Matrix.sub_apply, Int.cast_sub]

def wordF4 {F : Type*} [Field F] (σ : Equiv.Perm (Fin 4))
    (x : Fin 4 → Matrix (Fin 3) (Fin 3) F) : Matrix (Fin 3) (Fin 3) F :=
  x (σ 0) * x (σ 1) * x (σ 2) * x (σ 3)

theorem wordF_cast (F : Type*) [Field F] (X : Fin 4 → IM3) (σ : Equiv.Perm (Fin 4)) :
    wordF4 σ (fun i => castIM F (X i)) = castIM F (wordAt X (tupOf4 σ)) := by
  simp only [wordF4, wordAt, tupOf4, castIM_mul]


theorem IM3.mem_entries_iff (A : IM3) (n : Int) :
    n ∈ A.entries ↔ ∃ i j : Fin 3, A.ent i j = n := by
  unfold IM3.entries
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    rcases h with h | h | h | h | h | h | h | h | h
    · exact ⟨0, 0, by simp only [IM3.ent]; exact h.symm⟩
    · exact ⟨0, 1, by simp only [IM3.ent]; exact h.symm⟩
    · exact ⟨0, 2, by simp only [IM3.ent]; exact h.symm⟩
    · exact ⟨1, 0, by simp only [IM3.ent]; exact h.symm⟩
    · exact ⟨1, 1, by simp only [IM3.ent]; exact h.symm⟩
    · exact ⟨1, 2, by simp only [IM3.ent]; exact h.symm⟩
    · exact ⟨2, 0, by simp only [IM3.ent]; exact h.symm⟩
    · exact ⟨2, 1, by simp only [IM3.ent]; exact h.symm⟩
    · exact ⟨2, 2, by simp only [IM3.ent]; exact h.symm⟩
  · intro h
    rcases h with ⟨i, j, hij⟩
    fin_cases i <;> fin_cases j <;>
      simp only [IM3.ent] at hij <;>
      simp only [hij.symm, List.mem_cons, List.not_mem_nil, or_true, true_or]

theorem hasPMOne_spec {A : IM3} (h : hasPMOne A = true) :
    ∃ i j : Fin 3, A.ent i j = 1 ∨ A.ent i j = -1 := by
  unfold hasPMOne at h
  rw [List.any_eq_true] at h
  rcases h with ⟨n, hn, hp⟩
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hp
  obtain ⟨i, j, hij⟩ := (A.mem_entries_iff n).mp hn
  exact ⟨i, j, by rw [hij]; exact hp⟩

theorem castIM_ne_zero_of_hasPMOne (F : Type*) [Field F] {A : IM3}
    (h : hasPMOne A = true) : castIM F A ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hasPMOne_spec h
  intro hzero
  have hval : ((A.ent i j : Int) : F) = 0 := by
    have := congr_fun (congr_fun hzero i) j
    simpa only [castIM, Matrix.zero_apply] using this
  rcases hij with h1 | h1
  · rw [h1] at hval
    simp only [Int.cast_one] at hval
    exact one_ne_zero hval
  · rw [h1] at hval
    simp only [Int.cast_neg, Int.cast_one] at hval
    exact (neg_ne_zero.mpr one_ne_zero) hval

def Tpl4.tplPerm (T : Tpl4) : Equiv.Perm (Fin 4) := e4 T.tauIdx

theorem Tpl4.wlist_tau (T : Tpl4) : wlistE T.tauIdx = tupOf4 T.tplPerm := by
  rw [← congrFun wlist_eq_explicit T.tauIdx]
  rfl

theorem Tpl4.tupOf4_eq_tau_iff (T : Tpl4) (σ : Equiv.Perm (Fin 4)) :
    tupOf4 σ = wlistE T.tauIdx ↔ σ = T.tplPerm := by
  have hw : wlistE T.tauIdx = tupOf4 T.tplPerm := T.wlist_tau
  rw [hw]
  constructor
  · intro h; exact tupOf4_inj h
  · intro h; rw [h]

theorem checkTpl_parts (T : Tpl4) (h : checkTpl T = true) :
    checkSlice idT T.XQ T.V = true ∧
    checkSlice (wlistE T.tauIdx) T.XP (IM3.neg T.V) = true ∧
    hasPMOne T.V = true ∧ !eqT (wlistE T.tauIdx) idT = true := by
  unfold checkTpl at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem template_Q_field (F : Type*) [Field F] (T : Tpl4) (hT : checkTpl T = true)
    (σ : Equiv.Perm (Fin 4)) :
    wordF4 σ (fun i => castIM F (T.XQ i)) =
      if σ = 1 then castIM F T.V else 0 := by
  have hQ := (checkTpl_parts T hT).1
  have hspec := checkSlice_spec hQ σ
  rw [wordF_cast, hspec]
  by_cases hσ : σ = 1
  · have ht : tupOf4 σ = idT := (tupOf4_eq_idT_iff σ).mpr hσ
    rw [if_pos ht, if_pos hσ]
  · have ht : tupOf4 σ ≠ idT := fun hh => hσ ((tupOf4_eq_idT_iff σ).mp hh)
    rw [if_neg ht, if_neg hσ]
    simp only [castIM_zero]

theorem template_P_field (F : Type*) [Field F] (T : Tpl4) (hT : checkTpl T = true)
    (σ : Equiv.Perm (Fin 4)) :
    wordF4 σ (fun i => castIM F (T.XP i)) =
      if σ = T.tplPerm then -castIM F T.V else 0 := by
  have hP := (checkTpl_parts T hT).2.1
  have hspec := checkSlice_spec hP σ
  rw [wordF_cast, hspec]
  by_cases hσ : σ = T.tplPerm
  · have ht : tupOf4 σ = wlistE T.tauIdx := (T.tupOf4_eq_tau_iff σ).mpr hσ
    rw [if_pos ht, if_pos hσ, castIM_neg]
  · have ht : tupOf4 σ ≠ wlistE T.tauIdx := fun hh => hσ ((T.tupOf4_eq_tau_iff σ).mp hh)
    rw [if_neg ht, if_neg hσ]
    simp only [castIM_zero]


/-! ## Evaluation, relabelling, support inclusion -/

def wordP4 {F : Type*} [Field F] (σ : Equiv.Perm (Fin 4))
    (x : Fin 4 → M3 F) : M3 F :=
  x (σ 0) * x (σ 1) * x (σ 2) * x (σ 3)

theorem evalP4d_eq_sum_wordP4 {F : Type*} [Field F] (f : P4 F) (x : Fin 4 → M3 F) :
    evalP4d 3 f x = ∑ σ : Equiv.Perm (Fin 4), f σ • wordP4 σ x := rfl
theorem wordP4_eq_wordF4 {F : Type*} [Field F] (σ : Equiv.Perm (Fin 4))
    (x : Fin 4 → M3 F) : wordP4 σ x = wordF4 σ x := rfl

def relabel4 {F : Type*} [Field F] (ρ : Equiv.Perm (Fin 4))
    (x : Fin 4 → M3 F) : Fin 4 → M3 F :=
  fun i => x (ρ.symm i)

def permCoeff4 {F : Type*} [Field F] (ρ : Equiv.Perm (Fin 4))
    (f : P4 F) : P4 F :=
  fun σ => f (ρ * σ)

theorem wordP4_relabel4 {F : Type*} [Field F] (ρ : Equiv.Perm (Fin 4))
    (x : Fin 4 → M3 F) (τ : Equiv.Perm (Fin 4)) :
    wordP4 τ (relabel4 ρ x) = wordP4 (ρ.symm * τ) x := rfl

theorem evalP4d_permCoeff {F : Type*} [Field F] (ρ : Equiv.Perm (Fin 4))
    (f : P4 F) (x : Fin 4 → M3 F) :
    evalP4d 3 (permCoeff4 ρ f) x = evalP4d 3 f (relabel4 ρ x) := by
  rw [evalP4d_eq_sum_wordP4, evalP4d_eq_sum_wordP4]
  change ∑ σ, f (ρ * σ) • wordP4 σ x = ∑ τ, f τ • wordP4 τ (relabel4 ρ x)
  let g : Equiv.Perm (Fin 4) → M3 F :=
    fun τ => f τ • wordP4 (ρ.symm * τ) x
  have hsum : ∑ σ, g ((Equiv.mulLeft ρ) σ) = ∑ τ, g τ :=
    Equiv.sum_comp (Equiv.mulLeft ρ) g
  have hL : ∑ σ, f (ρ * σ) • wordP4 σ x =
      ∑ σ, g ((Equiv.mulLeft ρ) σ) := by
    apply Finset.sum_congr rfl
    intro σ _
    have hc : ρ.symm * (ρ * σ) = σ := by
      ext i
      simp only [Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
    simp only [g, Equiv.coe_mulLeft]
    rw [hc]
  have hR : ∑ τ, f τ • wordP4 τ (relabel4 ρ x) = ∑ τ, g τ := by
    apply Finset.sum_congr rfl
    intro τ _
    simp only [g, wordP4_relabel4]
  exact hL.trans (hsum.trans hR.symm)

theorem relabel4_symm {F : Type*} [Field F] (ρ : Equiv.Perm (Fin 4))
    (x : Fin 4 → M3 F) :
    relabel4 ρ (relabel4 ρ.symm x) = x := by
  funext i
  unfold relabel4
  simp only [Equiv.symm_symm, Equiv.apply_symm_apply]

theorem ZP4d_permCoeff_iff {F : Type*} [Field F] (ρ : Equiv.Perm (Fin 4))
    (f g : P4 F) :
    ZP4d 3 (permCoeff4 ρ f) ⊆ ZP4d 3 (permCoeff4 ρ g) ↔
      ZP4d 3 f ⊆ ZP4d 3 g := by
  constructor
  · intro h x hx
    change evalP4d 3 f x = 0 at hx
    let y := relabel4 ρ.symm x
    have hy : y ∈ ZP4d 3 (permCoeff4 ρ f) := by
      change evalP4d 3 (permCoeff4 ρ f) y = 0
      rw [evalP4d_permCoeff]
      have hrel : relabel4 ρ y = x := by
        unfold y
        exact relabel4_symm ρ x
      rw [hrel, hx]
    have hgy : y ∈ ZP4d 3 (permCoeff4 ρ g) := h hy
    change evalP4d 3 (permCoeff4 ρ g) y = 0 at hgy
    rw [evalP4d_permCoeff] at hgy
    have hrel : relabel4 ρ y = x := by
      unfold y
      exact relabel4_symm ρ x
    rwa [hrel] at hgy
  · intro h x hx
    change evalP4d 3 (permCoeff4 ρ f) x = 0 at hx
    rw [evalP4d_permCoeff] at hx
    have hx' : relabel4 ρ x ∈ ZP4d 3 f := hx
    have hg : relabel4 ρ x ∈ ZP4d 3 g := h hx'
    change evalP4d 3 g (relabel4 ρ x) = 0 at hg
    change evalP4d 3 (permCoeff4 ρ g) x = 0
    rw [evalP4d_permCoeff]
    exact hg

def chainT (F : Type*) [Field F] : Fin 4 → M3 F :=
  fun k => chainEdge (F := F) (d := 3) 0 1 2 k

theorem evalP4d_chainT (F : Type*) [Field F] (f : P4 F)
    (π : Equiv.Perm (Fin 4)) :
    evalP4d 3 f (fun i => chainT F (π.symm i)) =
      f π • Eunit (F := F) 3 0 2 := by
  have h01 : (0 : Fin 3) ≠ 1 := by norm_num
  have h02 : (0 : Fin 3) ≠ 2 := by norm_num
  have h12 : (1 : Fin 3) ≠ 2 := by norm_num
  exact evalP4d_chainEdge (F := F) (d := 3) 0 1 2 h01 h02 h12 f π

theorem support_inclusion_P4 (F : Type*) [Field F] (f g : P4 F)
    (hZ : ZP4d 3 f ⊆ ZP4d 3 g) {π : Equiv.Perm (Fin 4)} (hf : f π = 0) :
    g π = 0 := by
  have hz : evalP4d 3 f (fun i => chainT F (π.symm i)) = 0 := by
    rw [evalP4d_chainT, hf, zero_smul]
  have hg0 : (fun i => chainT F (π.symm i)) ∈ ZP4d 3 g := hZ hz
  change evalP4d 3 g (fun i => chainT F (π.symm i)) = 0 at hg0
  rw [evalP4d_chainT] at hg0
  exact Eunit_smul_eq_zero hg0

lemma wordP4_affine_at {F : Type*} [Field F] (p : Fin 4)
    (Q P C : Fin 4 → M3 F) (a b : F)
    (σ : Equiv.Perm (Fin 4)) :
    wordP4 σ (fun i => if i = p then a • Q i + b • P i else C i) =
      a • wordP4 σ (fun i => if i = p then Q i else C i) +
      b • wordP4 σ (fun i => if i = p then P i else C i) := by
  unfold wordP4
  generalize hdef : σ.symm p = j
  have hj : σ j = p := by
    have h2 : σ (σ.symm p) = p := Equiv.apply_symm_apply σ p
    rw [hdef] at h2
    exact h2
  have hiff : ∀ k : Fin 4, σ k = p ↔ k = j := by
    intro k
    constructor
    · intro hk
      apply σ.injective
      rw [hk, hj]
    · intro hk
      rw [hk]
      exact hj
  simp only [hiff]
  fin_cases j
  all_goals
    simp only [Fin.ext_iff]
    norm_num
    simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, add_smul]


/-! ## Template pair relation -/

lemma sum_eq_two_of_support {α : Type*} [Fintype α] [DecidableEq α]
    {M : Type*} [AddCommMonoid M] {a b : α} (hab : a ≠ b) (H : α → M)
    (h0 : ∀ x : α, x ≠ a → x ≠ b → H x = 0) :
    ∑ x : α, H x = H a + H b := by
  let s : Finset α := {a, b}
  have hs : s ⊆ Finset.univ := Finset.subset_univ s
  have hzero : ∀ x ∈ (Finset.univ : Finset α), x ∉ s → H x = 0 := by
    intro x _ hx
    apply h0
    · intro hxa
      apply hx
      simp only [s, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl hxa
    · intro hxb
      apply hx
      simp only [s, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr hxb
  have hsum : s.sum H = ∑ x : α, H x := Finset.sum_subset hs hzero
  rw [← hsum]
  exact Finset.sum_pair hab

theorem Tpl4.delta_ne_one (T : Tpl4) (hT : checkTpl T = true) :
    T.tplPerm ≠ 1 := by
  have hNe := (checkTpl_parts T hT).2.2.2
  have hfalse : eqT (wlistE T.tauIdx) idT = false := by
    cases h : eqT (wlistE T.tauIdx) idT with
    | false => rfl
    | true => rw [h] at hNe; exact nomatch hNe
  intro h
  have ht : tupOf4 T.tplPerm = idT := (tupOf4_eq_idT_iff T.tplPerm).mpr h
  have hwt : wlistE T.tauIdx = idT := by
    rw [T.wlist_tau]
    exact ht
  have heq : eqT (wlistE T.tauIdx) idT = true := (eqT_eq_true_iff _ _).mpr hwt
  rw [hfalse] at heq
  exact nomatch heq

def Tpl4.Xlin (T : Tpl4) (F : Type*) [Field F] (a b : F) : Fin 4 → M3 F :=
  fun i => if i = T.pivot then
      a • castIM F T.Q + b • castIM F T.P
    else castIM F (T.C i)

theorem Tpl4.XQf_eq (T : Tpl4) (F : Type*) [Field F] :
    (fun i => castIM F (T.XQ i)) =
      (fun i => if i = T.pivot then castIM F T.Q else castIM F (T.C i)) := by
  funext i
  unfold Tpl4.XQ
  by_cases h : i = T.pivot
  · simp only [h, ite_true]
  · simp only [h, ite_false]

theorem Tpl4.XPf_eq (T : Tpl4) (F : Type*) [Field F] :
    (fun i => castIM F (T.XP i)) =
      (fun i => if i = T.pivot then castIM F T.P else castIM F (T.C i)) := by
  funext i
  unfold Tpl4.XP
  by_cases h : i = T.pivot
  · simp only [h, ite_true]
  · simp only [h, ite_false]

theorem Tpl4.wordP4_Xlin (T : Tpl4) (F : Type*) [Field F] (a b : F)
    (σ : Equiv.Perm (Fin 4)) :
    wordP4 σ (T.Xlin F a b) =
      a • wordP4 σ (fun i => castIM F (T.XQ i)) +
      b • wordP4 σ (fun i => castIM F (T.XP i)) := by
  unfold Tpl4.Xlin
  have h := wordP4_affine_at (F := F) T.pivot
    (fun _ => castIM F T.Q) (fun _ => castIM F T.P)
    (fun i => castIM F (T.C i)) a b σ
  rw [T.XQf_eq F, T.XPf_eq F]
  exact h

theorem Tpl4.evalP4d_Xlin (T : Tpl4) (F : Type*) [Field F]
    (hT : checkTpl T = true) (f : P4 F) (a b : F) :
    evalP4d 3 f (T.Xlin F a b) =
      f 1 • (a • castIM F T.V) +
        f T.tplPerm • (b • (-castIM F T.V)) := by
  rw [evalP4d_eq_sum_wordP4]
  let H : Equiv.Perm (Fin 4) → M3 F :=
    fun σ => f σ • wordP4 σ (T.Xlin F a b)
  have hne : (1 : Equiv.Perm (Fin 4)) ≠ T.tplPerm := (T.delta_ne_one hT).symm
  have hsum : ∑ σ : Equiv.Perm (Fin 4), H σ =
      H 1 + H T.tplPerm := by
    apply sum_eq_two_of_support hne
    intro σ hσ1 hσδ
    simp only [H]
    have hw : wordP4 σ (T.Xlin F a b) = 0 := by
      rw [T.wordP4_Xlin, wordP4_eq_wordF4, wordP4_eq_wordF4,
        template_Q_field F T hT σ, template_P_field F T hT σ]
      rw [if_neg hσ1, if_neg hσδ]
      simp only [smul_zero, add_zero]
    rw [hw, smul_zero]
  change ∑ σ, H σ = _
  rw [hsum]
  have hw1 : wordP4 (1 : Equiv.Perm (Fin 4)) (T.Xlin F a b) =
      a • castIM F T.V := by
    rw [T.wordP4_Xlin, wordP4_eq_wordF4, wordP4_eq_wordF4,
      template_Q_field F T hT 1, template_P_field F T hT 1]
    have hne1 : (1 : Equiv.Perm (Fin 4)) ≠ T.tplPerm := (T.delta_ne_one hT).symm
    rw [if_pos rfl, if_neg hne1]
    simp only [smul_zero, add_zero]
  have hwδ : wordP4 T.tplPerm (T.Xlin F a b) =
      b • (-castIM F T.V) := by
    rw [T.wordP4_Xlin, wordP4_eq_wordF4, wordP4_eq_wordF4,
      template_Q_field F T hT T.tplPerm,
      template_P_field F T hT T.tplPerm]
    have hneδ : T.tplPerm ≠ 1 := T.delta_ne_one hT
    rw [if_neg hneδ, if_pos rfl]
    simp only [smul_zero, zero_add]
  simp only [H, hw1, hwδ]

theorem template_pair_relation (F : Type*) [Field F] (T : Tpl4)
    (hT : checkTpl T = true) (f g : P4 F)
    (hZ : ZP4d 3 f ⊆ ZP4d 3 g) :
    g 1 * f T.tplPerm = g T.tplPerm * f 1 := by
  have hf0 : evalP4d 3 f (T.Xlin F (f T.tplPerm) (f 1)) = 0 := by
    rw [T.evalP4d_Xlin F hT f]
    simp only [smul_smul]
    rw [smul_neg, mul_comm (f T.tplPerm) (f 1)]
    exact add_neg_cancel _
  have hg0 : evalP4d 3 g (T.Xlin F (f T.tplPerm) (f 1)) = 0 := by
    have hz : T.Xlin F (f T.tplPerm) (f 1) ∈ ZP4d 3 f := hf0
    exact hZ hz
  rw [T.evalP4d_Xlin F hT g] at hg0
  have hV : castIM F T.V ≠ 0 :=
    castIM_ne_zero_of_hasPMOne F (checkTpl_parts T hT).2.2.1
  have hg0' : ((g 1 * f T.tplPerm) • castIM F T.V) +
      (-((g T.tplPerm * f 1) • castIM F T.V)) = 0 := by
    rw [smul_smul, smul_smul] at hg0
    rw [smul_neg] at hg0
    exact hg0
  have hsub : (g 1 * f T.tplPerm - g T.tplPerm * f 1) • castIM F T.V = 0 := by
    rw [sub_smul, sub_eq_add_neg]
    exact hg0'
  have hscalar : g 1 * f T.tplPerm - g T.tplPerm * f 1 = 0 := by
    rcases smul_eq_zero.mp hsub with h | h
    · exact h
    · exact absurd h hV
  exact sub_eq_zero.mp hscalar


/-! ## Adjacency and propagation -/

def AIdx (d : Fin 24) : Bool :=
  tplList.any fun T => (T.tauIdx == d)

theorem exists_tpl_of_AIdx {d : Fin 24} (hall : checkAllTpl = true)
    (h : AIdx d = true) :
    ∃ T ∈ tplList, checkTpl T = true ∧ T.tauIdx = d := by
  unfold AIdx at h
  rw [List.any_eq_true] at h
  rcases h with ⟨T, hmem, hbeq⟩
  have heq : T.tauIdx = d := by
    simpa only [beq_iff_eq] using hbeq
  refine ⟨T, hmem, ?_, heq⟩
  exact (List.all_eq_true.mp hall) T hmem

def relIdxP (σ τ : Equiv.Perm (Fin 4)) : Fin 24 :=
  e4.symm (σ.symm * τ)

def AdjP (σ τ : Equiv.Perm (Fin 4)) : Prop :=
  σ ≠ τ ∧ AIdx (relIdxP σ τ) = true

theorem pair_relation_of_AIdx (F : Type*) [Field F]
    (hall : checkAllTpl = true) (f g : P4 F)
    (hZ : ZP4d 3 f ⊆ ZP4d 3 g)
    (σ τ : Equiv.Perm (Fin 4))
    (hA : AIdx (relIdxP σ τ) = true) :
    f σ * g τ = f τ * g σ := by
  obtain ⟨T, hmem, hchk, hidx⟩ := exists_tpl_of_AIdx hall hA
  have hδ : T.tplPerm = σ.symm * τ := by
    unfold Tpl4.tplPerm
    rw [hidx]
    exact e4.apply_symm_apply (σ.symm * τ)
  have hZ' : ZP4d 3 (permCoeff4 σ f) ⊆ ZP4d 3 (permCoeff4 σ g) :=
    (ZP4d_permCoeff_iff σ f g).mpr hZ
  have hrel := template_pair_relation F T hchk (permCoeff4 σ f) (permCoeff4 σ g) hZ'
  have hcancel : σ * σ.symm = 1 := by
    apply Equiv.ext
    intro i
    rw [Equiv.Perm.mul_def, Equiv.trans_apply]
    rw [show (1 : Equiv.Perm (Fin 4)) i = i from rfl]
    exact Equiv.apply_symm_apply σ i
  have hmul : σ * (σ.symm * τ) = τ := by
    rw [← mul_assoc, hcancel, one_mul]
  unfold permCoeff4 at hrel
  simp only [mul_one] at hrel
  rw [hδ, hmul] at hrel
  rw [mul_comm (g σ) (f τ), mul_comm (g τ) (f σ)] at hrel
  exact hrel.symm

theorem pair_relation_adj (F : Type*) [Field F]
    (hall : checkAllTpl = true) (f g : P4 F)
    (hZ : ZP4d 3 f ⊆ ZP4d 3 g)
    {σ τ : Equiv.Perm (Fin 4)} (hAdj : AdjP σ τ) :
    f σ * g τ = f τ * g σ := by
  exact pair_relation_of_AIdx F hall f g hZ σ τ hAdj.2

def suppP {F : Type*} [Field F] (f : P4 F) : Set (Equiv.Perm (Fin 4)) :=
  {x | f x ≠ 0}

def ReachWithin {α : Type*} (Adj : α → α → Prop) (S : Set α) (a0 : α) : Set α :=
  {x | ∀ T : Set α, a0 ∈ T →
    (∀ u, u ∈ T → u ∈ S → ∀ v, v ∈ S → Adj u v → v ∈ T) → x ∈ T}

theorem mem_reach_self {α : Type*} (Adj : α → α → Prop) (S : Set α) (a0 : α) :
    a0 ∈ ReachWithin Adj S a0 := by
  intro T hT _
  exact hT

theorem reach_subset {α : Type*} (Adj : α → α → Prop) (S : Set α) {a0 : α}
    (ha0 : a0 ∈ S) : ReachWithin Adj S a0 ⊆ S := by
  intro x hx
  exact hx S ha0 (fun u _ hu v hv _ => hv)

theorem reach_closed {α : Type*} (Adj : α → α → Prop) (S : Set α) {a0 u v : α}
    (hu : u ∈ ReachWithin Adj S a0) (huS : u ∈ S) (hvS : v ∈ S)
    (huv : Adj u v) : v ∈ ReachWithin Adj S a0 := by
  intro T hT hclosed
  exact hclosed u (hu T hT hclosed) huS v hvS huv

theorem propagate_reachWithin {F : Type*} [Field F]
    (hall : checkAllTpl = true) (f g : P4 F)
    (hZ : ZP4d 3 f ⊆ ZP4d 3 g) (lam : F) (a0 : Equiv.Perm (Fin 4))
    (ha0S : a0 ∈ suppP f) (ha0eq : g a0 = lam * f a0) :
    ∀ x ∈ ReachWithin AdjP (suppP f) a0, g x = lam * f x := by
  intro x hx
  let T : Set (Equiv.Perm (Fin 4)) :=
    {y | y ∉ suppP f ∨ g y = lam * f y}
  have hxT : x ∈ T := by
    apply hx
    · exact Or.inr ha0eq
    · intro u huT huS v hvS huv
      have hueq : g u = lam * f u := by
        rcases huT with hnot | heq
        · exact absurd huS hnot
        · exact heq
      have hedge := pair_relation_adj F hall f g hZ huv
      have hfu : f u ≠ 0 := huS
      have hgv : g v = lam * f v := by
        rw [hueq] at hedge
        have h1 : f u * g v = f u * (lam * f v) := by
          rw [hedge]
          ring
        exact mul_left_cancel₀ hfu h1
      exact Or.inr hgv
  have hxS : x ∈ suppP f := reach_subset AdjP (suppP f) ha0S hx
  rcases hxT with hnot | heq
  · exact absurd hxS hnot
  · exact heq

/-! ## Degree-3 contractions -/

abbrev Tup3 := Fin 3 × Fin 3 × Fin 3

def tupOf3 (τ : Equiv.Perm (Fin 3)) : Tup3 := (τ 0, τ 1, τ 2)

def permList3 : List (Equiv.Perm (Fin 3)) := permsOfList (List.finRange 3)

theorem permList3_nodup : permList3.Nodup := by
  unfold permList3
  apply nodup_permsOfList
  exact List.nodup_finRange 3

theorem permList3_mem (τ : Equiv.Perm (Fin 3)) : τ ∈ permList3 := by
  unfold permList3
  rw [mem_permsOfList_iff]
  intro x _
  exact List.mem_finRange x

def e3 : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  List.Nodup.getEquivOfForallMemList permList3 permList3_nodup permList3_mem

def wlist3E : Fin 6 → Tup3 := ![
  ((0 : Fin 3), (1 : Fin 3), (2 : Fin 3)),
  ((0 : Fin 3), (2 : Fin 3), (1 : Fin 3)),
  ((1 : Fin 3), (0 : Fin 3), (2 : Fin 3)),
  ((1 : Fin 3), (2 : Fin 3), (0 : Fin 3)),
  ((2 : Fin 3), (1 : Fin 3), (0 : Fin 3)),
  ((2 : Fin 3), (0 : Fin 3), (1 : Fin 3))
]

theorem wlist3_eq_explicit : (fun k : Fin 6 => tupOf3 (e3 k)) = wlist3E := by
  funext k
  fin_cases k <;> rfl

def wordAt3Tup {F : Type*} [Field F] (t : Tup3)
    (y : Fin 3 → M3 F) : M3 F :=
  y t.1 * y t.2.1 * y t.2.2

def wordP3 {F : Type*} [Field F] (τ : Equiv.Perm (Fin 3))
    (y : Fin 3 → M3 F) : M3 F :=
  y (τ 0) * y (τ 1) * y (τ 2)

theorem wordP3_eq_wordAt3Tup {F : Type*} [Field F] (τ : Equiv.Perm (Fin 3))
    (y : Fin 3 → M3 F) : wordP3 τ y = wordAt3Tup (tupOf3 τ) y := rfl

def wordAt4Tup {F : Type*} [Field F] (t : Tup4)
    (x : Fin 4 → M3 F) : M3 F :=
  x t.1 * x t.2.1 * x t.2.2.1 * x t.2.2.2

theorem wordP4_eq_wordAt4Tup {F : Type*} [Field F] (σ : Equiv.Perm (Fin 4))
    (x : Fin 4 → M3 F) : wordP4 σ x = wordAt4Tup (tupOf4 σ) x := rfl

theorem wordP4_e4_eq_wordAt {F : Type*} [Field F] (i : Fin 24)
    (x : Fin 4 → M3 F) : wordP4 (e4 i) x = wordAt4Tup (wlistE i) x := by
  rw [wordP4_eq_wordAt4Tup]
  exact congrArg (fun t : Tup4 => wordAt4Tup t x) (congrFun wlist_eq_explicit i)

def remRank (j s : Fin 4) : Fin 3 :=
  match j, s with
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨0, _⟩, _ => 2
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, _ => 2
  | ⟨2, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, _ => 2
  | _, ⟨0, _⟩ => 0
  | _, ⟨1, _⟩ => 1
  | _, ⟨2, _⟩ => 2
  | _, _ => 2

def substTuple {F : Type*} [Field F] (j : Fin 4) (y : Fin 3 → M3 F) :
    Fin 4 → M3 F :=
  fun s => if s = j then 1 else y (remRank j s)

def delTup (j : Fin 4) (t : Tup4) : Tup3 :=
  if t.1 = j then (remRank j t.2.1, remRank j t.2.2.1, remRank j t.2.2.2)
  else if t.2.1 = j then (remRank j t.1, remRank j t.2.2.1, remRank j t.2.2.2)
  else if t.2.2.1 = j then (remRank j t.1, remRank j t.2.1, remRank j t.2.2.2)
  else (remRank j t.1, remRank j t.2.1, remRank j t.2.2.1)

theorem wordAt4_tupOf4_subst (F : Type*) [Field F] (σ : Equiv.Perm (Fin 4))
    (j : Fin 4) (y : Fin 3 → M3 F) :
    wordAt4Tup (tupOf4 σ) (substTuple j y) =
      wordAt3Tup (delTup j (tupOf4 σ)) y := by
  generalize hdef : σ.symm j = p
  have hp : σ p = j := by
    have h2 : σ (σ.symm j) = j := Equiv.apply_symm_apply σ j
    rw [hdef] at h2
    exact h2
  have hiff : ∀ k : Fin 4, σ k = j ↔ k = p := by
    intro k
    constructor
    · intro hk
      apply σ.injective
      rw [hk, hp]
    · intro hk
      rw [hk]
      exact hp
  unfold tupOf4 wordAt4Tup wordAt3Tup delTup substTuple
  simp only [hiff]
  fin_cases p <;>
    simp only [Fin.ext_iff] <;>
    norm_num <;>
    simp only [Matrix.one_mul, Matrix.mul_one]

def delIdxTable : Fin 4 → Fin 24 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5, 0, 1, 0, 0, 1, 1, 2, 2, 2, 3, 3, 3, 5, 5, 4, 4, 4, 5],
   ![0, 1, 0, 0, 1, 1, 0, 1, 2, 3, 4, 5, 2, 3, 2, 2, 3, 3, 4, 5, 4, 4, 5, 5],
   ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 2, 3, 0, 1, 5, 4, 4, 4, 4, 5, 5, 5],
   ![0, 0, 1, 1, 1, 0, 2, 2, 3, 3, 3, 2, 4, 4, 5, 5, 5, 4, 3, 2, 4, 5, 1, 0]]

theorem delTable_spec (j : Fin 4) (i : Fin 24) :
    wlist3E (delIdxTable j i) = delTup j (wlistE i) := by
  fin_cases j <;> fin_cases i <;> rfl

theorem wordP4_subst (F : Type*) [Field F] (j : Fin 4) (i : Fin 24)
    (y : Fin 3 → M3 F) :
    wordP4 (e4 i) (substTuple j y) =
      wordAt3Tup (wlist3E (delIdxTable j i)) y := by
  rw [wordP4_e4_eq_wordAt]
  have hwe : tupOf4 (e4 i) = wlistE i := congrFun wlist_eq_explicit i
  have h := wordAt4_tupOf4_subst F (e4 i) j y
  rw [hwe] at h
  rw [h, ← delTable_spec j i]

def delCoeffIdx {F : Type*} [Field F] (j : Fin 4) (f : P4 F) (k : Fin 6) : F :=
  ∑ i : Fin 24, if delIdxTable j i = k then f (e4 i) else 0

def delCoeff {F : Type*} [Field F] (j : Fin 4) (f : P4 F) : P3 F :=
  fun τ => delCoeffIdx j f (e3.symm τ)

theorem delCoeff_e3_apply {F : Type*} [Field F] (j : Fin 4) (f : P4 F)
    (k : Fin 6) : delCoeff j f (e3 k) = delCoeffIdx j f k := by
  unfold delCoeff
  rw [Equiv.symm_apply_apply]

theorem evalP4d_subst_eq_evalP3d_delCoeff (F : Type*) [Field F]
    (j : Fin 4) (f : P4 F) (y : Fin 3 → M3 F) :
    evalP4d 3 f (substTuple j y) = evalP3d 3 (delCoeff j f) y := by
  rw [evalP4d_eq_sum_wordP4]
  -- reindex the P4 sum over e4
  rw [← Equiv.sum_comp e4 (fun σ : Equiv.Perm (Fin 4) =>
    f σ • wordP4 σ (substTuple j y))]
  -- expand the P3 evaluation
  unfold evalP3d
  let g : Equiv.Perm (Fin 3) → M3 F :=
    fun τ => delCoeff j f τ • wordP3 τ y
  change (∑ i : Fin 24, f (e4 i) • wordP4 (e4 i) (substTuple j y)) =
    ∑ τ : Equiv.Perm (Fin 3), g τ
  rw [← Equiv.sum_comp e3 g]
  have hstep1 : ∀ k : Fin 6, g (e3 k) =
      delCoeffIdx j f k • wordAt3Tup (wlist3E k) y := by
    intro k
    unfold g
    rw [delCoeff_e3_apply]
    have hw3 : tupOf3 (e3 k) = wlist3E k := congrFun wlist3_eq_explicit k
    rw [wordP3_eq_wordAt3Tup, hw3]
  simp only [hstep1]
  have hstep2 :
      ∑ k : Fin 6, delCoeffIdx j f k • wordAt3Tup (wlist3E k) y =
      ∑ k : Fin 6, (∑ i : Fin 24,
        if delIdxTable j i = k then f (e4 i) else 0) •
        wordAt3Tup (wlist3E k) y := by
    apply Finset.sum_congr rfl
    intro k _
    unfold delCoeffIdx
    rfl
  rw [hstep2]
  have hstep3 :
      ∑ k : Fin 6, (∑ i : Fin 24,
        if delIdxTable j i = k then f (e4 i) else 0) •
        wordAt3Tup (wlist3E k) y =
      ∑ k : Fin 6, ∑ i : Fin 24,
        (if delIdxTable j i = k then f (e4 i) else 0) •
        wordAt3Tup (wlist3E k) y := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_smul]
  rw [hstep3]
  rw [Finset.sum_comm]
  have hstep4 : ∀ i : Fin 24,
      (∑ k : Fin 6, (if delIdxTable j i = k then f (e4 i) else 0) •
        wordAt3Tup (wlist3E k) y) =
      f (e4 i) • wordP4 (e4 i) (substTuple j y) := by
    intro i
    have hsplit : ∀ k : Fin 6,
        (if delIdxTable j i = k then f (e4 i) else 0) •
          wordAt3Tup (wlist3E k) y =
        if delIdxTable j i = k then
          f (e4 i) • wordAt3Tup (wlist3E k) y else 0 := by
      intro k
      by_cases h : delIdxTable j i = k
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, zero_smul]
    simp only [hsplit]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    rw [← wordP4_subst F j i y]
  simp only [hstep4]

def MIdxList : Fin 3 → List (Fin 24)
  | 0 => [0, 1, 13, 18]
  | 1 => [0, 4, 10, 18]
  | 2 => [0, 1, 3, 7, 13, 22, 19]

theorem MIdxList_nodup (k : Fin 3) : (MIdxList k).Nodup := by
  fin_cases k <;> norm_num [MIdxList]

def inMIdx : Fin 3 → Fin 24 → Bool :=
  ![![true, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false],
   ![true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false],
   ![true, true, false, true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, true, false, false, true, false]]

theorem inMIdx_spec (k : Fin 3) (i : Fin 24) :
    inMIdx k i = true ↔ i ∈ MIdxList k := by
  fin_cases k <;> fin_cases i <;> norm_num [inMIdx, MIdxList]

theorem delCoeffIdx_eq_sum_MList {F : Type*} [Field F] (k : Fin 3) (j : Fin 4)
    (f : P4 F) (hf : ∀ i : Fin 24, inMIdx k i = false → f (e4 i) = 0)
    (l : Fin 6) :
    delCoeffIdx j f l =
      ((MIdxList k).map (fun i =>
        if delIdxTable j i = l then f (e4 i) else 0)).sum := by
  unfold delCoeffIdx
  have houtside : ∀ x ∈ (Finset.univ : Finset (Fin 24)),
      x ∉ (MIdxList k).toFinset →
      (if delIdxTable j x = l then f (e4 x) else 0) = 0 := by
    intro x _ hx
    have hnot : x ∉ MIdxList k := by
      intro hm
      exact hx (by rw [List.mem_toFinset]; exact hm)
    have hfalse : inMIdx k x = false := by
      cases h : inMIdx k x with
      | false => rfl
      | true => exact absurd ((inMIdx_spec k x).mp h) hnot
    have hfx := hf x hfalse
    by_cases hc : delIdxTable j x = l
    · rw [if_pos hc, hfx]
    · rw [if_neg hc]
  have hsum : (∑ x : Fin 24, if delIdxTable j x = l then f (e4 x) else 0)
      = (MIdxList k).toFinset.sum
          (fun x => if delIdxTable j x = l then f (e4 x) else 0) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _) houtside
  rw [hsum, List.sum_toFinset _ (MIdxList_nodup k)]

-- Coefficients of the compressed forms on the three exceptional supports.

theorem M1_coeffs {F : Type*} [Field F] (f : P4 F)
    (hf : ∀ i : Fin 24, inMIdx 0 i = false → f (e4 i) = 0) :
    delCoeffIdx 0 f 0 = f (e4 0) ∧
    delCoeffIdx 0 f 1 = f (e4 1) ∧
    delCoeffIdx 0 f 2 = f (e4 13) ∧
    delCoeffIdx 0 f 5 = f (e4 18) := by
  have h0 := delCoeffIdx_eq_sum_MList 0 0 f hf 0
  have h1 := delCoeffIdx_eq_sum_MList 0 0 f hf 1
  have h2 := delCoeffIdx_eq_sum_MList 0 0 f hf 2
  have h5 := delCoeffIdx_eq_sum_MList 0 0 f hf 5
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]; simp only [MIdxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [delIdxTable]
  · rw [h1]; simp only [MIdxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [delIdxTable]
  · rw [h2]; simp only [MIdxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [delIdxTable]
  · rw [h5]; simp only [MIdxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [delIdxTable]

theorem M2_coeffs {F : Type*} [Field F] (f : P4 F)
    (hf : ∀ i : Fin 24, inMIdx 1 i = false → f (e4 i) = 0) :
    delCoeffIdx 0 f 0 = f (e4 0) ∧
    delCoeffIdx 0 f 1 = f (e4 10) ∧
    delCoeffIdx 0 f 4 = f (e4 4) ∧
    delCoeffIdx 0 f 5 = f (e4 18) := by
  have h0 := delCoeffIdx_eq_sum_MList 1 0 f hf 0
  have h1 := delCoeffIdx_eq_sum_MList 1 0 f hf 1
  have h4 := delCoeffIdx_eq_sum_MList 1 0 f hf 4
  have h5 := delCoeffIdx_eq_sum_MList 1 0 f hf 5
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]; simp only [MIdxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [delIdxTable]
  · rw [h1]; simp only [MIdxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [delIdxTable]
  · rw [h4]; simp only [MIdxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [delIdxTable]
  · rw [h5]; simp only [MIdxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [delIdxTable]

theorem M3_coeffs_del2 {F : Type*} [Field F] (f : P4 F)
    (hf : ∀ i : Fin 24, inMIdx 2 i = false → f (e4 i) = 0) :
    delCoeffIdx 2 f 0 = f (e4 0) + f (e4 1) ∧
    delCoeffIdx 2 f 1 = f (e4 3) ∧
    delCoeffIdx 2 f 2 = f (e4 7) ∧
    delCoeffIdx 2 f 3 = f (e4 13) ∧
    delCoeffIdx 2 f 4 = f (e4 19) ∧
    delCoeffIdx 2 f 5 = f (e4 22) := by
  have h0 := delCoeffIdx_eq_sum_MList 2 2 f hf 0
  have h1 := delCoeffIdx_eq_sum_MList 2 2 f hf 1
  have h2 := delCoeffIdx_eq_sum_MList 2 2 f hf 2
  have h3 := delCoeffIdx_eq_sum_MList 2 2 f hf 3
  have h4 := delCoeffIdx_eq_sum_MList 2 2 f hf 4
  have h5 := delCoeffIdx_eq_sum_MList 2 2 f hf 5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]; simp only [MIdxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [delIdxTable]
  · rw [h1]; simp only [MIdxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [delIdxTable]
  · rw [h2]; simp only [MIdxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [delIdxTable]
  · rw [h3]; simp only [MIdxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [delIdxTable]
  · rw [h4]; simp only [MIdxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [delIdxTable]
  · rw [h5]; simp only [MIdxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [delIdxTable]

theorem M3_coeffs_del0 {F : Type*} [Field F] (f : P4 F)
    (hf : ∀ i : Fin 24, inMIdx 2 i = false → f (e4 i) = 0) :
    delCoeffIdx 0 f 0 = f (e4 0) ∧
    delCoeffIdx 0 f 1 = f (e4 1) + f (e4 7) ∧
    delCoeffIdx 0 f 2 = f (e4 13) ∧
    delCoeffIdx 0 f 3 = f (e4 3) ∧
    delCoeffIdx 0 f 4 = f (e4 22) ∧
    delCoeffIdx 0 f 5 = f (e4 19) := by
  have h0 := delCoeffIdx_eq_sum_MList 2 0 f hf 0
  have h1 := delCoeffIdx_eq_sum_MList 2 0 f hf 1
  have h2 := delCoeffIdx_eq_sum_MList 2 0 f hf 2
  have h3 := delCoeffIdx_eq_sum_MList 2 0 f hf 3
  have h4 := delCoeffIdx_eq_sum_MList 2 0 f hf 4
  have h5 := delCoeffIdx_eq_sum_MList 2 0 f hf 5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]; simp only [MIdxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [delIdxTable]
  · rw [h1]; simp only [MIdxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [delIdxTable]
  · rw [h2]; simp only [MIdxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [delIdxTable]
  · rw [h3]; simp only [MIdxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [delIdxTable]
  · rw [h4]; simp only [MIdxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [delIdxTable]
  · rw [h5]; simp only [MIdxList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [delIdxTable]

theorem ZP3d_delCoeff_subset {F : Type*} [Field F] (j : Fin 4) (f g : P4 F)
    (hZ : ZP4d 3 f ⊆ ZP4d 3 g) :
    ZP3d 3 (delCoeff j f) ⊆ ZP3d 3 (delCoeff j g) := by
  intro y hy
  change evalP3d 3 (delCoeff j f) y = 0 at hy
  have hx : evalP4d 3 f (substTuple j y) = 0 := by
    rw [evalP4d_subst_eq_evalP3d_delCoeff]
    exact hy
  have hg0 : ((substTuple j y)) ∈ ZP4d 3 g := hZ hx
  change evalP4d 3 g (substTuple j y) = 0 at hg0
  change evalP3d 3 (delCoeff j g) y = 0
  rw [← evalP4d_subst_eq_evalP3d_delCoeff]
  exact hg0

/-! ## Word tuples, adjacency table and multiplication table -/

def aWords : List Tup4 := [
  ((0 : Fin 4), (1 : Fin 4), (3 : Fin 4), (2 : Fin 4)),
  ((0 : Fin 4), (2 : Fin 4), (3 : Fin 4), (1 : Fin 4)),
  ((0 : Fin 4), (3 : Fin 4), (1 : Fin 4), (2 : Fin 4)),
  ((1 : Fin 4), (0 : Fin 4), (2 : Fin 4), (3 : Fin 4)),
  ((1 : Fin 4), (2 : Fin 4), (0 : Fin 4), (3 : Fin 4)),
  ((1 : Fin 4), (2 : Fin 4), (3 : Fin 4), (0 : Fin 4)),
  ((2 : Fin 4), (0 : Fin 4), (1 : Fin 4), (3 : Fin 4)),
  ((3 : Fin 4), (0 : Fin 4), (1 : Fin 4), (2 : Fin 4)),
  ((0 : Fin 4), (3 : Fin 4), (2 : Fin 4), (1 : Fin 4)),
  ((1 : Fin 4), (0 : Fin 4), (3 : Fin 4), (2 : Fin 4)),
  ((2 : Fin 4), (1 : Fin 4), (0 : Fin 4), (3 : Fin 4)),
  ((2 : Fin 4), (3 : Fin 4), (1 : Fin 4), (0 : Fin 4)),
  ((3 : Fin 4), (2 : Fin 4), (0 : Fin 4), (1 : Fin 4)),
  ((3 : Fin 4), (2 : Fin 4), (1 : Fin 4), (0 : Fin 4)),
  ((0 : Fin 4), (2 : Fin 4), (1 : Fin 4), (3 : Fin 4)),
  ((1 : Fin 4), (3 : Fin 4), (0 : Fin 4), (2 : Fin 4)),
  ((2 : Fin 4), (0 : Fin 4), (3 : Fin 4), (1 : Fin 4))
]

theorem aWords_eq_tpl :
    aWords = tplList.map (fun T => wlistE T.tauIdx) := rfl

def AWordT (t : Tup4) : Bool :=
  aWords.any fun s => eqT t s

theorem exists_tpl_of_AWordT (hall : checkAllTpl = true) {t : Tup4}
    (h : AWordT t = true) :
    ∃ T ∈ tplList, checkTpl T = true ∧ wlistE T.tauIdx = t := by
  unfold AWordT at h
  rw [List.any_eq_true] at h
  rcases h with ⟨s, hs, hEq⟩
  have hts : t = s := (eqT_eq_true_iff t s).mp hEq
  rw [aWords_eq_tpl] at hs
  rcases List.mem_map.mp hs with ⟨T, hTmem, hws⟩
  refine ⟨T, hTmem, ?_, hws.trans hts.symm⟩
  exact (List.all_eq_true.mp hall) T hTmem

theorem eqT_false_iff (t s : Tup4) : eqT t s = false ↔ t ≠ s := by
  constructor
  · intro h heq
    rw [heq, eqT_self] at h
    exact nomatch h
  · intro h
    cases hb : eqT t s with
    | false => rfl
    | true => exact absurd ((eqT_eq_true_iff t s).mp hb) h

def tupAt (a : Tup4) (i : Fin 4) : Fin 4 :=
  match i with
  | ⟨0, _⟩ => a.1
  | ⟨1, _⟩ => a.2.1
  | ⟨2, _⟩ => a.2.2.1
  | _ => a.2.2.2

theorem tupAt_tupOf4 (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    tupAt (tupOf4 σ) i = σ i := by
  fin_cases i <;> rfl

def compTup (a b : Tup4) : Tup4 :=
  (tupAt a (tupAt b 0), tupAt a (tupAt b 1),
    tupAt a (tupAt b 2), tupAt a (tupAt b 3))

theorem tupOf4_mul (σ τ : Equiv.Perm (Fin 4)) :
    tupOf4 (σ * τ) = compTup (tupOf4 σ) (tupOf4 τ) := by
  rw [show tupOf4 (σ * τ) = (σ (τ 0), σ (τ 1), σ (τ 2), σ (τ 3)) by
    unfold tupOf4
    simp only [Equiv.Perm.mul_apply]]
  unfold compTup
  simp only [tupAt_tupOf4]

def invVal4 (a : Tup4) (k : Fin 4) : Fin 4 :=
  if a.1.val = k.val then 0
  else if a.2.1.val = k.val then 1
  else if a.2.2.1.val = k.val then 2
  else 3

def relTup (a b : Tup4) : Tup4 :=
  (invVal4 a b.1, invVal4 a b.2.1, invVal4 a b.2.2.1, invVal4 a b.2.2.2)


theorem invVal4_tupOf4_apply (σ : Equiv.Perm (Fin 4)) (j : Fin 4) :
    invVal4 (tupOf4 σ) (σ j) = j := by
  fin_cases j
  · change invVal4 (tupOf4 σ) (σ (0 : Fin 4)) = (0 : Fin 4)
    unfold invVal4 tupOf4
    rw [if_pos rfl]
  · change invVal4 (tupOf4 σ) (σ (1 : Fin 4)) = (1 : Fin 4)
    unfold invVal4 tupOf4
    have h01 : (σ 0).val ≠ (σ 1).val := fun h => by
      have hv : σ 0 = σ 1 := Fin.ext h
      have := σ.injective hv
      norm_num at this
    rw [if_neg h01, if_pos rfl]
  · change invVal4 (tupOf4 σ) (σ (2 : Fin 4)) = (2 : Fin 4)
    unfold invVal4 tupOf4
    have h02 : (σ 0).val ≠ (σ 2).val := fun h => by
      have hv : σ 0 = σ 2 := Fin.ext h
      have := σ.injective hv
      norm_num at this
    have h12 : (σ 1).val ≠ (σ 2).val := fun h => by
      have hv : σ 1 = σ 2 := Fin.ext h
      have := σ.injective hv
      norm_num at this
    rw [if_neg h02, if_neg h12, if_pos rfl]
  · change invVal4 (tupOf4 σ) (σ (3 : Fin 4)) = (3 : Fin 4)
    unfold invVal4 tupOf4
    have h03 : (σ 0).val ≠ (σ 3).val := fun h => by
      have hv : σ 0 = σ 3 := Fin.ext h
      have := σ.injective hv
      norm_num at this
    have h13 : (σ 1).val ≠ (σ 3).val := fun h => by
      have hv : σ 1 = σ 3 := Fin.ext h
      have := σ.injective hv
      norm_num at this
    have h23 : (σ 2).val ≠ (σ 3).val := fun h => by
      have hv : σ 2 = σ 3 := Fin.ext h
      have := σ.injective hv
      norm_num at this
    rw [if_neg h03, if_neg h13, if_neg h23]

theorem invVal4_tupOf4_eq_inv (σ : Equiv.Perm (Fin 4)) (x : Fin 4) :
    invVal4 (tupOf4 σ) x = σ.symm x := by
  apply σ.injective
  obtain ⟨j, hj⟩ := σ.surjective x
  rw [← hj, invVal4_tupOf4_apply]
  exact (Equiv.apply_symm_apply σ (σ j)).symm

theorem relTup_tupOf4 (σ τ : Equiv.Perm (Fin 4)) :
    relTup (tupOf4 σ) (tupOf4 τ) = tupOf4 (σ.symm * τ) := by
  unfold relTup
  change (invVal4 (tupOf4 σ) (τ 0), invVal4 (tupOf4 σ) (τ 1),
    invVal4 (tupOf4 σ) (τ 2), invVal4 (tupOf4 σ) (τ 3)) =
    tupOf4 (σ.symm * τ)
  simp only [invVal4_tupOf4_eq_inv]
  unfold tupOf4
  simp only [Equiv.Perm.mul_apply]

def adjTable : Fin 24 → Fin 24 → Bool :=
  ![![false, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, false, false, true, true, false, true],
   ![true, false, true, true, true, true, true, true, true, false, true, true, false, false, true, false, true, true, false, true, true, false, true, true],
   ![true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, true, false, true, true, false, false, true, false],
   ![true, true, true, false, true, true, true, false, false, false, true, true, true, false, true, true, true, true, true, false, false, true, true, true],
   ![true, true, true, true, false, true, false, true, true, true, false, false, false, true, true, true, true, false, false, true, true, true, true, true],
   ![true, true, true, true, true, false, true, true, false, true, false, true, true, true, false, true, false, false, true, true, false, true, true, true],
   ![true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, false, true, false, false, true, true, true, false, false],
   ![true, true, true, false, true, true, true, false, true, true, true, true, true, false, false, false, true, true, true, true, false, true, false, true],
   ![true, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true, false, true, true, false, false, false, true, true],
   ![true, false, false, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, false],
   ![false, true, true, true, false, false, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, false, true],
   ![true, true, false, true, false, true, true, true, true, true, true, false, false, true, true, true, false, false, true, true, true, false, true, true],
   ![true, false, true, true, false, true, true, true, true, true, true, false, false, true, true, true, true, true, false, false, true, false, true, true],
   ![false, false, true, false, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, false, true],
   ![true, true, true, true, true, false, true, false, true, true, false, true, true, true, false, true, true, true, true, true, false, true, false, false],
   ![true, false, true, true, true, true, false, false, true, false, true, true, true, true, true, false, true, true, false, true, true, true, true, false],
   ![false, true, true, true, true, false, true, true, false, true, false, false, true, true, true, true, false, true, true, false, true, true, true, true],
   ![true, true, false, true, false, false, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false],
   ![false, false, true, true, false, true, false, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, true, true],
   ![false, true, true, false, true, true, true, true, false, true, true, true, false, false, true, true, false, true, true, false, true, true, true, true],
   ![true, true, false, false, true, false, true, false, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true],
   ![true, false, false, true, true, true, true, true, false, false, true, false, false, true, true, true, true, true, true, true, true, false, true, true],
   ![false, true, true, true, true, true, false, false, true, true, false, true, true, false, false, true, true, true, true, true, true, true, false, true],
   ![true, true, false, true, true, true, false, true, true, false, true, true, true, true, false, false, true, false, true, true, true, true, true, false]]

def mulIdxTable : Fin 24 → Fin 24 → Fin 24 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
   ![1, 0, 5, 4, 3, 2, 7, 6, 11, 10, 9, 8, 19, 18, 23, 22, 21, 20, 13, 12, 17, 16, 15, 14],
   ![2, 3, 0, 1, 5, 4, 14, 15, 12, 13, 17, 16, 8, 9, 6, 7, 11, 10, 20, 21, 18, 19, 23, 22],
   ![3, 2, 4, 5, 1, 0, 15, 14, 16, 17, 13, 12, 21, 20, 22, 23, 19, 18, 9, 8, 10, 11, 7, 6],
   ![4, 5, 3, 2, 0, 1, 22, 23, 21, 20, 18, 19, 16, 17, 15, 14, 12, 13, 10, 11, 9, 8, 6, 7],
   ![5, 4, 1, 0, 2, 3, 23, 22, 19, 18, 20, 21, 11, 10, 7, 6, 8, 9, 17, 16, 13, 12, 14, 15],
   ![6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 14, 15, 12, 13, 17, 16, 22, 23, 21, 20, 18, 19],
   ![7, 6, 11, 10, 9, 8, 1, 0, 5, 4, 3, 2, 23, 22, 19, 18, 20, 21, 15, 14, 16, 17, 13, 12],
   ![8, 9, 6, 7, 11, 10, 12, 13, 14, 15, 16, 17, 2, 3, 0, 1, 5, 4, 21, 20, 22, 23, 19, 18],
   ![9, 8, 10, 11, 7, 6, 13, 12, 17, 16, 15, 14, 20, 21, 18, 19, 23, 22, 3, 2, 4, 5, 1, 0],
   ![10, 11, 9, 8, 6, 7, 18, 19, 20, 21, 22, 23, 17, 16, 13, 12, 14, 15, 4, 5, 3, 2, 0, 1],
   ![11, 10, 7, 6, 8, 9, 19, 18, 23, 22, 21, 20, 5, 4, 1, 0, 2, 3, 16, 17, 15, 14, 12, 13],
   ![12, 13, 14, 15, 16, 17, 8, 9, 6, 7, 11, 10, 0, 1, 2, 3, 4, 5, 19, 18, 23, 22, 21, 20],
   ![13, 12, 17, 16, 15, 14, 9, 8, 10, 11, 7, 6, 18, 19, 20, 21, 22, 23, 1, 0, 5, 4, 3, 2],
   ![14, 15, 12, 13, 17, 16, 2, 3, 0, 1, 5, 4, 6, 7, 8, 9, 10, 11, 23, 22, 19, 18, 20, 21],
   ![15, 14, 16, 17, 13, 12, 3, 2, 4, 5, 1, 0, 22, 23, 21, 20, 18, 19, 7, 6, 11, 10, 9, 8],
   ![16, 17, 15, 14, 12, 13, 21, 20, 22, 23, 19, 18, 4, 5, 3, 2, 0, 1, 11, 10, 7, 6, 8, 9],
   ![17, 16, 13, 12, 14, 15, 20, 21, 18, 19, 23, 22, 10, 11, 9, 8, 6, 7, 5, 4, 1, 0, 2, 3],
   ![18, 19, 20, 21, 22, 23, 10, 11, 9, 8, 6, 7, 13, 12, 17, 16, 15, 14, 0, 1, 2, 3, 4, 5],
   ![19, 18, 23, 22, 21, 20, 11, 10, 7, 6, 8, 9, 1, 0, 5, 4, 3, 2, 12, 13, 14, 15, 16, 17],
   ![20, 21, 18, 19, 23, 22, 17, 16, 13, 12, 14, 15, 9, 8, 10, 11, 7, 6, 2, 3, 0, 1, 5, 4],
   ![21, 20, 22, 23, 19, 18, 16, 17, 15, 14, 12, 13, 3, 2, 4, 5, 1, 0, 8, 9, 6, 7, 11, 10],
   ![22, 23, 21, 20, 18, 19, 4, 5, 3, 2, 0, 1, 15, 14, 16, 17, 13, 12, 6, 7, 8, 9, 10, 11],
   ![23, 22, 19, 18, 20, 21, 5, 4, 1, 0, 2, 3, 7, 6, 11, 10, 9, 8, 14, 15, 12, 13, 17, 16]]

theorem adjTable_eq_word (a b : Fin 24) :
    adjTable a b = ((!eqT (wlistE a) (wlistE b)) &&
      AWordT (relTup (wlistE a) (wlistE b))) := by
  fin_cases a <;> fin_cases b <;> rfl

theorem mulIdxTable_eq_word (a b : Fin 24) :
    wlistE (mulIdxTable a b) = compTup (wlistE a) (wlistE b) := by
  fin_cases a <;> fin_cases b <;> rfl

theorem tupOf4_e4_eq_wlistE (i : Fin 24) :
    tupOf4 (e4 i) = wlistE i := congrFun wlist_eq_explicit i

theorem mulIdxTable_spec (a b : Fin 24) :
    e4 (mulIdxTable a b) = e4 a * e4 b := by
  apply tupOf4_inj
  rw [tupOf4_e4_eq_wlistE, tupOf4_mul, tupOf4_e4_eq_wlistE, tupOf4_e4_eq_wlistE]
  exact mulIdxTable_eq_word a b

theorem AWordT_relTup_iff (hall : checkAllTpl = true) (a b : Fin 24) :
    AWordT (relTup (wlistE a) (wlistE b)) = true ↔
      AIdx (relIdxP (e4 a) (e4 b)) = true := by
  have hrel : relTup (wlistE a) (wlistE b) =
      tupOf4 ((e4 a).symm * e4 b) := by
    rw [← tupOf4_e4_eq_wlistE a, ← tupOf4_e4_eq_wlistE b]
    exact relTup_tupOf4 (e4 a) (e4 b)
  rw [hrel]
  constructor
  · intro h
    obtain ⟨T, hmem, _, hw⟩ := exists_tpl_of_AWordT hall h
    have ht : tupOf4 ((e4 a).symm * e4 b) = wlistE T.tauIdx := hw.symm
    have hperm : e4 T.tauIdx = (e4 a).symm * e4 b := by
      apply tupOf4_inj
      rw [tupOf4_e4_eq_wlistE, ht]
    unfold AIdx
    rw [List.any_eq_true]
    refine ⟨T, hmem, ?_⟩
    rw [beq_iff_eq]
    unfold relIdxP
    rw [← hperm]
    exact (Equiv.symm_apply_apply e4 T.tauIdx).symm
  · intro h
    unfold AIdx at h
    rw [List.any_eq_true] at h
    rcases h with ⟨T, hmem, hbeq⟩
    have hidx : T.tauIdx = relIdxP (e4 a) (e4 b) := by
      simpa only [beq_iff_eq] using hbeq
    unfold AWordT
    rw [List.any_eq_true]
    refine ⟨wlistE T.tauIdx, ?_, ?_⟩
    · rw [aWords_eq_tpl]
      exact List.mem_map.mpr ⟨T, hmem, rfl⟩
    · have harg : tupOf4 ((e4 a).symm * e4 b) =
          wlistE (relIdxP (e4 a) (e4 b)) := by
        unfold relIdxP
        rw [← tupOf4_e4_eq_wlistE (e4.symm ((e4 a).symm * e4 b))]
        rw [Equiv.apply_symm_apply]
      rw [hidx, harg]
      exact eqT_self _

def AdjI (a b : Fin 24) : Prop := a ≠ b ∧ adjTable a b = true

lemma bool_not_eq_true_iff (b : Bool) : ((!b) = true) ↔ b = false := by
  cases b
  · constructor
    · intro _; rfl
    · intro _; rfl
  · constructor
    · intro h; exact nomatch h
    · intro h; exact nomatch h

theorem adjTable_spec (hall : checkAllTpl = true) (a b : Fin 24) :
    adjTable a b = true ↔ AdjP (e4 a) (e4 b) := by
  rw [adjTable_eq_word, Bool.and_eq_true, AWordT_relTup_iff hall]
  unfold AdjP
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    intro heq
    rw [bool_not_eq_true_iff, eqT_false_iff] at h1
    apply h1
    rw [← tupOf4_e4_eq_wlistE a, ← tupOf4_e4_eq_wlistE b, heq]
  · rintro ⟨hne, h2⟩
    refine ⟨?_, h2⟩
    rw [bool_not_eq_true_iff, eqT_false_iff]
    intro hw
    apply hne
    apply tupOf4_inj
    rw [tupOf4_e4_eq_wlistE, tupOf4_e4_eq_wlistE]
    exact hw

theorem AdjI_iff_AdjP (hall : checkAllTpl = true) (a b : Fin 24) :
    AdjI a b ↔ AdjP (e4 a) (e4 b) := by
  unfold AdjI
  constructor
  · rintro ⟨hne, htab⟩
    exact (adjTable_spec hall a b).mp htab
  · intro hadj
    refine ⟨?_, (adjTable_spec hall a b).mpr hadj⟩
    intro heq
    exact hadj.1 (by rw [heq])

theorem e4_zero : e4 0 = 1 := by
  apply tupOf4_inj
  rw [tupOf4_e4_eq_wlistE, tupOf4_one]
  rfl

def nonNbrIdx : Fin 6 → Fin 24
  | 0 => 10 | 1 => 13 | 2 => 16 | 3 => 22 | 4 => 19 | 5 => 18

theorem nonNbr_of_adjTable_zero (v : Fin 24) (hv0 : v ≠ 0)
    (h : adjTable 0 v = false) : ∃ t : Fin 6, nonNbrIdx t = v := by
  fin_cases v
  · exact absurd rfl hv0
  · exfalso
    change adjTable 0 (1 : Fin 24) = false at h
    have ht : adjTable 0 (1 : Fin 24) = true := rfl
    rw [ht] at h
    exact nomatch h
  · exfalso
    change adjTable 0 (2 : Fin 24) = false at h
    have ht : adjTable 0 (2 : Fin 24) = true := rfl
    rw [ht] at h
    exact nomatch h
  · exfalso
    change adjTable 0 (3 : Fin 24) = false at h
    have ht : adjTable 0 (3 : Fin 24) = true := rfl
    rw [ht] at h
    exact nomatch h
  · exfalso
    change adjTable 0 (4 : Fin 24) = false at h
    have ht : adjTable 0 (4 : Fin 24) = true := rfl
    rw [ht] at h
    exact nomatch h
  · exfalso
    change adjTable 0 (5 : Fin 24) = false at h
    have ht : adjTable 0 (5 : Fin 24) = true := rfl
    rw [ht] at h
    exact nomatch h
  · exfalso
    change adjTable 0 (6 : Fin 24) = false at h
    have ht : adjTable 0 (6 : Fin 24) = true := rfl
    rw [ht] at h
    exact nomatch h
  · exfalso
    change adjTable 0 (7 : Fin 24) = false at h
    have ht : adjTable 0 (7 : Fin 24) = true := rfl
    rw [ht] at h
    exact nomatch h
  · exfalso
    change adjTable 0 (8 : Fin 24) = false at h
    have ht : adjTable 0 (8 : Fin 24) = true := rfl
    rw [ht] at h
    exact nomatch h
  · exfalso
    change adjTable 0 (9 : Fin 24) = false at h
    have ht : adjTable 0 (9 : Fin 24) = true := rfl
    rw [ht] at h
    exact nomatch h
  · exact ⟨0, rfl⟩
  · exfalso
    change adjTable 0 (11 : Fin 24) = false at h
    have ht : adjTable 0 (11 : Fin 24) = true := rfl
    rw [ht] at h
    exact nomatch h
  · exfalso
    change adjTable 0 (12 : Fin 24) = false at h
    have ht : adjTable 0 (12 : Fin 24) = true := rfl
    rw [ht] at h
    exact nomatch h
  · exact ⟨1, rfl⟩
  · exfalso
    change adjTable 0 (14 : Fin 24) = false at h
    have ht : adjTable 0 (14 : Fin 24) = true := rfl
    rw [ht] at h
    exact nomatch h
  · exfalso
    change adjTable 0 (15 : Fin 24) = false at h
    have ht : adjTable 0 (15 : Fin 24) = true := rfl
    rw [ht] at h
    exact nomatch h
  · exact ⟨2, rfl⟩
  · exfalso
    change adjTable 0 (17 : Fin 24) = false at h
    have ht : adjTable 0 (17 : Fin 24) = true := rfl
    rw [ht] at h
    exact nomatch h
  · exact ⟨5, rfl⟩
  · exact ⟨4, rfl⟩
  · exfalso
    change adjTable 0 (20 : Fin 24) = false at h
    have ht : adjTable 0 (20 : Fin 24) = true := rfl
    rw [ht] at h
    exact nomatch h
  · exfalso
    change adjTable 0 (21 : Fin 24) = false at h
    have ht : adjTable 0 (21 : Fin 24) = true := rfl
    rw [ht] at h
    exact nomatch h
  · exact ⟨3, rfl⟩
  · exfalso
    change adjTable 0 (23 : Fin 24) = false at h
    have ht : adjTable 0 (23 : Fin 24) = true := rfl
    rw [ht] at h
    exact nomatch h

/-! ## M1, M2, M3 rigidity from degree-3 contractions -/

def SupportedOn {F : Type*} [Field F] (k : Fin 3) (f : P4 F) : Prop :=
  ∀ i : Fin 24, inMIdx k i = false → f (e4 i) = 0

lemma supported_of_ZP4d {F : Type*} [Field F] (k : Fin 3) {f g : P4 F}
    (hZ : ZP4d 3 f ⊆ ZP4d 3 g) (hf : SupportedOn k f) : SupportedOn k g := by
  intro i hi
  exact support_inclusion_P4 F f g hZ (hf i hi)

lemma eq_smul_of_M_values {F : Type*} [Field F] {k : Fin 3} {f g : P4 F}
    (hf : SupportedOn k f) (hg : SupportedOn k g) {lam : F}
    (hvals : ∀ i : Fin 24, inMIdx k i = true → g (e4 i) = lam * f (e4 i)) :
    g = lam • f := by
  funext σ
  let i : Fin 24 := e4.symm σ
  have hσ : e4 i = σ := e4.apply_symm_apply σ
  rw [← hσ]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hi : inMIdx k i = true
  · exact hvals i hi
  · have hfalse : inMIdx k i = false := by
      cases hb : inMIdx k i with
      | false => rfl
      | true => exact absurd hb hi
    rw [hg i hfalse, hf i hfalse, mul_zero]

lemma delCoeff_e3_smul_apply {F : Type*} [Field F] (j : Fin 4) {f g : P4 F}
    {lam : F} (h : delCoeff j g = lam • delCoeff j f) (k : Fin 6) :
    delCoeffIdx j g k = lam * delCoeffIdx j f k := by
  have hk := congrFun h (e3 k)
  simp only [delCoeff_e3_apply, Pi.smul_apply, smul_eq_mul] at hk
  exact hk

lemma degree3_del_rigidity {F : Type*} [Field F] (j : Fin 4) {f g : P4 F}
    (hZ : ZP4d 3 f ⊆ ZP4d 3 g) :
    ∃ lam : F, delCoeff j g = lam • delCoeff j f := by
  exact P3d_nullstellensatz_ZP3d F (d := 3) (by norm_num)
    (delCoeff j f) (delCoeff j g) (ZP3d_delCoeff_subset j f g hZ)

theorem M1_rigidity (F : Type*) [Field F] (f g : P4 F)
    (hZ : ZP4d 3 f ⊆ ZP4d 3 g) (hf : SupportedOn 0 f) :
    ∃ lam : F, g = lam • f := by
  have hg : SupportedOn 0 g := supported_of_ZP4d 0 hZ hf
  obtain ⟨lam, hlam⟩ := degree3_del_rigidity (j := 0) hZ
  have cf := M1_coeffs f hf
  have cg := M1_coeffs g hg
  have s0 := delCoeff_e3_smul_apply 0 hlam 0
  have s1 := delCoeff_e3_smul_apply 0 hlam 1
  have s2 := delCoeff_e3_smul_apply 0 hlam 2
  have s5 := delCoeff_e3_smul_apply 0 hlam 5
  rw [cf.1, cg.1] at s0
  rw [cf.2.1, cg.2.1] at s1
  rw [cf.2.2.1, cg.2.2.1] at s2
  rw [cf.2.2.2, cg.2.2.2] at s5
  refine ⟨lam, eq_smul_of_M_values hf hg ?_⟩
  intro i hi
  have hmem := (inMIdx_spec 0 i).mp hi
  simp only [MIdxList, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact s0
  · exact s1
  · exact s2
  · exact s5

theorem M2_rigidity (F : Type*) [Field F] (f g : P4 F)
    (hZ : ZP4d 3 f ⊆ ZP4d 3 g) (hf : SupportedOn 1 f) :
    ∃ lam : F, g = lam • f := by
  have hg : SupportedOn 1 g := supported_of_ZP4d 1 hZ hf
  obtain ⟨lam, hlam⟩ := degree3_del_rigidity (j := 0) hZ
  have cf := M2_coeffs f hf
  have cg := M2_coeffs g hg
  have s0 := delCoeff_e3_smul_apply 0 hlam 0
  have s1 := delCoeff_e3_smul_apply 0 hlam 1
  have s4 := delCoeff_e3_smul_apply 0 hlam 4
  have s5 := delCoeff_e3_smul_apply 0 hlam 5
  rw [cf.1, cg.1] at s0
  rw [cf.2.1, cg.2.1] at s1
  rw [cf.2.2.1, cg.2.2.1] at s4
  rw [cf.2.2.2, cg.2.2.2] at s5
  refine ⟨lam, eq_smul_of_M_values hf hg ?_⟩
  intro i hi
  have hmem := (inMIdx_spec 1 i).mp hi
  simp only [MIdxList, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact s0
  · -- i = 4
    exact s4
  · -- i = 10
    exact s1
  · exact s5

lemma prop_three {F : Type*} [Field F] {a b c a' b' c' : F}
    (ha : a = 0 → a' = 0) (hb : b = 0 → b' = 0) (hc : c = 0 → c' = 0)
    (hab : a * b' = b * a') (hac : a * c' = c * a') (hbc : b * c' = c * b') :
    ∃ lam : F, a' = lam * a ∧ b' = lam * b ∧ c' = lam * c := by
  by_cases ha0 : a = 0
  · have ha' : a' = 0 := ha ha0
    by_cases hb0 : b = 0
    · have hb' : b' = 0 := hb hb0
      by_cases hc0 : c = 0
      · have hc' : c' = 0 := hc hc0
        refine ⟨0, ?_, ?_, ?_⟩
        · rw [ha', ha0, mul_zero]
        · rw [hb', hb0, mul_zero]
        · rw [hc', hc0, mul_zero]
      · refine ⟨c' / c, ?_, ?_, ?_⟩
        · rw [ha', ha0, mul_zero]
        · rw [hb', hb0, mul_zero]
        · field_simp [hc0]
    · have hba' : b * a' = 0 := by
        rw [← hab, ha0, zero_mul]
      have ha' : a' = 0 := by
        rcases mul_eq_zero.mp hba' with hbzero | haz
        · exact absurd hbzero hb0
        · exact haz
      refine ⟨b' / b, ?_, ?_, ?_⟩
      · rw [ha', ha0, mul_zero]
      · field_simp [hb0]
      · field_simp [hb0]
        rw [mul_comm c' b, mul_comm b' c]
        exact hbc
  · refine ⟨a' / a, ?_, ?_, ?_⟩
    · field_simp [ha0]
    · field_simp [ha0]
      rw [mul_comm b' a, mul_comm a' b]
      exact hab
    · field_simp [ha0]
      rw [mul_comm c' a, mul_comm a' c]
      exact hac

theorem M3_rigidity (F : Type*) [Field F] (f g : P4 F)
    (hZ : ZP4d 3 f ⊆ ZP4d 3 g) (hf : SupportedOn 2 f) (hall : checkAllTpl = true) :
    ∃ lam : F, g = lam • f := by
  have hg : SupportedOn 2 g := supported_of_ZP4d 2 hZ hf
  obtain ⟨lam2, h2⟩ := degree3_del_rigidity (j := 2) hZ
  obtain ⟨lam0, h0⟩ := degree3_del_rigidity (j := 0) hZ
  have cf2 := M3_coeffs_del2 f hf
  have cg2 := M3_coeffs_del2 g hg
  have cf0 := M3_coeffs_del0 f hf
  have cg0 := M3_coeffs_del0 g hg
  have e2_0 := delCoeff_e3_smul_apply 2 h2 0
  have e2_1 := delCoeff_e3_smul_apply 2 h2 1
  have e2_2 := delCoeff_e3_smul_apply 2 h2 2
  have e2_3 := delCoeff_e3_smul_apply 2 h2 3
  have e2_4 := delCoeff_e3_smul_apply 2 h2 4
  have e2_5 := delCoeff_e3_smul_apply 2 h2 5
  have e0_0 := delCoeff_e3_smul_apply 0 h0 0
  have e0_1 := delCoeff_e3_smul_apply 0 h0 1
  have e0_2 := delCoeff_e3_smul_apply 0 h0 2
  have e0_3 := delCoeff_e3_smul_apply 0 h0 3
  have e0_4 := delCoeff_e3_smul_apply 0 h0 4
  have e0_5 := delCoeff_e3_smul_apply 0 h0 5
  rw [cf2.1, cg2.1] at e2_0
  rw [cf2.2.1, cg2.2.1] at e2_1
  rw [cf2.2.2.1, cg2.2.2.1] at e2_2
  rw [cf2.2.2.2.1, cg2.2.2.2.1] at e2_3
  rw [cf2.2.2.2.2.1, cg2.2.2.2.2.1] at e2_4
  rw [cf2.2.2.2.2.2, cg2.2.2.2.2.2] at e2_5
  rw [cf0.1, cg0.1] at e0_0
  rw [cf0.2.1, cg0.2.1] at e0_1
  rw [cf0.2.2.1, cg0.2.2.1] at e0_2
  rw [cf0.2.2.2.1, cg0.2.2.2.1] at e0_3
  rw [cf0.2.2.2.2.1, cg0.2.2.2.2.1] at e0_4
  rw [cf0.2.2.2.2.2, cg0.2.2.2.2.2] at e0_5
  by_cases hzero : f (e4 3) = 0 ∧ f (e4 13) = 0 ∧ f (e4 22) = 0 ∧ f (e4 19) = 0
  · -- residual support {0, 1, 7}
    have hf3 : f (e4 3) = 0 := hzero.1
    have hf13 : f (e4 13) = 0 := hzero.2.1
    have hf22 : f (e4 22) = 0 := hzero.2.2.1
    have hf19 : f (e4 19) = 0 := hzero.2.2.2
    have hg3 : g (e4 3) = 0 := by rw [e2_1, hf3, mul_zero]
    have hg13 : g (e4 13) = 0 := by rw [e0_2, hf13, mul_zero]
    have hg22 : g (e4 22) = 0 := by rw [e0_4, hf22, mul_zero]
    have hg19 : g (e4 19) = 0 := by rw [e0_5, hf19, mul_zero]
    have hAdjP01 : AdjP (e4 0) (e4 1) :=
      (adjTable_spec hall 0 1).mp rfl
    have hAdjP07 : AdjP (e4 0) (e4 7) :=
      (adjTable_spec hall 0 7).mp rfl
    have hAdjP17 : AdjP (e4 1) (e4 7) :=
      (adjTable_spec hall 1 7).mp rfl
    have h01 := pair_relation_adj F hall f g hZ hAdjP01
    have h07 := pair_relation_adj F hall f g hZ hAdjP07
    have h17 := pair_relation_adj F hall f g hZ hAdjP17
    have hprop := prop_three
      (a := f (e4 0)) (b := f (e4 1)) (c := f (e4 7))
      (a' := g (e4 0)) (b' := g (e4 1)) (c' := g (e4 7))
      (fun h => support_inclusion_P4 F f g hZ h)
      (fun h => support_inclusion_P4 F f g hZ h)
      (fun h => support_inclusion_P4 F f g hZ h)
      h01 h07 h17
    obtain ⟨lam, hval0, hval1, hval7⟩ := hprop
    refine ⟨lam, eq_smul_of_M_values hf hg ?_⟩
    intro i hi
    have hmem := (inMIdx_spec 2 i).mp hi
    simp only [MIdxList, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hval0
    · exact hval1
    · rw [hg3, hf3, mul_zero]
    · exact hval7
    · rw [hg13, hf13, mul_zero]
    · rw [hg22, hf22, mul_zero]
    · rw [hg19, hf19, mul_zero]
  · -- at least one of f3, f13, f22, f19 is nonzero
    have hsome : f (e4 3) ≠ 0 ∨ f (e4 13) ≠ 0 ∨
        f (e4 22) ≠ 0 ∨ f (e4 19) ≠ 0 := by
      by_contra h
      apply hzero
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_contra hh; exact h (Or.inl hh)
      · by_contra hh; exact h (Or.inr (Or.inl hh))
      · by_contra hh; exact h (Or.inr (Or.inr (Or.inl hh)))
      · by_contra hh; exact h (Or.inr (Or.inr (Or.inr hh)))
    have hdiff3 : (lam0 - lam2) * f (e4 3) = 0 := by
      rw [sub_mul, ← e0_3, ← e2_1, sub_self]
    have hdiff13 : (lam0 - lam2) * f (e4 13) = 0 := by
      rw [sub_mul, ← e0_2, ← e2_3, sub_self]
    have hdiff22 : (lam0 - lam2) * f (e4 22) = 0 := by
      rw [sub_mul, ← e0_4, ← e2_5, sub_self]
    have hdiff19 : (lam0 - lam2) * f (e4 19) = 0 := by
      rw [sub_mul, ← e0_5, ← e2_4, sub_self]
    have hlam_eq : lam0 = lam2 := by
      rcases hsome with h3 | h13 | h22 | h19
      · rcases mul_eq_zero.mp hdiff3 with hsub | hz
        · exact sub_eq_zero.mp hsub
        · exact absurd hz h3
      · rcases mul_eq_zero.mp hdiff13 with hsub | hz
        · exact sub_eq_zero.mp hsub
        · exact absurd hz h13
      · rcases mul_eq_zero.mp hdiff22 with hsub | hz
        · exact sub_eq_zero.mp hsub
        · exact absurd hz h22
      · rcases mul_eq_zero.mp hdiff19 with hsub | hz
        · exact sub_eq_zero.mp hsub
        · exact absurd hz h19
    have hg0 : g (e4 0) = lam2 * f (e4 0) := by
      rw [e0_0, hlam_eq]
    have hg3 : g (e4 3) = lam2 * f (e4 3) := e2_1
    have hg7 : g (e4 7) = lam2 * f (e4 7) := e2_2
    have hg13 : g (e4 13) = lam2 * f (e4 13) := e2_3
    have hg22 : g (e4 22) = lam2 * f (e4 22) := e2_5
    have hg19 : g (e4 19) = lam2 * f (e4 19) := e2_4
    have hg1 : g (e4 1) = lam2 * f (e4 1) := by
      have hp : g (e4 1) + g (e4 7) = lam2 * (f (e4 1) + f (e4 7)) := by
        rw [e0_1, hlam_eq]
      calc
        g (e4 1) = (g (e4 1) + g (e4 7)) - g (e4 7) := by ring
        _ = lam2 * (f (e4 1) + f (e4 7)) - g (e4 7) := by rw [hp]
        _ = lam2 * (f (e4 1) + f (e4 7)) - lam2 * f (e4 7) := by rw [hg7]
        _ = lam2 * f (e4 1) := by ring
    refine ⟨lam2, eq_smul_of_M_values hf hg ?_⟩
    intro i hi
    have hmem := (inMIdx_spec 2 i).mp hi
    simp only [MIdxList, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hg0
    · exact hg1
    · exact hg3
    · exact hg7
    · exact hg13
    · exact hg22
    · exact hg19

def AdjPU (σ τ : Equiv.Perm (Fin 4)) : Prop := AdjP σ τ ∨ AdjP τ σ

theorem pair_relation_adjPU (F : Type*) [Field F]
    (hall : checkAllTpl = true) (f g : P4 F)
    (hZ : ZP4d 3 f ⊆ ZP4d 3 g)
    {σ τ : Equiv.Perm (Fin 4)} (hAdj : AdjPU σ τ) :
    f σ * g τ = f τ * g σ := by
  rcases hAdj with h | h
  · exact pair_relation_adj F hall f g hZ h
  · exact (pair_relation_adj F hall f g hZ h).symm

theorem propagate_reachWithin_undir {F : Type*} [Field F]
    (hall : checkAllTpl = true) (f g : P4 F)
    (hZ : ZP4d 3 f ⊆ ZP4d 3 g) (lam : F) (a0 : Equiv.Perm (Fin 4))
    (ha0S : a0 ∈ suppP f) (ha0eq : g a0 = lam * f a0) :
    ∀ x ∈ ReachWithin AdjPU (suppP f) a0, g x = lam * f x := by
  intro x hx
  let T : Set (Equiv.Perm (Fin 4)) :=
    {y | y ∉ suppP f ∨ g y = lam * f y}
  have hxT : x ∈ T := by
    apply hx
    · exact Or.inr ha0eq
    · intro u huT huS v hvS huv
      have hueq : g u = lam * f u := by
        rcases huT with hnot | heq
        · exact absurd huS hnot
        · exact heq
      have hedge := pair_relation_adjPU F hall f g hZ huv
      have hfu : f u ≠ 0 := huS
      have hgv : g v = lam * f v := by
        rw [hueq] at hedge
        have h1 : f u * g v = f u * (lam * f v) := by
          rw [hedge]
          ring
        exact mul_left_cancel₀ hfu h1
      exact Or.inr hgv
  have hxS : x ∈ suppP f := reach_subset AdjPU (suppP f) ha0S hx
  rcases hxT with hnot | heq
  · exact absurd hxS hnot
  · exact heq

/-! ## Finite support classification on indices -/

def inBIdx (b : Fin 6 → Bool) (v : Fin 24) : Bool :=
  (List.finRange 6).any fun t => b t && (nonNbrIdx t == v)

def inCIdx (b : Fin 6 → Bool) (v : Fin 24) : Bool :=
  (List.finRange 6).all fun t => (!b t) || (!adjTable (nonNbrIdx t) v)

def inSIdx (b : Fin 6 → Bool) (v : Fin 24) : Bool :=
  inBIdx b v || inCIdx b v

def inTranslateIdx (a : Fin 24) (k : Fin 3) (v : Fin 24) : Bool :=
  (List.finRange 24).any fun w => inMIdx k w && (mulIdxTable a w == v)

def containedIdx (b : Fin 6 → Bool) (a : Fin 24) (k : Fin 3) : Bool :=
  (List.finRange 24).all fun v => (!inSIdx b v) || inTranslateIdx a k v

def classifyWitness (b0 b1 b2 b3 b4 b5 : Bool) : Fin 24 × Fin 3 :=
  match b0, b1, b2, b3, b4, b5 with
  | false, false, false, false, false, false => (0, 0)
  | true, false, false, false, false, false => (5, 2)
  | false, true, false, false, false, false => (0, 2)
  | true, true, false, false, false, false => (7, 2)
  | false, false, true, false, false, false => (10, 2)
  | true, false, true, false, false, false => (5, 2)
  | false, true, true, false, false, false => (13, 2)
  | true, true, true, false, false, false => (19, 2)
  | false, false, false, true, false, false => (7, 2)
  | true, false, false, true, false, false => (5, 2)
  | false, true, false, true, false, false => (0, 2)
  | true, true, false, true, false, false => (7, 2)
  | false, false, true, true, false, false => (5, 2)
  | true, false, true, true, false, false => (5, 2)
  | false, true, true, true, false, false => (19, 2)
  | true, true, true, true, false, false => (19, 2)
  | false, false, false, false, true, false => (13, 2)
  | true, false, false, false, true, false => (10, 2)
  | false, true, false, false, true, false => (0, 2)
  | true, true, false, false, true, false => (19, 2)
  | false, false, true, false, true, false => (10, 2)
  | true, false, true, false, true, false => (10, 2)
  | false, true, true, false, true, false => (13, 2)
  | true, true, true, false, true, false => (19, 2)
  | false, false, false, true, true, false => (0, 2)
  | true, false, false, true, true, false => (19, 2)
  | false, true, false, true, true, false => (0, 2)
  | true, true, false, true, true, false => (19, 2)
  | false, false, true, true, true, false => (19, 2)
  | true, false, true, true, true, false => (19, 2)
  | false, true, true, true, true, false => (19, 2)
  | true, true, true, true, true, false => (19, 2)
  | false, false, false, false, false, true => (1, 2)
  | true, false, false, false, false, true => (0, 1)
  | false, true, false, false, false, true => (0, 0)
  | true, true, false, false, false, true => (19, 2)
  | false, false, true, false, false, true => (19, 2)
  | true, false, true, false, false, true => (19, 2)
  | false, true, true, false, false, true => (19, 2)
  | true, true, true, false, false, true => (19, 2)
  | false, false, false, true, false, true => (18, 1)
  | true, false, false, true, false, true => (19, 2)
  | false, true, false, true, false, true => (19, 2)
  | true, true, false, true, false, true => (19, 2)
  | false, false, true, true, false, true => (19, 2)
  | true, false, true, true, false, true => (19, 2)
  | false, true, true, true, false, true => (19, 2)
  | true, true, true, true, false, true => (19, 2)
  | false, false, false, false, true, true => (18, 0)
  | true, false, false, false, true, true => (19, 2)
  | false, true, false, false, true, true => (19, 2)
  | true, true, false, false, true, true => (19, 2)
  | false, false, true, false, true, true => (19, 2)
  | true, false, true, false, true, true => (19, 2)
  | false, true, true, false, true, true => (19, 2)
  | true, true, true, false, true, true => (19, 2)
  | false, false, false, true, true, true => (19, 2)
  | true, false, false, true, true, true => (19, 2)
  | false, true, false, true, true, true => (19, 2)
  | true, true, false, true, true, true => (19, 2)
  | false, false, true, true, true, true => (19, 2)
  | true, false, true, true, true, true => (19, 2)
  | false, true, true, true, true, true => (19, 2)
  | true, true, true, true, true, true => (19, 2)

theorem containedIdx_witness (b0 b1 b2 b3 b4 b5 : Bool)
    (hnon : (b0 || b1 || b2 || b3 || b4 || b5) = true) :
    containedIdx (fun i : Fin 6 => match i with
      | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2
      | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | _ => b5)
      (classifyWitness b0 b1 b2 b3 b4 b5).1
      (classifyWitness b0 b1 b2 b3 b4 b5).2 = true := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    first | rfl | exact nomatch hnon

theorem inBIdx_spec (b : Fin 6 → Bool) (v : Fin 24) :
    inBIdx b v = true ↔ ∃ t : Fin 6, b t = true ∧ nonNbrIdx t = v := by
  unfold inBIdx
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t, _, ht⟩
    rw [Bool.and_eq_true, beq_iff_eq] at ht
    exact ⟨t, ht.1, ht.2⟩
  · rintro ⟨t, hbt, htv⟩
    refine ⟨t, List.mem_finRange t, ?_⟩
    rw [Bool.and_eq_true, beq_iff_eq]
    exact ⟨hbt, htv⟩

theorem inCIdx_spec (b : Fin 6 → Bool) (v : Fin 24) :
    inCIdx b v = true ↔
      ∀ t : Fin 6, b t = true → adjTable (nonNbrIdx t) v = false := by
  unfold inCIdx
  rw [List.all_eq_true]
  constructor
  · intro h t hbt
    have ht := h t (List.mem_finRange t)
    rw [Bool.or_eq_true, bool_not_eq_true_iff, bool_not_eq_true_iff] at ht
    rcases ht with hnb | hadj
    · rw [hnb] at hbt
      exact nomatch hbt
    · exact hadj
  · intro h t _
    rw [Bool.or_eq_true, bool_not_eq_true_iff, bool_not_eq_true_iff]
    by_cases hbt : b t = true
    · exact Or.inr (h t hbt)
    · left
      cases hb : b t with
      | false => rfl
      | true => exact absurd hb hbt

theorem inSIdx_spec (b : Fin 6 → Bool) (v : Fin 24) :
    inSIdx b v = true ↔ inBIdx b v = true ∨ inCIdx b v = true := by
  unfold inSIdx
  rw [Bool.or_eq_true]

theorem inTranslateIdx_spec (a : Fin 24) (k : Fin 3) (v : Fin 24) :
    inTranslateIdx a k v = true ↔
      ∃ w : Fin 24, inMIdx k w = true ∧ mulIdxTable a w = v := by
  unfold inTranslateIdx
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w, _, hw⟩
    rw [Bool.and_eq_true, beq_iff_eq] at hw
    exact ⟨w, hw.1, hw.2⟩
  · rintro ⟨w, hw, hwv⟩
    refine ⟨w, List.mem_finRange w, ?_⟩
    rw [Bool.and_eq_true, beq_iff_eq]
    exact ⟨hw, hwv⟩

theorem containedIdx_spec (b : Fin 6 → Bool) (a : Fin 24) (k : Fin 3)
    (hc : containedIdx b a k = true) :
    ∀ v : Fin 24, inSIdx b v = true →
      ∃ w : Fin 24, inMIdx k w = true ∧ mulIdxTable a w = v := by
  intro v hvS
  unfold containedIdx at hc
  rw [List.all_eq_true] at hc
  have hv := hc v (List.mem_finRange v)
  rw [Bool.or_eq_true, bool_not_eq_true_iff] at hv
  rcases hv with hnot | ht
  · rw [hnot] at hvS
    exact nomatch hvS
  · exact (inTranslateIdx_spec a k v).mp ht

def AdjIU (a b : Fin 24) : Prop := AdjI a b ∨ AdjI b a

theorem adjTable_spec_false (hall : checkAllTpl = true) (a b : Fin 24) :
    adjTable a b = false ↔ ¬ AdjP (e4 a) (e4 b) := by
  constructor
  · intro h hadj
    have ht := (adjTable_spec hall a b).mpr hadj
    rw [h] at ht
    exact nomatch ht
  · intro hnot
    cases hb : adjTable a b with
    | false => rfl
    | true => exact absurd ((adjTable_spec hall a b).mp hb) hnot

theorem disconnected_support_subset_translate (hall : checkAllTpl = true)
    (S : Set (Fin 24)) (h0 : (0 : Fin 24) ∈ S)
    (hnotconn : ∃ x : Fin 24, x ∈ S ∧
      x ∉ ReachWithin AdjIU S 0) :
    ∃ (a : Fin 24) (k : Fin 3),
      ∀ v : Fin 24, v ∈ S → ∃ w : Fin 24,
        inMIdx k w = true ∧ mulIdxTable a w = v := by
  classical
  let R : Set (Fin 24) := ReachWithin AdjIU S 0
  have h0R : (0 : Fin 24) ∈ R := mem_reach_self AdjIU S 0
  have hRS : R ⊆ S := reach_subset AdjIU S h0
  let B : Set (Fin 24) := {v | v ∈ S ∧ v ∉ R}
  have hBnon : ∃ u, u ∈ B := by
    rcases hnotconn with ⟨x, hxS, hxR⟩
    exact ⟨x, hxS, hxR⟩
  have hBnonnbr : ∀ u ∈ B, ∃ t : Fin 6, nonNbrIdx t = u := by
    intro u huB
    have huS : u ∈ S := huB.1
    have huR : u ∉ R := huB.2
    have hu0 : u ≠ 0 := by
      intro h; apply huR; rw [h]; exact h0R
    have htab : adjTable 0 u = false := by
      cases ht : adjTable 0 u with
      | false => rfl
      | true =>
        have hu01 : u ≠ 0 := hu0
        have hAdj : AdjI 0 u := ⟨hu01.symm, ht⟩
        have hAdjU : AdjIU 0 u := Or.inl hAdj
        have huR' : u ∈ R := reach_closed AdjIU S h0R h0 huS hAdjU
        exact absurd huR' huR
    exact nonNbr_of_adjTable_zero u hu0 htab
  let b : Fin 6 → Bool := fun t => if nonNbrIdx t ∈ B then true else false
  have hb_spec : ∀ t : Fin 6, b t = true ↔ nonNbrIdx t ∈ B := by
    intro t
    unfold b
    by_cases hmem : nonNbrIdx t ∈ B
    · rw [if_pos hmem]
      constructor
      · intro _; exact hmem
      · intro _; rfl
    · rw [if_neg hmem]
      constructor
      · intro h; exact nomatch h
      · intro h; exact absurd h hmem
  have hb_nonempty : (b 0 || b 1 || b 2 || b 3 || b 4 || b 5) = true := by
    rcases hBnon with ⟨u, huB⟩
    rcases hBnonnbr u huB with ⟨t, ht⟩
    have hbt : b t = true := (hb_spec t).mpr (by rw [ht]; exact huB)
    fin_cases t
    · change b 0 = true at hbt; simp only [hbt, Bool.true_or, Bool.or_true]
    · change b 1 = true at hbt; simp only [hbt, Bool.true_or, Bool.or_true]
    · change b 2 = true at hbt; simp only [hbt, Bool.true_or, Bool.or_true]
    · change b 3 = true at hbt; simp only [hbt, Bool.true_or, Bool.or_true]
    · change b 4 = true at hbt; simp only [hbt, Bool.true_or, Bool.or_true]
    · change b 5 = true at hbt; simp only [hbt, Bool.true_or, Bool.or_true]
  let bFn : Fin 6 → Bool := fun i => match i with
    | ⟨0, _⟩ => b 0 | ⟨1, _⟩ => b 1 | ⟨2, _⟩ => b 2
    | ⟨3, _⟩ => b 3 | ⟨4, _⟩ => b 4 | _ => b 5
  have hbFn : bFn = b := by
    funext i
    fin_cases i <;> rfl
  have hcontained := containedIdx_witness (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) hb_nonempty
  rw [← hbFn] at hcontained
  let p := classifyWitness (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)
  have hc : containedIdx b p.1 p.2 = true := hcontained
  refine ⟨p.1, p.2, ?_⟩
  intro v hvS
  have hinS : inSIdx b v = true := by
    by_cases hvB : v ∈ B
    · rcases hBnonnbr v hvB with ⟨t, ht⟩
      have hbt : b t = true := (hb_spec t).mpr (by rw [ht]; exact hvB)
      have hinB : inBIdx b v = true :=
        (inBIdx_spec b v).mpr ⟨t, hbt, ht⟩
      exact (inSIdx_spec b v).mpr (Or.inl hinB)
    · have hvR : v ∈ R := by
        by_contra hvRn
        exact hvB ⟨hvS, hvRn⟩
      have hinC : inCIdx b v = true := by
        rw [inCIdx_spec]
        intro t hbt
        cases htab : adjTable (nonNbrIdx t) v with
        | false => rfl
        | true =>
          have huB : nonNbrIdx t ∈ B := (hb_spec t).mp hbt
          have huS : nonNbrIdx t ∈ S := huB.1
          have huR : nonNbrIdx t ∉ R := huB.2
          have huv_ne : nonNbrIdx t ≠ v := by
            intro heq
            apply huR
            rw [heq]
            exact hvR
          have hAdjI : AdjI (nonNbrIdx t) v := ⟨huv_ne, htab⟩
          have hAdjU : AdjIU v (nonNbrIdx t) := Or.inr hAdjI
          have huR' : nonNbrIdx t ∈ R :=
            reach_closed AdjIU S hvR hvS huS hAdjU
          exact absurd huR' huR
      exact (inSIdx_spec b v).mpr (Or.inr hinC)
  exact containedIdx_spec b p.1 p.2 hc v hinS

lemma perm_mul_symm (ρ : Equiv.Perm (Fin 4)) : ρ * ρ.symm = 1 := by
  apply Equiv.ext
  intro i
  rw [Equiv.Perm.mul_def, Equiv.trans_apply]
  rw [show (1 : Equiv.Perm (Fin 4)) i = i from rfl]
  exact Equiv.apply_symm_apply ρ i

lemma perm_symm_mul (ρ : Equiv.Perm (Fin 4)) : ρ.symm * ρ = 1 := by
  apply Equiv.ext
  intro i
  rw [Equiv.Perm.mul_def, Equiv.trans_apply]
  rw [show (1 : Equiv.Perm (Fin 4)) i = i from rfl]
  exact Equiv.symm_apply_apply ρ i

lemma permCoeff4_injective (F : Type*) [Field F] (ρ : Equiv.Perm (Fin 4)) :
    Function.Injective (permCoeff4 (F := F) ρ) := by
  intro f g h
  funext σ
  have hη := congrFun h (ρ.symm * σ)
  unfold permCoeff4 at hη
  have hmul : ρ * (ρ.symm * σ) = σ := by
    rw [← mul_assoc, perm_mul_symm ρ, one_mul]
  rw [hmul] at hη
  exact hη

lemma permCoeff4_smul (F : Type*) [Field F] (ρ : Equiv.Perm (Fin 4))
    (lam : F) (f : P4 F) :
    permCoeff4 ρ (lam • f) = lam • permCoeff4 ρ f := by
  funext σ
  simp only [permCoeff4, Pi.smul_apply, smul_eq_mul]

lemma permCoeff_transfer_back (F : Type*) [Field F] (ρ : Equiv.Perm (Fin 4))
    {f g : P4 F} {lam : F}
    (h : permCoeff4 ρ g = lam • permCoeff4 ρ f) :
    g = lam • f := by
  apply permCoeff4_injective F ρ
  rw [h, permCoeff4_smul]

theorem rigidity_of_support_translate (F : Type*) [Field F]
    (hall : checkAllTpl = true)
    {ρ : Equiv.Perm (Fin 4)} {k : Fin 3} {f g : P4 F}
    (hZ : ZP4d 3 f ⊆ ZP4d 3 g)
    (hf : ∀ i : Fin 24, inMIdx k i = false → f (ρ * e4 i) = 0) :
    ∃ lam : F, g = lam • f := by
  have hf' : SupportedOn k (permCoeff4 ρ f) := by
    intro i hi
    unfold permCoeff4
    exact hf i hi
  have hZ' : ZP4d 3 (permCoeff4 ρ f) ⊆ ZP4d 3 (permCoeff4 ρ g) :=
    (ZP4d_permCoeff_iff ρ f g).mpr hZ
  have hres : ∃ lam : F, permCoeff4 ρ g = lam • permCoeff4 ρ f := by
    fin_cases k
    · exact M1_rigidity F (permCoeff4 ρ f) (permCoeff4 ρ g) hZ' hf'
    · exact M2_rigidity F (permCoeff4 ρ f) (permCoeff4 ρ g) hZ' hf'
    · exact M3_rigidity F (permCoeff4 ρ f) (permCoeff4 ρ g) hZ' hf' hall
  obtain ⟨lam, hlam⟩ := hres
  exact ⟨lam, permCoeff_transfer_back F ρ hlam⟩

lemma pair_relation_idx (F : Type*) [Field F] (hall : checkAllTpl = true)
    (f g : P4 F) (hZ : ZP4d 3 f ⊆ ZP4d 3 g)
    {a b : Fin 24} (hAdj : AdjI a b) :
    f (e4 a) * g (e4 b) = f (e4 b) * g (e4 a) := by
  exact pair_relation_adj F hall f g hZ ((AdjI_iff_AdjP hall a b).mp hAdj)

lemma pair_relation_idxU (F : Type*) [Field F] (hall : checkAllTpl = true)
    (f g : P4 F) (hZ : ZP4d 3 f ⊆ ZP4d 3 g)
    {a b : Fin 24} (hAdj : AdjIU a b) :
    f (e4 a) * g (e4 b) = f (e4 b) * g (e4 a) := by
  rcases hAdj with h | h
  · exact pair_relation_idx F hall f g hZ h
  · exact (pair_relation_idx F hall f g hZ h).symm

def suppIdx {F : Type*} [Field F] (f : P4 F) : Set (Fin 24) :=
  {i | f (e4 i) ≠ 0}

theorem propagate_idx {F : Type*} [Field F]
    (hall : checkAllTpl = true) (f g : P4 F)
    (hZ : ZP4d 3 f ⊆ ZP4d 3 g) (lam : F) (a0 : Fin 24)
    (ha0S : a0 ∈ suppIdx f) (ha0eq : g (e4 a0) = lam * f (e4 a0)) :
    ∀ x ∈ ReachWithin AdjIU (suppIdx f) a0,
      g (e4 x) = lam * f (e4 x) := by
  intro x hx
  let T : Set (Fin 24) := {y | y ∉ suppIdx f ∨ g (e4 y) = lam * f (e4 y)}
  have hxT : x ∈ T := by
    apply hx
    · exact Or.inr ha0eq
    · intro u huT huS v hvS huv
      have hueq : g (e4 u) = lam * f (e4 u) := by
        rcases huT with hnot | heq
        · exact absurd huS hnot
        · exact heq
      have hedge := pair_relation_idxU F hall f g hZ huv
      have hfu : f (e4 u) ≠ 0 := huS
      have hgv : g (e4 v) = lam * f (e4 v) := by
        rw [hueq] at hedge
        have h1 : f (e4 u) * g (e4 v) = f (e4 u) * (lam * f (e4 v)) := by
          rw [hedge]
          ring
        exact mul_left_cancel₀ hfu h1
      exact Or.inr hgv
  have hxS : x ∈ suppIdx f := reach_subset AdjIU (suppIdx f) ha0S hx
  rcases hxT with hnot | heq
  · exact absurd hxS hnot
  · exact heq

lemma eq_smul_of_all_idx {F : Type*} [Field F] (f g : P4 F) (lam : F)
    (hvals : ∀ i : Fin 24, g (e4 i) = lam * f (e4 i)) :
    g = lam • f := by
  funext σ
  let i : Fin 24 := e4.symm σ
  have hσ : e4 i = σ := e4.apply_symm_apply σ
  rw [← hσ]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact hvals i

theorem rigidity_of_connected_idx (F : Type*) [Field F]
    (hall : checkAllTpl = true) {f g : P4 F}
    (hZ : ZP4d 3 f ⊆ ZP4d 3 g) {a0 : Fin 24}
    (ha0S : a0 ∈ suppIdx f)
    (hconn : ∀ x : Fin 24, x ∈ suppIdx f →
      x ∈ ReachWithin AdjIU (suppIdx f) a0) :
    ∃ lam : F, g = lam • f := by
  have hg0 : ∀ i : Fin 24, f (e4 i) = 0 → g (e4 i) = 0 := by
    intro i hi
    exact support_inclusion_P4 F f g hZ hi
  let lam : F := g (e4 a0) / f (e4 a0)
  have hfa0 : f (e4 a0) ≠ 0 := ha0S
  have ha0eq : g (e4 a0) = lam * f (e4 a0) := by
    unfold lam
    field_simp [hfa0]
  refine ⟨lam, eq_smul_of_all_idx f g lam ?_⟩
  intro i
  by_cases hi : f (e4 i) ≠ 0
  · exact propagate_idx hall f g hZ lam a0 ha0S ha0eq i (hconn i hi)
  · have hfi : f (e4 i) = 0 := by by_contra h; exact hi h
    have hgi : g (e4 i) = 0 := hg0 i hfi
    rw [hgi, hfi, mul_zero]

lemma mulIdxTable_left_cancel (a w i : Fin 24)
    (h : mulIdxTable a w = mulIdxTable a i) : w = i := by
  have h1 := congrArg e4 h
  rw [mulIdxTable_spec, mulIdxTable_spec] at h1
  have h2 : e4 w = e4 i := mul_left_cancel h1
  exact e4.injective h2

theorem P4d_three_nullstellensatz_of_check (F : Type*) [Field F]
    (hall : checkAllTpl = true) (f g : P4 F)
    (hZ : ZP4d 3 f ⊆ ZP4d 3 g) :
    ∃ lam : F, g = lam • f := by
  by_cases hsupp : ∃ a0 : Fin 24, f (e4 a0) ≠ 0
  · obtain ⟨a0, ha0⟩ := hsupp
    let ρ0 : Equiv.Perm (Fin 4) := e4 a0
    let f' : P4 F := permCoeff4 ρ0 f
    let g' : P4 F := permCoeff4 ρ0 g
    have hZ' : ZP4d 3 f' ⊆ ZP4d 3 g' :=
      (ZP4d_permCoeff_iff ρ0 f g).mpr hZ
    have h0S : (0 : Fin 24) ∈ suppIdx f' := by
      change f' (e4 0) ≠ 0
      unfold f' permCoeff4
      rw [e4_zero, mul_one]
      exact ha0
    by_cases hconn : ∀ x : Fin 24, x ∈ suppIdx f' →
        x ∈ ReachWithin AdjIU (suppIdx f') 0
    · obtain ⟨lam, hlam⟩ :=
        rigidity_of_connected_idx F hall hZ' h0S hconn
      exact ⟨lam, permCoeff_transfer_back F ρ0 hlam⟩
    · have hnotconn : ∃ x : Fin 24, x ∈ suppIdx f' ∧
          x ∉ ReachWithin AdjIU (suppIdx f') 0 := by
        by_contra hno
        apply hconn
        intro x hx
        by_contra hxn
        exact hno ⟨x, hx, hxn⟩
      obtain ⟨a, k, hsub⟩ :=
        disconnected_support_subset_translate hall (suppIdx f') h0S hnotconn
      have hf_trans : ∀ i : Fin 24, inMIdx k i = false →
          f ((ρ0 * e4 a) * e4 i) = 0 := by
        intro i hi
        by_contra hfne
        let v : Fin 24 := mulIdxTable a i
        have hv_supp : v ∈ suppIdx f' := by
          change f' (e4 v) ≠ 0
          unfold f' permCoeff4
          show f (ρ0 * e4 v) ≠ 0
          rw [show e4 v = e4 a * e4 i from mulIdxTable_spec a i]
          have hfne' : f (ρ0 * (e4 a * e4 i)) ≠ 0 := by
            rw [← mul_assoc]
            exact hfne
          exact hfne'
        obtain ⟨w, hwM, hwv⟩ := hsub v hv_supp
        have hwi : w = i := by
          apply mulIdxTable_left_cancel a w i
          exact hwv
        rw [hwi] at hwM
        rw [hi] at hwM
        exact nomatch hwM
      have hf_trans' : ∀ i : Fin 24, inMIdx k i = false →
          f ((ρ0 * e4 a) * e4 i) = 0 := hf_trans
      obtain ⟨lam, hlam⟩ :=
        rigidity_of_support_translate F hall hZ (ρ := ρ0 * e4 a) (k := k) hf_trans'
      exact ⟨lam, hlam⟩
  · have hfzero : ∀ i : Fin 24, f (e4 i) = 0 := by
      intro i
      by_contra h
      exact hsupp ⟨i, h⟩
    have hgzero : ∀ i : Fin 24, g (e4 i) = 0 :=
      fun i => support_inclusion_P4 F f g hZ (hfzero i)
    refine ⟨0, eq_smul_of_all_idx f g 0 ?_⟩
    intro i
    rw [hgzero i, hfzero i, mul_zero]

theorem P4d_three_nullstellensatz_ZP4d_of_check (F : Type*) [Field F]
    (hall : checkAllTpl = true) (f g : P4 F)
    (hZ : ZP4d 3 f ⊆ ZP4d 3 g) : ∃ lam : F, g = lam • f :=
  P4d_three_nullstellensatz_of_check F hall f g hZ

theorem P4d_three_nullstellensatz (F : Type*) [Field F] (f g : P4 F)
    (h : ∀ x : Fin 4 → M3 F, evalP4d 3 f x = 0 → evalP4d 3 g x = 0) :
    ∃ lam : F, g = lam • f :=
  P4d_three_nullstellensatz_of_check F checkAllTpl_true f g h

theorem P4d_three_nullstellensatz_ZP4d (F : Type*) [Field F] (f g : P4 F)
    (hZ : ZP4d 3 f ⊆ ZP4d 3 g) :
    ∃ lam : F, g = lam • f :=
  P4d_three_nullstellensatz_of_check F checkAllTpl_true f g hZ

def W_M3 (F : Type*) [Field F] (f : P4 F) : Set (P4 F) :=
  {g | ZP4d 3 f ⊆ ZP4d 3 g}

theorem mem_W_M3_iff (F : Type*) [Field F] (f g : P4 F) :
    g ∈ W_M3 F f ↔ ∃ lam : F, g = lam • f := by
  constructor
  · intro h
    exact P4d_three_nullstellensatz_ZP4d F f g h
  · rintro ⟨lam, rfl⟩ x hx
    change evalP4d 3 f x = 0 at hx
    change evalP4d 3 (lam • f) x = 0
    rw [evalP4d_smul, hx, smul_zero]

theorem W_M3_eq_line (F : Type*) [Field F] (f : P4 F) :
    W_M3 F f = {g : P4 F | ∃ lam : F, g = lam • f} := by
  ext g
  exact mem_W_M3_iff F f g

theorem W_M3_eq_span (F : Type*) [Field F] (f : P4 F) :
    W_M3 F f = (Submodule.span F {f} : Set (P4 F)) := by
  ext g
  rw [mem_W_M3_iff]
  change (∃ lam : F, g = lam • f) ↔ g ∈ Submodule.span F {f}
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨lam, rfl⟩
    exact ⟨lam, rfl⟩
  · rintro ⟨lam, hlam⟩
    exact ⟨lam, hlam.symm⟩

theorem PI34_eq_bot (F : Type*) [Field F] : PI4d F 3 = ⊥ :=
  PI4d_three_eq_bot F

theorem P4d_three_separator (F : Type*) [Field F] (f g : P4 F) :
    (∃ lam : F, g = lam • f) ∨
      ∃ x : Fin 4 → M3 F, evalP4d 3 f x = 0 ∧ evalP4d 3 g x ≠ 0 := by
  classical
  by_cases hp : ∃ lam : F, g = lam • f
  · exact Or.inl hp
  · right
    by_contra hnone
    apply hp
    have hZ : ZP4d 3 f ⊆ ZP4d 3 g := by
      intro x hx
      change evalP4d 3 f x = 0 at hx
      change evalP4d 3 g x = 0
      by_contra hgx
      exact hnone ⟨x, hx, hgx⟩
    exact P4d_three_nullstellensatz_ZP4d F f g hZ

end Zpd
