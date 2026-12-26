import Research.Zpd.AffineRankN11PlaneKnf
import Research.Zpd.AffineRankN11PlaneSpan

/-!
# Column-membership forms for a two-plane of `F_2^6`

For a two-plane `V = span{v6OfNat a, v6OfNat b}` with pivot rows
`p, q : Fin 6` satisfying `PivotCond a b p q` (the 2x2 pivot minor is `1`),
the condition `col_j(A) ∈ V` is equivalent to four linear equations on the
six entries of column `j`.  This module constructs the 36-coordinate linear
map `genLinearMap` on `K_nf`, proves that its kernel is `L_V`, and proves
that the annihilator of `L_V` is the span of the 36 functionals attached to
the mask list `genMaskListFrom`.

The masks `formMask` are 31-bit natural numbers in the free coordinates of
`K_nf`, matching the literal tables in `N11PlaneData`.
-/

open Matrix ZpdAffineRank
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000000

namespace ZpdAffineRank
namespace N11
namespace Finite

/-! ## Entry masks of `K_nf` -/

/-- A one-bit mask at position `n`, kept as a named def so that the
entry-mask proofs can rewrite it before it reduces to a numeral. -/
def bitMask (n : Nat) : Nat := 1 <<< n

/-- A bounded `Fin 31` position from a natural numeral by reduction modulo 31. -/
def bitPos (n : Nat) : Fin 31 :=
  ⟨n % 31, Nat.mod_lt n (Nat.zero_lt_succ 30)⟩

/-- A one-bit mask indexed by a bounded `Fin 31` position. -/
def bitMaskFin (k : Fin 31) : Nat := 1 <<< k.val

/-- The 31-bit mask of the linear form `A ↦ A i j` on `K_nf`. -/
def entryMask (i j : Nat) : Nat :=
  match i, j with
  | 0, 0 => bitMaskFin (bitPos 0)
  | 0, 1 => bitMaskFin (bitPos 1)
  | 0, 2 => 0
  | 0, 3 => bitMaskFin (bitPos 2)
  | 0, 4 => bitMaskFin (bitPos 3)
  | 0, 5 => bitMaskFin (bitPos 4)
  | 1, 0 => bitMaskFin (bitPos 5)
  | 1, 1 => bitMaskFin (bitPos 6)
  | 1, 2 => bitMaskFin (bitPos 7)
  | 1, 3 => bitMaskFin (bitPos 18) ^^^ bitMaskFin (bitPos 25)
  | 1, 4 => bitMaskFin (bitPos 19)
  | 1, 5 => 0
  | 2, 0 => bitMaskFin (bitPos 8)
  | 2, 1 => bitMaskFin (bitPos 9)
  | 2, 2 => bitMaskFin (bitPos 10)
  | 2, 3 => bitMaskFin (bitPos 11)
  | 2, 4 => bitMaskFin (bitPos 12)
  | 2, 5 => bitMaskFin (bitPos 13)
  | 3, 0 => bitMaskFin (bitPos 14)
  | 3, 1 => bitMaskFin (bitPos 15)
  | 3, 2 => bitMaskFin (bitPos 16)
  | 3, 3 => bitMaskFin (bitPos 17)
  | 3, 4 => bitMaskFin (bitPos 18)
  | 3, 5 => bitMaskFin (bitPos 19)
  | 4, 0 => bitMaskFin (bitPos 20)
  | 4, 1 => bitMaskFin (bitPos 21)
  | 4, 2 => bitMaskFin (bitPos 22)
  | 4, 3 => bitMaskFin (bitPos 23)
  | 4, 4 => bitMaskFin (bitPos 24)
  | 4, 5 => bitMaskFin (bitPos 25)
  | 5, 0 => bitMaskFin (bitPos 26)
  | 5, 1 => bitMaskFin (bitPos 27)
  | 5, 2 => bitMaskFin (bitPos 28)
  | 5, 3 => bitMaskFin (bitPos 29)
  | 5, 4 => bitMaskFin (bitPos 30)
  | 5, 5 => bitMaskFin (bitPos 0) ^^^ bitMaskFin (bitPos 6) ^^^ bitMaskFin (bitPos 10) ^^^ bitMaskFin (bitPos 17) ^^^ bitMaskFin (bitPos 24)
  | _, _ => 0

/-- `vecOfNat (1 <<< k)` is the `k`-th standard basis vector. -/
lemma vecOfNat_pow_two (k : Fin 31) :
    vecOfNat (1 <<< k.val) = Pi.single k (1 : F2) := by
  funext i
  unfold vecOfNat bitZ
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  by_cases hik : i = k
  · subst hik
    rw [Nat.testBit_two_pow_self]
    simp only [if_true, Pi.single_eq_same]
  · have hne : k.val ≠ i.val := fun h => hik (Fin.ext h.symm)
    rw [Nat.testBit_two_pow_of_ne hne]
    simp only [Bool.false_eq_true, ite_false]
    rw [Pi.single_eq_of_ne hik]

/-- The same basis-vector statement with the named `bitMask`. -/
lemma vecOfNat_bitMask (n : Nat) : vecOfNat (bitMask n) = vecOfNat (1 <<< n) := rfl

lemma dotVec_vecOfNat_pow_two (k : Fin 31) (x : Vec31) :
    dotVec (vecOfNat (1 <<< k.val)) x = x k := by
  rw [vecOfNat_pow_two k, dotVec_comm, dotVec_single_right]

lemma dotVec_bitMaskFin (k : Fin 31) (x : Vec31) :
    dotVec (vecOfNat (bitMaskFin k)) x = x k := by
  unfold bitMaskFin
  exact dotVec_vecOfNat_pow_two k x

lemma dotVec_bitMaskFin_freeCoord (k : Fin 31) (A : KNf F2) :
    dotVec (vecOfNat (bitMaskFin k)) (freeCoord A) =
      A.1 (freePos k).1 (freePos k).2 := by
  rw [dotVec_bitMaskFin]
  rfl

lemma dotVec_vecOfNat_bit (n : Nat) (x : Vec31) :
    dotVec (vecOfNat (1 <<< n)) x = if h : n < 31 then x ⟨n, h⟩ else 0 := by
  by_cases h : n < 31
  · rw [dif_pos h]
    have := dotVec_vecOfNat_pow_two (⟨n, h⟩ : Fin 31) x
    simpa using this
  · rw [dif_neg h]
    have hz : vecOfNat (1 <<< n) = 0 := by
      funext i
      unfold vecOfNat bitZ
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hne : n ≠ i.val := fun hn => h (hn ▸ i.isLt)
      rw [Nat.testBit_two_pow_of_ne hne]
      rfl
    rw [hz, dotVec_zero_left]

/-- The bit-mask version of `dotVec_vecOfNat_bit`. -/
lemma dotVec_vecOfNat_bitMask (n : Nat) (x : Vec31) :
    dotVec (vecOfNat (bitMask n)) x = if h : n < 31 then x ⟨n, h⟩ else 0 := by
  unfold bitMask
  exact dotVec_vecOfNat_bit n x

lemma dotVec_entryMask_fin (i j : Fin 6) (A : KNf F2) :
    dotVec (vecOfNat (entryMask i.val j.val)) (freeCoord A) = A.1 i j := by
  have hA := (mem_KNf A.1).mp A.2
  obtain ⟨htr, h02, h15, h1435, h133445⟩ := hA
  have htr' : A.1 0 0 + A.1 1 1 + A.1 2 2 + A.1 3 3 + A.1 4 4 + A.1 5 5 = 0 := by
    simpa [Fin.sum_univ_six] using htr
  have h14 : A.1 1 4 = A.1 3 5 := eq_of_add_eq_zero_f2 (by simpa using h1435)
  have h13 : A.1 1 3 = A.1 3 4 + A.1 4 5 := by
    have h' : A.1 1 3 + A.1 3 4 + A.1 4 5 = 0 := by simpa using h133445
    exact eq_add_of_add_add_eq_zero h'
  have h55 : A.1 5 5 = A.1 0 0 + A.1 1 1 + A.1 2 2 + A.1 3 3 + A.1 4 4 := by
    let S : F2 := A.1 0 0 + A.1 1 1 + A.1 2 2 + A.1 3 3 + A.1 4 4
    have hS : A.1 5 5 + S = 0 := by
      calc A.1 5 5 + S = A.1 0 0 + A.1 1 1 + A.1 2 2 + A.1 3 3 + A.1 4 4 + A.1 5 5 := by
            simp only [S]; ring
        _ = 0 := htr'
    exact eq_of_add_eq_zero_f2 hS
  have hdiag : dotVec (vecOfNat (bitMaskFin (bitPos 0) ^^^ bitMaskFin (bitPos 6) ^^^
      bitMaskFin (bitPos 10) ^^^ bitMaskFin (bitPos 17) ^^^ bitMaskFin (bitPos 24)))
      (freeCoord A) = A.1 0 0 + A.1 1 1 + A.1 2 2 + A.1 3 3 + A.1 4 4 := by
    rw [vecOfNat_xor, vecOfNat_xor, vecOfNat_xor, vecOfNat_xor,
      dotVec_add_left, dotVec_add_left, dotVec_add_left, dotVec_add_left]
    rw [dotVec_bitMaskFin_freeCoord (bitPos 0) A,
      dotVec_bitMaskFin_freeCoord (bitPos 6) A,
      dotVec_bitMaskFin_freeCoord (bitPos 10) A,
      dotVec_bitMaskFin_freeCoord (bitPos 17) A,
      dotVec_bitMaskFin_freeCoord (bitPos 24) A]
    simp only [freePos, bitPos, Fin.val_mk]
  fin_cases i <;> fin_cases j <;>
    simp [entryMask, dotVec_bitMaskFin_freeCoord, vecOfNat_xor,
      dotVec_add_left, vecOfNat_zero, dotVec_zero_left, h02, h15, h14, h13,
      h55, hdiag, freeCoord, freePos, Matrix.of_apply, bitPos]
/-! ## The 36-coordinate column-membership map -/

/-- The mask of the `(j,r)` column-membership form for plane basis `(a,b)`
with pivot rows `p,q`.  The coordinate is zero at the pivot rows. -/
def formMask (a b p q : Nat) (k : Fin 36) : Nat :=
  let jr := (finProdFinEquiv (m := 6) (n := 6)).symm k
  let j := jr.1.val
  let r := jr.2.val
  if r == p || r == q then 0 else
    entryMask r j ^^^
      (if xor (a.testBit r && b.testBit q) (b.testBit r && a.testBit q)
        then entryMask p j else 0) ^^^
      (if xor (a.testBit r && b.testBit p) (b.testBit r && a.testBit p)
        then entryMask q j else 0)

/-- The literal list of 36 masks attached to `(a,b,p,q)`. -/
def genMaskListFrom (a b p q : Nat) : List Nat :=
  (List.finRange 36).map (formMask a b p q)

lemma genMaskListFrom_length (a b p q : Nat) :
    (genMaskListFrom a b p q).length = 36 := by
  simp only [genMaskListFrom, List.length_map, List.length_finRange]

lemma formMask_mem_genMaskListFrom (a b p q : Nat) (k : Fin 36) :
    formMask a b p q k ∈ genMaskListFrom a b p q := by
  unfold genMaskListFrom
  apply List.mem_map.mpr
  exact ⟨k, List.mem_finRange k, rfl⟩

lemma exists_formMask_of_mem_genMaskListFrom {a b p q m : Nat}
    (hm : m ∈ genMaskListFrom a b p q) : ∃ k : Fin 36, formMask a b p q k = m := by
  unfold genMaskListFrom at hm
  rcases List.mem_map.mp hm with ⟨k, hk, rfl⟩
  exact ⟨k, rfl⟩

/-! ## Bits and pivot algebra in `F_2^6` -/

lemma v6OfNat_mul (n m : Nat) (r s : Fin 6) :
    v6OfNat n r * v6OfNat m s =
      if (n.testBit r.val && m.testBit s.val) then (1 : F2) else 0 := by
  unfold v6OfNat
  cases hn : n.testBit r.val <;> cases hm : m.testBit s.val <;>
    simp only [hn, hm, Bool.false_and, Bool.true_and, ite_true, ite_false] <;>
    first | rfl | (simp only [one_mul, mul_one, mul_zero, zero_mul])

lemma bool_xor_char2 (b c : Bool) :
    (if xor b c then (1 : F2) else 0) =
      (if b then (1 : F2) else 0) + (if c then (1 : F2) else 0) :=
  boolXor_zmod b c

/-- The pivot determinant condition for rows `p,q`. -/
def PivotCond (a b : Nat) (p q : Fin 6) : Prop :=
  v6OfNat a p * v6OfNat b q + v6OfNat b p * v6OfNat a q = 1

lemma pivot_swap_eq_one {a b : Nat} {p q : Fin 6} (h : PivotCond a b p q) :
    v6OfNat b q * v6OfNat a p + v6OfNat b p * v6OfNat a q = 1 := by
  unfold PivotCond at h
  rw [mul_comm (v6OfNat b q) (v6OfNat a p)]
  exact h

lemma pivot_self_apbp {a b : Nat} {p : Fin 6} :
    v6OfNat a p * v6OfNat b p + v6OfNat b p * v6OfNat a p = 0 := by
  rw [mul_comm (v6OfNat a p) (v6OfNat b p)]
  exact f2_add_self _

lemma pivot_self_aqaq {a : Nat} {q : Fin 6} :
    v6OfNat a q * v6OfNat a q + v6OfNat a q * v6OfNat a q = 0 := by
  exact f2_add_self _

lemma pivot_self_bqbq {b : Nat} {q : Fin 6} :
    v6OfNat b q * v6OfNat b q + v6OfNat b q * v6OfNat b q = 0 := by
  exact f2_add_self _

lemma pivot_self_bpbp {b : Nat} {p : Fin 6} :
    v6OfNat b p * v6OfNat b p + v6OfNat b p * v6OfNat b p = 0 := by
  exact f2_add_self _

lemma pivot_w_expr_p {a b : Nat} {p q : Fin 6} (h : PivotCond a b p q)
    (w : Vec6) :
    (v6OfNat b q * w p + v6OfNat b p * w q) * v6OfNat a p +
      (v6OfNat a q * w p + v6OfNat a p * w q) * v6OfNat b p = w p := by
  have h1 := pivot_swap_eq_one h
  have hrw : (v6OfNat b q * w p + v6OfNat b p * w q) * v6OfNat a p +
      (v6OfNat a q * w p + v6OfNat a p * w q) * v6OfNat b p =
      w p * (v6OfNat b q * v6OfNat a p + v6OfNat b p * v6OfNat a q) +
        w q * (v6OfNat a p * v6OfNat b p + v6OfNat b p * v6OfNat a p) := by
    ring
  rw [hrw, h1, mul_one]
  have hzero : v6OfNat a p * v6OfNat b p + v6OfNat b p * v6OfNat a p = 0 :=
    pivot_self_apbp
  rw [hzero, mul_zero, add_zero]

lemma pivot_w_expr_q {a b : Nat} {p q : Fin 6} (h : PivotCond a b p q)
    (w : Vec6) :
    (v6OfNat b q * w p + v6OfNat b p * w q) * v6OfNat a q +
      (v6OfNat a q * w p + v6OfNat a p * w q) * v6OfNat b q = w q := by
  have h1 := pivot_swap_eq_one h
  have hrw : (v6OfNat b q * w p + v6OfNat b p * w q) * v6OfNat a q +
      (v6OfNat a q * w p + v6OfNat a p * w q) * v6OfNat b q =
      w p * (v6OfNat b q * v6OfNat a q + v6OfNat a q * v6OfNat b q) +
        w q * (v6OfNat b p * v6OfNat a q + v6OfNat a p * v6OfNat b q) := by
    ring
  rw [hrw]
  have hzero : v6OfNat b q * v6OfNat a q + v6OfNat a q * v6OfNat b q = 0 := by
    rw [mul_comm (v6OfNat b q) (v6OfNat a q)]
    exact f2_add_self _
  have hdet : v6OfNat b p * v6OfNat a q + v6OfNat a p * v6OfNat b q = 1 := by
    unfold PivotCond at h
    rw [add_comm]
    exact h
  rw [hzero, hdet]
  ring

/-- The column-membership coefficient of row `r` for pivot rows `p,q`. -/
def cpBit (a b : Nat) (p q r : Fin 6) : F2 :=
  v6OfNat a r * v6OfNat b q + v6OfNat b r * v6OfNat a q

/-- Second column-membership coefficient. -/
def cqBit (a b : Nat) (p q r : Fin 6) : F2 :=
  v6OfNat a r * v6OfNat b p + v6OfNat b r * v6OfNat a p

/-- The column-membership form value on a `6`-vector `w`. -/
def colFormVec (a b : Nat) (p q : Fin 6) (w : Vec6) (r : Fin 6) : F2 :=
  w r + cpBit a b p q r * w p + cqBit a b p q r * w q

lemma cpBit_eq_if (a b : Nat) (p q r : Fin 6) :
    cpBit a b p q r =
      if xor (a.testBit r.val && b.testBit q.val)
            (b.testBit r.val && a.testBit q.val)
        then (1 : F2) else 0 := by
  unfold cpBit
  rw [v6OfNat_mul a b r q, v6OfNat_mul b a r q]
  exact (bool_xor_char2 _ _).symm

lemma cqBit_eq_if (a b : Nat) (p q r : Fin 6) :
    cqBit a b p q r =
      if xor (a.testBit r.val && b.testBit p.val)
            (b.testBit r.val && a.testBit p.val)
        then (1 : F2) else 0 := by
  unfold cqBit
  rw [v6OfNat_mul a b r p, v6OfNat_mul b a r p]
  exact (bool_xor_char2 _ _).symm

lemma colForm_combination (a b : Nat) (p q : Fin 6) (α β : F2) (r : Fin 6) :
    colFormVec a b p q (α • v6OfNat a + β • v6OfNat b) r =
      α * colFormVec a b p q (v6OfNat a) r +
        β * colFormVec a b p q (v6OfNat b) r := by
  unfold colFormVec cpBit
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma colForm_u_zero {a b : Nat} {p q : Fin 6} (h : PivotCond a b p q) (r : Fin 6) :
    colFormVec a b p q (v6OfNat a) r = 0 := by
  unfold colFormVec cpBit cqBit
  have h1 : v6OfNat b q * v6OfNat a p + v6OfNat b p * v6OfNat a q = 1 :=
    pivot_swap_eq_one h
  have h2 : v6OfNat a q * v6OfNat a p + v6OfNat a p * v6OfNat a q = 0 := by
    rw [mul_comm (v6OfNat a q) (v6OfNat a p)]
    exact f2_add_self _
  have hrw : v6OfNat a r + (v6OfNat a r * v6OfNat b q +
        v6OfNat b r * v6OfNat a q) * v6OfNat a p +
      (v6OfNat a r * v6OfNat b p + v6OfNat b r * v6OfNat a p) * v6OfNat a q =
      v6OfNat a r * (1 + (v6OfNat b q * v6OfNat a p + v6OfNat b p * v6OfNat a q)) +
        v6OfNat b r * (v6OfNat a q * v6OfNat a p + v6OfNat a p * v6OfNat a q) := by
    ring
  rw [hrw, h1, h2]
  have h11 : (1 : F2) + 1 = 0 := f2_add_self 1
  rw [h11]
  ring

lemma colForm_v_zero {a b : Nat} {p q : Fin 6} (h : PivotCond a b p q) (r : Fin 6) :
    colFormVec a b p q (v6OfNat b) r = 0 := by
  unfold colFormVec cpBit cqBit
  have h1 : v6OfNat b q * v6OfNat a p + v6OfNat b p * v6OfNat a q = 1 :=
    pivot_swap_eq_one h
  have h2 : v6OfNat b q * v6OfNat b p + v6OfNat b p * v6OfNat b q = 0 := by
    rw [mul_comm (v6OfNat b q) (v6OfNat b p)]
    exact f2_add_self _
  have hrw : v6OfNat b r + (v6OfNat a r * v6OfNat b q +
        v6OfNat b r * v6OfNat a q) * v6OfNat b p +
      (v6OfNat a r * v6OfNat b p + v6OfNat b r * v6OfNat a p) * v6OfNat b q =
      v6OfNat a r * (v6OfNat b q * v6OfNat b p + v6OfNat b p * v6OfNat b q) +
        v6OfNat b r * (1 + (v6OfNat b q * v6OfNat a p + v6OfNat b p * v6OfNat a q)) := by
    ring
  rw [hrw, h1, h2]
  have h11 : (1 : F2) + 1 = 0 := f2_add_self 1
  rw [h11]
  ring

/-- The linear column-membership lemma for a plane with pivot rows `p,q`. -/
lemma mem_span_pair_iff_colForms {a b : Nat} {p q : Fin 6} (h : PivotCond a b p q)
    (w : Vec6) :
    w ∈ Submodule.span F2 ({v6OfNat a, v6OfNat b} : Set Vec6) ↔
      ∀ r : Fin 6, r ≠ p → r ≠ q → colFormVec a b p q w r = 0 := by
  constructor
  · intro hw r hrp hrq
    have hyt : ∃ α β : F2, α • v6OfNat a + β • v6OfNat b = w := by
      have hspan : Submodule.span F2 ({v6OfNat a, v6OfNat b} : Set Vec6) =
          Submodule.span F2 ({v6OfNat a} : Set Vec6) ⊔
            Submodule.span F2 ({v6OfNat b} : Set Vec6) := by
        rw [← Submodule.span_union]
        rfl
      rw [hspan] at hw
      rcases Submodule.mem_sup.mp hw with ⟨x, hx, y, hy, hxy⟩
      rcases Submodule.mem_span_singleton.mp hx with ⟨α, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨β, rfl⟩
      exact ⟨α, β, hxy⟩
    rcases hyt with ⟨α, β, rfl⟩
    rw [colForm_combination]
    rw [colForm_u_zero h r, colForm_v_zero h r]
    ring
  · intro hforms
    let α : F2 := v6OfNat b q * w p + v6OfNat b p * w q
    let β : F2 := v6OfNat a q * w p + v6OfNat a p * w q
    have hw : w = α • v6OfNat a + β • v6OfNat b := by
      funext i
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      by_cases hip : i = p
      · rw [hip]
        change w p = α * v6OfNat a p + β * v6OfNat b p
        exact (pivot_w_expr_p h w).symm
      · by_cases hiq : i = q
        · rw [hiq]
          change w q = α * v6OfNat a q + β * v6OfNat b q
          exact (pivot_w_expr_q h w).symm
        · have hform := hforms i hip hiq
          unfold colFormVec at hform
          have hform' : w i + (cpBit a b p q i * w p + cqBit a b p q i * w q) = 0 := by
            calc w i + (cpBit a b p q i * w p + cqBit a b p q i * w q)
                = w i + cpBit a b p q i * w p + cqBit a b p q i * w q := by ring
              _ = 0 := hform
          have hwi : w i = cpBit a b p q i * w p + cqBit a b p q i * w q :=
            eq_of_add_eq_zero_f2 hform'
          rw [hwi]
          unfold α β cpBit cqBit
          ring
    rw [hw]
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by left; rfl))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by right; rfl))

/-! ## The value of the 36 forms on `K_nf` -/

/-- The value of the `(j,r)` form on a matrix in `K_nf`. -/
def colFormMat (a b : Nat) (p q : Fin 6) (A : KNf F2) (k : Fin 36) : F2 :=
  let jr := (finProdFinEquiv (m := 6) (n := 6)).symm k
  let j : Fin 6 := jr.1
  let r : Fin 6 := jr.2
  if r = p ∨ r = q then 0 else colFormVec a b p q (fun i => A.1 i j) r

/-- The 36-coordinate linear map given by the column-membership forms. -/
noncomputable def genLinearMap (a b : Nat) (p q : Fin 6) :
    KNf F2 →ₗ[F2] (Fin 36 → F2) :=
  LinearMap.pi fun k => phiOfVecEquiv (vecOfNat (formMask a b p.val q.val k))

lemma dotVec_formMask_fin (a b : Nat) (p q : Fin 6) (A : KNf F2) (k : Fin 36) :
    dotVec (vecOfNat (formMask a b p.val q.val k)) (freeCoord A) =
      colFormMat a b p q A k := by
  unfold formMask colFormMat
  let jr := (finProdFinEquiv (m := 6) (n := 6)).symm k
  let j : Fin 6 := jr.1
  let r : Fin 6 := jr.2
  have hjr : (finProdFinEquiv (m := 6) (n := 6)).symm k = jr := rfl
  by_cases hpq : jr.2 = p ∨ jr.2 = q
  · have hbeq : (jr.2.val == p.val || jr.2.val == q.val) = true := by
      rcases hpq with h | h
      · rw [h]; simp only [beq_self_eq_true, Bool.true_or]
      · rw [h]; simp only [beq_self_eq_true, Bool.or_true]
    simp only [hjr, hbeq, ite_true, hpq, vecOfNat_zero, dotVec_zero_left]
  · have hbeq : (jr.2.val == p.val || jr.2.val == q.val) = false := by
      have hpne : jr.2.val ≠ p.val := fun h => hpq (Or.inl (Fin.ext h))
      have hqne : jr.2.val ≠ q.val := fun h => hpq (Or.inr (Fin.ext h))
      have h1 : (jr.2.val == p.val) = false := by
        cases hb : (jr.2.val == p.val)
        · rfl
        · exfalso
          exact hpne ((Nat.beq_eq).mp hb)
      have h2 : (jr.2.val == q.val) = false := by
        cases hb : (jr.2.val == q.val)
        · rfl
        · exfalso
          exact hqne ((Nat.beq_eq).mp hb)
      rw [h1, h2]
      rfl
    simp only [hjr, hbeq, Bool.false_eq_true, ite_false, hpq, not_false_eq_true]
    -- expand the XOR of the three entry masks
    rw [vecOfNat_xor, vecOfNat_xor, dotVec_add_left, dotVec_add_left]
    rw [dotVec_entryMask_fin r j A]
    have hcp := cpBit_eq_if a b p q r
    have hcq := cqBit_eq_if a b p q r
    have hterm : ∀ (row : Fin 6) (bcond : Bool),
        dotVec (vecOfNat (if bcond then entryMask row.val j.val else 0))
          (freeCoord A) = (if bcond then A.1 row j else 0) := by
      intro row bcond
      cases bcond with
      | false =>
          simp only [Bool.false_eq_true, ite_false, vecOfNat_zero, dotVec_zero_left]
      | true =>
          simp only [ite_true]
          exact dotVec_entryMask_fin row j A
    rw [hterm p (xor (a.testBit r.val && b.testBit q.val)
          (b.testBit r.val && a.testBit q.val))]
    rw [hterm q (xor (a.testBit r.val && b.testBit p.val)
          (b.testBit r.val && a.testBit p.val))]
    have hpterm : (if xor (a.testBit r.val && b.testBit q.val)
          (b.testBit r.val && a.testBit q.val) then A.1 p j else 0) =
        cpBit a b p q r * A.1 p j := by
      rw [hcp]
      by_cases hcond : xor (a.testBit r.val && b.testBit q.val)
          (b.testBit r.val && a.testBit q.val) = true
      · simp only [hcond, ite_true, one_mul]
      · simp only [Bool.not_eq_true] at hcond
        simp only [hcond, Bool.false_eq_true, ite_false, zero_mul]
    have hqterm : (if xor (a.testBit r.val && b.testBit p.val)
          (b.testBit r.val && a.testBit p.val) then A.1 q j else 0) =
        cqBit a b p q r * A.1 q j := by
      rw [hcq]
      by_cases hcond : xor (a.testBit r.val && b.testBit p.val)
          (b.testBit r.val && a.testBit p.val) = true
      · simp only [hcond, ite_true, one_mul]
      · simp only [Bool.not_eq_true] at hcond
        simp only [hcond, Bool.false_eq_true, ite_false, zero_mul]
    rw [hpterm, hqterm]
    unfold colFormVec
    ring

lemma genLinearMap_apply (a b : Nat) (p q : Fin 6) (A : KNf F2) (k : Fin 36) :
    genLinearMap a b p q A k = colFormMat a b p q A k := by
  unfold genLinearMap
  rw [LinearMap.pi_apply]
  rw [phiOfVec_apply]
  exact dotVec_formMask_fin a b p q A k

/-- The kernel of `genLinearMap` is exactly `L_V = LVSub (PlaneOfPair a b)`. -/
lemma ker_genLinearMap {a b : Nat} {p q : Fin 6} (h : PivotCond a b p q) :
    LinearMap.ker (genLinearMap a b p q) = LVSub (PlaneOfPair a b) := by
  apply Submodule.ext
  intro A
  rw [LinearMap.mem_ker, mem_LVSub]
  constructor
  · intro hzero j
    apply (mem_span_pair_iff_colForms h (fun i => A.1 i j)).mpr
    intro r hrp hrq
    let k : Fin 36 := finProdFinEquiv (j, r)
    have hk : (finProdFinEquiv (m := 6) (n := 6)).symm k = (j, r) :=
      Equiv.symm_apply_apply _ _
    have hval := congrFun hzero k
    rw [genLinearMap_apply] at hval
    unfold colFormMat at hval
    rw [hk] at hval
    simpa [hrp, hrq] using hval
  · intro hcol
    funext k
    rw [genLinearMap_apply]
    unfold colFormMat
    let jr := (finProdFinEquiv (m := 6) (n := 6)).symm k
    change (if jr.2 = p ∨ jr.2 = q then (0 : F2)
      else colFormVec a b p q (fun i => A.1 i jr.1) jr.2) = 0
    by_cases hpq : jr.2 = p ∨ jr.2 = q
    · rw [if_pos hpq]
    · rw [if_neg hpq]
      have hcolj : (fun i => A.1 i jr.1) ∈
          Submodule.span F2 ({v6OfNat a, v6OfNat b} : Set Vec6) := by
        have h := hcol jr.1
        change (fun i => A.1 i jr.1) ∈ PlaneOfPair a b at h
        simpa [PlaneOfPair] using h
      exact (mem_span_pair_iff_colForms h (fun i => A.1 i jr.1)).mp hcolj jr.2
        (by intro hr; exact hpq (Or.inl hr))
        (by intro hr; exact hpq (Or.inr hr))

/-! ## The annihilator is the span of the generators -/

/-- The `k`-th generator functional attached to a plane basis. -/
noncomputable def genFun (a b : Nat) (p q : Fin 6) (k : Fin 36) :
    Module.Dual F2 (KNf F2) :=
  phiOfVecEquiv (vecOfNat (formMask a b p.val q.val k))

lemma genFun_eq_phiOfVec (a b : Nat) (p q : Fin 6) (k : Fin 36) :
    genFun a b p q k = phiOfVecEquiv (vecOfNat (formMask a b p.val q.val k)) := rfl

lemma genLinearMap_apply_genFun (a b : Nat) (p q : Fin 6) (A : KNf F2) (k : Fin 36) :
    genLinearMap a b p q A k = genFun a b p q k A := rfl

lemma sum_single_eq_fun {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → F2) :
    (∑ i : ι, w i • (Pi.single i (1 : F2) : ι → F2)) = w := by
  funext j
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
  · intro i _ hij
    have hne : j ≠ i := fun h => hij h.symm
    simp only [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_eq_mul, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

lemma span_genFun_eq_range_dualMap (a b : Nat) (p q : Fin 6) :
    Submodule.span F2 (Set.range (genFun a b p q)) =
      LinearMap.range (genLinearMap a b p q).dualMap := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨LinearMap.proj k, ?_⟩
    apply LinearMap.ext
    intro A
    rw [LinearMap.dualMap_apply]
    rfl
  · rintro _ ⟨θ, rfl⟩
    have hθ : θ = ∑ k : Fin 36,
        θ (Pi.single k (1 : F2)) • LinearMap.proj k := by
      apply LinearMap.ext
      intro y
      rw [LinearMap.sum_apply]
      have hy : y = ∑ k : Fin 36, y k • Pi.single k (1 : F2) :=
        (sum_single_eq_fun y).symm
      conv_lhs => rw [hy]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, smul_eq_mul]
      simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      rw [mul_comm]
    rw [hθ]
    rw [map_sum]
    apply Submodule.sum_mem
    intro k _
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hgen : (genLinearMap a b p q).dualMap (LinearMap.proj k) =
        genFun a b p q k := by
      apply LinearMap.ext
      intro A
      rw [LinearMap.dualMap_apply]
      rfl
    rw [hgen]
    exact Submodule.subset_span ⟨k, rfl⟩

/-- `Kills` on `PlaneOfPair` is membership of the functional in the span of
the 36 generator functionals. -/
lemma kills_iff_span_genFun {a b : Nat} {p q : Fin 6} (h : PivotCond a b p q)
    (φ : Module.Dual F2 (KNf F2)) :
    Kills φ (PlaneOfPair a b) ↔
      φ ∈ Submodule.span F2 (Set.range (genFun a b p q)) := by
  have h1 := span_genFun_eq_range_dualMap a b p q
  have h2 := LinearMap.range_dualMap_eq_dualAnnihilator_ker (genLinearMap a b p q)
  have h3 := ker_genLinearMap (a := a) (b := b) (p := p) (q := q) h
  rw [h1, h2, h3, Submodule.mem_dualAnnihilator]
  constructor
  · intro hk A hA
    exact hk A (mem_LVSub.mp hA)
  · intro hann A hcol
    exact hann A (mem_LVSub.mpr hcol)

/-! ## Rewriting the span of the generators as a mask span -/

lemma mem_span_range_equiv {V W : Type*} [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W]
    (e : V ≃ₗ[F2] W) {ι : Type*} (g : ι → V) (v : V) :
    e v ∈ Submodule.span F2 (Set.range (fun i => e (g i))) ↔
      v ∈ Submodule.span F2 (Set.range g) := by
  constructor
  · intro h
    have hmem : v ∈ Submodule.map e.symm.toLinearMap
        (Submodule.span F2 (Set.range (fun i => e (g i)))) :=
      ⟨e v, h, e.left_inv v⟩
    rw [Submodule.map_span] at hmem
    have hset : e.symm.toLinearMap '' Set.range (fun i => e (g i)) = Set.range g := by
      ext y
      constructor
      · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, (e.left_inv (g i)).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨e (g i), ⟨i, rfl⟩, e.left_inv (g i)⟩
    rw [hset] at hmem
    exact hmem
  · intro h
    have hmem : e v ∈ Submodule.map e.toLinearMap
        (Submodule.span F2 (Set.range g)) :=
      ⟨v, h, rfl⟩
    rw [Submodule.map_span] at hmem
    have hset : e.toLinearMap '' Set.range g =
        Set.range (fun i => e (g i)) := by
      ext y
      constructor
      · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨g i, ⟨i, rfl⟩, rfl⟩
    rw [hset] at hmem
    exact hmem

lemma kills_iff_spanMasks_gen {a b : Nat} {p q : Fin 6} (h : PivotCond a b p q)
    (x : Nat) :
    Kills (phiOfVecEquiv (vecOfNat x)) (PlaneOfPair a b) ↔
      vecOfNat x ∈ spanMasks (genMaskListFrom a b p.val q.val) := by
  rw [kills_iff_span_genFun h]
  have hrange : Set.range (genFun a b p q) =
      Set.range (fun k : Fin 36 =>
        phiOfVecEquiv (vecOfNat (formMask a b p.val q.val k))) := rfl
  rw [hrange]
  have hmem := mem_span_range_equiv phiOfVecEquiv
    (fun k : Fin 36 => vecOfNat (formMask a b p.val q.val k)) (vecOfNat x)
  rw [hmem]
  have hset : Set.range (fun k : Fin 36 => vecOfNat (formMask a b p.val q.val k)) =
      Set.range (fun k : Fin (genMaskListFrom a b p.val q.val).length =>
        vecOfNat (listGet (genMaskListFrom a b p.val q.val) k)) := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨idx, hidx⟩ := exists_listGet_of_mem
        (formMask_mem_genMaskListFrom a b p.val q.val k)
      exact ⟨idx, by
        change vecOfNat (listGet (genMaskListFrom a b p.val q.val) idx) =
          vecOfNat (formMask a b p.val q.val k)
        rw [hidx]⟩
    · rintro ⟨idx, rfl⟩
      obtain ⟨k, hk⟩ := exists_formMask_of_mem_genMaskListFrom
        (listGet_mem (genMaskListFrom a b p.val q.val) idx)
      exact ⟨k, by
        change vecOfNat (formMask a b p.val q.val k) =
          vecOfNat (listGet (genMaskListFrom a b p.val q.val) idx)
        rw [hk]⟩
  rw [hset]
  rfl

end Finite
end N11
end ZpdAffineRank
