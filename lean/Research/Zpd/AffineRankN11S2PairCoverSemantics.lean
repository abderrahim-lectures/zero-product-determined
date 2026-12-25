import Research.Zpd.AffineRankN11Corners
import Research.Zpd.AffineRankN11S2PairCoverData

/-!
# Semantics of the finite `s = 2` pair-cover certificates

The Boolean tables in `S2PairCoverData` are interpreted as matrices in `K_nf`.
A minor/row-span certificate proves rank two, and the three mask tables yield
explicit matrices avoiding all nonzero pairs of a candidate pair space.
-/

open Matrix ZpdAffineRank
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace N11
namespace S2PairCover

open N11PairCover

/-- Interpret a Boolean as an element of `F₂`. -/
def boolF2 (b : Bool) : F2 := if b then 1 else 0

/-- The two Boolean values map to distinct field elements. -/
lemma one_ne_zero_f2 : (1 : F2) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  change (1 : Nat) = 0 at hv
  exact Nat.one_ne_zero hv

lemma boolF2_eq_zero_iff (b : Bool) : boolF2 b = 0 ↔ b = false := by
  cases b with
  | false => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | true =>
      constructor
      · intro h
        exact absurd h one_ne_zero_f2
      · intro h
        exact Bool.noConfusion h

lemma boolF2_true : boolF2 true = 1 := rfl

lemma boolF2_xor (a b : Bool) : boolF2 (xor a b) = boolF2 a + boolF2 b := by
  cases a <;> cases b
  · rfl
  · change (1 : F2) = 0 + 1
    rw [zero_add]
  · change (1 : F2) = 1 + 0
    rw [add_zero]
  · change (0 : F2) = 1 + 1
    exact (add_self_eq_zero_of_f2 (1 : F2)).symm

lemma boolF2_and (a b : Bool) : boolF2 (a && b) = boolF2 a * boolF2 b := by
  cases a <;> cases b <;>
    simp only [boolF2, Bool.false_and, Bool.true_and, Bool.false_eq_true,
      Bool.true_eq_false, ite_false, ite_true, zero_mul, mul_zero, one_mul, mul_one]

/-- The `6 × 6` matrix represented by a 31-bit normal-form code. -/
def matOfCode (x : Nat) : Mat6 F2 :=
  Matrix.of fun i j => boolF2 (N11PairCover.entryBit x i.val j.val)

lemma matOfCode_apply (x : Nat) (i j : Fin 6) :
    matOfCode x i j = boolF2 (N11PairCover.entryBit x i.val j.val) := rfl

lemma boolF2_xor5 (b0 b1 b2 b3 b4 : Bool) :
    boolF2 (xor (xor (xor (xor b0 b1) b2) b3) b4) =
      boolF2 b0 + boolF2 b1 + boolF2 b2 + boolF2 b3 + boolF2 b4 := by
  rw [boolF2_xor, boolF2_xor, boolF2_xor, boolF2_xor]

/-- Every 31-bit code defines a matrix satisfying the five `K_nf` equations. -/
lemma matOfCode_mem_KNf (x : Nat) : matOfCode x ∈ KNf F2 := by
  rw [ZpdAffineRank.N11.mem_KNf]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_six]
    change boolF2 (x.testBit 0) + boolF2 (x.testBit 6) +
      boolF2 (x.testBit 10) + boolF2 (x.testBit 17) + boolF2 (x.testBit 24) +
      boolF2 (xor (xor (xor (xor (x.testBit 0) (x.testBit 6))
        (x.testBit 10)) (x.testBit 17)) (x.testBit 24)) = 0
    rw [boolF2_xor5]
    let S : F2 := boolF2 (x.testBit 0) + boolF2 (x.testBit 6) +
      boolF2 (x.testBit 10) + boolF2 (x.testBit 17) + boolF2 (x.testBit 24)
    change S + S = 0
    exact add_self_eq_zero_of_f2 S
  · change boolF2 false = 0
    rfl
  · change boolF2 false = 0
    rfl
  · change boolF2 (x.testBit 19) + boolF2 (x.testBit 19) = 0
    exact add_self_eq_zero_of_f2 (boolF2 (x.testBit 19))
  · change boolF2 (xor (x.testBit 18) (x.testBit 25)) +
      boolF2 (x.testBit 18) + boolF2 (x.testBit 25) = 0
    rw [boolF2_xor]
    let B18 : F2 := boolF2 (x.testBit 18)
    let B25 : F2 := boolF2 (x.testBit 25)
    change (B18 + B25) + B18 + B25 = 0
    calc (B18 + B25) + B18 + B25 = (B18 + B18) + (B25 + B25) := by ring
      _ = 0 := by
          rw [add_self_eq_zero_of_f2 B18, add_self_eq_zero_of_f2 B25, add_zero]

/-- A coded matrix as a term of the subtype `K_nf`. -/
def matOfCodeKNf (x : Nat) : KNf F2 := ⟨matOfCode x, matOfCode_mem_KNf x⟩

/-- The six-bit mask as a vector in `F₂⁶`. -/
def vecOfMask (u : Nat) : Fin 6 → F2 := fun i => boolF2 (u.testBit i.val)

lemma boolF2_sum_fin6 (b : Fin 6 → Bool) :
    (∑ i : Fin 6, boolF2 (b i)) =
      boolF2 (xor (b 0) (xor (b 1) (xor (b 2) (xor (b 3) (xor (b 4) (b 5)))))) := by
  rw [Fin.sum_univ_six, boolF2_xor, boolF2_xor, boolF2_xor, boolF2_xor, boolF2_xor]
  ring

/-- Interpret the low-six-bit parity in `F₂`. -/
lemma boolF2_par6 (m : Nat) :
    boolF2 (par6 m) =
      boolF2 (m.testBit 0) + boolF2 (m.testBit 1) + boolF2 (m.testBit 2) +
        boolF2 (m.testBit 3) + boolF2 (m.testBit 4) + boolF2 (m.testBit 5) := by
  simp only [par6, boolF2_xor]
  ring

/-- Taking a bit commutes with a Boolean conditional integer. -/
lemma testBit_ite (b : Bool) (a j : Nat) :
    (if b then a else 0).testBit j = (b && a.testBit j) := by
  cases b <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true,
      Bool.false_and, Bool.true_and, Nat.zero_testBit]

/-- Taking a bit of a conditionally XOR-updated accumulator. -/
lemma testBit_ite_xor (b : Bool) (r a j : Nat) :
    (if b then Nat.xor r a else r).testBit j =
      xor (r.testBit j) (b && a.testBit j) := by
  cases b
  · simp only [Bool.false_eq_true, ite_false, Bool.false_and, Bool.xor_false]
  · change (r ^^^ a).testBit j = xor (r.testBit j) (true && a.testBit j)
    rw [Nat.testBit_xor]
    simp only [Bool.true_and]

/-- The bits of `rowMask` are exactly the matrix entries. -/
lemma rowMask_testBit (x i : Nat) (j : Fin 6) :
    (rowMask x i).testBit j.val = N11PairCover.entryBit x i j.val := by
  fin_cases j <;>
    simp only [rowMask, Nat.testBit_or, testBit_ite, Bool.false_and, Bool.true_and] <;>
    norm_num [Nat.testBit]

/-- Numeral specializations used by the finite parity expansions. -/
lemma rowMask_testBit0 (x i : Nat) :
    (rowMask x i).testBit 0 = N11PairCover.entryBit x i 0 := rowMask_testBit x i 0
lemma rowMask_testBit1 (x i : Nat) :
    (rowMask x i).testBit 1 = N11PairCover.entryBit x i 1 := rowMask_testBit x i 1
lemma rowMask_testBit2 (x i : Nat) :
    (rowMask x i).testBit 2 = N11PairCover.entryBit x i 2 := rowMask_testBit x i 2
lemma rowMask_testBit3 (x i : Nat) :
    (rowMask x i).testBit 3 = N11PairCover.entryBit x i 3 := rowMask_testBit x i 3
lemma rowMask_testBit4 (x i : Nat) :
    (rowMask x i).testBit 4 = N11PairCover.entryBit x i 4 := rowMask_testBit x i 4
lemma rowMask_testBit5 (x i : Nat) :
    (rowMask x i).testBit 5 = N11PairCover.entryBit x i 5 := rowMask_testBit x i 5

/-- A bit of the conjunction of a row mask and a vector mask. -/
lemma land_rowMask_testBit (x i v : Nat) (j : Fin 6) :
    (Nat.land (rowMask x i) v).testBit j.val =
      (N11PairCover.entryBit x i j.val && v.testBit j.val) := by
  change (((rowMask x i) &&& v).testBit j.val) = _
  rw [Nat.testBit_and, rowMask_testBit]

lemma land_rowMask_testBit0 (x i v : Nat) :
    (Nat.land (rowMask x i) v).testBit 0 =
      (N11PairCover.entryBit x i 0 && v.testBit 0) := land_rowMask_testBit x i v 0
lemma land_rowMask_testBit1 (x i v : Nat) :
    (Nat.land (rowMask x i) v).testBit 1 =
      (N11PairCover.entryBit x i 1 && v.testBit 1) := land_rowMask_testBit x i v 1
lemma land_rowMask_testBit2 (x i v : Nat) :
    (Nat.land (rowMask x i) v).testBit 2 =
      (N11PairCover.entryBit x i 2 && v.testBit 2) := land_rowMask_testBit x i v 2
lemma land_rowMask_testBit3 (x i v : Nat) :
    (Nat.land (rowMask x i) v).testBit 3 =
      (N11PairCover.entryBit x i 3 && v.testBit 3) := land_rowMask_testBit x i v 3
lemma land_rowMask_testBit4 (x i v : Nat) :
    (Nat.land (rowMask x i) v).testBit 4 =
      (N11PairCover.entryBit x i 4 && v.testBit 4) := land_rowMask_testBit x i v 4
lemma land_rowMask_testBit5 (x i v : Nat) :
    (Nat.land (rowMask x i) v).testBit 5 =
      (N11PairCover.entryBit x i 5 && v.testBit 5) := land_rowMask_testBit x i v 5

/-- The bits of `rowCombMask` are the selected entry parities. -/
lemma rowCombMask_testBit (x u : Nat) (j : Fin 6) :
    (rowCombMask x u).testBit j.val =
      xor (u.testBit 0 && N11PairCover.entryBit x 0 j.val)
        (xor (u.testBit 1 && N11PairCover.entryBit x 1 j.val)
          (xor (u.testBit 2 && N11PairCover.entryBit x 2 j.val)
            (xor (u.testBit 3 && N11PairCover.entryBit x 3 j.val)
              (xor (u.testBit 4 && N11PairCover.entryBit x 4 j.val)
                (u.testBit 5 && N11PairCover.entryBit x 5 j.val))))) := by
  simp only [rowCombMask, rowCombAux, testBit_ite_xor,
    rowMask_testBit, Bool.false_and, Bool.true_and, Nat.zero_testBit, Bool.false_xor,
    Bool.xor_assoc]

/-- A column of `uᵀ A` is the corresponding bit of `rowCombMask`. -/
lemma vecMul_vecOfMask_apply (x u : Nat) (j : Fin 6) :
    Matrix.vecMul (vecOfMask u) (matOfCode x) j =
      boolF2 ((rowCombMask x u).testBit j.val) := by
  rw [Matrix.vecMul_apply_eq_sum]
  simp only [vecOfMask, matOfCode_apply, Fin.sum_univ_six, rowCombMask_testBit,
    boolF2_xor, boolF2_and]
  norm_num [Fin.val]
  ring

/-- Every row mask fits in six bits. -/
lemma rowMask_lt_64 (x i : Nat) : rowMask x i < 64 := by
  change rowMask x i < 2 ^ 6
  have h0 : (if N11PairCover.entryBit x i 0 then 1 else 0) < 2 ^ 6 := by
    split <;> norm_num
  have h1 : (if N11PairCover.entryBit x i 1 then 2 else 0) < 2 ^ 6 := by
    split <;> norm_num
  have h2 : (if N11PairCover.entryBit x i 2 then 4 else 0) < 2 ^ 6 := by
    split <;> norm_num
  have h3 : (if N11PairCover.entryBit x i 3 then 8 else 0) < 2 ^ 6 := by
    split <;> norm_num
  have h4 : (if N11PairCover.entryBit x i 4 then 16 else 0) < 2 ^ 6 := by
    split <;> norm_num
  have h5 : (if N11PairCover.entryBit x i 5 then 32 else 0) < 2 ^ 6 := by
    split <;> norm_num
  unfold rowMask
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow h0 h1) h2) h3) h4) h5

/-- The recursive row combination stays below `2⁶`. -/
lemma rowCombAux_lt_64 (x u : Nat) : ∀ n, rowCombAux x u n < 64
  | 0 => by
      rw [rowCombAux]
      exact Nat.zero_lt_succ 63
  | n + 1 => by
      rw [rowCombAux]
      dsimp only
      change (if u.testBit n then Nat.xor (rowCombAux x u n) (rowMask x n)
        else rowCombAux x u n) < 2 ^ 6
      split
      · exact Nat.xor_lt_two_pow (rowCombAux_lt_64 x u n) (rowMask_lt_64 x n)
      · exact rowCombAux_lt_64 x u n

lemma rowCombMask_lt_64 (x u : Nat) : rowCombMask x u < 64 :=
  rowCombAux_lt_64 x u 6

/-- If `rowCombNZ` is true, then `uᵀ A` is nonzero. -/
lemma vecMul_ne_zero_of_rowCombNZ {x u : Nat} (h : rowCombNZ x u = true) :
    Matrix.vecMul (vecOfMask u) (matOfCode x) ≠ 0 := by
  intro hz
  have hm : rowCombMask x u = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 6
    · let jf : Fin 6 := ⟨j, hj⟩
      have hj0 := congrFun hz jf
      rw [vecMul_vecOfMask_apply] at hj0
      have hb := (boolF2_eq_zero_iff _).mp hj0
      rw [hb]
      simp only [Nat.zero_testBit]
    · have hj6 : 6 ≤ j := Nat.le_of_not_lt hj
      have hpow : 64 ≤ 2 ^ j := by
        have hp := Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hj6
        norm_num at hp
        exact hp
      have hlt : rowCombMask x u < 2 ^ j :=
        Nat.lt_of_lt_of_le (rowCombMask_lt_64 x u) hpow
      have hbit := Nat.testBit_lt_two_pow hlt
      rw [hbit]
      simp only [Nat.zero_testBit]
  rw [rowCombNZ, hm] at h
  exact Bool.noConfusion h

/-- An entry of `A v` is the parity of the corresponding row and `v`. -/
lemma mulVec_vecOfMask_apply (x v : Nat) (i : Fin 6) :
    Matrix.mulVec (matOfCode x) (vecOfMask v) i =
      boolF2 (par6 (Nat.land (rowMask x i.val) v)) := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [vecOfMask, matOfCode_apply, Fin.sum_univ_six, land_rowMask_testBit0,
    land_rowMask_testBit1, land_rowMask_testBit2, land_rowMask_testBit3,
    land_rowMask_testBit4, land_rowMask_testBit5, par6, boolF2_and, boolF2_xor]
  norm_num [Fin.val]
  ring

/-- If `mulVecNZ` is true, then `A v` is nonzero. -/
lemma mulVec_ne_zero_of_mulVecNZ {x v : Nat} (h : mulVecNZ x v = true) :
    Matrix.mulVec (matOfCode x) (vecOfMask v) ≠ 0 := by
  intro hz
  simp only [mulVecNZ, List.any_eq_true] at h
  rcases h with ⟨i, hi, hpar⟩
  have hi6 : i < 6 := List.mem_range.mp hi
  let ifin : Fin 6 := ⟨i, hi6⟩
  have hi0 := congrFun hz ifin
  rw [mulVec_vecOfMask_apply] at hi0
  have hb := (boolF2_eq_zero_iff _).mp hi0
  rw [hb] at hpar
  exact Bool.noConfusion hpar

/-- The dimension of a singleton span is at most one. -/
lemma finrank_span_singleton_le_one' {V : Type*} [AddCommGroup V] [Module F2 V]
    (x : V) : Module.finrank F2 (Submodule.span F2 ({x} : Set V)) ≤ 1 := by
  have hrange : LinearMap.range (LinearMap.toSpanSingleton F2 V x) =
      Submodule.span F2 ({x} : Set V) := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.toSpanSingleton_apply,
      Submodule.mem_span_singleton]
  rw [← hrange]
  simpa only [Module.finrank_self] using
    (LinearMap.finrank_range_le (LinearMap.toSpanSingleton F2 V x))

/-- The dimension of a sum of two singleton spans is at most two. -/
lemma finrank_two_singletons_le {V : Type*} [AddCommGroup V] [Module F2 V]
    (x y : V) : Module.finrank F2
      ((Submodule.span F2 ({x} : Set V) ⊔ Submodule.span F2 ({y} : Set V)) :
        Submodule F2 V) ≤ 2 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span F2 ({x} : Set V)) (Submodule.span F2 ({y} : Set V))
  have hx := finrank_span_singleton_le_one' x
  have hy := finrank_span_singleton_le_one' y
  linarith

/-- A matrix whose columns lie in a space of dimension at most two has rank at most two. -/
lemma rank_le_two_of_col_mem_le {V : Submodule F2 (Fin 6 → F2)}
    (hV : Module.finrank F2 V ≤ 2) {A : Mat6 F2}
    (hA : ∀ j : Fin 6, A.col j ∈ V) : A.rank ≤ 2 := by
  rw [← Matrix.finrank_span_range_col]
  have hspan : Submodule.span F2 (Set.range A.col) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hA j
  exact le_trans (Submodule.finrank_mono hspan) hV

/-- Soundness of the row equations in `certCheck`. -/
lemma row_eq_of_certCheck {x p q c1 c2 coefs : Nat}
    (h : certCheck x p q c1 c2 coefs = true) (hp : p < 6) (hq : q < 6)
    (i : Fin 6) :
    (matOfCode x).row i =
      boolF2 (coefs.testBit (2 * i.val)) • (matOfCode x).row ⟨p, hp⟩ +
      boolF2 (coefs.testBit (2 * i.val + 1)) • (matOfCode x).row ⟨q, hq⟩ := by
  simp only [certCheck, Bool.and_eq_true_iff] at h
  have hirow := List.all_eq_true.mp h.2 i.val (List.mem_range.mpr i.isLt)
  ext j
  have hj := List.all_eq_true.mp hirow j.val (List.mem_range.mpr j.isLt)
  have heq : N11PairCover.entryBit x i.val j.val =
      xor (coefs.testBit (2 * i.val) && N11PairCover.entryBit x p j.val)
        (coefs.testBit (2 * i.val + 1) && N11PairCover.entryBit x q j.val) :=
    by
      cases hleft : N11PairCover.entryBit x i.val j.val <;>
        cases hright : xor (coefs.testBit (2 * i.val) &&
            N11PairCover.entryBit x p j.val)
          (coefs.testBit (2 * i.val + 1) && N11PairCover.entryBit x q j.val)
      · rfl
      · rw [hleft, hright] at hj
        exact Bool.noConfusion hj
      · rw [hleft, hright] at hj
        exact Bool.noConfusion hj
      · rfl
  have hf := congrArg boolF2 heq
  simp only [boolF2_xor, boolF2_and] at hf
  exact hf

/-- Soundness of the nonzero minor in `certCheck`: the matrix has rank at least two. -/
lemma two_le_rank_of_certCheck {x p q c1 c2 coefs : Nat}
    (h : certCheck x p q c1 c2 coefs = true) : 2 ≤ (matOfCode x).rank := by
  simp only [certCheck, Bool.and_eq_true_iff] at h
  have hp : p < 6 := Nat.blt_eq.mp h.1.1.1.1.1
  have hq : q < 6 := Nat.blt_eq.mp h.1.1.1.1.2
  have hc1 : c1 < 6 := Nat.blt_eq.mp h.1.1.1.2
  have hc2 : c2 < 6 := Nat.blt_eq.mp h.1.1.2
  have hminor := h.1.2
  let P : Fin 2 → Fin 6 := ![⟨p, hp⟩, ⟨q, hq⟩]
  let C : Fin 2 → Fin 6 := ![⟨c1, hc1⟩, ⟨c2, hc2⟩]
  let B := (matOfCode x).submatrix P C
  have hdet : B.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [B, P, C, Matrix.submatrix, Matrix.of_apply, matOfCode_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
    rw [← boolF2_and, ← boolF2_and, ← boolF2_xor]
    simp only [minorCheck] at hminor
    rw [hminor]
    rfl
  have hdet0 : B.det ≠ 0 := by
    rw [hdet]
    exact one_ne_zero_f2
  have hrankB : B.rank = 2 := by
    rw [Matrix.rank_of_det_ne_zero hdet0]
    rfl
  have hle : B.rank ≤ (matOfCode x).rank :=
    Matrix.rank_submatrix_le_of_finite_width (matOfCode x) P C
  rw [hrankB] at hle
  exact hle

/-- The rank certificate is sound: every certified coded matrix has rank exactly two. -/
lemma rank_two_of_certCheck {x p q c1 c2 coefs : Nat}
    (h : certCheck x p q c1 c2 coefs = true) : (matOfCode x).rank = 2 := by
  have hp : p < 6 := by
    simp only [certCheck, Bool.and_eq_true_iff] at h
    exact Nat.blt_eq.mp h.1.1.1.1.1
  have hq : q < 6 := by
    simp only [certCheck, Bool.and_eq_true_iff] at h
    exact Nat.blt_eq.mp h.1.1.1.1.2
  apply Nat.le_antisymm
  · rw [← Matrix.finrank_span_range_row]
    let rp := (matOfCode x).row ⟨p, hp⟩
    let rq := (matOfCode x).row ⟨q, hq⟩
    let V := Submodule.span F2 ({rp} : Set (Fin 6 → F2)) ⊔
      Submodule.span F2 ({rq} : Set (Fin 6 → F2))
    have hspan : Submodule.span F2 (Set.range (matOfCode x).row) ≤ V := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hrow := row_eq_of_certCheck h hp hq i
      change (matOfCode x).row i ∈ V
      rw [hrow]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_singleton rp))))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_singleton rq))))
    exact le_trans (Submodule.finrank_mono hspan) (finrank_two_singletons_le rp rq)
  · exact two_le_rank_of_certCheck h

end S2PairCover
end N11
end ZpdAffineRank
