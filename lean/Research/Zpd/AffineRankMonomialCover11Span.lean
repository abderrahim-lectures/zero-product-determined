import Research.Zpd.AffineRankMonomialCoverCore
import Research.Zpd.AffineRankMonomialFreeEquiv
import Research.Zpd.AffineRankMonomialCodim2
import Research.Zpd.AffineRankMonomialVOne

/-!
# Spanning half of Lemma `lem:cover11`

This module connects the finite eleven-subspace covering certificate of
`AffineRankMonomialCoverCore` (which proves that the active subspaces span
`K^20`) to the actual spaces `KSpace K`, `Ssigma` and `KOne` of the paper.

The finite certificate is re-checked in a form adapted to the concrete row
description of `freeMat`: for each of the eleven 2-planes `W_j` and each
generator `g` of `K_j`, all five rows of the corresponding matrix in `KSpace K`
lie in the `K`-span of the two basis vectors of `W_j`; hence that matrix has
rank at most two.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K] [CharP K 2]

/-! ## Bit-vector helpers -/

/-- The `5`-bit vector in `K^5` encoded by the natural number `n`. -/
def vbNat (K : Type*) [Zero K] [One K] (n : Nat) : Fin 5 → K :=
  fun j => if n.testBit j.val then (1 : K) else 0

lemma vbNat_zero : vbNat K 0 = 0 := by
  funext j
  simp only [vbNat, Nat.zero_testBit, Bool.false_eq_true, ite_false, Pi.zero_apply]

/-- Pointwise equality of two `Bool` tuples on `Fin 5`. -/
def tupleEqB (r t : Fin 5 → Bool) : Bool :=
  (List.finRange 5).all (fun j => (r j == t j))

lemma tupleEqB_eq_true {r t : Fin 5 → Bool} (h : tupleEqB r t = true) : r = t := by
  funext j
  unfold tupleEqB at h
  have hj := List.all_eq_true.mp h j (List.mem_finRange j)
  exact beq_iff_eq.mp hj

/-- The Bool row test used to certify that a row lies in a two-plane. -/
def rowOKbits (a b : Nat) (r : Fin 5 → Bool) : Bool :=
  tupleEqB r (fun _ => false) ||
  tupleEqB r (fun j => a.testBit j.val) ||
  tupleEqB r (fun j => b.testBit j.val) ||
  tupleEqB r (fun j => a.testBit j.val != b.testBit j.val)

lemma bool_xor_char2 (x y : Bool) :
    (if (x != y) then (1 : K) else 0) =
      (if x then (1 : K) else 0) + (if y then (1 : K) else 0) := by
  cases x <;> cases y <;>
    simp only [Bool.false_bne, Bool.bne_false, Bool.true_bne, Bool.bne_true,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
      zero_add, add_zero, CharTwo.add_self_eq_zero]

lemma rowOKbits_sound {a b : Nat} {r : Fin 5 → Bool}
    (h : rowOKbits a b r = true) :
    (fun j : Fin 5 => if r j then (1 : K) else 0) ∈
      Submodule.span K {vbNat K a, vbNat K b} := by
  unfold rowOKbits at h
  simp only [Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h
  · have hr : r = fun _ => false := tupleEqB_eq_true h
    have hv : (fun j : Fin 5 => if r j then (1 : K) else 0) = 0 := by
      rw [hr]
      funext j
      simp only [Bool.false_eq_true, ite_false, Pi.zero_apply]
    rw [hv]
    exact (Submodule.span K _).zero_mem
  · have hr : r = fun j => a.testBit j.val := tupleEqB_eq_true h
    have hv : (fun j : Fin 5 => if r j then (1 : K) else 0) = vbNat K a := by
      rw [hr]; rfl
    rw [hv]
    exact Submodule.subset_span (Set.mem_insert _ _)
  · have hr : r = fun j => b.testBit j.val := tupleEqB_eq_true h
    have hv : (fun j : Fin 5 => if r j then (1 : K) else 0) = vbNat K b := by
      rw [hr]; rfl
    rw [hv]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · have hr : r = fun j => (a.testBit j.val != b.testBit j.val) := tupleEqB_eq_true h
    have hv : (fun j : Fin 5 => if r j then (1 : K) else 0) =
        vbNat K a + vbNat K b := by
      rw [hr]
      funext j
      simp only [vbNat, Pi.add_apply]
      exact bool_xor_char2 (a.testBit j.val) (b.testBit j.val)
    rw [hv]
    exact (Submodule.span K _).add_mem
      (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-! ## The row bits of a generator matrix -/

/-- The `j`-th bit of the `i`-th row of the `0-1` matrix corresponding to the
free-coordinate mask `g`, using the first-column parity formula. -/
def rowBit (g : Nat) (i : Fin 5) (j : Fin 5) : Bool :=
  if j.val = 0 then Zpd.MonomialCover11.firstColParity g i.val
  else g.testBit (4 * i.val + (j.val - 1))

/-- The matrix in `KSpace K` associated to the `20`-bit free-coordinate mask `g`. -/
noncomputable def freeMaskMat (K : Type*) [Field K] [CharP K 2] (g : Nat) : KSpace K :=
  (freeCoordEquiv K).symm (Zpd.MonomialCover11.maskVec (K := K) g)

lemma finProdFinEquiv_val (i : Fin 5) (j : Fin 4) :
    (finProdFinEquiv (i, j)).val = 4 * i.val + j.val := by
  change j.val + 4 * i.val = 4 * i.val + j.val
  exact Nat.add_comm _ _

lemma freeMaskMat_val (g : Nat) :
    (freeMaskMat (K := K) g).1 =
      freeMat K (fun i j => if g.testBit (4 * i.val + j.val) then (1 : K) else 0) := by
  unfold freeMaskMat
  change freeMat K (fun i j =>
    Zpd.MonomialCover11.maskVec (K := K) g (finProdFinEquiv (i, j))) = _
  congr 1
  funext i j
  unfold Zpd.MonomialCover11.maskVec
  rw [finProdFinEquiv_val]

/-- The first-column formula of `freeMat` in terms of the parity of the free
bits along the anti-diagonal. -/
lemma freeMaskMat_row_zero (g : Nat) (i : Fin 5) :
    (freeMaskMat (K := K) g).1 i 0 =
      if Zpd.MonomialCover11.firstColParity g i.val then (1 : K) else 0 := by
  rw [freeMaskMat_val]
  fin_cases i
  · change freeMat K (fun i j => if g.testBit (4 * i.val + j.val) then (1 : K) else 0)
      (0 : Fin 5) 0 =
      if Zpd.MonomialCover11.firstColParity g (0 : Fin 5).val then (1 : K) else 0
    rw [freeMat_first_col_zero]
    unfold Zpd.MonomialCover11.firstColParity
    rw [show List.range (0 : Fin 5).val = [] from rfl]
    simp only [List.foldr_nil, Bool.false_eq_true, if_false]
  · change freeMat K (fun i j => if g.testBit (4 * i.val + j.val) then (1 : K) else 0)
      (1 : Fin 5) 0 =
      if Zpd.MonomialCover11.firstColParity g (1 : Fin 5).val then (1 : K) else 0
    rw [freeMat_first_col_one]
    unfold Zpd.MonomialCover11.firstColParity
    rw [show List.range (1 : Fin 5).val = [0] from rfl]
    simp only [List.foldr_cons, List.foldr_nil]
    change (if g.testBit (4 * 0 + 0) then (1 : K) else 0) =
      if Zpd.MonomialCover11.bxor (g.testBit (4 * 0 + (1 - 0 - 1))) false
        then (1 : K) else 0
    cases h : g.testBit (4 * 0 + 0) <;>
      simp only [h, Zpd.MonomialCover11.bxor, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_false, ite_true]
  · change freeMat K (fun i j => if g.testBit (4 * i.val + j.val) then (1 : K) else 0)
      (2 : Fin 5) 0 =
      if Zpd.MonomialCover11.firstColParity g (2 : Fin 5).val then (1 : K) else 0
    rw [freeMat_first_col_two]
    unfold Zpd.MonomialCover11.firstColParity
    rw [show List.range (2 : Fin 5).val = [0, 1] from rfl]
    simp only [List.foldr_cons, List.foldr_nil]
    change (if g.testBit (4 * 0 + 1) then (1 : K) else 0) +
      (if g.testBit (4 * 1 + 0) then (1 : K) else 0) =
      if Zpd.MonomialCover11.bxor (g.testBit (4 * 0 + 1))
        (Zpd.MonomialCover11.bxor (g.testBit (4 * 1 + 0)) false)
        then (1 : K) else 0
    cases h0 : g.testBit (4 * 0 + 1) <;> cases h1 : g.testBit (4 * 1 + 0) <;>
      simp only [h0, h1, Zpd.MonomialCover11.bxor, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_false, ite_true, zero_add, add_zero,
        CharTwo.add_self_eq_zero]
  · change freeMat K (fun i j => if g.testBit (4 * i.val + j.val) then (1 : K) else 0)
      (3 : Fin 5) 0 =
      if Zpd.MonomialCover11.firstColParity g (3 : Fin 5).val then (1 : K) else 0
    rw [freeMat_first_col_three]
    unfold Zpd.MonomialCover11.firstColParity
    rw [show List.range (3 : Fin 5).val = [0, 1, 2] from rfl]
    simp only [List.foldr_cons, List.foldr_nil]
    change (if g.testBit (4 * 0 + 2) then (1 : K) else 0) +
      (if g.testBit (4 * 1 + 1) then (1 : K) else 0) +
      (if g.testBit (4 * 2 + 0) then (1 : K) else 0) =
      if Zpd.MonomialCover11.bxor (g.testBit (4 * 0 + 2))
        (Zpd.MonomialCover11.bxor (g.testBit (4 * 1 + 1))
          (Zpd.MonomialCover11.bxor (g.testBit (4 * 2 + 0)) false))
        then (1 : K) else 0
    cases h0 : g.testBit (4 * 0 + 2) <;>
      cases h1 : g.testBit (4 * 1 + 1) <;>
      cases h2 : g.testBit (4 * 2 + 0) <;>
      simp only [h0, h1, h2, Zpd.MonomialCover11.bxor, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ite_false, ite_true, zero_add,
        add_zero, CharTwo.add_self_eq_zero]
  · change freeMat K (fun i j => if g.testBit (4 * i.val + j.val) then (1 : K) else 0)
      (4 : Fin 5) 0 =
      if Zpd.MonomialCover11.firstColParity g (4 : Fin 5).val then (1 : K) else 0
    rw [freeMat_first_col_four]
    unfold Zpd.MonomialCover11.firstColParity
    rw [show List.range (4 : Fin 5).val = [0, 1, 2, 3] from rfl]
    simp only [List.foldr_cons, List.foldr_nil]
    change (if g.testBit (4 * 0 + 3) then (1 : K) else 0) +
      (if g.testBit (4 * 1 + 2) then (1 : K) else 0) +
      (if g.testBit (4 * 2 + 1) then (1 : K) else 0) +
      (if g.testBit (4 * 3 + 0) then (1 : K) else 0) =
      if Zpd.MonomialCover11.bxor (g.testBit (4 * 0 + 3))
        (Zpd.MonomialCover11.bxor (g.testBit (4 * 1 + 2))
          (Zpd.MonomialCover11.bxor (g.testBit (4 * 2 + 1))
            (Zpd.MonomialCover11.bxor (g.testBit (4 * 3 + 0)) false)))
        then (1 : K) else 0
    cases h0 : g.testBit (4 * 0 + 3) <;>
      cases h1 : g.testBit (4 * 1 + 2) <;>
      cases h2 : g.testBit (4 * 2 + 1) <;>
      cases h3 : g.testBit (4 * 3 + 0) <;>
      simp only [h0, h1, h2, h3, Zpd.MonomialCover11.bxor, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ite_false, ite_true, zero_add,
        add_zero, CharTwo.add_self_eq_zero]

lemma freeMaskMat_row_eq (g : Nat) (i : Fin 5) :
    (fun j : Fin 5 => (freeMaskMat (K := K) g).1 i j) =
      fun j : Fin 5 => if rowBit g i j then (1 : K) else 0 := by
  funext j
  fin_cases j
  · change (freeMaskMat (K := K) g).1 i (0 : Fin 5) =
      if rowBit g i (0 : Fin 5) then (1 : K) else 0
    rw [freeMaskMat_row_zero]
    unfold rowBit
    simp only [Fin.val_zero, ite_true]
  · change (freeMaskMat (K := K) g).1 i (1 : Fin 5) =
      if rowBit g i (1 : Fin 5) then (1 : K) else 0
    unfold rowBit
    have h10 : (1 : Fin 5).val ≠ 0 := by norm_num
    simp only [h10, ite_false, Nat.sub_self, Nat.zero_eq]
    rw [freeMaskMat_val]
    have h1 : (1 : Fin 5) = colOf4 0 := Fin.ext rfl
    conv_lhs => rw [h1]
    rw [freeMat_free_entry]
    rfl
  · change (freeMaskMat (K := K) g).1 i (2 : Fin 5) =
      if rowBit g i (2 : Fin 5) then (1 : K) else 0
    unfold rowBit
    have h20 : (2 : Fin 5).val ≠ 0 := by norm_num
    simp only [h20, ite_false]
    norm_num
    rw [freeMaskMat_val]
    have h2 : (2 : Fin 5) = colOf4 1 := Fin.ext rfl
    conv_lhs => rw [h2]
    rw [freeMat_free_entry]
    rfl
  · change (freeMaskMat (K := K) g).1 i (3 : Fin 5) =
      if rowBit g i (3 : Fin 5) then (1 : K) else 0
    unfold rowBit
    have h30 : (3 : Fin 5).val ≠ 0 := by norm_num
    simp only [h30, ite_false]
    norm_num
    rw [freeMaskMat_val]
    have h3 : (3 : Fin 5) = colOf4 2 := Fin.ext rfl
    conv_lhs => rw [h3]
    rw [freeMat_free_entry]
    rfl
  · change (freeMaskMat (K := K) g).1 i (4 : Fin 5) =
      if rowBit g i (4 : Fin 5) then (1 : K) else 0
    unfold rowBit
    have h40 : (4 : Fin 5).val ≠ 0 := by norm_num
    simp only [h40, ite_false]
    norm_num
    rw [freeMaskMat_val]
    have h4 : (4 : Fin 5) = colOf4 3 := Fin.ext rfl
    conv_lhs => rw [h4]
    rw [freeMat_free_entry]
    rfl

/-! ## The finite certificate for the generator rows -/

/-- The `j`-th plane pair `(a_j,b_j)`. -/
lemma planePairsList_length :
    Zpd.MonomialCover11.planePairsList.length = 11 := rfl

def planePair (j : Fin 11) : Nat × Nat :=
  Zpd.MonomialCover11.planePairsList.get
    ⟨j.val, by rw [planePairsList_length]; exact j.isLt⟩

/-- Every generator of every plane has all five rows in that plane. -/
def gensRowsOK : Bool :=
  (List.finRange 11).all (fun j =>
    let p := planePair j
    Zpd.MonomialCover11.gensByPlane j |>.all (fun g =>
      (List.finRange 5).all (fun i => rowOKbits p.1 p.2 (rowBit g i))))

theorem gensRowsOK_true : gensRowsOK = true := rfl

lemma gensRows_ok (j : Fin 11) {g : Nat} (hg : g ∈ Zpd.MonomialCover11.gensByPlane j) (i : Fin 5) :
    rowOKbits (planePair j).1 (planePair j).2 (rowBit g i) = true := by
  have h := gensRowsOK_true
  unfold gensRowsOK at h
  have hj := List.all_eq_true.mp h j (List.mem_finRange j)
  simp only at hj
  have hg' := List.all_eq_true.mp hj g hg
  exact List.all_eq_true.mp hg' i (List.mem_finRange i)

/-- The `K`-linear map `(x_0,x_1) ↦ x_0 u + x_1 v` from `K^2` to `K^5`. -/
noncomputable def pairSpanMap (u v : Fin 5 → K) :
    (Fin 2 → K) →ₗ[K] (Fin 5 → K) where
  toFun x := x 0 • u + x 1 • v
  map_add' x y := by
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, smul_add, add_smul]
    ring
  map_smul' a x := by
    funext l
    simp only [Pi.smul_apply, Pi.add_apply, RingHom.id_apply, smul_add,
      smul_eq_mul, smul_smul, mul_add]
    ring

lemma rank_le_two_of_rows_mem_span {C : Mat5 K} {u v : Fin 5 → K}
    (hrows : ∀ i : Fin 5, (fun l : Fin 5 => C i l) ∈ Submodule.span K {u, v}) :
    C.rank ≤ 2 := by
  rw [← Matrix.finrank_span_range_row C]
  have hsub : Submodule.span K (Set.range C.row) ≤ Submodule.span K {u, v} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hrows i
  have hle := Submodule.finrank_mono hsub
  let f := pairSpanMap (u := u) (v := v)
  have hrange : LinearMap.range f = Submodule.span K {u, v} := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact (Submodule.span K _).add_mem
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · apply Submodule.span_le.mpr
      rintro w (rfl | rfl)
      · refine ⟨fun i => if i = 0 then (1 : K) else 0, ?_⟩
        funext l
        have h10 : (1 : Fin 2) ≠ 0 := fun h => Fin.zero_ne_one h.symm
        simp only [f, pairSpanMap, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, ite_true,
          ite_false, h10, zero_smul, one_smul, zero_add, add_zero, zero_mul,
          mul_one, mul_zero, one_mul]
      · refine ⟨fun i => if i = 1 then (1 : K) else 0, ?_⟩
        funext l
        simp only [f, pairSpanMap, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, ite_true,
          ite_false, Fin.zero_ne_one, zero_smul, one_smul, zero_add, add_zero,
          mul_one, mul_zero, one_mul]
  have hdim : Module.finrank K (Submodule.span K {u, v}) ≤ 2 := by
    rw [← hrange]
    have := LinearMap.finrank_range_le f
    simpa only [Module.finrank_fin_fun] using this
  exact le_trans hle hdim

lemma freeMaskMat_rank_le_two (j : Fin 11) {g : Nat} (hg : g ∈ Zpd.MonomialCover11.gensByPlane j) :
    ((freeMaskMat (K := K) g).1).rank ≤ 2 := by
  apply rank_le_two_of_rows_mem_span
    (u := vbNat K (planePair j).1) (v := vbNat K (planePair j).2)
  intro i
  rw [freeMaskMat_row_eq]
  exact rowOKbits_sound (gensRows_ok j hg i)

/-! ## The active-span implication -/

lemma uppsMask_testBit_iff (k : Fin 20) :
    Zpd.MonomialCover11.uppsMask.testBit k.val = true ↔
      (freeIdxEquiv k).1.val + ((freeIdxEquiv k).2.val + 1) < 5 := by
  fin_cases k <;>
    first
    | (rw [show Zpd.MonomialCover11.uppsMask.testBit _ = true from rfl]
       simp only [true_iff]
       unfold freeIdxEquiv finProdFinEquiv
       norm_num)
    | (rw [show Zpd.MonomialCover11.uppsMask.testBit _ = false from rfl]
       simp only [false_iff]
       unfold freeIdxEquiv finProdFinEquiv
       norm_num)

lemma freeMat_mem_lowerS (f : Fin 5 → Fin 4 → K)
    (hf : ∀ i : Fin 5, ∀ j : Fin 4, i.val + j.val + 1 < 5 → f i j = 0) :
    freeMat K f ∈ lowerS K := by
  intro i j hij
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext (by simpa only [Fin.val_zero] using hj)
    subst hj0
    fin_cases i
    · change freeMat K f (0 : Fin 5) 0 = 0
      rw [freeMat_first_col_zero]
    · change freeMat K f (1 : Fin 5) 0 = 0
      rw [freeMat_first_col_one, hf 0 0 (by norm_num)]
    · change freeMat K f (2 : Fin 5) 0 = 0
      rw [freeMat_first_col_two, hf 0 1 (by norm_num), hf 1 0 (by norm_num),
        add_zero]
    · change freeMat K f (3 : Fin 5) 0 = 0
      rw [freeMat_first_col_three, hf 0 2 (by norm_num), hf 1 1 (by norm_num),
        hf 2 0 (by norm_num), add_zero, add_zero]
    · change freeMat K f (4 : Fin 5) 0 = 0
      rw [freeMat_first_col_four, hf 0 3 (by norm_num), hf 1 2 (by norm_num),
        hf 2 1 (by norm_num), hf 3 0 (by norm_num), add_zero, add_zero,
        add_zero]
  · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
    let j4 : Fin 4 := ⟨j.val - 1, by
      have hjlt := j.isLt
      have h := Nat.sub_add_cancel hjpos
      rw [← h] at hjlt
      exact Nat.lt_of_succ_lt_succ hjlt⟩
    have hj_eq : j = colOf4 j4 := by
      apply Fin.ext
      simp only [colOf4_val, j4]
      exact (Nat.sub_add_cancel hjpos).symm
    rw [hj_eq, freeMat_free_entry]
    apply hf i j4
    rw [Nat.add_assoc, show j4.val + 1 = j.val from Nat.sub_add_cancel hjpos]
    exact hij

lemma freeIdxEquiv_finProdFinEquiv (i : Fin 5) (j : Fin 4) :
    freeIdxEquiv (finProdFinEquiv (i, j)) = (i, j) := by
  simp only [freeIdxEquiv, Equiv.symm_apply_apply]

lemma freeCoordEquiv_symm_mem_KOne_iff (v : Fin 20 → K) :
    ((freeCoordEquiv K).symm v) ∈ KOne K ↔
      v ∈ Zpd.MonomialCover11.Kone K := by
  constructor
  · intro hC k hk
    have hlow : ((freeCoordEquiv K).symm v).1 ∈ lowerS K := by
      rw [KOne_eq_lowerKS] at hC
      exact hC
    have hkval := (uppsMask_testBit_iff k).mp hk
    have hzero : ((freeCoordEquiv K).symm v).1 (freeIdxEquiv k).1
        (colOf4 (freeIdxEquiv k).2) = 0 := by
      apply hlow
      simpa only [colOf4_val] using hkval
    have hsymm := congrFun ((freeCoordEquiv K).apply_symm_apply v) k
    change ((freeCoordEquiv K) ((freeCoordEquiv K).symm v)) k = v k at hsymm
    change (freeCoordEquiv K) ((freeCoordEquiv K).symm v) k = v k at hsymm
    rw [show (freeCoordEquiv K) ((freeCoordEquiv K).symm v) k =
        ((freeCoordEquiv K).symm v).1 (freeIdxEquiv k).1
          (colOf4 (freeIdxEquiv k).2) from rfl] at hsymm
    rw [← hsymm]
    exact hzero
  · intro hv
    rw [KOne_eq_lowerKS]
    change ((freeCoordEquiv K).symm v).1 ∈ lowerS K
    have hmat : ((freeCoordEquiv K).symm v).1 =
        freeMat K (fun i j => v (finProdFinEquiv (i, j))) := rfl
    rw [hmat]
    apply freeMat_mem_lowerS
    intro i j hij
    have hbit : Zpd.MonomialCover11.uppsMask.testBit
        (finProdFinEquiv (i, j)).val = true := by
      rw [uppsMask_testBit_iff]
      simp only [freeIdxEquiv_finProdFinEquiv]
      simpa only [Nat.add_assoc] using hij
    exact hv (finProdFinEquiv (i, j)) hbit

lemma rank_le_two_of_smul {C : Mat5 K} (hC : C.rank ≤ 2) (c : K) :
    (c • C).rank ≤ 2 := by
  classical
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, Matrix.rank_zero]
    norm_num
  · have hspan : Submodule.span K (Set.range (c • C).row) =
        Submodule.span K (Set.range C.row) := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        have hrow : (c • C).row i = c • C.row i := by
          funext j
          simp only [Matrix.row_apply, Matrix.smul_apply, Pi.smul_apply,
            smul_eq_mul]
        rw [hrow]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        have hrow : C.row i = c⁻¹ • (c • C).row i := by
          funext j
          simp only [Matrix.row_apply, Matrix.smul_apply, Pi.smul_apply,
            smul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        rw [hrow]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hrank : (c • C).rank = C.rank := by
      rw [← Matrix.finrank_span_range_row (c • C),
        ← Matrix.finrank_span_range_row C, hspan]
    rwa [hrank]

theorem cover11_span_eq_top (σ : Module.Dual K (KSpace K))
    (hσne : σ ≠ 0) (hσKOne : KillsKOne σ) :
    Submodule.span K (Ssigma σ) = ⊤ := by
  classical
  let τ : (Fin 20 → K) →ₗ[K] K := σ.comp (freeCoordEquiv K).symm.toLinearMap
  have hτne : τ ≠ 0 := by
    intro hzero
    apply hσne
    apply LinearMap.ext
    intro C
    have h0 := LinearMap.congr_fun hzero (freeCoordEquiv K C)
    have heq : (freeCoordEquiv K).symm (freeCoordEquiv K C) = C :=
      (freeCoordEquiv K).symm_apply_apply C
    simpa only [τ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, heq,
      LinearMap.zero_apply] using h0
  have hτKone : ∀ v ∈ Zpd.MonomialCover11.Kone K, τ v = 0 := by
    intro v hv
    have hmem : ((freeCoordEquiv K).symm v) ∈ KOne K :=
      (freeCoordEquiv_symm_mem_KOne_iff v).mpr hv
    exact hσKOne _ hmem
  have hact := Zpd.MonomialCover11.activeSpan_activeMask_eq_top τ hτne hτKone
  let f : (Fin 20 → K) →ₗ[K] KSpace K :=
    (freeCoordEquiv K).symm.toLinearMap
  have hf_surj : Function.Surjective f :=
    (freeCoordEquiv K).symm.surjective
  have hgen : ∀ g ∈ Zpd.MonomialCover11.activeGenList
      (Zpd.MonomialCover11.activeMask K τ),
      freeMaskMat (K := K) g ∈ Submodule.span K (Ssigma σ) := by
    intro g hg
    rw [Zpd.MonomialCover11.mem_activeGenList_iff] at hg
    rcases hg with ⟨j, hbit, hgj⟩
    have hactive : Zpd.MonomialCover11.activeBool K τ j = true := by
      have h := Zpd.MonomialCover11.activeMask_testBit τ j
      rw [hbit] at h
      exact h.symm
    rcases (Zpd.MonomialCover11.activeBool_true_iff (K := K) τ j).mp hactive with
      ⟨g0, hg0, hg0ne⟩
    have hg0tau : σ (freeMaskMat (K := K) g0) ≠ 0 := by
      intro hz
      apply hg0ne
      change τ (Zpd.MonomialCover11.maskVec (K := K) g0) = 0
      change σ ((freeCoordEquiv K).symm
        (Zpd.MonomialCover11.maskVec (K := K) g0)) = 0
      exact hz
    have hC0rank : ((freeMaskMat (K := K) g0).1).rank ≤ 2 :=
      freeMaskMat_rank_le_two j hg0
    let c0 : K := (σ (freeMaskMat (K := K) g0))⁻¹
    have hc0 : c0 * σ (freeMaskMat (K := K) g0) = 1 :=
      inv_mul_cancel₀ hg0tau
    let y : KSpace K := c0 • freeMaskMat (K := K) g0
    have hyrank : (y.1).rank ≤ 2 := by
      have hval : (y.1) = c0 • (freeMaskMat (K := K) g0).1 := rfl
      rw [hval]
      exact rank_le_two_of_smul hC0rank c0
    have hyS : y ∈ Ssigma σ := by
      refine ⟨?_, hyrank⟩
      change σ y = 1
      change σ (c0 • freeMaskMat (K := K) g0) = 1
      rw [map_smul, smul_eq_mul]
      exact hc0
    have hy_mem : y ∈ Submodule.span K (Ssigma σ) := Submodule.subset_span hyS
    by_cases hgσ : σ (freeMaskMat (K := K) g) = 0
    · have hCgrank : ((freeMaskMat (K := K) g).1).rank ≤ 2 :=
        freeMaskMat_rank_le_two j hgj
      let z : KSpace K := y + freeMaskMat (K := K) g
      have hzrank : (z.1).rank ≤ 2 := by
        have hval : z.1 = y.1 + (freeMaskMat (K := K) g).1 := rfl
        rw [hval]
        apply rank_le_two_of_rows_mem_span
          (u := vbNat K (planePair j).1) (v := vbNat K (planePair j).2)
        intro i
        have hyrow : (fun l => y.1 i l) ∈
            Submodule.span K {vbNat K (planePair j).1, vbNat K (planePair j).2} := by
          have hval' : y.1 = c0 • (freeMaskMat (K := K) g0).1 := rfl
          rw [hval']
          rw [show (fun l : Fin 5 => (c0 • (freeMaskMat (K := K) g0).1) i l) =
              c0 • (fun l : Fin 5 => (freeMaskMat (K := K) g0).1 i l) from by
                funext l
                simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]]
          rw [freeMaskMat_row_eq]
          exact Submodule.smul_mem _ _ (rowOKbits_sound (gensRows_ok j hg0 i))
        have hcrow : (fun l => (freeMaskMat (K := K) g).1 i l) ∈
            Submodule.span K {vbNat K (planePair j).1, vbNat K (planePair j).2} := by
          rw [freeMaskMat_row_eq]
          exact rowOKbits_sound (gensRows_ok j hgj i)
        have hadd : (fun l => (y.1 + (freeMaskMat (K := K) g).1) i l) =
            (fun l => y.1 i l) + (fun l => (freeMaskMat (K := K) g).1 i l) := by
          funext l; rfl
        rw [hadd]
        exact Submodule.add_mem _ hyrow hcrow
      have hzS : z ∈ Ssigma σ := by
        refine ⟨?_, hzrank⟩
        change σ z = 1
        change σ (y + freeMaskMat (K := K) g) = 1
        rw [map_add, show σ y = 1 from hyS.1, hgσ, add_zero]
      have hz_mem : z ∈ Submodule.span K (Ssigma σ) := Submodule.subset_span hzS
      have heq : freeMaskMat (K := K) g = y + z := by
        change freeMaskMat (K := K) g = y + (y + freeMaskMat (K := K) g)
        have h2 : y + y = 0 := by
          have h2' : (2 : K) • y = 0 := by
            rw [show (2 : K) = 0 from CharP.cast_eq_zero K 2, zero_smul]
          rw [← two_smul K y, h2']
        rw [← add_assoc, h2, zero_add]
      rw [heq]
      exact Submodule.add_mem _ hy_mem hz_mem
    · let cg : K := (σ (freeMaskMat (K := K) g))⁻¹
      have hcg : cg * σ (freeMaskMat (K := K) g) = 1 :=
        inv_mul_cancel₀ hgσ
      let yg : KSpace K := cg • freeMaskMat (K := K) g
      have hygrank : (yg.1).rank ≤ 2 := by
        have hval : yg.1 = cg • (freeMaskMat (K := K) g).1 := rfl
        rw [hval]
        exact rank_le_two_of_smul (freeMaskMat_rank_le_two j hgj) cg
      have hygS : yg ∈ Ssigma σ := by
        refine ⟨?_, hygrank⟩
        change σ yg = 1
        change σ (cg • freeMaskMat (K := K) g) = 1
        rw [map_smul, smul_eq_mul]
        exact hcg
      have hyg_mem : yg ∈ Submodule.span K (Ssigma σ) :=
        Submodule.subset_span hygS
      have hscal : freeMaskMat (K := K) g =
          σ (freeMaskMat (K := K) g) • yg := by
        change freeMaskMat (K := K) g =
          σ (freeMaskMat (K := K) g) • (cg • freeMaskMat (K := K) g)
        rw [smul_smul, show σ (freeMaskMat (K := K) g) * cg = 1 from by
          rw [mul_comm, hcg], one_smul]
      rw [hscal]
      exact Submodule.smul_mem _ _ hyg_mem
  have hmap : Submodule.map f (Zpd.MonomialCover11.spanMasks K
      (Zpd.MonomialCover11.activeGenList
        (Zpd.MonomialCover11.activeMask K τ))) ≤
      Submodule.span K (Ssigma σ) := by
    rw [Zpd.MonomialCover11.spanMasks, Submodule.map_span, Submodule.span_le]
    rintro y ⟨s, hs, rfl⟩
    simp only [Set.mem_range] at hs
    rcases hs with ⟨⟨g, hg⟩, rfl⟩
    exact hgen g hg
  apply eq_top_iff.mpr
  have htop : Submodule.map f (Zpd.MonomialCover11.spanMasks K
      (Zpd.MonomialCover11.activeGenList
        (Zpd.MonomialCover11.activeMask K τ))) = ⊤ := by
    rw [hact, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr hf_surj
  rw [← htop]
  exact hmap

end Monomial
end ZpdAffineRank
