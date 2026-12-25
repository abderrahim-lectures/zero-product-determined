import Research.Zpd.AffineRankMonomialS2DegenerateData

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace ZpdAffineRank.MonomialDeg

open ZpdAffineRank.Monomial
open ZpdAffineRank.MonomialS2
open ZpdAffineRank.MonomialChar2

/-- Row-plane analogue of `uvMatF2_colPlane_eq`. -/
lemma uvMatF2_rowPlane_eq {u1 u2 v1 v2 : Nat}
    (hu1 : u1 < 32) (hu2 : u2 < 32) (hu10 : u1 ≠ 0) (hu20 : u2 ≠ 0)
    (hu12 : u1 ≠ u2)
    (hv1 : v1 < 32) (hv2 : v2 < 32) (hv10 : v1 ≠ 0) (hv20 : v2 ≠ 0)
    (hv12 : v1 ≠ v2)
    (C : KSpace F2) (hC : C.1 = uvMatF2 u1 u2 v1 v2) :
    rowPlane C = Submodule.span F2 ({vecOfNat v1, vecOfNat v2} : Set V5) := by
  let U := mat52Cols u1 u2
  let V := mat52Cols v1 v2
  have hU : U.rank = 2 := mat52Cols_rank_eq_two hu1 hu2 hu10 hu20 hu12
  have hV : V.rank = 2 := mat52Cols_rank_eq_two hv1 hv2 hv10 hv20 hv12
  have hUT : (Uᵀ).rank = 2 := by
    rw [Matrix.rank_transpose, hU]
  have hsurj : Function.Surjective (Uᵀ.mulVec) := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card]
    simpa only [Fintype.card_fin] using hUT
  have hrangeCT : LinearMap.range (C.1ᵀ).mulVecLin = LinearMap.range V.mulVecLin := by
    have hCT : C.1ᵀ = V * Uᵀ := by
      rw [hC, uvMatF2_eq_mul_transpose, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    rw [hCT]
    change LinearMap.range (V * Uᵀ).mulVecLin = LinearMap.range V.mulVecLin
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
  have hrow : rowPlane C = LinearMap.range (C.1ᵀ).mulVecLin := by
    have hrowvec : (fun i : Fin 5 => fun j : Fin 5 => C.1 i j) =
        (C.1ᵀ).col := by
      funext i j
      simp only [Matrix.col, Matrix.transpose_apply]
    unfold rowPlane
    rw [hrowvec, ← Matrix.range_mulVecLin (C.1ᵀ)]
  have hrangeV : LinearMap.range V.mulVecLin =
      Submodule.span F2 ({vecOfNat v1, vecOfNat v2} : Set V5) := by
    rw [Matrix.range_mulVecLin]
    congr 1
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k
      · simp only [Matrix.col, Matrix.transpose_apply, V, mat52Cols,
          Fin.val_zero, ite_true]
        exact Set.mem_insert _ _
      · simp only [Matrix.col, Matrix.transpose_apply, V, mat52Cols,
          Fin.val_one, Nat.one_ne_zero, ite_false]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · intro hz
      rcases hz with hz | hz
      · refine ⟨0, ?_⟩
        simp only [Matrix.col, Matrix.transpose_apply, V, mat52Cols,
          Fin.val_zero, ite_true]
        exact hz.symm
      · refine ⟨1, ?_⟩
        simp only [Matrix.col, Matrix.transpose_apply, V, mat52Cols,
          Fin.val_one, Nat.one_ne_zero, ite_false]
        exact hz.symm
  rw [hrow, hrangeCT, hrangeV]

/-- Rank-two elements whose column and row planes avoid the two prescribed bad
plane sets. -/
def BothGood (a b c d : Nat) : Set (KSpace F2) :=
  {C | C.1.rank = 2 ∧
    colPlane C ∉ BVec (Submodule.span F2 ({vecOfNat a, vecOfNat b} : Set V5)) ∧
    rowPlane C ∉ BVec (Submodule.span F2 ({vecOfNat c, vecOfNat d} : Set V5))}

lemma tupleMatrix_mem_bothGood {a b c d : Nat} {t : CertTuple}
    (ha : a < 32) (hb : b < 32) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    (hc : c < 32) (hd : d < 32) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hcd : c ≠ d)
    (ht : tupleStructOK t = true)
    (hdetCol : detB a b t.2.1 t.2.2.1 = true)
    (hdetRow : detB c d t.2.2.2.1 t.2.2.2.2 = true) :
    maskKS t.1 (tupleStructOK_sound ht).2.2.2.2.2.2.2.2.2.2.2.1 ∈ BothGood a b c d := by
  let hts := tupleStructOK_sound ht
  let C : KSpace F2 := maskKS t.1 hts.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hts with
    ⟨hx, hu1, hu2, hv1, hv2, hu10, hu20, hu12, hv10, hv20, hv12, hks, hentry⟩
  have hmat : f2MatOfMask t.1 = uvMatF2 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 :=
    matrixEntryOK_sound hentry
  have hCval : C.1 = uvMatF2 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := hmat
  constructor
  · change (f2MatOfMask t.1).rank = 2
    rw [hmat]
    exact uvMatF2_rank_eq_two hu1 hu2 hu10 hu20 hu12 hv1 hv2 hv10 hv20 hv12
  constructor
  · have hcol := uvMatF2_colPlane_eq hu1 hu2 hu10 hu20 hu12 hv1 hv2 hv10 hv20 hv12
      C hCval
    rw [hcol]
    exact span_u_not_mem_BVec ha hb ha0 hb0 hab hu1 hu2 hu10 hu20 hu12 hdetCol
  · have hrow := uvMatF2_rowPlane_eq hu1 hu2 hu10 hu20 hu12 hv1 hv2 hv10 hv20 hv12
      C hCval
    rw [hrow]
    exact span_u_not_mem_BVec hc hd hc0 hd0 hcd hv1 hv2 hv10 hv20 hv12 hdetRow

lemma decsRowOK_sound {c d : Nat} {ds : List (List CertTuple)}
    (h : decsRowOK c d ds = true) :
    ∀ e ∈ ds, ∀ t ∈ e, detB c d t.2.2.2.1 t.2.2.2.2 = true := by
  induction ds generalizing c d with
  | nil =>
      intro e he
      exact absurd he (List.not_mem_nil)
  | cons e rest ih =>
      unfold decsRowOK at h
      rw [Bool.and_eq_true] at h
      rcases h with ⟨he, hrest⟩
      intro e' he' t ht
      rw [List.mem_cons] at he'
      rcases he' with rfl | hmem
      · have := List.all_eq_true.mp he t ht
        exact this
      · exact ih hrest e' hmem t ht

lemma sumMask_mem_span_bothGood {a b c d : Nat}
    (ha : a < 32) (hb : b < 32) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    (hc : c < 32) (hd : d < 32) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hcd : c ≠ d)
    (e : List CertTuple)
    (hall : ∀ t ∈ e, tupleStructOK t = true)
    (hcol : ∀ t ∈ e, detB a b t.2.1 t.2.2.1 = true)
    (hrow : ∀ t ∈ e, detB c d t.2.2.2.1 t.2.2.2.2 = true) :
    ∃ L : KSpace F2,
      L ∈ Submodule.span F2 (BothGood a b c d) ∧
      L.1 = (e.map (fun t : CertTuple => f2MatOfMask t.1)).sum := by
  induction e with
  | nil =>
      refine ⟨0, (Submodule.span F2 (BothGood a b c d)).zero_mem, ?_⟩
      simp only [List.map_nil, List.sum_nil]
      rfl
  | cons t ts ih =>
      have ht : tupleStructOK t = true := hall t (List.mem_cons.mpr (Or.inl rfl))
      have hdtc : detB a b t.2.1 t.2.2.1 = true :=
        hcol t (List.mem_cons.mpr (Or.inl rfl))
      have hdtr : detB c d t.2.2.2.1 t.2.2.2.2 = true :=
        hrow t (List.mem_cons.mpr (Or.inl rfl))
      have hts : ∀ u ∈ ts, tupleStructOK u = true := by
        intro u hu; exact hall u (List.mem_cons_of_mem t hu)
      have hcols : ∀ u ∈ ts, detB a b u.2.1 u.2.2.1 = true := by
        intro u hu; exact hcol u (List.mem_cons_of_mem t hu)
      have hrows : ∀ u ∈ ts, detB c d u.2.2.2.1 u.2.2.2.2 = true := by
        intro u hu; exact hrow u (List.mem_cons_of_mem t hu)
      rcases ih hts hcols hrows with ⟨L, hLW, hLval⟩
      refine ⟨maskKS t.1 (tupleStructOK_sound ht).2.2.2.2.2.2.2.2.2.2.2.1 + L, ?_, ?_⟩
      · apply (Submodule.span F2 (BothGood a b c d)).add_mem ?_ hLW
        apply Submodule.subset_span
        exact tupleMatrix_mem_bothGood ha hb ha0 hb0 hab hc hd hc0 hd0 hcd ht hdtc hdtr
      · simp only [Submodule.coe_add, hLval, List.map_cons, List.sum_cons]
        rfl

lemma targetKS_mem_span_bothGood {a b c d : Nat}
    (ha : a < 32) (hb : b < 32) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    (hc : c < 32) (hd : d < 32) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hcd : c ≠ d)
    {ds : List (List CertTuple)}
    (hdecomp : decompsStructOK 0 ds = true)
    (hcol : decsColOK a b ds = true)
    (hrow : decsRowOK c d ds = true) (k : Fin 20) :
    targetKS k ∈ Submodule.span F2 (BothGood a b c d) := by
  rcases decompsStructOK_sound 0 ds hdecomp (j := k.val)
      (Nat.zero_le _) k.isLt with ⟨e, hde, hxor, htup⟩
  have hdtc : ∀ t ∈ e, detB a b t.2.1 t.2.2.1 = true :=
    decsColOK_sound hcol e hde
  have hdtr : ∀ t ∈ e, detB c d t.2.2.2.1 t.2.2.2.2 = true :=
    decsRowOK_sound hrow e hde
  rcases sumMask_mem_span_bothGood ha hb ha0 hb0 hab hc hd hc0 hd0 hcd e htup hdtc hdtr with
    ⟨L, hLW, hLval⟩
  have hmat : (targetKS k).1 = (e.map (fun t : CertTuple => f2MatOfMask t.1)).sum := by
    rw [targetKS_val k, ← hxor, f2MatOfMask_xorTuples]
  have hEq : targetKS k = L := by
    apply Subtype.ext
    rw [hmat, hLval]
  rw [hEq]
  exact hLW

lemma span_bothGood_of_decomp {a b c d : Nat}
    (ha : a < 32) (hb : b < 32) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    (hc : c < 32) (hd : d < 32) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hcd : c ≠ d)
    {ds : List (List CertTuple)}
    (hdecomp : decompsStructOK 0 ds = true)
    (hcol : decsColOK a b ds = true)
    (hrow : decsRowOK c d ds = true) :
    Submodule.span F2 (BothGood a b c d) = ⊤ := by
  apply span_eq_top_of_targetKS_mem
  intro k
  exact targetKS_mem_span_bothGood ha hb ha0 hb0 hab hc hd hc0 hd0 hcd
    hdecomp hcol hrow k

/-- Rank-two elements with nonzero first row and first column. -/
def FirstRowColGood : Set (KSpace F2) :=
  {C | C.1.rank = 2 ∧ (∃ j : Fin 5, C.1 0 j = 1) ∧ (∃ i : Fin 5, C.1 i 0 = 1)}

lemma or5_true_elim {a0 a1 a2 a3 a4 : Bool}
    (h : ((((a0 || a1) || a2) || a3) || a4) = true) :
    a0 = true ∨ a1 = true ∨ a2 = true ∨ a3 = true ∨ a4 = true := by
  rw [Bool.or_eq_true] at h
  rcases h with h | h4
  · rw [Bool.or_eq_true] at h
    rcases h with h | h3
    · rw [Bool.or_eq_true] at h
      rcases h with h | h2
      · rw [Bool.or_eq_true] at h
        rcases h with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))

lemma specialTupleOK_facts {t : CertTuple} (h : specialTupleOK t = true) :
    tupleStructOK t = true ∧
    (∃ j : Fin 5, f2MatOfMask t.1 0 j = 1) ∧
    (∃ i : Fin 5, f2MatOfMask t.1 i 0 = 1) := by
  unfold specialTupleOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨ht, hrow⟩, hcol⟩
  refine ⟨ht, ?_, ?_⟩
  · rcases or5_true_elim hrow with h0 | h1 | h2 | h3 | h4
    · refine ⟨0, ?_⟩
      change bitF2 (t.1.testBit 0) = 1
      rw [h0]; rfl
    · refine ⟨1, ?_⟩
      change bitF2 (t.1.testBit 1) = 1
      rw [h1]; rfl
    · refine ⟨2, ?_⟩
      change bitF2 (t.1.testBit 2) = 1
      rw [h2]; rfl
    · refine ⟨3, ?_⟩
      change bitF2 (t.1.testBit 3) = 1
      rw [h3]; rfl
    · refine ⟨4, ?_⟩
      change bitF2 (t.1.testBit 4) = 1
      rw [h4]; rfl
  · rcases or5_true_elim hcol with h0 | h1 | h2 | h3 | h4
    · refine ⟨0, ?_⟩
      change bitF2 (t.1.testBit 0) = 1
      rw [h0]; rfl
    · refine ⟨1, ?_⟩
      change bitF2 (t.1.testBit 5) = 1
      rw [h1]; rfl
    · refine ⟨2, ?_⟩
      change bitF2 (t.1.testBit 10) = 1
      rw [h2]; rfl
    · refine ⟨3, ?_⟩
      change bitF2 (t.1.testBit 15) = 1
      rw [h3]; rfl
    · refine ⟨4, ?_⟩
      change bitF2 (t.1.testBit 20) = 1
      rw [h4]; rfl

lemma tupleMatrix_mem_firstRowColGood {t : CertTuple}
    (h : specialTupleOK t = true) :
    maskKS t.1 (tupleStructOK_sound (specialTupleOK_facts h).1).2.2.2.2.2.2.2.2.2.2.2.1 ∈ FirstRowColGood := by
  let hts := tupleStructOK_sound (specialTupleOK_facts h).1
  let C : KSpace F2 := maskKS t.1 hts.2.2.2.2.2.2.2.2.2.2.2.1
  rcases specialTupleOK_facts h with ⟨ht, hrow, hcol⟩
  rcases hts with
    ⟨hx, hu1, hu2, hv1, hv2, hu10, hu20, hu12, hv10, hv20, hv12, hks, hentry⟩
  have hmat : f2MatOfMask t.1 = uvMatF2 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 :=
    matrixEntryOK_sound hentry
  constructor
  · change (f2MatOfMask t.1).rank = 2
    rw [hmat]
    exact uvMatF2_rank_eq_two hu1 hu2 hu10 hu20 hu12 hv1 hv2 hv10 hv20 hv12
  constructor
  · rcases hrow with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    change f2MatOfMask t.1 0 j = 1
    exact hj
  · rcases hcol with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    change f2MatOfMask t.1 i 0 = 1
    exact hi

lemma sumMask_mem_span_firstRowColGood (e : List CertTuple)
    (hall : ∀ t ∈ e, specialTupleOK t = true) :
    ∃ L : KSpace F2,
      L ∈ Submodule.span F2 FirstRowColGood ∧
      L.1 = (e.map (fun t : CertTuple => f2MatOfMask t.1)).sum := by
  induction e with
  | nil =>
      refine ⟨0, (Submodule.span F2 FirstRowColGood).zero_mem, ?_⟩
      simp only [List.map_nil, List.sum_nil]
      rfl
  | cons t ts ih =>
      have ht : specialTupleOK t = true := hall t (List.mem_cons.mpr (Or.inl rfl))
      have htspec : ∀ u ∈ ts, specialTupleOK u = true := by
        intro u hu; exact hall u (List.mem_cons_of_mem t hu)
      rcases ih htspec with ⟨L, hLW, hLval⟩
      refine ⟨maskKS t.1 (tupleStructOK_sound (specialTupleOK_facts ht).1).2.2.2.2.2.2.2.2.2.2.2.1 + L, ?_, ?_⟩
      · apply (Submodule.span F2 FirstRowColGood).add_mem ?_ hLW
        apply Submodule.subset_span
        exact tupleMatrix_mem_firstRowColGood ht
      · simp only [Submodule.coe_add, hLval, List.map_cons, List.sum_cons]
        rfl

lemma targetKS_mem_span_firstRowColGood
    (hdecomp : decompsStructOK 0 degSpecialCerts = true)
    (hspecial : degSpecialCerts.all (fun ds => ds.all specialTupleOK) = true)
    (k : Fin 20) :
    targetKS k ∈ Submodule.span F2 FirstRowColGood := by
  rcases decompsStructOK_sound 0 degSpecialCerts hdecomp (j := k.val)
      (Nat.zero_le _) k.isLt with ⟨e, hde, hxor, htup⟩
  have hsp : ∀ t ∈ e, specialTupleOK t = true := by
    rw [List.all_eq_true] at hspecial
    have hdeall := hspecial e hde
    rw [List.all_eq_true] at hdeall
    exact hdeall
  have htup' : ∀ t ∈ e, tupleStructOK t = true := by
    intro t ht
    have hs := hsp t ht
    unfold specialTupleOK at hs
    rw [Bool.and_eq_true, Bool.and_eq_true] at hs
    exact hs.1.1
  rcases sumMask_mem_span_firstRowColGood e hsp with ⟨L, hLW, hLval⟩
  have hmat : (targetKS k).1 = (e.map (fun t : CertTuple => f2MatOfMask t.1)).sum := by
    rw [targetKS_val k, ← hxor, f2MatOfMask_xorTuples]
  have hEq : targetKS k = L := by
    apply Subtype.ext
    rw [hmat, hLval]
  rw [hEq]
  exact hLW

lemma span_firstRowColGood :
    Submodule.span F2 FirstRowColGood = ⊤ := by
  have h := degSpecialOK_true
  unfold degSpecialOK at h
  rw [Bool.and_eq_true] at h
  rcases h with ⟨hdecomp, hspecial⟩
  apply span_eq_top_of_targetKS_mem
  intro k
  exact targetKS_mem_span_firstRowColGood hdecomp hspecial k

end ZpdAffineRank.MonomialDeg
