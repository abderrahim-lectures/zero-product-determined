import Research.Zpd.AffineRankN11FinDefs
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace N11Fin

/-! ## Basic boolean equality and list membership -/

def matEqB (a b : Mat) : Bool :=
  Nat.beq a.r0 b.r0 && Nat.beq a.r1 b.r1 && Nat.beq a.r2 b.r2 &&
    Nat.beq a.r3 b.r3 && Nat.beq a.r4 b.r4 && Nat.beq a.r5 b.r5

theorem matEqB_sound {a b : Mat} (h : matEqB a b = true) : a = b := by
  simp only [matEqB, Bool.and_eq_true_iff] at h
  rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  exact Mat.ext (Nat.eq_of_beq_eq_true h0) (Nat.eq_of_beq_eq_true h1)
    (Nat.eq_of_beq_eq_true h2) (Nat.eq_of_beq_eq_true h3)
    (Nat.eq_of_beq_eq_true h4) (Nat.eq_of_beq_eq_true h5)

theorem matEqB_refl (a : Mat) : matEqB a a = true := by
  simp only [matEqB, Nat.beq_refl, Bool.and_true]

def memListB (M : Mat) (l : List Mat) : Bool :=
  l.any (fun x => matEqB x M)

theorem memListB_sound {M : Mat} {l : List Mat} (h : memListB M l = true) : M ∈ l := by
  simp only [memListB, List.any_eq_true] at h
  rcases h with ⟨x, hx, hxm⟩
  have hxm' : x = M := matEqB_sound hxm
  rw [← hxm']
  exact hx

def allZipB {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && allZipB f as bs
  | _, _ => false

theorem allZipB_getElem {α β : Type} {f : α → β → Bool} {l1 : List α} {l2 : List β}
    (h : allZipB f l1 l2 = true) :
    ∀ (i : Nat) (hi : i < l1.length) (hi2 : i < l2.length),
      f (l1[i]'hi) (l2[i]'hi2) = true := by
  induction l1 generalizing l2 with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | cons a as ih =>
      cases l2 with
      | nil =>
          simp only [allZipB] at h
          exact absurd h (Bool.false_ne_true)
      | cons b bs =>
          simp only [allZipB, Bool.and_eq_true_iff] at h
          rcases h with ⟨hab, hrest⟩
          intro i hi hi2
          cases i with
          | zero => exact hab
          | succ k =>
              simp only [List.length_cons] at hi hi2
              exact ih hrest k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi2)

def nodupMatB : List Mat → Bool
  | [] => true
  | a :: l => (!(memListB a l)) && nodupMatB l

theorem nodupMatB_sound {l : List Mat} (h : nodupMatB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
      simp only [nodupMatB, Bool.and_eq_true_iff] at h
      rcases h with ⟨hnot, hrest⟩
      have hnotmem : a ∉ l := by
        intro hm
        have htrue : memListB a l = true := by
          simp only [memListB, List.any_eq_true]
          exact ⟨a, hm, matEqB_refl a⟩
        rw [htrue] at hnot
        exact absurd hnot (Bool.false_ne_true)
      exact List.nodup_cons.mpr ⟨hnotmem, ih hrest⟩

def rowsOf (M : Mat) : List Nat := [M.r0, M.r1, M.r2, M.r3, M.r4, M.r5]

/-! ## Membership in KNf as a span of the 31 free-coordinate matrices -/

def knfPred (M : Mat) : Prop := M ∈ knfbasis

def IsKNf (M : Mat) : Prop := Span knfPred M

def form1 (M : Mat) : Bool :=
  xor (M.r0.testBit 0) (xor (M.r1.testBit 1) (xor (M.r2.testBit 2)
    (xor (M.r3.testBit 3) (xor (M.r4.testBit 4) (M.r5.testBit 5)))))

def form2 (M : Mat) : Bool := M.r0.testBit 2
def form3 (M : Mat) : Bool := M.r1.testBit 5
def form4 (M : Mat) : Bool := xor (M.r1.testBit 4) (M.r3.testBit 5)
def form5 (M : Mat) : Bool :=
  xor (M.r1.testBit 3) (xor (M.r3.testBit 4) (M.r4.testBit 5))

def inKNf (M : Mat) : Bool :=
  (!(form1 M)) && (!(form2 M)) && (!(form3 M)) && (!(form4 M)) && (!(form5 M))

theorem form1_mxor (a b : Mat) : form1 (mxor a b) = xor (form1 a) (form1 b) := by
  simp only [form1, mxor, Nat.testBit_xor]
  simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

theorem form2_mxor (a b : Mat) : form2 (mxor a b) = xor (form2 a) (form2 b) := by
  simp only [form2, mxor, Nat.testBit_xor]

theorem form3_mxor (a b : Mat) : form3 (mxor a b) = xor (form3 a) (form3 b) := by
  simp only [form3, mxor, Nat.testBit_xor]

theorem form4_mxor (a b : Mat) : form4 (mxor a b) = xor (form4 a) (form4 b) := by
  simp only [form4, mxor, Nat.testBit_xor]
  simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

theorem form5_mxor (a b : Mat) : form5 (mxor a b) = xor (form5 a) (form5 b) := by
  simp only [form5, mxor, Nat.testBit_xor]
  simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

theorem not_true_eq_false {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => simp only [Bool.not_true, Bool.false_eq_true] at h

theorem not_false_eq_true {b : Bool} (h : b = false) : (!b) = true := by
  rw [h]; rfl

theorem inKNf_zero : inKNf mzero = true := by
  simp only [inKNf, form1, form2, form3, form4, form5, mzero, Nat.zero_testBit,
    Bool.false_xor, Bool.not_false, Bool.and_true]

theorem knfbasis_inKNf : ∀ y ∈ knfbasis, inKNf y = true := by
  have h : knfbasis.all inKNf = true := by rfl
  intro y hy
  exact (List.all_eq_true.mp h) y hy

theorem inKNf_mxor {a b : Mat} (ha : inKNf a = true) (hb : inKNf b = true) :
    inKNf (mxor a b) = true := by
  simp only [inKNf, Bool.and_eq_true_iff] at ha hb ⊢
  rcases ha with ⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩, ha5⟩
  rcases hb with ⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩, hb5⟩
  have h1 := not_true_eq_false ha1
  have h2 := not_true_eq_false ha2
  have h3 := not_true_eq_false ha3
  have h4 := not_true_eq_false ha4
  have h5 := not_true_eq_false ha5
  have g1 := not_true_eq_false hb1
  have g2 := not_true_eq_false hb2
  have g3 := not_true_eq_false hb3
  have g4 := not_true_eq_false hb4
  have g5 := not_true_eq_false hb5
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [form1_mxor, h1, g1]; rfl
  · rw [form2_mxor, h2, g2]; rfl
  · rw [form3_mxor, h3, g3]; rfl
  · rw [form4_mxor, h4, g4]; rfl
  · rw [form5_mxor, h5, g5]; rfl

theorem inKNf_of_isKNf {M : Mat} (h : IsKNf M) : inKNf M = true := by
  induction h with
  | zero => exact inKNf_zero
  | single hy => exact knfbasis_inKNf _ hy
  | add _ _ ih1 ih2 => exact inKNf_mxor ih1 ih2

def rowsSmall (M : Mat) : Prop :=
  M.r0 < 64 ∧ M.r1 < 64 ∧ M.r2 < 64 ∧ M.r3 < 64 ∧ M.r4 < 64 ∧ M.r5 < 64

def rowsSmallB (M : Mat) : Bool :=
  Nat.blt M.r0 64 && Nat.blt M.r1 64 && Nat.blt M.r2 64 &&
    Nat.blt M.r3 64 && Nat.blt M.r4 64 && Nat.blt M.r5 64

theorem rowsSmallB_sound {M : Mat} (h : rowsSmallB M = true) : rowsSmall M := by
  simp only [rowsSmallB, Bool.and_eq_true_iff, Nat.blt_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨h0, h1, h2, h3, h4, h5⟩

theorem rowsSmall_zero : rowsSmall mzero := by
  simp only [rowsSmall, mzero]
  exact ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_lt_succ _,
    Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩

theorem rowsSmall_mxor {a b : Mat} (ha : rowsSmall a) (hb : rowsSmall b) :
    rowsSmall (mxor a b) := by
  rcases ha with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases hb with ⟨b0, b1, b2, b3, b4, b5⟩
  simp only [rowsSmall, mxor]
  exact ⟨Nat.xor_lt_two_pow (n:=6) a0 b0, Nat.xor_lt_two_pow (n:=6) a1 b1,
    Nat.xor_lt_two_pow (n:=6) a2 b2, Nat.xor_lt_two_pow (n:=6) a3 b3,
    Nat.xor_lt_two_pow (n:=6) a4 b4, Nat.xor_lt_two_pow (n:=6) a5 b5⟩

theorem knfbasis_rowsSmall : ∀ y ∈ knfbasis, rowsSmall y := by
  have h : knfbasis.all rowsSmallB = true := by rfl
  intro y hy
  exact rowsSmallB_sound ((List.all_eq_true.mp h) y hy)

theorem rowsSmall_of_isKNf {M : Mat} (h : IsKNf M) : rowsSmall M := by
  induction h with
  | zero => exact rowsSmall_zero
  | single hy => exact knfbasis_rowsSmall _ hy
  | add _ _ ih1 ih2 => exact rowsSmall_mxor ih1 ih2

/-! ## Row-rank predicates and matrix-vector products -/

def rankOneRowsBool (M : Mat) : Bool :=
  (rowsOf M).any (fun r => (!(Nat.beq r 0)) &&
    (rowsOf M).all (fun s => Nat.beq s 0 || Nat.beq s r))

def rankTwoRowsBool (M : Mat) : Bool :=
  (rowsOf M).any (fun r1 => (!(Nat.beq r1 0)) &&
    (rowsOf M).any (fun r2 => (!(Nat.beq r2 0)) && (!(Nat.beq r1 r2)) &&
      (rowsOf M).all (fun s => Nat.beq s 0 || Nat.beq s r1 ||
        Nat.beq s r2 || Nat.beq s (r1 ^^^ r2))))

def vecMulNZ (nu : Nat) (M : Mat) : Bool :=
  let r := (if nu.testBit 0 then M.r0 else 0) ^^^
    ((if nu.testBit 1 then M.r1 else 0) ^^^
    ((if nu.testBit 2 then M.r2 else 0) ^^^
    ((if nu.testBit 3 then M.r3 else 0) ^^^
    ((if nu.testBit 4 then M.r4 else 0) ^^^
      (if nu.testBit 5 then M.r5 else 0)))))
  !(Nat.beq r 0)

def rowDot (r mu : Nat) : Bool := par (r &&& mu) 6

def mulVecNZ (M : Mat) (mu : Nat) : Bool :=
  rowDot M.r0 mu || rowDot M.r1 mu || rowDot M.r2 mu ||
    rowDot M.r3 mu || rowDot M.r4 mu || rowDot M.r5 mu

def rankOneKNf (M : Mat) : Prop := IsKNf M ∧ rankOneRowsBool M = true

def uvMatList : List Bool → Nat → Mat
  | [b0, b1, b2, b3, b4, b5], v => ⟨if b0 then v else 0, if b1 then v else 0,
      if b2 then v else 0, if b3 then v else 0, if b4 then v else 0,
      if b5 then v else 0⟩
  | _, _ => mzero

def hasTrue : List Bool → Bool
  | [] => false
  | b :: l => b || hasTrue l

def boolLists : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (boolLists n).flatMap (fun tail => [false :: tail, true :: tail])

theorem boolLists_spec : ∀ l : List Bool, l ∈ boolLists l.length := by
  intro l
  induction l with
  | nil => simp only [List.length_nil, boolLists, List.mem_singleton]
  | cons b t ih =>
      simp only [List.length_cons, boolLists]
      rw [List.mem_flatMap]
      refine ⟨t, ih, ?_⟩
      cases b with
      | false => exact List.mem_cons_self ..
      | true => exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

def allUV : List (List Bool × Nat) :=
  (boolLists 6).flatMap (fun us => (List.range 64).map (fun v => (us, v)))


def l0basis : List Mat :=
  l0basisData.map (fun p => p.1)


def validUV (us : List Bool) (v : Nat) : Bool :=
  (!(Nat.beq v 0)) && hasTrue us && inKNf (uvMatList us v)


def fieldEqOfRow (a r : Nat) (hrow : Nat.beq a 0 || Nat.beq a r = true) (hr : r ≠ 0) :
    (if Nat.beq a r then r else 0) = a := by
  rw [Bool.or_eq_true_iff] at hrow
  rcases hrow with h0 | h1
  · have ha : a = 0 := Nat.eq_of_beq_eq_true h0
    subst ha
    have hb : Nat.beq 0 r = false := nat_beq_false_of_ne (fun hh => hr hh.symm)
    rw [hb]
    rfl
  · have ha : a = r := Nat.eq_of_beq_eq_true h1
    rw [ha, Nat.beq_refl]
    rfl

theorem allUV_mem (us : List Bool) (v : Nat) (h : us.length = 6) (hv : v < 64) :
    (us, v) ∈ allUV := by
  simp only [allUV, List.mem_flatMap, List.mem_map]
  refine ⟨us, ?_, v, List.mem_range.mpr hv, rfl⟩
  have hb := boolLists_spec us
  rw [h] at hb
  exact hb

def usOf (M : Mat) (r : Nat) : List Bool :=
  [Nat.beq M.r0 r, Nat.beq M.r1 r, Nat.beq M.r2 r,
    Nat.beq M.r3 r, Nat.beq M.r4 r, Nat.beq M.r5 r]

theorem usOf_length (M : Mat) (r : Nat) : (usOf M r).length = 6 := rfl

theorem row_lt_of_mem_rowsOf {M : Mat} {r : Nat} (h : r ∈ rowsOf M) (hs : rowsSmall M) :
    r < 64 := by
  simp only [rowsOf, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2.1
  · exact hs.2.2.2.1
  · exact hs.2.2.2.2.1
  · exact hs.2.2.2.2.2

theorem hasTrue_usOf_of_mem {M : Mat} {r : Nat} (h : r ∈ rowsOf M) :
    hasTrue (usOf M r) = true := by
  simp only [rowsOf, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [hasTrue, usOf, Nat.beq_refl, Bool.true_or, Bool.or_true]
  · simp only [hasTrue, usOf, Nat.beq_refl, Bool.true_or, Bool.or_true]
  · simp only [hasTrue, usOf, Nat.beq_refl, Bool.true_or, Bool.or_true]
  · simp only [hasTrue, usOf, Nat.beq_refl, Bool.true_or, Bool.or_true]
  · simp only [hasTrue, usOf, Nat.beq_refl, Bool.true_or, Bool.or_true]
  · simp only [hasTrue, usOf, Nat.beq_refl, Bool.true_or, Bool.or_true]

theorem rankOneRows_to_uv {M : Mat} (hK : IsKNf M) (hR : rankOneRowsBool M = true) :
    ∃ us v, M = uvMatList us v ∧ us.length = 6 ∧ v < 64 ∧ validUV us v = true := by
  have hIn : inKNf M = true := inKNf_of_isKNf hK
  have hsmall := rowsSmall_of_isKNf hK
  simp only [rankOneRowsBool, List.any_eq_true] at hR
  rcases hR with ⟨r, hrMem, hrCond⟩
  simp only [Bool.and_eq_true_iff] at hrCond
  rcases hrCond with ⟨hrNZ, hrAll⟩
  have hrne : r ≠ 0 := by
    intro hz
    have hb : Nat.beq r 0 = true := by rw [hz]; exact Nat.beq_refl 0
    have hf := not_true_eq_false hrNZ
    rw [hb] at hf
    exact Bool.noConfusion hf
  have hrAll' : ∀ s ∈ rowsOf M, (Nat.beq s 0 || Nat.beq s r) = true :=
    List.all_eq_true.mp hrAll
  have hr64 : r < 64 := row_lt_of_mem_rowsOf hrMem hsmall
  let us : List Bool := usOf M r
  have huslen : us.length = 6 := rfl
  have huv : uvMatList us r = M := by
    apply Mat.ext
    · exact fieldEqOfRow M.r0 r (hrAll' M.r0 (List.mem_cons_self ..)) hrne
    · exact fieldEqOfRow M.r1 r (hrAll' M.r1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hrne
    · exact fieldEqOfRow M.r2 r (hrAll' M.r2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) hrne
    · exact fieldEqOfRow M.r3 r (hrAll' M.r3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) hrne
    · exact fieldEqOfRow M.r4 r (hrAll' M.r4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))) hrne
    · exact fieldEqOfRow M.r5 r (hrAll' M.r5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))) hrne
  have htrue : hasTrue us = true := hasTrue_usOf_of_mem hrMem
  have hvalid : validUV us r = true := by
    simp only [validUV, huv, htrue, hIn, Bool.and_true]
    have hbeq : Nat.beq r 0 = false := nat_beq_false_of_ne hrne
    rw [hbeq]
    rfl
  exact ⟨us, r, huv.symm, huslen, hr64, hvalid⟩


def l0Check : Bool :=
  l0basisData.all (fun p => matEqB (xorSel p.2 knfbasis) p.1 && rankOneRowsBool p.1) &&
    Nat.beq l0basisData.length 28

theorem l0Check_true : l0Check = true := by rfl

theorem l0basis_rankOne {M : Mat} (hM : M ∈ l0basis) : rankOneKNf M := by
  simp only [l0basis, List.mem_map] at hM
  rcases hM with ⟨p, hp, rfl⟩
  have hall := l0Check_true
  simp only [l0Check, Bool.and_eq_true_iff] at hall
  rcases hall with ⟨hAll, hLen⟩
  have hcheck := (List.all_eq_true.mp hAll) p hp
  simp only [Bool.and_eq_true_iff] at hcheck
  rcases hcheck with ⟨hknf, hrank⟩
  have heq : xorSel p.2 knfbasis = p.1 := matEqB_sound hknf
  exact ⟨span_mem_of_eq_xorSel heq, hrank⟩

theorem l0basis_length : l0basis.length = 28 := by
  simp only [l0basis, List.length_map]
  rfl
/-! ## Completeness of `l0basis` for the rank-one part of `K_nf`, and count -/

def validUVList : List (List Bool × Nat) := allUV.filter (fun p => validUV p.1 p.2)

theorem validUVList_length : validUVList.length = 385 := by rfl

/-- Coefficient masks over `l0basis`, aligned with `allUV`; zero where invalid. -/
def l0coeffAll : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 4, 0, 5, 0, 0, 0, 0, 0, 6, 0, 7, 0, 0, 0, 0, 0, 8, 0, 9, 0, 0, 0, 0, 0, 10, 0, 11, 0, 0, 0, 0, 0, 12, 0, 13, 0, 0, 0, 0, 0, 14, 0, 15, 0, 0, 0, 0, 0, 0, 16, 0, 0, 32, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 256, 384, 0, 0, 0, 0, 512, 640, 768, 896, 0, 0, 0, 0, 1024, 1152, 1280, 1408, 0, 0, 0, 0, 1536, 1664, 1792, 1920, 0, 0, 0, 0, 2048, 2176, 2304, 2432, 0, 0, 0, 0, 2560, 2688, 2816, 2944, 0, 0, 0, 0, 3072, 3200, 3328, 3456, 0, 0, 0, 0, 3584, 3712, 3840, 3968, 0, 0, 0, 0, 0, 0, 257, 0, 0, 0, 0, 0, 514, 0, 771, 0, 0, 0, 0, 0, 1028, 0, 1285, 0, 0, 0, 0, 0, 1542, 0, 1799, 0, 0, 0, 0, 0, 2056, 0, 2313, 0, 0, 0, 0, 0, 2570, 0, 2827, 0, 0, 0, 0, 0, 3084, 0, 3341, 0, 0, 0, 0, 0, 3598, 0, 3855, 0, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 4096, 4240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8192, 16384, 24576, 32768, 40960, 49152, 57344, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16385, 0, 0, 0, 0, 0, 0, 65536, 0, 81921, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8208, 0, 0, 32800, 41008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24640, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8320, 16640, 24960, 0, 0, 0, 0, 0, 0, 0, 0, 111475, 103411, 127603, 119539, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16641, 0, 0, 0, 0, 0, 0, 66176, 0, 82817, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8336, 0, 0, 0, 0, 53248, 61584, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 131072, 262144, 393216, 524288, 655360, 786432, 917504, 1048576, 1179648, 1310720, 1441792, 1572864, 1703936, 1835008, 1966080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 262145, 0, 0, 0, 0, 0, 1048578, 0, 1310723, 0, 0, 0, 0, 0, 0, 2097152, 0, 2359297, 0, 0, 0, 0, 0, 3145730, 0, 3407875, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 131088, 0, 0, 524320, 655408, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 393280, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 131200, 262400, 393600, 0, 0, 0, 0, 1049088, 1180288, 1311488, 1442688, 0, 0, 0, 0, 0, 0, 0, 0, 2758005, 2627061, 3019893, 2888949, 0, 0, 0, 0, 3807093, 3676149, 4068981, 3938037, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 262401, 0, 0, 0, 0, 0, 1049090, 0, 1311491, 0, 0, 0, 0, 0, 0, 2098304, 0, 2360705, 0, 0, 0, 0, 0, 3147394, 0, 3409795, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 131216, 0, 0, 0, 0, 790528, 921744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 393664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 139264, 278528, 417792, 557056, 696320, 835584, 974848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 278529, 0, 0, 0, 0, 0, 0, 1245184, 0, 1523713, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 139280, 0, 0, 557088, 696368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 417856, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 139392, 278784, 418176, 0, 0, 0, 0, 0, 0, 0, 0, 1684339, 1807347, 1962611, 2085619, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 278785, 0, 0, 0, 0, 0, 0, 1245824, 0, 1524609, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 139408, 0, 0, 0, 0, 839680, 979088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 418240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 8388608, 12582912, 16777216, 20971520, 25165824, 29360128, 33554432, 37748736, 41943040, 46137344, 50331648, 54525952, 58720256, 62914560, 67108864, 71303168, 75497472, 79691776, 83886080, 88080384, 92274688, 96468992, 100663296, 104857600, 109051904, 113246208, 117440512, 121634816, 125829120, 130023424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8388609, 0, 0, 0, 0, 0, 33554434, 0, 41943043, 0, 0, 0, 0, 0, 67108868, 0, 75497477, 0, 0, 0, 0, 0, 100663302, 0, 109051911, 0, 0, 0, 0, 0, 0, 134217728, 0, 142606337, 0, 0, 0, 0, 0, 167772162, 0, 176160771, 0, 0, 0, 0, 0, 201326596, 0, 209715205, 0, 0, 0, 0, 0, 234881030, 0, 243269639, 0, 0, 0, 0, 0, 4194320, 0, 0, 16777248, 20971568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12582976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194432, 8388864, 12583296, 0, 0, 0, 0, 33554944, 37749376, 41943808, 46138240, 0, 0, 0, 0, 67109888, 71304320, 75498752, 79693184, 0, 0, 0, 0, 100664832, 104859264, 109053696, 113248128, 0, 0, 0, 0, 0, 0, 0, 0, 155195769, 151001593, 163584121, 159389945, 0, 0, 0, 0, 188750713, 184556537, 197139065, 192944889, 0, 0, 0, 0, 222305657, 218111481, 230694009, 226499833, 0, 0, 0, 0, 255860601, 251666425, 264248953, 260054777, 0, 0, 8388865, 0, 0, 0, 0, 0, 33554946, 0, 41943811, 0, 0, 0, 0, 0, 67109892, 0, 75498757, 0, 0, 0, 0, 0, 100664838, 0, 109053703, 0, 0, 0, 0, 0, 0, 134219904, 0, 142608769, 0, 0, 0, 0, 0, 167774850, 0, 176163715, 0, 0, 0, 0, 0, 201329796, 0, 209718661, 0, 0, 0, 0, 0, 234884742, 0, 243273607, 0, 0, 0, 0, 0, 4194448, 0, 0, 0, 0, 25169920, 29364368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12583360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4202496, 8404992, 12607488, 16809984, 21012480, 25214976, 29417472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8404993, 0, 0, 0, 0, 0, 0, 37814272, 0, 46219265, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4202512, 0, 0, 16810016, 21012528, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12607552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4202624, 8405248, 12607872, 0, 0, 0, 0, 0, 0, 0, 0, 50443123, 54629363, 58847859, 63034099, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8405249, 0, 0, 0, 0, 0, 0, 37814912, 0, 46220161, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4202640, 0, 0, 0, 0, 25219072, 29421712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12607936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4325376, 8650752, 12976128, 17301504, 21626880, 25952256, 30277632, 34603008, 38928384, 43253760, 47579136, 51904512, 56229888, 60555264, 64880640, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8650753, 0, 0, 0, 0, 0, 34603010, 0, 43253763, 0, 0, 0, 0, 0, 0, 73400320, 0, 82051073, 0, 0, 0, 0, 0, 108003330, 0, 116654083, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4325392, 0, 0, 17301536, 21626928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12976192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4325504, 8651008, 12976512, 0, 0, 0, 0, 34603520, 38929024, 43254528, 47580032, 0, 0, 0, 0, 0, 0, 0, 0, 86644085, 90707445, 95294581, 99357941, 0, 0, 0, 0, 121247605, 125310965, 129898101, 133961461, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8651009, 0, 0, 0, 0, 0, 34603522, 0, 43254531, 0, 0, 0, 0, 0, 0, 73401472, 0, 82052481, 0, 0, 0, 0, 0, 108004994, 0, 116656003, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4325520, 0, 0, 0, 0, 25956352, 30281872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12976576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4333568, 8667136, 13000704, 17334272, 21667840, 26001408, 30334976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8667137, 0, 0, 0, 0, 0, 0, 38993920, 0, 47661057, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4333584, 0, 0, 17334304, 21667888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13000768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4333696, 8667392, 13001088, 0, 0, 0, 0, 0, 0, 0, 0, 52015987, 56333299, 60682867, 65000179, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8667393, 0, 0, 0, 0, 0, 0, 38994560, 0, 47661953, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4333712, 0, 0, 0, 0, 26005504, 30339216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13001152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem l0coeffAll_length : l0coeffAll.length = allUV.length := by rfl

theorem l0spanCheck :
    allZipB (fun (p : List Bool × Nat) m =>
      (!(validUV p.1 p.2)) || matEqB (xorSel m l0basis) (uvMatList p.1 p.2))
      allUV l0coeffAll = true := by rfl

theorem rankOne_span_l0basis {M : Mat} (h : rankOneKNf M) :
    Span (fun y => y ∈ l0basis) M := by
  obtain ⟨us, v, rfl, huslen, hv, hvalid⟩ := rankOneRows_to_uv h.1 h.2
  have hmem : (us, v) ∈ allUV := allUV_mem us v huslen hv
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
  have hk2 : k < l0coeffAll.length := by
    rw [l0coeffAll_length]; exact hk
  have hz := allZipB_getElem l0spanCheck k hk hk2
  have hvalid' : validUV us v = true := hvalid
  have hz' : ((!(validUV us v)) || matEqB (xorSel (l0coeffAll[k]'hk2) l0basis)
      (uvMatList us v)) = true := by
    have hthis := hz
    rw [hkeq] at hthis
    exact hthis
  rw [hvalid'] at hz'
  simp only [Bool.not_true, Bool.false_or] at hz'
  have heq : xorSel (l0coeffAll[k]'hk2) l0basis = uvMatList us v := matEqB_sound hz'
  exact span_mem_of_eq_xorSel heq

theorem span_rankOne_eq_span_l0basis (x : Mat) :
    Span (fun M => rankOneKNf M) x ↔ Span (fun y => y ∈ l0basis) x := by
  constructor
  · intro hx
    exact span_flatten (fun M hM => rankOne_span_l0basis hM) hx
  · intro hx
    apply span_mono _ hx
    intro y hy
    exact l0basis_rankOne hy

theorem exceptionPairs_length : exceptionPairs.length = 19 := by rfl

theorem exceptionPairs_nonzero :
    exceptionPairs.all (fun p => !(Nat.beq p.1 0) && !(Nat.beq p.2 0)) = true := by rfl

end N11Fin
