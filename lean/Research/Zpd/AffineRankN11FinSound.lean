import Research.Zpd.AffineRankN11FinAnn
import Research.Zpd.AffineRankN11FinGoodOne
import Research.Zpd.AffineRankN11FinGoodTwo
import Research.Zpd.AffineRankN11FinCoverA
import Research.Zpd.AffineRankN11FinCoverB
import Research.Zpd.AffineRankN11FinExtraCheck
import Research.Zpd.AffineRankN11FinExcCheck

/-!
# Soundness of the fast certificate family for the N11 exception dichotomy

This pure-Init module proves the soundness of the dense-mask certificates in
`AffineRankN11FinData`: additivity of `xorSel` in the mask, soundness of the
rank-one and rank-two row witnesses, soundness of `checkFastCover` and
`checkFastExcW`, and the resulting dichotomy for all nonzero row masks below
64.  None of the finite checks is hidden: every Boolean certificate is
discharged by kernel reduction in the imported `...True` theorems.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace N11Fin

/-! ## Boolean conjunction helpers -/

/-- Left conjunct of a true conjunction. -/
theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true :=
  (Bool.and_eq_true_iff.mp h).1

/-- Right conjunct of a true conjunction. -/
theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true :=
  (Bool.and_eq_true_iff.mp h).2

/-! ## Additivity of `xorSel` in the mask -/

/-- A commutativity variant for nested `Nat.xor` rewrites. -/
theorem nat_xor_left_comm' (x y z : Nat) :
    x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [← Nat.xor_assoc, Nat.xor_comm x y, Nat.xor_assoc]

/-- Selecting by `a ^^^ b` is the same as XORing the selections by `a` and `b`. -/
theorem xorSel_xor_mask (a b : Nat) (l : List Mat) :
    xorSel (a ^^^ b) l = mxor (xorSel a l) (xorSel b l) := by
  induction l generalizing a b with
  | nil =>
      simp only [xorSel_nil, mxor_zero_left]
  | cons x l ih =>
      rw [xorSel_cons, xorSel_cons, xorSel_cons, Nat.shiftRight_xor_distrib,
        ih (a >>> 1) (b >>> 1), Nat.testBit_xor]
      have hsel : ∀ (α β : Bool) (z : Mat),
          (if (α ^^ β) then z else mzero) =
            mxor (if α then z else mzero) (if β then z else mzero) := by
        intro α β z
        cases α <;> cases β <;>
          simp only [Bool.xor_false, Bool.false_xor, Bool.xor_true, Bool.true_xor,
            Bool.not_true, Bool.not_false, Bool.false_eq_true,
            if_true, if_false, mxor_zero_left, mxor_zero_right, mxor_self]
      rw [hsel (a.testBit 0) (b.testBit 0) x]
      apply Mat.ext <;>
        simp only [mxor, Nat.xor_assoc, nat_xor_left_comm', Nat.xor_comm]

/-- `xorSelNatMask` computes the coordinate mask of a XOR of selected matrices. -/
theorem xorSel_xorSelNatMask (m : Nat) (ms : List Nat) (l : List Mat) :
    xorSel (xorSelNatMask m ms) l =
      xorSel m (ms.map (fun mi => xorSel mi l)) := by
  induction ms generalizing m with
  | nil =>
      rw [xorSelNatMask, xorSel_zero]
      rfl
  | cons a ms ih =>
      rw [xorSelNatMask, xorSel_xor_mask, ih (m >>> 1), List.map_cons, xorSel_cons]
      cases hb : m.testBit 0 with
      | false =>
          simp only [Bool.false_eq_true, if_false, xorSel_zero, mxor_zero_left]
      | true =>
          simp only [if_true]

/-- XOR-selecting from a list of vectors already in a span stays in the span. -/
theorem span_xorSel_of_spans {P : Mat → Prop} :
    ∀ (L : List Mat) (m : Nat), (∀ y ∈ L, Span P y) → Span P (xorSel m L)
  | [], _, _ => by
      rw [xorSel_nil]
      exact Span.zero
  | a :: L, m, h => by
      rw [xorSel_cons]
      cases hb : m.testBit 0 with
      | false =>
          simp only [Bool.false_eq_true, if_false, mxor_zero_left]
          exact span_xorSel_of_spans L (m >>> 1)
            (fun y hy => h y (List.mem_cons_of_mem _ hy))
      | true =>
          simp only [if_true]
          exact Span.add (h a (List.mem_cons_self ..))
            (span_xorSel_of_spans L (m >>> 1)
              (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- Selecting by `xorSelNatMask` from matrices in a span stays in the span. -/
theorem span_xorSel_xorSelNatMask {P : Mat → Prop} {l : List Mat} {ms : List Nat}
    (h : ∀ i (hi : i < ms.length), Span P (xorSel (ms[i]'hi) l)) :
    ∀ m : Nat, Span P (xorSel (xorSelNatMask m ms) l) := by
  intro m
  rw [xorSel_xorSelNatMask]
  apply span_xorSel_of_spans
  intro y hy
  rw [List.mem_map] at hy
  rcases hy with ⟨mi, hmi, rfl⟩
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmi
  rw [← hget]
  exact h i hi

/-! ## Row-rank witnesses imply the Boolean rank predicates -/

/-- A rank-one row witness forces `rankOneRowsBool`. -/
theorem rankOneRowsBool_of_witness {r : Nat} {M : Mat}
    (h : rankOneWitnessB r M = true) : rankOneRowsBool M = true := by
  have hleft := bool_and_left h
  have hall := bool_and_right h
  have hne := bool_and_left hleft
  have hany := bool_and_right hleft
  rcases List.any_eq_true.mp hany with ⟨s, hs, hsr⟩
  have hsr' : s = r := Nat.eq_of_beq_eq_true hsr
  subst hsr'
  rw [rankOneRowsBool, List.any_eq_true]
  exact ⟨s, hs, Bool.and_eq_true_iff.mpr ⟨hne, hall⟩⟩

/-- A rank-two row witness forces `rankTwoRowsBool`. -/
theorem rankTwoRowsBool_of_witness {r1 r2 : Nat} {M : Mat}
    (h : rankTwoWitnessB r1 r2 M = true) : rankTwoRowsBool M = true := by
  have hb := bool_and_left h
  have hall := bool_and_right h
  have hb1 := bool_and_left hb
  have hany2 := bool_and_right hb
  have hb2 := bool_and_left hb1
  have hany1 := bool_and_right hb1
  have hb3 := bool_and_left hb2
  have hne12 := bool_and_right hb2
  have hne2 := bool_and_right hb3
  have hne1 := bool_and_left hb3
  rcases List.any_eq_true.mp hany1 with ⟨s1, hs1, hb1'⟩
  rcases List.any_eq_true.mp hany2 with ⟨s2, hs2, hb2'⟩
  have hs1r : s1 = r1 := Nat.eq_of_beq_eq_true hb1'
  have hs2r : s2 = r2 := Nat.eq_of_beq_eq_true hb2'
  rw [← hs1r] at hne1
  rw [← hs2r] at hne2
  rw [← hs1r, ← hs2r] at hne12
  rw [← hs1r, ← hs2r] at hall
  rw [rankTwoRowsBool, List.any_eq_true]
  refine ⟨s1, hs1, Bool.and_eq_true_iff.mpr ⟨hne1, ?_⟩⟩
  rw [List.any_eq_true]
  refine ⟨s2, hs2, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨?_, hall⟩
  exact Bool.and_eq_true_iff.mpr ⟨hne2, hne12⟩

/-! ## Lengths of the basis lists -/

/-- There are 28 vectors in `l0basisData`. -/
theorem l0basisData_length : l0basisData.length = 28 := by rfl

/-- There are 28 entries in `l0basisMasks`. -/
theorem l0basisMasks_length : l0basisMasks.length = 28 := by
  rw [l0basisMasks, List.length_map, l0basisData_length]

/-- There are 31 vectors in `knfbasis`. -/
theorem knfbasis_length : knfbasis.length = 31 := by rfl

/-- There are 31 entries in `knfbasisMasks`. -/
theorem knfbasisMasks_length : knfbasisMasks.length = 31 := by rfl

/-! ## Specifications of the two "good" matrix bases -/

/-- Every `goodOneAt` matrix lies in the `knfbasis` span and has a rank-one row witness. -/
theorem goodOneAt_spec (i : Fin 129) :
    xorSel (goodOneAt i).2.1 knfbasis = (goodOneAt i).1 ∧
      rankOneWitnessB (goodOneAt i).2.2 (goodOneAt i).1 = true := by
  have hmem : goodOneAt i ∈ goodOneData := by
    rw [goodOneAt]
    exact List.get_mem _ _
  have h := (List.all_eq_true.mp goodOne_check) (goodOneAt i) hmem
  rw [Bool.and_eq_true_iff] at h
  exact ⟨matEqB_sound h.1, h.2⟩

/-- Every `goodTwoAt` matrix lies in the `knfbasis` span and has a rank-two row witness. -/
theorem goodTwoAt_spec (i : Fin 588) :
    xorSel (goodTwoAt i).2.1 knfbasis = (goodTwoAt i).1 ∧
      rankTwoWitnessB (goodTwoAt i).2.2.1 (goodTwoAt i).2.2.2 (goodTwoAt i).1 = true := by
  have hmem : goodTwoAt i ∈ goodTwoData := by
    rw [goodTwoAt]
    exact List.get_mem _ _
  have h := (List.all_eq_true.mp goodTwo_check) (goodTwoAt i) hmem
  rw [Bool.and_eq_true_iff] at h
  exact ⟨matEqB_sound h.1, h.2⟩

/-- For each index, the `knfbasisMasks` entry yields the corresponding basis matrix. -/
theorem knfbasis_xorSel_mask (k : Nat) (hk : k < 31) :
    xorSel (knfbasisMasks[k]'(by rw [knfbasisMasks_length]; exact hk)) knfbasis =
      knfbasis[k]'(by rw [knfbasis_length]; exact hk) := by
  have hcheck := knfbasisMasks_check
  rw [Bool.and_eq_true_iff] at hcheck
  have hz := allZipB_getElem hcheck.2 k
    (by rw [knfbasis_length]; exact hk)
    (by rw [knfbasisMasks_length]; exact hk)
  exact matEqB_sound hz

/-- The `l0basisData` mask of each index yields the corresponding `l0basis` matrix. -/
theorem l0basis_xorSel_mask (k : Nat) (hk : k < 28) :
    xorSel (l0basisMasks[k]'(by rw [l0basisMasks_length]; exact hk)) knfbasis =
      l0basis[k]'(by rw [l0basis_length]; exact hk) := by
  have hz := allZipB_getElem l0basisMasks_check k
    (by rw [l0basisData_length]; exact hk)
    (by rw [l0basisMasks_length]; exact hk)
  have hm := bool_and_right hz
  have heq := matEqB_sound hm
  rw [heq]
  simp only [l0basis, List.getElem_map]

/-! ## Soundness of the dense coverage certificates -/

/-- A `checkFastCover` certificate covers all of `l0basis` by rank-one matrices
satisfying `cond`. -/
theorem cert_sound_fast {cond : Mat → Bool} {c : FastCoverCert}
    (hc : checkFastCover cond c = true) :
    ∀ t ∈ l0basis,
      Span (fun M => IsKNf M ∧ rankOneRowsBool M = true ∧ cond M = true) t := by
  simp only [checkFastCover] at hc
  have hcd := bool_and_left hc
  have hzip2 := bool_and_right hc
  have hcd2 := bool_and_left hcd
  have hbasis := bool_and_right hcd
  have hcd3 := bool_and_left hcd2
  have hzip1 := bool_and_right hcd2
  have hlm := bool_and_left hcd3
  have hlenCb := bool_and_right hcd3
  have hlenBb := bool_and_left hlm
  have hlenMb := bool_and_right hlm
  have hlenB : c.basis.length = 28 := Nat.eq_of_beq_eq_true hlenBb
  have hlenM : c.masks.length = 28 := Nat.eq_of_beq_eq_true hlenMb
  have hlenC : c.coeffs.length = 28 := Nat.eq_of_beq_eq_true hlenCb
  have hmask : ∀ i (hi : i < c.masks.length),
      c.masks[i]'hi =
        (goodOneAt (c.basis[i]'(by rw [hlenB, ← hlenM]; exact hi))).2.1 := by
    intro i hi
    have hiB : i < c.basis.length := by rw [hlenB, ← hlenM]; exact hi
    have hz := allZipB_getElem hzip1 i hi hiB
    exact Nat.eq_of_beq_eq_true hz
  have hgood : ∀ i (hi : i < c.masks.length),
      Span (fun M => IsKNf M ∧ rankOneRowsBool M = true ∧ cond M = true)
        (xorSel (c.masks[i]'hi) knfbasis) := by
    intro i hi
    have hiB : i < c.basis.length := by rw [hlenB, ← hlenM]; exact hi
    have hspec := goodOneAt_spec (c.basis[i]'hiB)
    have heq : xorSel (c.masks[i]'hi) knfbasis = (goodOneAt (c.basis[i]'hiB)).1 := by
      rw [hmask i hi]
      exact hspec.1
    rw [heq]
    have hmemB : c.basis[i]'hiB ∈ c.basis := List.getElem_mem hiB
    have hcnd := (List.all_eq_true.mp hbasis) (c.basis[i]'hiB) hmemB
    exact Span.single ⟨span_mem_of_eq_xorSel hspec.1,
      rankOneRowsBool_of_witness hspec.2, hcnd⟩
  intro t ht
  obtain ⟨k, hk, hkt⟩ := List.mem_iff_getElem.mp ht
  rw [← hkt]
  have hk28 : k < 28 := by rw [l0basis_length] at hk; exact hk
  have hkM : k < l0basisMasks.length := by rw [l0basisMasks_length]; exact hk28
  have hkC : k < c.coeffs.length := by rw [hlenC]; exact hk28
  have hz2 := allZipB_getElem hzip2 k hkM hkC
  have hcoeff : xorSelNatMask (c.coeffs[k]'hkC) c.masks = l0basisMasks[k]'hkM :=
    Nat.eq_of_beq_eq_true hz2
  have h1 : l0basis[k]'hk = xorSel (l0basisMasks[k]'hkM) knfbasis :=
    (l0basis_xorSel_mask k hk28).symm
  have h2 : xorSel (l0basisMasks[k]'hkM) knfbasis =
      xorSel (xorSelNatMask (c.coeffs[k]'hkC) c.masks) knfbasis := by
    rw [hcoeff]
  have hsp := span_xorSel_xorSelNatMask
    (P := fun M => IsKNf M ∧ rankOneRowsBool M = true ∧ cond M = true)
    (l := knfbasis) (ms := c.masks) (fun i hi => hgood i hi) (c.coeffs[k]'hkC)
  rw [h1, h2]
  exact hsp

/-- A column coverage certificate gives `L0Covered`. -/
theorem cover_of_certA_fast {mu nu : Nat} {c : FastCoverCert}
    (h : checkFastCover (vecMulNZ nu) c = true) : L0Covered mu nu := by
  intro t ht
  have hsp := cert_sound_fast (cond := vecMulNZ nu) h t ht
  exact span_mono (fun M hM =>
    ⟨⟨hM.1, hM.2.1⟩, Bool.or_eq_true_iff.mpr (Or.inl hM.2.2)⟩) hsp

/-- A row coverage certificate gives `L0Covered`. -/
theorem cover_of_certB_fast {mu nu : Nat} {c : FastCoverCert}
    (h : checkFastCover (fun M => mulVecNZ M mu) c = true) : L0Covered mu nu := by
  intro t ht
  have hsp := cert_sound_fast (cond := fun M => mulVecNZ M mu) h t ht
  exact span_mono (fun M hM =>
    ⟨⟨hM.1, hM.2.1⟩, Bool.or_eq_true_iff.mpr (Or.inr hM.2.2)⟩) hsp

/-- A joint coverage certificate gives `L0Covered`. -/
theorem cover_of_certOR_fast {mu nu : Nat} {c : FastCoverCert}
    (h : checkFastCover (fun M => vecMulNZ nu M || mulVecNZ M mu) c = true) :
    L0Covered mu nu := by
  intro t ht
  have hsp := cert_sound_fast (cond := fun M => vecMulNZ nu M || mulVecNZ M mu) h t ht
  exact span_mono (fun M hM => ⟨⟨hM.1, hM.2.1⟩, hM.2.2⟩) hsp

/-! ## Soundness of the dense exception certificates -/

/-- The generators of the exceptional-pair span: complementary rank-one matrices
together with rank-two matrices satisfying both non-vanishing conditions. -/
def excPred (mu nu : Nat) (M : Mat) : Prop :=
  (rankOneKNf M ∧ (vecMulNZ nu M || mulVecNZ M mu) = true) ∨
    (IsKNf M ∧ rankTwoRowsBool M = true ∧
      (vecMulNZ nu M && mulVecNZ M mu) = true)

/-- A span of `KNf` matrices consists of `KNf` matrices. -/
theorem isKNf_of_span_isKNf {x : Mat} (h : Span (fun M => IsKNf M) x) : IsKNf x := by
  induction h with
  | zero => exact Span.zero
  | single hM => exact hM
  | add _ _ ih1 ih2 => exact Span.add ih1 ih2

/-- An exceptional-rank certificate shows that `excPred` spans all of `KNf`. -/
theorem exc_full_of_cert_fast {mu nu : Nat} {c : FastExcCert}
    (hc : checkFastExcW mu nu c = true) :
    ∀ x : Mat, Span (excPred mu nu) x ↔ IsKNf x := by
  simp only [checkFastExcW] at hc
  have hcd := bool_and_left hc
  have hzip2 := bool_and_right hc
  have hcd2 := bool_and_left hcd
  have hbasis := bool_and_right hcd
  have hcd3 := bool_and_left hcd2
  have hzip1 := bool_and_right hcd2
  have hlm := bool_and_left hcd3
  have hlenCb := bool_and_right hcd3
  have hlenBb := bool_and_left hlm
  have hlenMb := bool_and_right hlm
  have hlenB : c.basis.length = 31 := Nat.eq_of_beq_eq_true hlenBb
  have hlenM : c.masks.length = 31 := Nat.eq_of_beq_eq_true hlenMb
  have hlenC : c.coeffs.length = 31 := Nat.eq_of_beq_eq_true hlenCb
  have hmask : ∀ i (hi : i < c.masks.length),
      c.masks[i]'hi =
        (goodTwoAt (c.basis[i]'(by rw [hlenB, ← hlenM]; exact hi))).2.1 := by
    intro i hi
    have hiB : i < c.basis.length := by rw [hlenB, ← hlenM]; exact hi
    have hz := allZipB_getElem hzip1 i hi hiB
    exact Nat.eq_of_beq_eq_true hz
  have hgood : ∀ i (hi : i < c.masks.length),
      Span (excPred mu nu) (xorSel (c.masks[i]'hi) knfbasis) := by
    intro i hi
    have hiB : i < c.basis.length := by rw [hlenB, ← hlenM]; exact hi
    have hspec := goodTwoAt_spec (c.basis[i]'hiB)
    have heq : xorSel (c.masks[i]'hi) knfbasis = (goodTwoAt (c.basis[i]'hiB)).1 := by
      rw [hmask i hi]
      exact hspec.1
    rw [heq]
    have hmemB : c.basis[i]'hiB ∈ c.basis := List.getElem_mem hiB
    have hb := (List.all_eq_true.mp hbasis) (c.basis[i]'hiB) hmemB
    have hr2 := bool_and_left hb
    have hcond := bool_and_right hb
    exact Span.single (Or.inr ⟨span_mem_of_eq_xorSel hspec.1,
      rankTwoRowsBool_of_witness hr2, hcond⟩)
  have hcov : ∀ t ∈ knfbasis, Span (excPred mu nu) t := by
    intro t ht
    obtain ⟨k, hk, hkt⟩ := List.mem_iff_getElem.mp ht
    rw [← hkt]
    have hk31 : k < 31 := by rw [knfbasis_length] at hk; exact hk
    have hkKM : k < knfbasisMasks.length := by rw [knfbasisMasks_length]; exact hk31
    have hkC : k < c.coeffs.length := by rw [hlenC]; exact hk31
    have hz2 := allZipB_getElem hzip2 k hkKM hkC
    have hcoeff : xorSelNatMask (c.coeffs[k]'hkC) c.masks = knfbasisMasks[k]'hkKM :=
      Nat.eq_of_beq_eq_true hz2
    have hbase := knfbasis_xorSel_mask k hk31
    have h1 : knfbasis[k]'hk = xorSel (knfbasisMasks[k]'hkKM) knfbasis := hbase.symm
    have h2 : xorSel (knfbasisMasks[k]'hkKM) knfbasis =
        xorSel (xorSelNatMask (c.coeffs[k]'hkC) c.masks) knfbasis := by
      rw [hcoeff]
    have hsp := span_xorSel_xorSelNatMask (P := excPred mu nu) (l := knfbasis)
      (ms := c.masks) (fun i hi => hgood i hi) (c.coeffs[k]'hkC)
    rw [h1, h2]
    exact hsp
  intro x
  constructor
  · intro hx
    have hKNf : ∀ M, excPred mu nu M → IsKNf M := by
      intro M hM
      rcases hM with h1 | h2
      · exact h1.1.1
      · exact h2.1
    exact span_flatten hKNf hx
  · intro hx
    exact span_flatten (fun y hy => hcov y hy) hx

/-! ## The fast Boolean checks and the dichotomy -/

/-- Boolean membership test for a list of naturals. -/
theorem memNatB_iff {x : Nat} {l : List Nat} :
    memNatB x l = true ↔ x ∈ l := by
  simp only [memNatB, List.any_eq_true]
  constructor
  · rintro ⟨y, hy, hb⟩
    have hxy : x = y := Nat.eq_of_beq_eq_true hb
    rw [hxy]
    exact hy
  · intro hx
    exact ⟨x, hx, Nat.beq_refl x⟩

/-- Characterisation of `specialABool`. -/
theorem specialABool_iff {nu : Nat} : specialABool nu = true ↔ nu ∈ specialA :=
  memNatB_iff

/-- Characterisation of `specialBBool`. -/
theorem specialBBool_iff {mu : Nat} : specialBBool mu = true ↔ mu ∈ specialB :=
  memNatB_iff

/-- Boolean membership test for the 19 exceptional ordered pairs. -/
def exceptionPairBool (mu nu : Nat) : Bool :=
  exceptionPairs.any (fun p => Nat.beq mu p.1 && Nat.beq nu p.2)

/-- `exceptionPairBool` recognises membership in `exceptionPairs`. -/
theorem isExceptionPair_iff (mu nu : Nat) :
    exceptionPairBool mu nu = true ↔ (mu, nu) ∈ exceptionPairs := by
  simp only [exceptionPairBool]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, hp, hbeq⟩
    simp only [Bool.and_eq_true_iff] at hbeq
    rcases hbeq with ⟨h1, h2⟩
    have hm : mu = p.1 := Nat.eq_of_beq_eq_true h1
    have hn : nu = p.2 := Nat.eq_of_beq_eq_true h2
    rw [hm, hn]
    exact hp
  · intro hmem
    refine ⟨(mu, nu), hmem, ?_⟩
    simp only [Nat.beq_refl, Bool.and_true]

/-- Every exceptional certificate slot is present when no extra cover certificate exists. -/
def fastExcNonnoneCheck : Bool :=
  specialB.all (fun mu => specialA.all (fun nu =>
    match fastCertExtra mu nu with
    | some _ => true
    | none => (fastExcCertFn mu nu).isSome))

/-- Kernel-checked truth of `fastExcNonnoneCheck`. -/
theorem fastExcNonnoneCheck_true : fastExcNonnoneCheck = true := by rfl

/-- When an extra cover certificate is absent, the pair is exceptional. -/
def fastExcAllCoverCheck : Bool :=
  specialB.all (fun mu => specialA.all (fun nu =>
    match fastCertExtra mu nu with
    | some _ => true
    | none => exceptionPairBool mu nu))

/-- Kernel-checked truth of `fastExcAllCoverCheck`. -/
theorem fastExcAllCoverCheck_true : fastExcAllCoverCheck = true := by rfl

/-- The combined special-pair certificate check using the fast witness checker. -/
def fastSpecialPairCheckW (mu nu : Nat) : Bool :=
  match fastCertExtra mu nu with
  | some c => checkFastCover (fun M => vecMulNZ nu M || mulVecNZ M mu) c
  | none =>
    match fastExcCertFn mu nu with
    | some e => checkFastExcW mu nu e
    | none => false

/-- All special pairs satisfy the combined fast certificate check. -/
def fastCheckSpecialAllW : Bool :=
  specialB.all (fun mu => specialA.all (fun nu => fastSpecialPairCheckW mu nu))

/-- Kernel-checked truth of `fastCheckSpecialAllW`, assembled from the
separately checked coverage, exception, and existence certificates. -/
theorem fastCheckSpecialAllW_true : fastCheckSpecialAllW = true := by
  rw [fastCheckSpecialAllW, List.all_eq_true]
  intro mu hmu
  rw [List.all_eq_true]
  intro nu hnu
  have hE0 := (List.all_eq_true.mp fastCheckExtraAll_true) mu hmu
  have hE := (List.all_eq_true.mp hE0) nu hnu
  have hX0 := (List.all_eq_true.mp fastCheckExcAllW_true) mu hmu
  have hX := (List.all_eq_true.mp hX0) nu hnu
  have hN0 := (List.all_eq_true.mp fastExcNonnoneCheck_true) mu hmu
  have hN := (List.all_eq_true.mp hN0) nu hnu
  simp only [fastSpecialPairCheckW]
  cases hce : fastCertExtra mu nu with
  | some c =>
      simp only [hce] at hE
      exact hE
  | none =>
      simp only [hce] at hN
      cases hx : fastExcCertFn mu nu with
      | some e =>
          simp only [hx] at hX
          simp only [hx]
          exact hX
      | none =>
          simp only [hx] at hN
          exact absurd hN Bool.false_ne_true

/-- Every exceptional pair lies in `specialB × specialA`. -/
def exceptionPairsSpecialCheck : Bool :=
  exceptionPairs.all (fun p => memNatB p.1 specialB && memNatB p.2 specialA)

/-- Kernel-checked truth of `exceptionPairsSpecialCheck`. -/
theorem exceptionPairsSpecialCheck_true : exceptionPairsSpecialCheck = true := by rfl

/-- The fast exception dichotomy for all nonzero row masks below 64. -/
theorem dichotomy_lt_fast {mu nu : Nat} (hμ : mu < 64) (hν : nu < 64)
    (hμ0 : mu ≠ 0) (hν0 : nu ≠ 0) :
    L0Covered mu nu ∨ (∀ x : Mat, Span (excPred mu nu) x ↔ IsKNf x) := by
  have hA := (List.all_eq_true.mp fastCheckAAll_true) nu (List.mem_range.mpr hν)
  rw [nat_beq_false_of_ne hν0] at hA
  simp only [Bool.false_or] at hA
  cases hca : fastCertA nu with
  | some c =>
      simp only [fastAEntryCheck, hca] at hA
      exact Or.inl (cover_of_certA_fast (mu := mu) (nu := nu) (c := c) hA)
  | none =>
      simp only [fastAEntryCheck, hca] at hA
      have hmemA : nu ∈ specialA := specialABool_iff.mp hA
      have hB := (List.all_eq_true.mp fastCheckBAll_true) mu (List.mem_range.mpr hμ)
      rw [nat_beq_false_of_ne hμ0] at hB
      simp only [Bool.false_or] at hB
      cases hcb : fastCertB mu with
      | some c =>
          simp only [fastBEntryCheck, hcb] at hB
          exact Or.inl (cover_of_certB_fast (mu := mu) (nu := nu) (c := c) hB)
      | none =>
          simp only [fastBEntryCheck, hcb] at hB
          have hmemB : mu ∈ specialB := specialBBool_iff.mp hB
          have hallB := (List.all_eq_true.mp fastCheckSpecialAllW_true) mu hmemB
          have hsp := (List.all_eq_true.mp hallB) nu hmemA
          cases hce : fastCertExtra mu nu with
          | some c =>
              simp only [fastSpecialPairCheckW, hce] at hsp
              exact Or.inl (cover_of_certOR_fast (mu := mu) (nu := nu) (c := c) hsp)
          | none =>
              simp only [fastSpecialPairCheckW, hce] at hsp
              cases he : fastExcCertFn mu nu with
              | none =>
                  simp only [he] at hsp
                  exact absurd hsp Bool.false_ne_true
              | some e =>
                  simp only [he] at hsp
                  exact Or.inr (exc_full_of_cert_fast (mu := mu) (nu := nu) (c := e) hsp)

/-- Every non-exceptional nonzero pair is `L0`-covered. -/
theorem covered_of_not_exceptionPair_fast {mu nu : Nat}
    (hμ : mu < 64) (hν : nu < 64) (hμ0 : mu ≠ 0) (hν0 : nu ≠ 0)
    (hnot : exceptionPairBool mu nu = false) : L0Covered mu nu := by
  have hA := (List.all_eq_true.mp fastCheckAAll_true) nu (List.mem_range.mpr hν)
  rw [nat_beq_false_of_ne hν0] at hA
  simp only [Bool.false_or] at hA
  cases hca : fastCertA nu with
  | some c =>
      simp only [fastAEntryCheck, hca] at hA
      exact cover_of_certA_fast (mu := mu) (nu := nu) (c := c) hA
  | none =>
      simp only [fastAEntryCheck, hca] at hA
      have hmemA : nu ∈ specialA := specialABool_iff.mp hA
      have hB := (List.all_eq_true.mp fastCheckBAll_true) mu (List.mem_range.mpr hμ)
      rw [nat_beq_false_of_ne hμ0] at hB
      simp only [Bool.false_or] at hB
      cases hcb : fastCertB mu with
      | some c =>
          simp only [fastBEntryCheck, hcb] at hB
          exact cover_of_certB_fast (mu := mu) (nu := nu) (c := c) hB
      | none =>
          simp only [fastBEntryCheck, hcb] at hB
          have hmemB : mu ∈ specialB := specialBBool_iff.mp hB
          have hnc0 := (List.all_eq_true.mp fastExcAllCoverCheck_true) mu hmemB
          have hnc := (List.all_eq_true.mp hnc0) nu hmemA
          cases hce : fastCertExtra mu nu with
          | some c =>
              have hE0 := (List.all_eq_true.mp fastCheckExtraAll_true) mu hmemB
              have hE := (List.all_eq_true.mp hE0) nu hmemA
              simp only [hce] at hE
              exact cover_of_certOR_fast (mu := mu) (nu := nu) (c := c) hE
          | none =>
              simp only [hce] at hnc
              rw [hnot] at hnc
              exact absurd hnc Bool.false_ne_true

/-- Every exceptional pair satisfies `Span (excPred mu nu) = IsKNf`. -/
theorem exc_full_of_exceptionPair {mu nu : Nat}
    (hμ : mu < 64) (hν : nu < 64) (hμ0 : mu ≠ 0) (hν0 : nu ≠ 0)
    (hex : exceptionPairBool mu nu = true) :
    ∀ x : Mat, Span (excPred mu nu) x ↔ IsKNf x := by
  have hmem : (mu, nu) ∈ exceptionPairs := (isExceptionPair_iff mu nu).mp hex
  have hnotcov : ¬ L0Covered mu nu := not_L0Covered_of_exceptionPair hmem
  have hall := (List.all_eq_true.mp exceptionPairsSpecialCheck_true) (mu, nu) hmem
  have hB := bool_and_left hall
  have hA := bool_and_right hall
  have hmemB : mu ∈ specialB := memNatB_iff.mp hB
  have hmemA : nu ∈ specialA := memNatB_iff.mp hA
  have hX0 := (List.all_eq_true.mp fastCheckExcAllW_true) mu hmemB
  have hX := (List.all_eq_true.mp hX0) nu hmemA
  have hN0 := (List.all_eq_true.mp fastExcNonnoneCheck_true) mu hmemB
  have hN := (List.all_eq_true.mp hN0) nu hmemA
  cases hce : fastCertExtra mu nu with
  | some c =>
      have hE0 := (List.all_eq_true.mp fastCheckExtraAll_true) mu hmemB
      have hE := (List.all_eq_true.mp hE0) nu hmemA
      simp only [hce] at hE
      exact absurd (cover_of_certOR_fast (mu := mu) (nu := nu) (c := c) hE) hnotcov
  | none =>
      simp only [hce] at hN
      cases he : fastExcCertFn mu nu with
      | none =>
          simp only [he] at hN
          exact absurd hN Bool.false_ne_true
      | some e =>
          simp only [he] at hX
          exact exc_full_of_cert_fast (mu := mu) (nu := nu) (c := e) hX

/-- A nonzero pair is exceptional exactly when it is not `L0`-covered. -/
theorem exceptionPairBool_iff_not_L0Covered {mu nu : Nat}
    (hμ : mu < 64) (hν : nu < 64) (hμ0 : mu ≠ 0) (hν0 : nu ≠ 0) :
    exceptionPairBool mu nu = true ↔ ¬ L0Covered mu nu := by
  constructor
  · intro hex
    exact not_L0Covered_of_exceptionPair ((isExceptionPair_iff mu nu).mp hex)
  · intro hnot
    cases hb : exceptionPairBool mu nu with
    | true => rfl
    | false =>
        exact absurd (covered_of_not_exceptionPair_fast hμ hν hμ0 hν0 hb) hnot

end N11Fin
