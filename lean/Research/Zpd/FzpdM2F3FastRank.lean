import Research.Zpd.FzpdM2F3Census
import Research.Zpd.FzpdM2F3FixedData

/-!
# Compact rank certificates for the F₃ census

The 42 shared universal-zero points span a fixed 42-dimensional subspace.  We
certify that subspace once with a 42-by-42 inverse minor and 22 sparse
annihilating functionals.  For each rank-four representative it then suffices
to certify 18 additional zeros and the invertibility of their 18-by-18 images
under the sparse functionals.
-/

open scoped BigOperators
open Matrix Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 0
set_option maxRecDepth 4000000

namespace Zpd.FzpdM2.Char3Cert

open Zpd.FzpdM2

/-- Coordinate vector of a coded triple in the 64 pure-tensor coordinates. -/
def coordVec3 (z : Trip3) : Fin 64 → ZMod 3 :=
  fun q => (pureData z q : ZMod 3)

/-- The sparse linear functional encoded by a list of coordinate coefficients. -/
def listVal (l : List (Fin 64 × Nat)) (v : Fin 64 → ZMod 3) : ZMod 3 :=
  (l.map fun p => (p.2 : ZMod 3) * v p.1).sum

/-- A sparse list functional vanishes on the zero vector. -/
lemma listVal_zero (l : List (Fin 64 × Nat)) : listVal l 0 = 0 := by
  -- Induct over the stored sparse list.
  unfold listVal
  induction l with
  | nil => exact rfl
  | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      simp only [Pi.zero_apply, mul_zero, zero_add]

/-- Linearity of a sparse list functional under addition. -/
lemma listVal_add (l : List (Fin 64 × Nat)) (v w : Fin 64 → ZMod 3) :
    listVal l (v + w) = listVal l v + listVal l w := by
  -- Induct over the stored sparse list.
  unfold listVal
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, add_zero]
  | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      simp only [Pi.add_apply, mul_add]
      ring

/-- Linearity of a sparse list functional under scalar multiplication. -/
lemma listVal_smul (l : List (Fin 64 × Nat)) (c : ZMod 3) (v : Fin 64 → ZMod 3) :
    listVal l (c • v) = c * listVal l v := by
  -- Induct over the stored sparse list.
  unfold listVal
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
  | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

/-- A sparse list functional is additive over finite sums. -/
lemma listVal_finsetSum {ι : Type*} (l : List (Fin 64 × Nat))
    (s : Finset ι) (f : ι → Fin 64 → ZMod 3) :
    listVal l (∑ i ∈ s, f i) = ∑ i ∈ s, listVal l (f i) := by
  classical
  -- Induct over the finite set.
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, listVal_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, listVal_add, ih]

/-- A sparse list functional is additive over `Fin n`-indexed sums. -/
lemma listVal_sum {n : Nat} (l : List (Fin 64 × Nat))
    (f : Fin n → Fin 64 → ZMod 3) :
    listVal l (∑ i, f i) = ∑ i, listVal l (f i) := by
  exact listVal_finsetSum l Finset.univ f

/-- Evaluation of a sparse list functional on a coded triple is its coded sum. -/
def listValData (l : List (Fin 64 × Nat)) (z : Trip3) : Nat :=
  ((l.map fun p => p.2 * pureData z p.1).sum) % 3

/-- The coded Nat sum agrees with the field-valued sparse functional. -/
lemma listVal_eq_data (l : List (Fin 64 × Nat)) (z : Trip3) :
    listVal l (coordVec3 z) = (listValData l z : ZMod 3) := by
  -- Convert each term through `natCast_mod_three`.
  unfold listVal listValData coordVec3
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.zero_mod, Nat.cast_zero]
  | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [natCast_mod_three (F := ZMod 3)]
      rw [Nat.cast_add, Nat.cast_mul]
      have hrest :
          (List.map (fun p => (p.2 : ZMod 3) * (pureData z p.1 : ZMod 3)) rest).sum =
            ((List.map (fun p => p.2 * pureData z p.1) rest).sum : ZMod 3) := by
        rw [ih, natCast_mod_three]
      rw [hrest]

/-- The sparse annihilator evaluation on base points. -/
def wBaseCheck : Bool :=
  allFin 22 fun t => allFin 42 fun j =>
    decide (listValData (WSparse t) (newNatTriple j) = 0)

/-- Kernel check that all sparse functionals annihilate the base points. -/
lemma wBaseCheck_true : wBaseCheck = true := by rfl

/-- Every sparse functional vanishes on every base point. -/
lemma listVal_base (t : Fin 22) (j : Fin 42) :
    listVal (WSparse t) (coordVec3 (newNatTriple j)) = 0 := by
  have ht := allFin_spec wBaseCheck_true t
  have hj := allFin_spec ht j
  have hz : listValData (WSparse t) (newNatTriple j) = 0 := of_decide_eq_true hj
  rw [listVal_eq_data, hz]
  exact Nat.cast_zero

/-- Matrix product check over `ZMod 3` using encoded natural-number entries. -/
def matrixLeftCheck3 {m n : Nat} (L : Fin m → Fin n → Nat)
    (M : Fin n → Fin m → Nat) : Bool :=
  allFin m fun i => allFin m fun j =>
    decide ((sumNat n (fun k => L i k * M k j)) % 3 = if i = j then 1 else 0)

/-- Soundness of the encoded matrix left-inverse check. -/
lemma matrixLeftCheck3_sound {m n : Nat} (L : Fin m → Fin n → Nat)
    (M : Fin n → Fin m → Nat) (h : matrixLeftCheck3 L M = true) :
    (show Matrix (Fin m) (Fin n) (ZMod 3) from fun i k => (L i k : ZMod 3)) *
      (show Matrix (Fin n) (Fin m) (ZMod 3) from fun k j => (M k j : ZMod 3)) = 1 := by
  ext i j
  have hi := allFin_spec h i
  have hij := allFin_spec hi j
  have hmod := of_decide_eq_true hij
  have hcast : ((sumNat n (fun k => L i k * M k j) : Nat) : ZMod 3) =
      if i = j then 1 else 0 := by
    calc
      ((sumNat n (fun k => L i k * M k j) : Nat) : ZMod 3) =
          (((sumNat n (fun k => L i k * M k j)) % 3 : Nat) : ZMod 3) :=
        (natCast_mod_three (F := ZMod 3) _).symm
      _ = ((if i = j then 1 else 0 : Nat) : ZMod 3) := by rw [hmod]
      _ = if i = j then (1 : ZMod 3) else 0 := by
        by_cases hEq : i = j
        · subst j
          simp only [if_true, Nat.cast_one]
        · simp only [if_neg hEq, Nat.cast_zero]
  rw [Matrix.mul_apply]
  calc
    (∑ k : Fin n, (L i k : ZMod 3) * (M k j : ZMod 3)) =
        ((sumNat n (fun k => L i k * M k j) : Nat) : ZMod 3) := by
      rw [sumNat_eq_sum, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.cast_mul]
    _ = if i = j then (1 : ZMod 3) else 0 := hcast
    _ = (1 : Matrix (Fin m) (Fin m) (ZMod 3)) i j := by
      by_cases hEq : i = j
      · subst j
        simp only [Matrix.one_apply, if_true]
      · simp only [Matrix.one_apply, if_neg hEq]

/-- The base evaluation minor matrix: pivot coordinate `i` on base point `j`. -/
def baseAMat : Matrix (Fin 42) (Fin 42) (ZMod 3) :=
  fun i j => (pureData (newNatTriple j) (pivVec i) : ZMod 3)

/-- The encoded base inverse matrix. -/
def baseInvMat : Matrix (Fin 42) (Fin 42) (ZMod 3) :=
  fun i j => (AinvData i j : ZMod 3)

/-- Kernel check for the fixed 42-by-42 base inverse. -/
def baseInvCheck : Bool :=
  matrixLeftCheck3 AinvData (fun k j => pureData (newNatTriple j) (pivVec k))

/-- The fixed base inverse check is true. -/
lemma baseInvCheck_true : baseInvCheck = true := by rfl

/-- Entrywise form of the fixed 42-by-42 base inverse check. -/
lemma baseInv_entry (i j : Fin 42) :
    (∑ k : Fin 42, (AinvData i k : ZMod 3) *
      (pureData (newNatTriple j) (pivVec k) : ZMod 3)) =
      if i = j then 1 else 0 := by
  have hi := allFin_spec baseInvCheck_true i
  have hj := allFin_spec hi j
  have hmod := of_decide_eq_true hj
  calc
    (∑ k : Fin 42, (AinvData i k : ZMod 3) *
        (pureData (newNatTriple j) (pivVec k) : ZMod 3)) =
        ((sumNat 42 (fun k => AinvData i k *
          pureData (newNatTriple j) (pivVec k)) : Nat) : ZMod 3) := by
      rw [sumNat_eq_sum, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.cast_mul]
    _ = ((if i = j then 1 else 0 : Nat) : ZMod 3) := by
      calc
        ((sumNat 42 (fun k => AinvData i k *
          pureData (newNatTriple j) (pivVec k)) : Nat) : ZMod 3) =
            (((sumNat 42 (fun k => AinvData i k *
              pureData (newNatTriple j) (pivVec k))) % 3 : Nat) : ZMod 3) :=
          (natCast_mod_three (F := ZMod 3) _).symm
        _ = ((if i = j then 1 else 0 : Nat) : ZMod 3) := by rw [hmod]
    _ = if i = j then 1 else 0 := by
      by_cases hEq : i = j
      · subst j
        simp only [if_true, Nat.cast_one]
      · simp only [if_neg hEq, Nat.cast_zero]

/-- A linear relation among the 42 base coordinate vectors is trivial. -/
lemma base_coord_linearIndependent :
    LinearIndependent (ZMod 3) (fun i : Fin 42 => coordVec3 (newNatTriple i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- Evaluate the relation at the 42 pivot coordinates.
  have hcoord : ∀ k : Fin 42,
      ∑ j : Fin 42, baseAMat k j * g j = 0 := by
    intro k
    have hval := congrArg (fun v : Fin 64 → ZMod 3 => v (pivVec k)) hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    calc
      (∑ j : Fin 42, baseAMat k j * g j) =
          ∑ j : Fin 42, g j * coordVec3 (newNatTriple j) (pivVec k) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [baseAMat, coordVec3]
        ring
      _ = 0 := hval
  -- Invert the fixed 42-by-42 matrix from its entrywise inverse identity.
  intro i
  have hzero : (∑ k : Fin 42, (AinvData i k : ZMod 3) *
      (∑ j : Fin 42, baseAMat k j * g j)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [hcoord k, mul_zero]
  calc
    g i = (∑ j : Fin 42, (if i = j then 1 else 0 : ZMod 3) * g j) := by
      rw [Finset.sum_eq_single i]
      · simp only [if_true, one_mul]
      · intro j _ hj
        rw [if_neg (Ne.symm hj), zero_mul]
      · intro hnot
        exact absurd (Finset.mem_univ i) hnot
    _ = (∑ j : Fin 42,
        (∑ k : Fin 42, (AinvData i k : ZMod 3) * baseAMat k j) * g j) := by
      apply Finset.sum_congr rfl
      intro j _
      have hentry : (∑ k : Fin 42, (AinvData i k : ZMod 3) * baseAMat k j) =
          if i = j then 1 else 0 := by
        rw [← baseInv_entry i j]
        rfl
      rw [hentry]
    _ = (∑ k : Fin 42, (AinvData i k : ZMod 3) *
        (∑ j : Fin 42, baseAMat k j * g j)) := by
      calc
        (∑ j : Fin 42, (∑ k : Fin 42, (AinvData i k : ZMod 3) * baseAMat k j) * g j) =
            ∑ j : Fin 42, ∑ k : Fin 42,
              ((AinvData i k : ZMod 3) * baseAMat k j) * g j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
        _ = ∑ k : Fin 42, ∑ j : Fin 42,
              ((AinvData i k : ZMod 3) * baseAMat k j) * g j := Finset.sum_comm
        _ = ∑ k : Fin 42, (AinvData i k : ZMod 3) *
              (∑ j : Fin 42, baseAMat k j * g j) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = 0 := hzero

/-- Per-certificate quotient pairing check. -/
def quotCheck (extra : Fin 18 → Trip3) (rowsel : Fin 18 → Fin 22)
    (qData : Fin 18 → Fin 18 → Nat) : Bool :=
  allFin 18 fun k => allFin 18 fun j =>
    decide (listValData (WSparse (rowsel k)) (extra j) = qData k j)

/-- Additional-zero check for the 18 extra triples of a representative. -/
def extraZeroCheck (ac : Fin 6 → Nat) (extra : Fin 18 → Trip3) : Bool :=
  allFin 18 fun i => allFin 4 fun k => decide (eval3Data ac (extra i) k = 0)

/-- The quotient pairing entries agree with the stored table. -/
lemma quotCheck_entry (extra : Fin 18 → Trip3) (rowsel : Fin 18 → Fin 22)
    (qData : Fin 18 → Fin 18 → Nat) (h : quotCheck extra rowsel qData = true)
    (k j : Fin 18) : listValData (WSparse (rowsel k)) (extra j) = qData k j := by
  have hk := allFin_spec h k
  have hj := allFin_spec hk j
  exact of_decide_eq_true hj

/-- The sparse quotient functional evaluated on an extra point matches `qData`. -/
lemma listVal_extra (extra : Fin 18 → Trip3) (rowsel : Fin 18 → Fin 22)
    (qData : Fin 18 → Fin 18 → Nat) (h : quotCheck extra rowsel qData = true)
    (k j : Fin 18) :
    listVal (WSparse (rowsel k)) (coordVec3 (extra j)) = (qData k j : ZMod 3) := by
  rw [listVal_eq_data, quotCheck_entry extra rowsel qData h k j]

/-- If the 18 extra points have invertible quotient pairing, then the 60
combined coordinate vectors are linearly independent. -/
lemma coords_linearIndependent_of_cert (extra : Fin 18 → Trip3)
    (rowsel : Fin 18 → Fin 22) (qData : Fin 18 → Fin 18 → Nat)
    (leftData : Fin 18 → Fin 18 → Nat)
    (hq : quotCheck extra rowsel qData = true)
    (hl : matrixLeftCheck3 leftData qData = true) :
    LinearIndependent (ZMod 3)
      (fun i : Fin 60 => coordVec3 (Fin.addCases newNatTriple extra i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- Split the 60 coefficients into the 42 base and 18 extra parts.
  let a : Fin 42 → ZMod 3 := fun i => g (Fin.castAdd 18 i)
  let c : Fin 18 → ZMod 3 := fun j => g (Fin.natAdd 42 j)
  have hsplit : (∑ i : Fin 42, a i • coordVec3 (newNatTriple i)) +
      ∑ j : Fin 18, c j • coordVec3 (extra j) = 0 := by
    have hsum := hg
    rw [Fin.sum_univ_add (a := 42) (b := 18)] at hsum
    simpa only [a, c, Fin.addCases_left, Fin.addCases_right] using hsum
  -- Apply every sparse annihilator to the relation.
  have hWbase : ∀ t : Fin 22,
      listVal (WSparse t) (∑ i : Fin 42, a i • coordVec3 (newNatTriple i)) = 0 := by
    intro t
    rw [listVal_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [listVal_smul, listVal_base, mul_zero]
  have hWO : ∀ t : Fin 22,
      listVal (WSparse t) (∑ j : Fin 18, c j • coordVec3 (extra j)) = 0 := by
    intro t
    have hrel := congrArg (listVal (WSparse t)) hsplit
    rw [listVal_add, hWbase t, zero_add, listVal_zero] at hrel
    exact hrel
  -- In particular, the 18 selected quotient pairings claim `Q *ᵥ c = 0`.
  have hQ : (show Matrix (Fin 18) (Fin 18) (ZMod 3) from fun k j => (qData k j : ZMod 3)) *ᵥ c = 0 := by
    ext k
    have hk := hWO (rowsel k)
    rw [listVal_sum] at hk
    have hentry : (∑ j : Fin 18, listVal (WSparse (rowsel k)) (c j • coordVec3 (extra j))) =
        ∑ j : Fin 18, c j * (qData k j : ZMod 3) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [listVal_smul, listVal_extra extra rowsel qData hq k j]
    rw [hentry] at hk
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    calc
      (∑ j : Fin 18, (qData k j : ZMod 3) * c j) =
          ∑ j : Fin 18, c j * (qData k j : ZMod 3) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := hk
  -- Invert `Q` to kill the 18 extra coefficients.
  have hc : c = 0 := by
    have hsound := matrixLeftCheck3_sound (m := 18) (n := 18) leftData qData hl
    have hinv := congrArg
      (fun v : Fin 18 → ZMod 3 =>
        (show Matrix (Fin 18) (Fin 18) (ZMod 3) from fun i j => (leftData i j : ZMod 3)) *ᵥ v) hQ
    rw [Matrix.mulVec_zero] at hinv
    have hmat : (show Matrix (Fin 18) (Fin 18) (ZMod 3) from fun i j => (leftData i j : ZMod 3)) *
        (show Matrix (Fin 18) (Fin 18) (ZMod 3) from fun i j => (qData i j : ZMod 3)) = 1 := hsound
    rw [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec] at hinv
    exact hinv
  -- Then the base relation is trivial by base independence.
  have ha : a = 0 := by
    have hbase : ∑ i : Fin 42, a i • coordVec3 (newNatTriple i) = 0 := by
      have hsum := hsplit
      rw [hc] at hsum
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hsum
      exact hsum
    have hres := Fintype.linearIndependent_iff.mp base_coord_linearIndependent a hbase
    funext i
    exact hres i
  -- Reconstruct `g = 0` from its two halves.
  intro i
  refine @Fin.addCases 42 18 (fun i => g i = 0) (fun i => ?_) (fun j => ?_) i
  · exact congrFun ha i
  · exact congrFun hc j

/-- Coordinate independence transfers to independence of evaluation functionals. -/
lemma evAt_linearIndependent_of_coord (Z : Fin 60 → Fin 3 → M2 (ZMod 3))
    (h : LinearIndependent (ZMod 3) (fun i : Fin 60 => fun q : Fin 64 => tensorEntryF (Z i) q)) :
    LinearIndependent (ZMod 3) (fun i : Fin 60 => evAt (Z i)) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg
  apply h g
  funext q
  -- Evaluate the functional relation at the coordinate form `coordMul q`.
  have hq := congrArg (fun Φ : Module.Dual (ZMod 3) (WGen (ZMod 3) 3) =>
    Φ (coordMul (F := ZMod 3) (qProd q))) hg
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    evAt_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hq
  calc
    (∑ i : Fin 60, g i * tensorEntryF (Z i) q) =
        ∑ i : Fin 60, g i * coordMul (F := ZMod 3) (qProd q) (Z i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [tensorEntryF_eq_coordMul]
    _ = 0 := hq

/-- The coordinate vectors of the 60 certificate points match `tensorEntryF`. -/
lemma coordVec3_eq_tensorEntry (z : Trip3) (q : Fin 64) :
    coordVec3 z q = tensorEntryF (tripleF (F := ZMod 3) z) q := by
  simp only [coordVec3, tensorEntryF_eq_coordMul]
  exact (pureData_eq_coordMul z q).symm

/-- Bundled data of a compact rank certificate.  Every field is used by
`CompactCert.isFZPD3`; in particular there are no placeholder data. -/
structure CompactCert where
  /-- The six coefficients of the representative in paper lexicographic order. -/
  αcode : Fin 6 → Nat
  /-- The 18 additional zero triples beyond the shared universal-zero points. -/
  extraData : Fin 18 → Trip3
  /-- The 18 selected quotient rows among the 22 sparse annihilators. -/
  rowSel : Fin 18 → Fin 22
  /-- Pairing table of the selected rows against the 18 extra points. -/
  qTable : Fin 18 → Fin 18 → Nat
  /-- Natural-number left inverse of the quotient pairing table. -/
  leftTable : Fin 18 → Fin 18 → Nat
  /-- The coefficient vector is nonzero, so the form is not identically zero. -/
  hne : αof αcode ≠ 0
  /-- The rank is four: the two alternating trace sums do not both vanish. -/
  hT : ¬ (Cplus (αof αcode) = 0 ∧ Cminus (αof αcode) = 0)

/-- A compact rank certificate proves positivity of its rank-four representative. -/
lemma isFZPD3_of_compactCert (ac : Fin 6 → Nat) (extra : Fin 18 → Trip3)
    (rowsel : Fin 18 → Fin 22) (qData : Fin 18 → Fin 18 → Nat)
    (leftData : Fin 18 → Fin 18 → Nat)
    (hne : αof ac ≠ 0) (hT : ¬ (Cplus (αof ac) = 0 ∧ Cminus (αof ac) = 0))
    (hz : extraZeroCheck ac extra = true)
    (hq : quotCheck extra rowsel qData = true)
    (hl : matrixLeftCheck3 leftData qData = true) :
    IsFZPD3 (αof ac) := by
  -- Assemble the 60 points: 42 shared universal zeros and 18 checked zeros.
  let Z : Fin 60 → Fin 3 → M2 (ZMod 3) :=
    fun i => tripleF (Fin.addCases newNatTriple extra i)
  have hZ : ∀ i, evalMap (coeffP3 (αof ac)) (Z i) = 0 := by
    intro i
    refine @Fin.addCases 42 18
      (fun i => evalMap (coeffP3 (αof ac)) (Z i) = 0) (fun b => ?_) (fun j => ?_) i
    · have hb : Z (Fin.castAdd 18 b) = newTripleF (F := ZMod 3) b := by
        simp only [Z, Fin.addCases_left, newTripleF]
      rw [hb]
      exact evalMap_eq_zero_of_universalZero (α := αof ac)
        (newTripleF_universalZero (F := ZMod 3) b)
    · have hj := allFin_spec hz j
      have hzero : ∀ k : Fin 4, eval3Data ac (extra j) k = 0 := by
        intro k
        exact of_decide_eq_true (allFin_spec hj k)
      have heq : Z (Fin.natAdd 42 j) = tripleF (F := ZMod 3) (extra j) := by
        simp only [Z, Fin.addCases_right]
      rw [heq]
      exact evalMap_eq_zero_of_data (ac := ac) (z := extra j) hzero
  have hcoord : LinearIndependent (ZMod 3)
      (fun i : Fin 60 => fun q : Fin 64 => tensorEntryF (Z i) q) := by
    have h := coords_linearIndependent_of_cert extra rowsel qData leftData hq hl
    have heq : (fun i : Fin 60 => coordVec3 (Fin.addCases newNatTriple extra i)) =
        (fun i : Fin 60 => fun q : Fin 64 => tensorEntryF (Z i) q) := by
      funext i q
      simp only [Z]
      exact coordVec3_eq_tensorEntry _ q
    rw [← heq]
    exact h
  have hli : LinearIndependent (ZMod 3) (fun i : Fin 60 => evAt (Z i)) :=
    evAt_linearIndependent_of_coord Z hcoord
  have hrank : rf3 (αof ac) = 4 :=
    (Zpd.FZPDM2.PaperDeg3.paper_lem_image_rank (ZMod 3) _ hne).2 hT
  have hge : 60 ≤ finrank (ZMod 3) (Ef (coeffP3 (αof ac))) :=
    finrank_Ef_ge_of_independent Z hZ hli
  have hU : finrank (ZMod 3) (Uf (coeffP3 (αof ac))) = 4 := by
    rw [← rf_eq_finrank_Uf]
    exact hrank
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq
    (Uf (coeffP3 (αof ac)))
  have hsum' : 4 + finrank (ZMod 3)
      ((Uf (coeffP3 (αof ac))).dualAnnihilator) = 64 := by
    calc
      4 + finrank (ZMod 3) ((Uf (coeffP3 (αof ac))).dualAnnihilator) =
          finrank (ZMod 3) (Uf (coeffP3 (αof ac))) +
            finrank (ZMod 3) ((Uf (coeffP3 (αof ac))).dualAnnihilator) := by rw [hU]
      _ = finrank (ZMod 3) (WGen (ZMod 3) 3) := hsum
      _ = 64 := by rw [finrank_WGen]; norm_num
  have hdual : finrank (ZMod 3)
      ((Uf (coeffP3 (αof ac))).dualAnnihilator) = 60 := by
    apply Nat.add_left_cancel (n := 4)
    calc
      4 + finrank (ZMod 3) ((Uf (coeffP3 (αof ac))).dualAnnihilator) = 64 := hsum'
      _ = 4 + 60 := by norm_num
  have hupper : finrank (ZMod 3) (Ef (coeffP3 (αof ac))) ≤ 60 := by
    rw [← hdual]
    exact Submodule.finrank_mono (Ef_le_dualAnnihilator_Uf (coeffP3 (αof ac)))
  have heq := Nat.le_antisymm hupper hge
  apply (isFZPDGen_iff_finrank_Ef (coeffP3 (αof ac))).mpr
  rw [heq, show rf (coeffP3 (αof ac)) = 4 from hrank]
  exact of_decide_eq_true rfl

/-- Positivity theorem packaged from a `CompactCert`: the three checked Boolean
certificates supply the hypotheses of `isFZPD3_of_compactCert`. -/
lemma CompactCert.isFZPD3 (c : CompactCert)
    (hz : extraZeroCheck c.αcode c.extraData = true)
    (hq : quotCheck c.extraData c.rowSel c.qTable = true)
    (hl : matrixLeftCheck3 c.leftTable c.qTable = true) :
    IsFZPD3 (αof c.αcode) :=
  isFZPD3_of_compactCert c.αcode c.extraData c.rowSel c.qTable c.leftTable
    c.hne c.hT hz hq hl

#print axioms Zpd.FzpdM2.Char3Cert.baseInv_entry
#print axioms Zpd.FzpdM2.Char3Cert.base_coord_linearIndependent
#print axioms Zpd.FzpdM2.Char3Cert.coords_linearIndependent_of_cert
#print axioms Zpd.FzpdM2.Char3Cert.isFZPD3_of_compactCert
#print axioms Zpd.FzpdM2.Char3Cert.CompactCert.isFZPD3

end Zpd.FzpdM2.Char3Cert
