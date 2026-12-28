import Research.Zpd.FzpdM2SupportF3Counts
import Research.Zpd.FzpdM2V0Dim

/-!
# Scalar-blind quartics of support four over `F₃`

The main result, `eq_smul_negRep_of_memV0`, classifies every scalar-blind
coefficient vector with exactly four nonzero entries as a point on one of six
explicit lines.  The proof has two independent kernel-checked parts.

* A 24-bit mask certificate scans the `C(24,4)` support sets.  It proves that
  only six supports have no singleton intersection with a contraction group.
  Scalar-blindness rules out such singleton intersections because the
  corresponding contracted coefficient would be a lone nonzero coefficient.
* For each of those six supports, a check over `3^4` coefficient tuples forces
  the alternating sign pattern `(c,-c,-c,c)` with `c ≠ 0`.

No external rank enumeration or witness data is used by this classification.
-/


open scoped BigOperators
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.V0Dim

namespace Zpd.FzpdM2.Support4

/-- Bitwise union is commutative; a named local instance keeps the audit complete. -/
local instance commutativeLor : Std.Commutative Nat.lor where
  comm a b := by rw [Nat.lor_eq, Nat.lor_eq, Nat.or_comm]

/-- Bitwise union is associative; a named local instance keeps the audit complete. -/
local instance associativeLor : Std.Associative Nat.lor where
  assoc a b c := by rw [Nat.lor_eq, Nat.lor_eq, Nat.lor_eq, Nat.lor_eq, Nat.or_assoc]

def supportMask (S : Finset (Fin 24)) : ℕ := S.fold Nat.lor 0 fun j => 2 ^ j.val

lemma testBit_supportMask (S : Finset (Fin 24)) (n : ℕ) :
    (supportMask S).testBit n = decide (∃ j ∈ S, j.val = n) := by
  induction S using Finset.induction with
  | empty =>
      simp [supportMask]
  | @insert a S ha ih =>
      rw [show supportMask (insert a S) = Nat.lor (2 ^ a.val) (supportMask S) by
        exact Finset.fold_insert ha]
      rw [Nat.lor_eq, Nat.testBit_or, Nat.testBit_two_pow, ih]
      simp only [Finset.mem_insert]
      rw [← Bool.decide_or]
      apply decide_eq_decide.mpr
      constructor
      · rintro (h | ⟨j, hj, hjn⟩)
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨j, Or.inr hj, hjn⟩
      · rintro ⟨j, hj, hjn⟩
        rcases hj with rfl | hj
        · exact Or.inl hjn
        · exact Or.inr ⟨j, hj, hjn⟩

lemma supportMask_injective : Function.Injective supportMask := by
  intro S T h
  apply Finset.ext
  intro j
  have hb := congrArg (fun n => n.testBit j.val) h
  rw [testBit_supportMask, testBit_supportMask] at hb
  have he : (∃ k ∈ S, k.val = j.val) ↔ (∃ k ∈ T, k.val = j.val) := by
    exact decide_eq_decide.mp hb
  constructor
  · intro hj
    obtain ⟨k, hk, hkj⟩ := he.mp ⟨j, hj, rfl⟩
    exact Fin.ext hkj ▸ hk
  · intro hj
    obtain ⟨k, hk, hkj⟩ := he.mpr ⟨j, hj, rfl⟩
    exact Fin.ext hkj ▸ hk

lemma land_supportMask (G S : Finset (Fin 24)) :
    Nat.land (supportMask G) (supportMask S) = supportMask (G.filter fun j => j ∈ S) := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.land_eq, Nat.testBit_and]
  rw [testBit_supportMask, testBit_supportMask, testBit_supportMask]
  simp only [Finset.mem_filter]
  rw [← Bool.decide_and]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨⟨j, hjG, hjn⟩, ⟨k, hkS, hkn⟩⟩
    have hjk : j = k := Fin.ext (hjn.trans hkn.symm)
    exact ⟨j, ⟨hjG, hjk ▸ hkS⟩, hjn⟩
  · rintro ⟨j, ⟨hjG, hjS⟩, hjn⟩
    exact ⟨⟨j, hjG, hjn⟩, ⟨j, hjS, hjn⟩⟩

def singletonMask (n : ℕ) : Bool := decide (n ≠ 0 ∧ Nat.land n (n - 1) = 0)

lemma testBit_supportMask_singleton (j : Fin 24) (n : ℕ) :
    (supportMask {j}).testBit n = decide (j.val = n) := by
  rw [testBit_supportMask]
  apply decide_eq_decide.mpr
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, han⟩
    exact ha ▸ han
  · intro hjn
    exact ⟨j, rfl, hjn⟩

lemma supportMask_singleton (j : Fin 24) : supportMask {j} = 2 ^ j.val := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [testBit_supportMask_singleton, Nat.testBit_two_pow]

lemma singletonMask_supportMask (T : Finset (Fin 24)) :
    singletonMask (supportMask T) = true ↔ T.card = 1 := by
  constructor
  · intro h
    have hp : (supportMask T).isPowerOfTwo := by
      apply Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.mp
      exact of_decide_eq_true h
    obtain ⟨k, hk⟩ := hp
    have hn : supportMask T ≠ 0 := (of_decide_eq_true h).1
    have hne : T.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, supportMask, Finset.fold_empty] at hn
      exact hn rfl
    obtain ⟨j, hj⟩ := hne
    have hb : (supportMask T).testBit j.val = true := by
      rw [testBit_supportMask]
      exact decide_eq_true ⟨j, hj, rfl⟩
    rw [hk, Nat.testBit_two_pow] at hb
    have hkj : k = j.val := of_decide_eq_true hb
    have hm : supportMask T = supportMask {j} := by
      rw [hk, hkj, supportMask_singleton]
    rw [supportMask_injective hm]
    exact Finset.card_singleton j
  · intro h
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h
    rw [supportMask_singleton]
    apply decide_eq_true
    apply Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.mpr
    exact ⟨j.val, rfl⟩


abbrev F3 := ZMod 3

def contractGroup (i : Fin 4) (r : Fin 6) : Finset (Fin 24) :=
  Finset.univ.filter fun j => redIdx i j = r

def negSupport : Fin 6 → Fin 4 → Fin 24 :=
  ![![0,1,6,7], ![2,3,12,13], ![4,5,18,19],
    ![8,9,14,15], ![10,11,20,21], ![16,17,22,23]]

def negSet (k : Fin 6) : Finset (Fin 24) :=
  {negSupport k 0, negSupport k 1, negSupport k 2, negSupport k 3}

def groupIndices : List (Fin 4 × Fin 6) :=
  (List.finRange 4).flatMap fun i => (List.finRange 6).map fun r => (i, r)

def groupMasks : List ℕ :=
  [833, 3202, 3407888, 13107232, 204808, 53252,
   77, 178, 1836032, 14682112, 229888, 28928,
   4103, 8248, 5046272, 11665408, 36352, 16832,
   262163, 524332, 4272128, 8568832, 2099968, 1049792]

lemma groupMasks_eq : groupMasks =
    groupIndices.map (fun q => supportMask (contractGroup q.1 q.2)) := by
  with_unfolding_all rfl

def noSingletonMask (n : ℕ) : Bool :=
  groupMasks.all fun g => !(singletonMask (Nat.land g n))

lemma noSingletonMask_supportMask (S : Finset (Fin 24))
    (h : ∀ (i : Fin 4) (r : Fin 6),
      ((contractGroup i r).filter (fun j => j ∈ S)).card ≠ 1) :
    noSingletonMask (supportMask S) = true := by
  unfold noSingletonMask
  rw [groupMasks_eq]
  apply List.all_eq_true.mpr
  intro gm hgm
  rw [List.mem_map] at hgm
  obtain ⟨⟨i, r⟩, _hq, rfl⟩ := hgm
  rw [land_supportMask]
  cases hs : singletonMask (supportMask ((contractGroup i r).filter fun j => j ∈ S)) with
  | false => rfl
  | true =>
      exfalso
      exact h i r ((singletonMask_supportMask _).mp hs)

lemma noSingleton_of_memV0 (α : P4c F3) (hV0 : MemV0 F3 α) :
    ∀ (i : Fin 4) (r : Fin 6),
      ((contractGroup i r).filter (fun j => j ∈ SupportF3.support4 α)).card ≠ 1 := by
  intro i r hcard
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
  have hz := (memV0_iff_contractCoeff_eq_zero α).mp hV0 i r
  change (∑ k ∈ contractGroup i r, α k) = 0 at hz
  have hjG : j ∈ contractGroup i r := by
    have hjmem : j ∈ (contractGroup i r).filter (fun j => j ∈ SupportF3.support4 α) := by
      rw [hj]
      exact Finset.mem_singleton_self j
    exact (Finset.mem_filter.mp hjmem).1
  have hsum : (∑ k ∈ contractGroup i r, α k) = α j := by
    apply Finset.sum_eq_single_of_mem j hjG
    intro b hbG hbj
    by_contra hbne
    have hbS : b ∈ SupportF3.support4 α := (SupportF3.mem_support4 α b).mpr hbne
    have hbF : b ∈ (contractGroup i r).filter (fun j => j ∈ SupportF3.support4 α) :=
      Finset.mem_filter.mpr ⟨hbG, hbS⟩
    rw [hj] at hbF
    exact hbj (Finset.mem_singleton.mp hbF)
  rw [hsum] at hz
  have hmem : j ∈ SupportF3.support4 α := by
    have hjmem : j ∈ (contractGroup i r).filter (fun j => j ∈ SupportF3.support4 α) := by
      rw [hj]
      exact Finset.mem_singleton_self j
    exact (Finset.mem_filter.mp hjmem).2
  exact (SupportF3.mem_support4 α j).mp hmem hz

def supportClassifyBool (S : Finset (Fin 24)) : Bool :=
  if noSingletonMask (supportMask S) then
    decide (∃ k : Fin 6, S = negSet k)
  else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma supportClassify_check : ∀ (S : Finset (Fin 24))
    (_hS : S ∈ (Finset.univ : Finset (Fin 24)).powersetCard 4),
    supportClassifyBool S = true := by
  letI := Finset.decidableDforallFinset
    (s := (Finset.univ : Finset (Fin 24)).powersetCard 4)
    (p := fun S _hS => supportClassifyBool S = true)
  exact of_decide_eq_true rfl

lemma support4_eq_negSet_of_memV0 (α : P4c F3)
    (hcard : (SupportF3.support4 α).card = 4) (hV0 : MemV0 F3 α) :
    ∃ k : Fin 6, SupportF3.support4 α = negSet k := by
  have hmem : SupportF3.support4 α ∈
      (Finset.univ : Finset (Fin 24)).powersetCard 4 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
  have hb := supportClassify_check (SupportF3.support4 α) hmem
  rw [supportClassifyBool, if_pos (noSingletonMask_supportMask _
    (noSingleton_of_memV0 α hV0))] at hb
  exact of_decide_eq_true hb


def negParam (k : Fin 6) (v : Fin 4 → F3) : P4c F3 := fun j =>
  if j = negSupport k 0 then v 0 else
  if j = negSupport k 1 then v 1 else
  if j = negSupport k 2 then v 2 else
  if j = negSupport k 3 then v 3 else 0

def negRep (k : Fin 6) : P4c F3 := negParam k ![1, 2, 2, 1]

lemma mem_negSet (k : Fin 6) (j : Fin 24) :
    j ∈ negSet k ↔ ∃ t : Fin 4, j = negSupport k t := by
  fin_cases k <;> fin_cases j <;> exact of_decide_eq_true rfl

lemma eq_negParam_of_support (α : P4c F3) {k : Fin 6}
    (hS : SupportF3.support4 α = negSet k) :
    α = negParam k (fun t => α (negSupport k t)) := by
  funext j
  by_cases hj : ∃ t : Fin 4, j = negSupport k t
  · obtain ⟨t, rfl⟩ := hj
    fin_cases k <;> fin_cases t <;> rfl
  · have hzero : α j = 0 := by
      by_contra hne
      have hmem : j ∈ SupportF3.support4 α := (SupportF3.mem_support4 α j).mpr hne
      rw [hS] at hmem
      exact hj ((mem_negSet k j).mp hmem)
    rw [hzero]
    simp only [negParam]
    rw [if_neg (fun h => hj ⟨0, h⟩), if_neg (fun h => hj ⟨1, h⟩),
      if_neg (fun h => hj ⟨2, h⟩), if_neg (fun h => hj ⟨3, h⟩)]

lemma negParam_classify_check : ∀ (k : Fin 6) (v : Fin 4 → F3),
    (∀ (i : Fin 4) (r : Fin 6), contractCoeff (negParam k v) i r = 0) →
    (∀ t, v t ≠ 0) →
    ∃ c : F3, c ≠ 0 ∧ negParam k v = c • negRep k := by
  exact of_decide_eq_true rfl

lemma eq_smul_negRep_of_memV0 (α : P4c F3)
    (hcard : (SupportF3.support4 α).card = 4) (hV0 : MemV0 F3 α) :
    ∃ (c : F3) (k : Fin 6), c ≠ 0 ∧ α = c • negRep k := by
  obtain ⟨k, hS⟩ := support4_eq_negSet_of_memV0 α hcard hV0
  let v : Fin 4 → F3 := fun t => α (negSupport k t)
  have hα : α = negParam k v := eq_negParam_of_support α hS
  have hv : ∀ t, v t ≠ 0 := by
    intro t
    apply (SupportF3.mem_support4 α (negSupport k t)).mp
    rw [hS]
    exact (mem_negSet k (negSupport k t)).mpr ⟨t, rfl⟩
  have hc : ∀ (i : Fin 4) (r : Fin 6), contractCoeff (negParam k v) i r = 0 := by
    rw [← hα]
    exact (memV0_iff_contractCoeff_eq_zero α).mp hV0
  obtain ⟨c, hc0, hparam⟩ := negParam_classify_check k v hc hv
  exact ⟨c, k, hc0, hα.trans hparam⟩

end Zpd.FzpdM2.Support4
