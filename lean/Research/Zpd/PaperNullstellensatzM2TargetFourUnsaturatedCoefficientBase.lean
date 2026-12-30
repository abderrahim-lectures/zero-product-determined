import Research.Zpd.PaperNullstellensatzM2TargetFourComplementDescent
import Research.Zpd.PaperNullstellensatzM2TargetFourComplementPartner
import Research.Zpd.PaperNullstellensatzM2AlternatingParity
import Research.Zpd.PaperNullstellensatzM2SeparatorTransport

/-!
# Coefficient parity data for unsaturated target-four classes

A minimal balanced five-set has a common isolated support word for itself and
its complement.  At that word, every different-scalar detected block has a
nonzero residual.  Four-sets consequently have no odd gaps and five-sets have
exactly one odd gap.  For two third-class four-sets, the two explicit
same-scalar five-set partners from P151 therefore give coefficient-level
restrictions on one and the same word.

The finite part of this module checks the resulting parity conditions on only
`2 * (5!) ^ 2` alternating words for each of the four complementary candidate
pairs.  It is a label-normalized obstruction, not a global counterexample and
not by itself an arbitrary-label exclusion theorem.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TargetFourUnsaturatedCoefficient

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.MixedRankScalar
open Zpd.PaperM2.TargetFourStratum
open Zpd.PaperM2.TargetFourThirdScalar
open Zpd.PaperM2.TargetFourFiveScalar
open Zpd.PaperM2.TargetFourComplementDescent
open Zpd.PaperM2.TargetFourComplementPartner
open Zpd.PaperM2.SupportedParityPath
open Zpd.PaperM2.RunGap

attribute [-instance] Classical.propDecidable

universe u

/-- All insertion positions of one entry.  This structural generator avoids
well-founded recursion in kernel-checked finite certificates. -/
def insertions {α : Type*} (x : α) : List α → List (List α)
  | [] => [[x]]
  | a :: l => (x :: a :: l) :: (insertions x l).map (a :: ·)

/-- A structural permutation generator. -/
def structuralPermutations {α : Type*} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (structuralPermutations xs).flatMap (insertions x)

/-- Every list occurs among the insertion positions of its first erased
entry. -/
theorem mem_insertions_erase {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]
    {x : α} : ∀ {r : List α}, x ∈ r → r ∈ insertions x (r.erase x)
  | [], h => by
    simp only [List.not_mem_nil] at h
  | a :: r, h => by
    by_cases ha : a = x
    · subst a
      rw [List.erase_cons_head]
      cases r with
      | nil => exact List.mem_singleton_self _
      | cons b l => exact List.mem_cons_self
    · have hx : x ∈ r := by
        rcases List.mem_cons.mp h with hax | hx
        · exact (ha hax.symm).elim
        · exact hx
      have ih := mem_insertions_erase hx
      rw [List.erase_cons_tail (not_beq_of_ne ha)]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, ih, rfl⟩)

/-- The structural generator contains every permutation of its input. -/
theorem mem_structuralPermutations_of_perm {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]
    {r : List α} : ∀ {l : List α}, r.Perm l → r ∈ structuralPermutations l
  | [], h => by
    have hr : r = [] := List.perm_nil.mp h
    subst r
    exact List.mem_singleton_self _
  | x :: xs, h => by
    have hxr : x ∈ r := h.mem_iff.mpr (List.mem_cons_self : x ∈ x :: xs)
    have hr' : (r.erase x).Perm xs := by
      have he := h.erase x
      simpa only [List.erase_cons_head] using he
    have hrins : r ∈ insertions x (r.erase x) := mem_insertions_erase hxr
    rw [structuralPermutations, List.mem_flatMap]
    exact ⟨r.erase x, mem_structuralPermutations_of_perm hr', hrins⟩

/-- Strict alternation of two lists, with structural recursion for kernel
computation. -/
def alternate {α : Type*} : List α → List α → List α
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => x :: y :: alternate xs ys

/-- The list in the even positions of a ten-label word. -/
def evenWord (σ : Equiv.Perm (Fin 10)) : List (Fin 10) :=
  List.ofFn fun i : Fin 5 => σ (evenPairPos i)

/-- The list in the odd positions of a ten-label word. -/
def oddWord (σ : Equiv.Perm (Fin 10)) : List (Fin 10) :=
  List.ofFn fun i : Fin 5 => σ (oddPairPos i)

/-- Alternating the even and odd position lists reconstructs the original
word. -/
theorem alternate_evenWord_oddWord (σ : Equiv.Perm (Fin 10)) :
    alternate (evenWord σ) (oddWord σ) = List.ofFn σ := by
  simp [evenWord, oddWord, List.ofFn_succ, alternate]
  decide; done

/-- Membership in the even-position list is membership in the forward parity
cover. -/
theorem mem_evenWord (σ : Equiv.Perm (Fin 10)) (x : Fin 10) :
    x ∈ evenWord σ ↔ x ∈ baseForward σ := by
  constructor
  · intro hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    apply mem_baseForward.mpr
    dsimp only [evenPairPos]
    omega; done
  · intro hx
    obtain ⟨p, rfl⟩ : ∃ p, σ p = x := ⟨σ.symm x, Equiv.apply_symm_apply σ x⟩
    have hp : p.val % 2 = 0 := mem_baseForward.mp hx
    let i : Fin 5 := ⟨p.val / 2, by omega⟩
    apply List.mem_ofFn.mpr
    refine ⟨i, ?_⟩
    congr 1
    apply Fin.ext
    dsimp only [evenPairPos, i]
    omega; done

/-- Membership in the odd-position list is membership in the odd parity
cover. -/
theorem mem_oddWord (σ : Equiv.Perm (Fin 10)) (x : Fin 10) :
    x ∈ oddWord σ ↔ x ∈ baseOdd σ := by
  constructor
  · intro hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    apply mem_baseOdd.mpr
    dsimp only [oddPairPos]
    omega; done
  · intro hx
    obtain ⟨p, rfl⟩ : ∃ p, σ p = x := ⟨σ.symm x, Equiv.apply_symm_apply σ x⟩
    have hp : p.val % 2 = 1 := mem_baseOdd.mp hx
    let i : Fin 5 := ⟨p.val / 2, by omega⟩
    apply List.mem_ofFn.mpr
    refine ⟨i, ?_⟩
    congr 1
    apply Fin.ext
    dsimp only [oddPairPos, i]
    omega; done

/-- The even-position list has no duplicate labels. -/
theorem nodup_evenWord (σ : Equiv.Perm (Fin 10)) : (evenWord σ).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j hij
  have hpos := σ.injective hij
  have hval := congrArg Fin.val hpos
  apply Fin.ext
  dsimp only [evenPairPos] at hval
  omega; done

/-- The odd-position list has no duplicate labels. -/
theorem nodup_oddWord (σ : Equiv.Perm (Fin 10)) : (oddWord σ).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j hij
  have hpos := σ.injective hij
  have hval := congrArg Fin.val hpos
  apply Fin.ext
  dsimp only [oddPairPos] at hval
  omega; done

/-- Two duplicate-free lists with the same members are permutations. -/
theorem perm_of_nodup_of_mem_iff {α : Type*} [DecidableEq α]
    {xs ys : List α} (hxs : xs.Nodup) (hys : ys.Nodup)
    (hmem : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.Perm ys :=
  (List.perm_ext_iff_of_nodup hxs hys).mpr hmem

/-- The recursive run count on `List.ofFn σ` is the canonical odd-gap count. -/
theorem oddRunCount_ofFn {m : ℕ} (T : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    oddRunCount T (List.ofFn σ) 0 = oddGapCount T σ := by
  have hnodup : (List.ofFn σ).Nodup := List.nodup_ofFn_ofInjective σ.injective
  exact (oddRunCount_eq_oddGapFrom T (List.ofFn σ) hnodup 0).trans
    (oddGapFrom_zero_ofFn T σ)

/-- At an even boundary, a nonzero residual at a detected five-set forces
exact run-cover cost seven and exactly one odd gap. -/
theorem runCover_eq_and_oddGap_eq_one_of_residual_ne_zero_of_card_five
    {F : Type*} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) {T : Finset (Fin 10)} {lam : F}
    {σ : Equiv.Perm (Fin 10)} (hTdet : Detected α T) (hTcard : T.card = 5)
    (hT : ∀ τ, partSum β T τ = lam * partSum α T τ)
    (hσ : residual α β lam σ ≠ 0) :
    runCoverBound σ T = 7 ∧ oddGapCount T σ = 1 := by
  have hlower : 7 ≤ runCoverBound σ T :=
    Zpd.PaperM2.ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
      hP hTdet hT hσ
  have hupper : runCoverBound σ T ≤ 7 := by
    have hparity := runCoverBound_le_parity σ T
    rw [hTcard] at hparity
    exact hparity
  have hbound : runCoverBound σ T = 7 := Nat.le_antisymm hupper hlower
  have hid := two_mul_runCoverBound_add_oddGapCount σ T
  rw [hTcard, hbound] at hid
  have hodd : oddGapCount T σ = 1 := by omega; done
  exact ⟨hbound, hodd⟩

/-- A common isolated support word has the local pointwise ratio, and hence a
nonzero residual at every different scalar. -/
theorem residual_ne_zero_of_isolates_of_scalar_ne
    {F : Type*} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    {V : Finset (Fin 10)} {σ : Equiv.Perm (Fin 10)} {lamV lamW : F}
    (hVisol : Isolates V σ) (hVsum : partSum α V σ ≠ 0)
    (hV : partSum β V σ = lamV * partSum α V σ) (hne : lamV ≠ lamW) :
    residual α β lamW σ ≠ 0 := by
  have hα : α σ ≠ 0 := by
    rwa [partSum_of_singleton α hVisol] at hVsum
  have hβ : β σ = lamV * α σ := by
    have heq := hV
    rwa [partSum_of_singleton β hVisol, partSum_of_singleton α hVisol] at heq
  change β σ - lamW * α σ ≠ 0
  rw [hβ]
  apply sub_ne_zero.mpr
  intro heq
  exact hne (mul_right_cancel₀ hα heq)

/-- The alternating words obtained from prescribed orders of the two balanced
label classes.  Only `2 * (5!)^2` words occur at the ten-label boundary. -/
def alternatingWords (left right : List (Fin 10)) : List (List (Fin 10)) :=
  (structuralPermutations left).flatMap fun xs =>
    (structuralPermutations right).flatMap fun ys => [alternate xs ys, alternate ys xs]

/-- The six simultaneous odd-gap conditions supplied by nonzero residuals at
one common isolated support word. -/
def goodTwoProfileWord (A C E G PE PG : Finset (Fin 10))
    (w : List (Fin 10)) : Bool :=
  (oddRunCount A w 0 == 0) && (oddRunCount C w 0 == 0) &&
    (oddRunCount E w 0 == 0) && (oddRunCount G w 0 == 0) &&
    (oddRunCount PE w 0 == 1) && (oddRunCount PG w 0 == 1)

/-- Absence of a good alternating word is checked by ordinary Boolean list
recursion. -/
def noGoodTwoProfileWord (A C E G PE PG : Finset (Fin 10))
    (left right : List (Fin 10)) : Bool :=
  (alternatingWords left right).all fun w => !(goodTwoProfileWord A C E G PE PG w)

/-- Soundness of a Boolean certificate.  The orders may be any permutations of
the two prescribed lists, and either label class may occupy the first
position. -/
theorem not_goodTwoProfileWord_of_certificate
    {A C E G PE PG : Finset (Fin 10)} {left right : List (Fin 10)}
    (hcert : noGoodTwoProfileWord A C E G PE PG left right = true)
    {xs ys : List (Fin 10)} (hxs : xs.Perm left) (hys : ys.Perm right)
    {w : List (Fin 10)} (hw : w = alternate xs ys ∨ w = alternate ys xs)
    (hA : oddRunCount A w 0 = 0) (hC : oddRunCount C w 0 = 0)
    (hE : oddRunCount E w 0 = 0) (hG : oddRunCount G w 0 = 0)
    (hPE : oddRunCount PE w 0 = 1) (hPG : oddRunCount PG w 0 = 1) : False := by
  have hwmem : w ∈ alternatingWords left right := by
    rw [alternatingWords, List.mem_flatMap]
    refine ⟨xs, mem_structuralPermutations_of_perm hxs, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨ys, mem_structuralPermutations_of_perm hys, ?_⟩
    simpa only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] using hw
  have hfalse : goodTwoProfileWord A C E G PE PG w = false := by
    have hnot := (List.all_eq_true.mp hcert) w hwmem
    cases hval : goodTwoProfileWord A C E G PE PG w with
    | false => rfl
    | true =>
      rw [hval] at hnot
      exact Bool.noConfusion hnot
  have htrue : goodTwoProfileWord A C E G PE PG w = true := by
    simp only [goodTwoProfileWord, hA, hC, hE, hG, hPE, hPG, beq_self_eq_true,
      Bool.and_self]
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

/-- **Common-word coefficient data for a fourth five-set scalar.**  In the
actual target-minimal-four configuration, let `E,G` be two third-profile
four-sets carrying `lam3`.  If a minimal five-set `V` carries a scalar distinct
from zero, `lamC`, and `lam3`, then one support word has the new pointwise
ratio, is an endpoint parity cover for `V`, has zero odd gaps on `A,C,E,G`, and
has one odd gap on each explicit third-scalar five-set partner.  The four
split-two intersections are retained for finite candidate classification. -/
theorem exists_commonWord_data_of_two_thirdProfiles_of_new_five_scalar
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T C E G V : Finset (Fin 10)} {mu lam3 lamV : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hCminβ : MinimalDetected β C) (hCcard : C.card = 4)
    (hEmin : MinimalDetected α E) (hEcard : E.card = 4)
    (hE : ∀ σ, partSum β E σ = lam3 * partSum α E σ)
    (hGmin : MinimalDetected α G) (hGcard : G.card = 4)
    (hG : ∀ σ, partSum β G σ = lam3 * partSum α G σ)
    (hVmin : MinimalDetected α V) (hVcard : V.card = 5)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hlam30 : lam3 ≠ 0) :
    ∃ lamC : F, lamC ≠ 0 ∧ MinimalDetected α C ∧
      (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
      (lam3 ≠ lamC → lamV ≠ 0 → lamV ≠ lamC → lamV ≠ lam3 →
        ∃ σ : Equiv.Perm (Fin 10), α σ ≠ 0 ∧ β σ = lamV * α σ ∧
          (V = parityCover (q := 5) σ 0 ∨ V = parityCover (q := 5) σ 5) ∧
          oddGapCount A σ = 0 ∧ oddGapCount C σ = 0 ∧
          oddGapCount E σ = 0 ∧ oddGapCount G σ = 0 ∧
          oddGapCount (Eᶜ \ (A ∩ C)) σ = 1 ∧
          oddGapCount (Gᶜ \ (A ∩ C)) σ = 1 ∧
          (A ∩ V).card = 2 ∧ (C ∩ V).card = 2 ∧
          (E ∩ V).card = 2 ∧ (G ∩ V).card = 2) := by
  have hconfig0 := hconfig
  obtain ⟨hAmin, hAcard, _hTmin, _hTcard, hAzero, _hT, _hmu, _hinter⟩ := hconfig
  obtain ⟨lamC, hlamC, hCmin, hC, hpartner⟩ :=
    exists_thirdScalar_complement_partner_of_target_minimalDetected_four
      hP hK hconfig0 hCminβ hCcard
  refine ⟨lamC, hlamC, hCmin, hC, ?_⟩
  intro hlam3C hlamV0 hlamVC hlamV3
  have hA : ∀ σ, partSum β A σ = 0 * partSum α A σ := by
    intro σ
    rw [hAzero σ, zero_mul]
  obtain ⟨σ, hVisol, _hVCisol, hVsum, _hVCsum, hend⟩ :=
    Zpd.PaperM2.AlternatingParity.exists_isolates_compl_parityEndpoint_of_minimalDetected_balanced
      (q := 5) hVcard hVmin
  have hασ : α σ ≠ 0 := by
    rwa [partSum_of_singleton α hVisol] at hVsum
  have hβσ : β σ = lamV * α σ := by
    have heq := hV σ
    rwa [partSum_of_singleton β hVisol, partSum_of_singleton α hVisol] at heq
  have hresA : residual α β 0 σ ≠ 0 :=
    residual_ne_zero_of_isolates_of_scalar_ne hVisol hVsum (hV σ) hlamV0
  have hresC : residual α β lamC σ ≠ 0 :=
    residual_ne_zero_of_isolates_of_scalar_ne hVisol hVsum (hV σ) hlamVC
  have hresE : residual α β lam3 σ ≠ 0 :=
    residual_ne_zero_of_isolates_of_scalar_ne hVisol hVsum (hV σ) hlamV3
  have hresG : residual α β lam3 σ ≠ 0 :=
    residual_ne_zero_of_isolates_of_scalar_ne hVisol hVsum (hV σ) hlamV3
  obtain ⟨hPEmin, hPEcard, _hPEsub, hPE, _hPEunique⟩ :=
    hpartner hEmin hEcard hE hlam30 hlam3C
  obtain ⟨hPGmin, hPGcard, _hPGsub, hPG, _hPGunique⟩ :=
    hpartner hGmin hGcard hG hlam30 hlam3C
  have hresPE : residual α β lam3 σ ≠ 0 := hresE
  have hresPG : residual α β lam3 σ ≠ 0 := hresG
  have hoddA : oddGapCount A σ = 0 :=
    (Zpd.PaperM2.SynchronizedCommonWord.runCover_eq_and_oddGap_eq_zero_of_residual_ne_zero_of_card_four
      (q := 5) hP hAmin.1 hAcard hA hresA).2
  have hoddC : oddGapCount C σ = 0 :=
    (Zpd.PaperM2.SynchronizedCommonWord.runCover_eq_and_oddGap_eq_zero_of_residual_ne_zero_of_card_four
      (q := 5) hP hCmin.1 hCcard hC hresC).2
  have hoddE : oddGapCount E σ = 0 :=
    (Zpd.PaperM2.SynchronizedCommonWord.runCover_eq_and_oddGap_eq_zero_of_residual_ne_zero_of_card_four
      (q := 5) hP hEmin.1 hEcard hE hresE).2
  have hoddG : oddGapCount G σ = 0 :=
    (Zpd.PaperM2.SynchronizedCommonWord.runCover_eq_and_oddGap_eq_zero_of_residual_ne_zero_of_card_four
      (q := 5) hP hGmin.1 hGcard hG hresG).2
  have hoddPE : oddGapCount (Eᶜ \ (A ∩ C)) σ = 1 :=
    (runCover_eq_and_oddGap_eq_one_of_residual_ne_zero_of_card_five
      hP hPEmin.1 hPEcard hPE hresPE).2
  have hoddPG : oddGapCount (Gᶜ \ (A ∩ C)) σ = 1 :=
    (runCover_eq_and_oddGap_eq_one_of_residual_ne_zero_of_card_five
      hP hPGmin.1 hPGcard hPG hresPG).2
  have hAV : (A ∩ V).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hAmin hVmin hAcard hVcard hne hA hV
    exact hlamV0 heq.symm
  have hCV : (C ∩ V).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hCmin hVmin hCcard hVcard hne hC hV
    exact hlamVC heq.symm
  have hEV : (E ∩ V).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hEmin hVmin hEcard hVcard hne hE hV
    exact hlamV3 heq.symm
  have hGV : (G ∩ V).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hGmin hVmin hGcard hVcard hne hG hV
    exact hlamV3 heq.symm
  exact ⟨σ, hασ, hβσ, hend, hoddA, hoddC, hoddE, hoddG, hoddPE, hoddPG,
    hAV, hCV, hEV, hGV⟩

/-- The canonical two-profile four-sets and their explicit five-set
partners. -/
def canonicalE : Finset (Fin 10) := {3, 6, 7, 8}
def canonicalG : Finset (Fin 10) := {3, 6, 7, 9}
def canonicalPE : Finset (Fin 10) := {1, 2, 4, 5, 9}
def canonicalPG : Finset (Fin 10) := {1, 2, 4, 5, 8}

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000


/-- Kernel-checked parity obstruction for the first complementary candidate
pair. -/
theorem noGoodTwoProfileWord_01689 :
    noGoodTwoProfileWord canonicalA canonicalC canonicalE canonicalG canonicalPE canonicalPG
      [0, 1, 6, 8, 9] [2, 3, 4, 5, 7] = true := by
  unfold noGoodTwoProfileWord alternatingWords structuralPermutations alternate goodTwoProfileWord
    oddRunCount canonicalA canonicalC canonicalE canonicalG canonicalPE canonicalPG
  decide; done

/-- Second candidate pair. -/
theorem noGoodTwoProfileWord_02689 :
    noGoodTwoProfileWord canonicalA canonicalC canonicalE canonicalG canonicalPE canonicalPG
      [0, 2, 6, 8, 9] [1, 3, 4, 5, 7] = true := by
  unfold noGoodTwoProfileWord alternatingWords structuralPermutations alternate goodTwoProfileWord
    oddRunCount canonicalA canonicalC canonicalE canonicalG canonicalPE canonicalPG
  decide; done

/-- Third candidate pair. -/
theorem noGoodTwoProfileWord_03489 :
    noGoodTwoProfileWord canonicalA canonicalC canonicalE canonicalG canonicalPE canonicalPG
      [0, 3, 4, 8, 9] [1, 2, 5, 6, 7] = true := by
  unfold noGoodTwoProfileWord alternatingWords structuralPermutations alternate goodTwoProfileWord
    oddRunCount canonicalA canonicalC canonicalE canonicalG canonicalPE canonicalPG
  decide; done

/-- Fourth candidate pair. -/
theorem noGoodTwoProfileWord_03589 :
    noGoodTwoProfileWord canonicalA canonicalC canonicalE canonicalG canonicalPE canonicalPG
      [0, 3, 5, 8, 9] [1, 2, 4, 6, 7] = true := by
  unfold noGoodTwoProfileWord alternatingWords structuralPermutations alternate goodTwoProfileWord
    oddRunCount canonicalA canonicalC canonicalE canonicalG canonicalPE canonicalPG
  decide; done



end Zpd.PaperM2.TargetFourUnsaturatedCoefficient

-- Restore ordinary classical computation for downstream modules.  The instance
-- removal above is needed only by the finite certificates.
attribute [instance] Classical.propDecidable
