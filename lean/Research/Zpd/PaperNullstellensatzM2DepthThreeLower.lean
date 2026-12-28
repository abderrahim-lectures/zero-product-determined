import Research.Zpd.PaperNullstellensatzM2DepthThreeConnectivity
import Research.Zpd.PaperNullstellensatzM2GlobalCubeSign
import Research.Zpd.PaperNullstellensatzM2ComplementScalar
import Research.Zpd.PaperNullstellensatzM2MinimalComplement

/-!
# Lower-stratum and short-expansion reductions of depth-three connectivity

A depth-three kernel vector with no inclusion-minimal detected set below the
middle cardinality has no detected set below that cardinality at all, so the
canonical top-stratum theorem applies. Thus the exact residual is the lower
minimal-detected case. At `q = 4` this is precisely the detected-three-set
case.

The file also proves connectivity for every expansion of at most two signed
cubes. Nonzero scalar multiplication preserves middle connectivity, so the
canonical arbitrary two-cube theorem handles all coefficients, including
zero. The final residual equivalence excludes both the top-only case and all
short expansions; it asserts no unproved connectivity theorem.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.DepthThreeLower

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.DepthThreeConnectivity
open Zpd.PaperM2.GlobalCubeSign

variable {F : Type*} [Field F]

/-- A detected middle-level vector has a proper lower stratum when some
inclusion-minimal detected set has cardinality below `q`. -/
def HasLowerMinimalDetected {m q : ℕ} (α : Equiv.Perm (Fin m) → F) : Prop :=
  ∃ T : Finset (Fin m), MinimalDetected α T ∧ T.card < q

/-- The exact lower-stratum depth-three connectivity predicate. -/
def LowerDepthThreeMiddleConnected (F : Type*) [Field F] (q : ℕ) : Prop :=
  ∀ α : Equiv.Perm (Fin (2 * q)) → F,
    LowMarginKernel α 3 → HasLowerMinimalDetected (q := q) α →
      MiddleConnected α q (q + 1)

/-- Without a lower minimal witness, no set below the middle cardinality is
detected: a minimal detected subset of such a set would itself be lower. -/
lemma not_detected_card_lt_of_not_hasLowerMinimalDetected
    {m q : ℕ} {α : Equiv.Perm (Fin m) → F}
    (hno : ¬ HasLowerMinimalDetected (q := q) α) {U : Finset (Fin m)}
    (hUcard : U.card < q) : ¬ Detected α U := by
  intro hUdet
  obtain ⟨T, hTU, hTmin⟩ := exists_minimalDetected_subset hUdet
  apply hno
  refine ⟨T, hTmin, ?_⟩
  exact lt_of_le_of_lt (Finset.card_le_card hTU) hUcard

/-- The top-stratum theorem discharges every vector with no lower minimal
witness. No depth-three hypothesis is needed for this implication. -/
theorem middleConnected_of_not_hasLowerMinimalDetected
    {q : ℕ} {α : Equiv.Perm (Fin (2 * q)) → F}
    (hno : ¬ HasLowerMinimalDetected (q := q) α) : MiddleConnected α q (q + 1) := by
  apply Zpd.PaperM2.CubeFiltration.middleConnected_of_not_detected_card_lt
  intro U hUcard
  exact not_detected_card_lt_of_not_hasLowerMinimalDetected hno hUcard

/-- Depth-three middle connectivity is exactly its lower minimal-detected
case; the complementary top-only case is already unconditional. -/
theorem depthThreeMiddleConnected_iff_lower {q : ℕ} :
    DepthThreeMiddleConnected F q ↔ LowerDepthThreeMiddleConnected F q := by
  constructor
  · intro h α hK _hlower
    exact h α hK
  · intro h α hK
    by_cases hlower : HasLowerMinimalDetected (q := q) α
    · exact h α hK hlower
    · exact middleConnected_of_not_hasLowerMinimalDetected hlower

/-- A detected three-set in a depth-three kernel is inclusion-minimal. -/
lemma minimalDetected_of_detected_card_eq_three
    {m : ℕ} {α : Equiv.Perm (Fin m) → F} (hK : LowMarginKernel α 3)
    {T : Finset (Fin m)} (hTcard : T.card = 3) (hTdet : Detected α T) :
    MinimalDetected α T := by
  exact Zpd.PaperM2.ComplementScalar.minimalDetected_of_card_eq_of_lowMarginKernel
    hK hTcard hTdet

/-- Every minimal detected set in a depth-three kernel has at least three
labels. -/
lemma three_le_card_of_minimalDetected
    {m : ℕ} {α : Equiv.Perm (Fin m) → F} (hK : LowMarginKernel α 3)
    {T : Finset (Fin m)} (hTmin : MinimalDetected α T) : 3 ≤ T.card := by
  by_contra hnot
  have hTcard : T.card < 3 := Nat.lt_of_not_ge hnot
  obtain ⟨σ, hσ⟩ := hTmin.1
  exact hσ (hK T hTcard σ)

/-- At middle cardinality four, a lower minimal witness is exactly a detected
three-set. -/
lemma hasLowerMinimalDetected_four_iff {α : Equiv.Perm (Fin 8) → F}
    (hK : LowMarginKernel α 3) :
    HasLowerMinimalDetected (q := 4) α ↔
      ∃ T : Finset (Fin 8), T.card = 3 ∧ Detected α T := by
  constructor
  · rintro ⟨T, hTmin, hTlt⟩
    have hTge := three_le_card_of_minimalDetected hK hTmin
    have hTcard : T.card = 3 := by omega
    exact ⟨T, hTcard, hTmin.1⟩
  · rintro ⟨T, hTcard, hTdet⟩
    have hTmin := minimalDetected_of_detected_card_eq_three hK hTcard hTdet
    have hTlt : T.card < 4 := by omega
    exact ⟨T, hTmin, hTlt⟩

/-- Connectivity in the presence of a detected three-set. -/
def RankThreeDepthThreeMiddleConnected (F : Type*) [Field F] (q : ℕ) : Prop :=
  ∀ α : Equiv.Perm (Fin (2 * q)) → F,
    LowMarginKernel α 3 →
      (∃ T : Finset (Fin (2 * q)), T.card = 3 ∧ Detected α T) →
        MiddleConnected α q (q + 1)

/-- The first non-top depth-three case, at `q = 4`, is exactly the
rank-three detected-set problem. -/
theorem depthThreeMiddleConnected_four_iff_rankThree :
    DepthThreeMiddleConnected F 4 ↔ RankThreeDepthThreeMiddleConnected F 4 := by
  constructor
  · intro h α hK hthree
    have hlower := (hasLowerMinimalDetected_four_iff hK).mpr hthree
    exact (depthThreeMiddleConnected_iff_lower.mp h) α hK hlower
  · intro h
    apply depthThreeMiddleConnected_iff_lower.mpr
    intro α hK hlower
    exact h α hK ((hasLowerMinimalDetected_four_iff hK).mp hlower)

/-- At `q ≤ 3`, depth-three vanishing itself puts the vector in the canonical
top low-margin stratum, so connectivity is unconditional. -/
theorem depthThreeMiddleConnected_of_q_le_three {q : ℕ} (hq : q ≤ 3) :
    DepthThreeMiddleConnected F q := by
  intro α hK
  apply Zpd.PaperM2.CubeFiltration.middleConnected_of_not_detected_card_lt
  intro U hUcard hUdet
  obtain ⟨σ, hσ⟩ := hUdet
  have hUthree : U.card < 3 := lt_of_lt_of_le hUcard hq
  exact hσ (hK U hUthree σ)

/-- A nonzero depth-three kernel vector has at least eight support words. -/
theorem eight_le_wordSupport_card {m : ℕ} {α : Equiv.Perm (Fin m) → F}
    (hα : α ≠ 0) (hK : LowMarginKernel α 3) : 8 ≤ (wordSupport α).card := by
  have hbound := two_pow_le_support_card_of_partSum_eq_zero hα 3 hK
  have hpow : 2 ^ 3 = 8 := by norm_num
  rw [hpow] at hbound
  exact hbound

/-- At exactly eight support words, the exponential isolation endpoint is a
detected three-set. -/
theorem exists_detected_three_of_wordSupport_card_eq_eight
    {m : ℕ} {α : Equiv.Perm (Fin m) → F}
    (hα : α ≠ 0) (hK : LowMarginKernel α 3)
    (hcard : (wordSupport α).card = 8) :
    ∃ U : Finset (Fin m), U.card = 3 ∧ Detected α U := by
  have hpow : 2 ^ 3 = 8 := by norm_num
  have hcard' : (wordSupport α).card = 2 ^ 3 := by
    rw [hpow]
    exact hcard
  exact Zpd.PaperM2.SupportEquality.exists_detected_card_eq_of_support_card_eq_two_pow
    hα 3 hcard' hK

/-- Fewer than eight support words make a depth-three kernel vector zero,
so this support range is unconditionally middle-connected. -/
theorem middleConnected_of_wordSupport_card_lt_eight {q : ℕ}
    {α : Equiv.Perm (Fin (2 * q)) → F} (hK : LowMarginKernel α 3)
    (hcard : (wordSupport α).card < 8) : MiddleConnected α q (q + 1) := by
  have hα : α = 0 := by
    by_contra hne
    have hbound := eight_le_wordSupport_card hne hK
    exact (Nat.not_le_of_gt hcard) hbound
  rw [hα]
  exact Zpd.PaperM2.SupportSurgery.middleConnected_zero

/-- Detection is invariant under multiplication by a nonzero scalar. -/
lemma detected_smul_iff_of_ne_zero {m : ℕ} {α : Equiv.Perm (Fin m) → F}
    {c : F} (hc : c ≠ 0) (U : Finset (Fin m)) :
    Detected (c • α) U ↔ Detected α U := by
  constructor
  · intro hdet
    have hinv := Zpd.PaperM2.TwoCubeConnectivity.detected_smul_of_ne_zero
      (inv_ne_zero hc) hdet
    have hvec : c⁻¹ • (c • α) = α := by
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    rwa [hvec] at hinv
  · exact Zpd.PaperM2.TwoCubeConnectivity.detected_smul_of_ne_zero hc

/-- Middle connectivity is invariant under every nonzero scalar multiple. -/
theorem middleConnected_smul_of_ne_zero {m q u : ℕ}
    {α : Equiv.Perm (Fin m) → F} {c : F} (hc : c ≠ 0)
    (hconn : MiddleConnected α q u) : MiddleConnected (c • α) q u := by
  intro T V hTcard hVcard hTdet hVdet
  have hT : Detected α T := (detected_smul_iff_of_ne_zero hc T).mp hTdet
  have hV : Detected α V := (detected_smul_iff_of_ne_zero hc V).mp hVdet
  have hpath := hconn T V hTcard hVcard hT hV
  apply Relation.ReflTransGen.mono
    (r := MiddleStep α q u) (p := MiddleStep (c • α) q u) ?_ T V hpath
  intro A B hstep
  rcases hstep with ⟨hAcard, hBcard, hAdet, hBdet, hunion⟩
  exact ⟨hAcard, hBcard, (detected_smul_iff_of_ne_zero hc A).mpr hAdet,
    (detected_smul_iff_of_ne_zero hc B).mpr hBdet, hunion⟩

/-- One signed cube term has connected detected middle graph, including when
its scalar coefficient is zero. -/
theorem middleConnected_eval {q : ℕ} (C : CubeTerm F (2 * q) 3) :
    MiddleConnected (eval C) q (q + 1) := by
  by_cases hc : C.coeff = 0
  · have hzero : eval C = 0 := by
      unfold eval
      rw [hc, zero_smul]
    rw [hzero]
    exact Zpd.PaperM2.SupportSurgery.middleConnected_zero
  · unfold eval
    apply middleConnected_smul_of_ne_zero hc
    exact Zpd.PaperM2.PartitionKernel.middleConnected_cubeVec
      (Nat.le_refl (q + 1)) C.disjoint C.base

/-- Two arbitrary signed cube terms have connected detected middle graph.
The first nonzero coefficient is factored out so the canonical theorem with
leading coefficient one applies. -/
theorem middleConnected_eval_pair {q : ℕ} (C D : CubeTerm F (2 * q) 3) :
    MiddleConnected (eval C + eval D) q (q + 1) := by
  by_cases hC : C.coeff = 0
  · have hzero : eval C = 0 := by
      unfold eval
      rw [hC, zero_smul]
    rw [hzero, zero_add]
    exact middleConnected_eval D
  · let c : F := C.coeff⁻¹ * D.coeff
    have hvec : eval C + eval D = C.coeff •
        (cubeVec (F := F) C.edges C.base +
          c • cubeVec (F := F) D.edges D.base) := by
      unfold eval c
      rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hC, one_mul]
    rw [hvec]
    apply middleConnected_smul_of_ne_zero hC
    exact Zpd.PaperM2.TwoCubeConnectivity.middleConnected_add_smul_cubeVec
      C.disjoint D.disjoint C.base D.base c

/-- Every explicit expansion of at most two signed depth-three cubes is
middle-connected. -/
theorem middleConnected_evalList_of_length_le_two {q : ℕ}
    {Cs : List (CubeTerm F (2 * q) 3)} (hlen : Cs.length ≤ 2) :
    MiddleConnected (evalList Cs) q (q + 1) := by
  cases Cs with
  | nil =>
      rw [evalList_nil]
      exact Zpd.PaperM2.SupportSurgery.middleConnected_zero
  | cons C Cs =>
      cases Cs with
      | nil =>
          rw [evalList_cons, evalList_nil, add_zero]
          exact middleConnected_eval C
      | cons D Cs =>
          cases Cs with
          | nil =>
              rw [evalList_cons, evalList_cons, evalList_nil, add_zero]
              exact middleConnected_eval_pair C D
          | cons E Cs =>
              have hlen' := hlen
              simp only [List.length_cons] at hlen'
              have hcontra : False := by omega
              exact hcontra.elim

/-- A short depth-three expansion is an explicit sum of at most two signed
cubes. -/
def ShortDepthThreeExpansion {q : ℕ} (α : Equiv.Perm (Fin (2 * q)) → F) : Prop :=
  ∃ Cs : List (CubeTerm F (2 * q) 3), Cs.length ≤ 2 ∧ α = evalList Cs

/-- If no short expansion exists, every explicit expansion has length at
least three. -/
lemma three_le_length_of_not_shortDepthThreeExpansion {q : ℕ}
    {α : Equiv.Perm (Fin (2 * q)) → F} (hlong : ¬ ShortDepthThreeExpansion α)
    {Cs : List (CubeTerm F (2 * q) 3)} (hα : α = evalList Cs) :
    3 ≤ Cs.length := by
  by_contra hnot
  have hlen : Cs.length ≤ 2 := by omega
  exact hlong ⟨Cs, hlen, hα⟩

/-- Every vector with a short depth-three expansion is middle-connected. -/
theorem middleConnected_of_shortDepthThreeExpansion {q : ℕ}
    {α : Equiv.Perm (Fin (2 * q)) → F} (hshort : ShortDepthThreeExpansion α) :
    MiddleConnected α q (q + 1) := by
  obtain ⟨Cs, hlen, rfl⟩ := hshort
  exact middleConnected_evalList_of_length_le_two hlen

/-- The sharpened residual: a lower minimal witness is present and no
representation by fewer than three signed cubes exists. -/
def LongLowerDepthThreeMiddleConnected (F : Type*) [Field F] (q : ℕ) : Prop :=
  ∀ α : Equiv.Perm (Fin (2 * q)) → F,
    LowMarginKernel α 3 → HasLowerMinimalDetected (q := q) α →
      ¬ ShortDepthThreeExpansion α → MiddleConnected α q (q + 1)

/-- Exact residual equivalence. Any remaining counterexample must have a
lower minimal detected set and every one of its explicit cube expansions
must have length at least three; all other cases are proved above. -/
theorem depthThreeMiddleConnected_iff_longLower {q : ℕ} :
    DepthThreeMiddleConnected F q ↔ LongLowerDepthThreeMiddleConnected F q := by
  constructor
  · intro h α hK _hlower _hlong
    exact h α hK
  · intro h α hK
    by_cases hshort : ShortDepthThreeExpansion α
    · exact middleConnected_of_shortDepthThreeExpansion hshort
    · by_cases hlower : HasLowerMinimalDetected (q := q) α
      · exact h α hK hlower hshort
      · exact middleConnected_of_not_hasLowerMinimalDetected hlower

end Zpd.PaperM2.DepthThreeLower
