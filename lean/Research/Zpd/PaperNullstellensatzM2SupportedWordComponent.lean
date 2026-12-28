import Research.Zpd.PaperNullstellensatzM2SupportedParityPath

/-!
# Common-cover connectors and supported-minimal connectivity

Two words related by an adjacent position transposition share an explicit
parity cover, and adjacent transpositions generate the symmetric group.  A
common-cover step gives an actual detected middle path only when both endpoint
coefficients are nonzero; an all-word chain may cross zero-support words, so no
single support component is asserted.  The remaining premise is precisely
`SupportedMinimalConnected`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.SupportedParityPath

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration

variable {q : ℕ}

/-- Two words have a common explicitly indexed parity cover. -/
def CoverShare (σ τ : Equiv.Perm (Fin (2 * q))) : Prop :=
  ∃ k l : ℕ, k ≤ q ∧ l ≤ q ∧ parityCover σ k = parityCover τ l

/-- An adjacent transposition inside a pair shifts the common-cover index by
one.  Only the selected label in that pair changes; the two stage choices
compensate for the swap. -/
lemma coverShare_mul_edgePerm_of_even {σ : Equiv.Perm (Fin (2 * q))}
    (e : Edge (2 * q)) (he : e.pos.val % 2 = 0) :
    CoverShare σ (σ * edgePerm e) := by
  let r := e.pos.val / 2
  have hr : r < q := by
    have hlt := e.lt
    dsimp only [r]
    exact by omega
  let ir : Fin q := ⟨r, hr⟩
  have hpos : e.pos = evenPairPos ir := by
    apply Fin.ext
    dsimp only [ir, evenPairPos, r]
    exact by omega
  have hsucc : e.succ = oddPairPos ir := by
    apply Fin.ext
    dsimp only [Edge.succ, ir, oddPairPos, r]
    exact by omega
  refine ⟨r, r + 1, Nat.le_of_lt hr, Nat.succ_le_of_lt hr, ?_⟩
  unfold parityCover
  apply Finset.image_congr
  intro i _hi
  by_cases hir : i.val < r
  · have hir' : i.val < r + 1 := by omega
    have hnePos : oddPairPos i ≠ e.pos := by
      intro hEq
      have hv := congrArg Fin.val hEq
      rw [hpos] at hv
      dsimp only [oddPairPos, evenPairPos] at hv
      exact by omega
    have hneSucc : oddPairPos i ≠ e.succ := by
      intro hEq
      have hv := congrArg Fin.val hEq
      rw [hsucc] at hv
      dsimp only [oddPairPos, ir] at hv
      exact by omega
    simp only [parityPos]
    rw [ite_eq_left hir, ite_eq_left hir']
    rw [Equiv.Perm.mul_apply, edgePerm_apply_of_ne e hnePos hneSucc]
  · by_cases hiEq : i = ir
    · subst i
      have hnot : ¬ r < r := Nat.lt_irrefl r
      have hlt : r < r + 1 := Nat.lt_succ_self r
      simp only [parityPos]
      rw [ite_eq_right hnot, ite_eq_left hlt]
      rw [← hpos, ← hsucc, Equiv.Perm.mul_apply, edgePerm_apply_succ]
    · have hr_lt : r < i.val := by
        have hne : i.val ≠ r := by
          intro hEq
          apply hiEq
          apply Fin.ext
          exact hEq
        exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt hir) (Ne.symm hne)
      have hnot : ¬ i.val < r := hir
      have hnot' : ¬ i.val < r + 1 := by omega
      have hnePos : evenPairPos i ≠ e.pos := by
        intro hEq
        have hv := congrArg Fin.val hEq
        rw [hpos] at hv
        dsimp only [evenPairPos] at hv
        exact by omega
      have hneSucc : evenPairPos i ≠ e.succ := by
        intro hEq
        have hv := congrArg Fin.val hEq
        rw [hsucc] at hv
        dsimp only [evenPairPos, oddPairPos] at hv
        exact by omega
      simp only [parityPos]
      rw [ite_eq_right hnot, ite_eq_right hnot']
      rw [Equiv.Perm.mul_apply, edgePerm_apply_of_ne e hnePos hneSucc]

/-- An adjacent transposition across two consecutive pairs preserves the
middle parity cover.  The two selected labels at the boundary are exchanged. -/
lemma coverShare_mul_edgePerm_of_odd {σ : Equiv.Perm (Fin (2 * q))}
    (e : Edge (2 * q)) (he : e.pos.val % 2 ≠ 0) :
    CoverShare σ (σ * edgePerm e) := by
  let r := e.pos.val / 2
  have heOne : e.pos.val % 2 = 1 := by omega
  have hr : r + 1 < q := by
    have hlt := e.lt
    dsimp only [r]
    exact by omega
  have hrq : r < q := by omega
  let ir : Fin q := ⟨r, hrq⟩
  let jr : Fin q := ⟨r + 1, hr⟩
  have hpos : e.pos = oddPairPos ir := by
    apply Fin.ext
    dsimp only [ir, oddPairPos, r]
    exact by omega
  have hsucc : e.succ = evenPairPos jr := by
    apply Fin.ext
    dsimp only [Edge.succ, jr, evenPairPos, r]
    exact by omega
  have forward : ∀ (w : Equiv.Perm (Fin (2 * q))) (i : Fin q),
      ∃ j : Fin q, w (parityPos (r + 1) i) =
        (w * edgePerm e) (parityPos (r + 1) j) := by
    intro w i
    by_cases hir' : i.val < r
    · have hiStage : i.val < r + 1 := by omega
      have hnePos : oddPairPos i ≠ e.pos := by
        intro hEq
        have hv := congrArg Fin.val hEq
        rw [hpos] at hv
        dsimp only [oddPairPos, ir] at hv
        exact by omega
      have hneSucc : oddPairPos i ≠ e.succ := by
        intro hEq
        have hv := congrArg Fin.val hEq
        rw [hsucc] at hv
        dsimp only [oddPairPos, evenPairPos, jr] at hv
        exact by omega
      refine ⟨i, ?_⟩
      simp only [parityPos]
      rw [ite_eq_left hiStage]
      rw [Equiv.Perm.mul_apply, edgePerm_apply_of_ne e hnePos hneSucc]
    · by_cases hiI : i = ir
      · subst i
        have hlt : r < r + 1 := Nat.lt_succ_self r
        have hnot : ¬ r + 1 < r + 1 := Nat.lt_irrefl (r + 1)
        refine ⟨jr, ?_⟩
        simp only [parityPos, ir, jr]
        rw [ite_eq_left hlt, ite_eq_right hnot]
        rw [← hpos, ← hsucc, Equiv.Perm.mul_apply, edgePerm_apply_succ]
      · by_cases hiJ : i = jr
        · subst i
          have hlt : r < r + 1 := Nat.lt_succ_self r
          have hnot : ¬ r + 1 < r + 1 := Nat.lt_irrefl (r + 1)
          refine ⟨ir, ?_⟩
          simp only [parityPos, ir, jr]
          rw [ite_eq_right hnot, ite_eq_left hlt]
          rw [← hpos, ← hsucc, Equiv.Perm.mul_apply, edgePerm_apply_pos]
        · have hgt : r + 1 < i.val := by
            have hneR : i.val ≠ r := by
              intro hEq
              apply hiI
              apply Fin.ext
              exact hEq
            have hneJ : i.val ≠ r + 1 := by
              intro hEq
              apply hiJ
              apply Fin.ext
              exact hEq
            exact by omega
          have hnot : ¬ i.val < r + 1 := by omega
          have hnePos : evenPairPos i ≠ e.pos := by
            intro hEq
            have hv := congrArg Fin.val hEq
            rw [hpos] at hv
            dsimp only [evenPairPos, oddPairPos, ir] at hv
            exact by omega
          have hneSucc : evenPairPos i ≠ e.succ := by
            intro hEq
            have hv := congrArg Fin.val hEq
            rw [hsucc] at hv
            dsimp only [evenPairPos, jr] at hv
            exact by omega
          refine ⟨i, ?_⟩
          simp only [parityPos]
          rw [ite_eq_right hnot]
          rw [Equiv.Perm.mul_apply, edgePerm_apply_of_ne e hnePos hneSucc]
  refine ⟨r + 1, r + 1, Nat.le_of_lt hr, Nat.le_of_lt hr, ?_⟩
  unfold parityCover
  apply Finset.ext
  intro x
  constructor
  · intro hx
    obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj⟩ := forward σ i
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩
  · intro hx
    obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj⟩ := forward (σ * edgePerm e) i
    have hdouble : (σ * edgePerm e) * edgePerm e = σ := by
      rw [mul_assoc, edgePerm_mul_self, mul_one]
    rw [hdouble] at hj
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩

/-- Every adjacent position transposition has an explicit common parity
cover, with both indices in the supported-path range. -/
lemma coverShare_mul_edgePerm (σ : Equiv.Perm (Fin (2 * q))) (e : Edge (2 * q)) :
    CoverShare σ (σ * edgePerm e) := by
  by_cases he : e.pos.val % 2 = 0
  · exact coverShare_mul_edgePerm_of_even e he
  · exact coverShare_mul_edgePerm_of_odd e he

/-- Right multiplication by any permutation connects a word to its translate
through common-cover steps.  This is the adjacent-swap generation argument. -/
lemma coverShare_path_mul_right_succ (r : ℕ)
    (σ π : Equiv.Perm (Fin (2 * (r + 1)))) :
    Relation.ReflTransGen (CoverShare (q := r + 1)) σ (σ * π) := by
  revert σ
  refine Submonoid.dense_induction
    (Set.range (fun i : Fin (2 * r + 1) => Equiv.swap i.castSucc i.succ))
    (Equiv.Perm.mclosure_swap_castSucc_succ (2 * r + 1)) ?_ ?_ ?_ π
  · intro x hx w
    obtain ⟨i, rfl⟩ := hx
    let e : Edge (2 * (r + 1)) :=
      { pos := i.castSucc
        lt := by
          have hi := i.isLt
          dsimp only [Fin.val_castSucc]
          exact by omega }
    have hepos : e.pos = i.castSucc := rfl
    have hesucc : e.succ = i.succ := by
      apply Fin.ext
      rfl
    have hedge : edgePerm e = Equiv.swap i.castSucc i.succ := by
      unfold edgePerm
      rw [hepos, hesucc]
    change Relation.ReflTransGen CoverShare w (w * Equiv.swap i.castSucc i.succ)
    rw [← hedge]
    exact Relation.ReflTransGen.single (coverShare_mul_edgePerm w e)
  · intro w
    rw [mul_one]
  · intro x y hx hy w
    rw [← mul_assoc]
    exact (hx w).trans (hy (w * x))

/-- Any two words are joined by a chain of common parity covers. -/
theorem reflTransGen_coverShare (σ τ : Equiv.Perm (Fin (2 * q))) :
    Relation.ReflTransGen (CoverShare (q := q)) σ τ := by
  cases q with
  | zero =>
      have hEq : σ = τ := by
        apply Equiv.ext
        intro x
        exact Fin.elim0 x
      subst τ
      exact Relation.ReflTransGen.refl
  | succ r =>
      have hpath := coverShare_path_mul_right_succ r (σ := σ) (π := σ⁻¹ * τ)
      rw [mul_inv_cancel_left] at hpath
      exact hpath

section MiddlePaths

variable {F : Type*} [Field F]
variable {α : Equiv.Perm (Fin (2 * q)) → F}

/-- A common-cover step between two supported words gives an actual detected
middle path between any prescribed parity covers of those words. -/
lemma middlePath_parityCover_of_coverShare {σ τ : Equiv.Perm (Fin (2 * q))}
    (hlink : CoverShare σ τ) (hσ : α σ ≠ 0) (hτ : α τ ≠ 0)
    {a b : ℕ} (ha : a ≤ q) (hb : b ≤ q) :
    Relation.ReflTransGen (MiddleStep α q (q + 1))
      (parityCover σ a) (parityCover τ b) := by
  obtain ⟨k, l, hk, hl, hEq⟩ := hlink
  have hleft : Relation.ReflTransGen (MiddleStep α q (q + 1))
      (parityCover σ a) (parityCover σ k) :=
    detected_parityCover_path_of_le σ hσ ha hk
  have hright : Relation.ReflTransGen (MiddleStep α q (q + 1))
      (parityCover τ l) (parityCover τ b) :=
    detected_parityCover_path_of_le τ hτ hl hb
  rw [← hEq] at hright
  exact hleft.trans hright

/-- In particular, supported words sharing a parity cover have their forward
parity covers in the same detected middle component. -/
lemma middlePath_baseForward_of_coverShare {σ τ : Equiv.Perm (Fin (2 * q))}
    (hlink : CoverShare σ τ) (hσ : α σ ≠ 0) (hτ : α τ ≠ 0) :
    Relation.ReflTransGen (MiddleStep α q (q + 1))
      (baseForward σ) (baseForward τ) := by
  rw [← parityCover_zero σ, ← parityCover_zero τ]
  exact middlePath_parityCover_of_coverShare hlink hσ hτ
    (Nat.zero_le q) (Nat.zero_le q)

/-- Adjacent position transposition is a detected middle connector whenever
both endpoint words have nonzero coefficients. -/
lemma middlePath_baseForward_mul_edgePerm (σ : Equiv.Perm (Fin (2 * q)))
    (e : Edge (2 * q)) (hσ : α σ ≠ 0) (hswap : α (σ * edgePerm e) ≠ 0) :
    Relation.ReflTransGen (MiddleStep α q (q + 1))
      (baseForward σ) (baseForward (σ * edgePerm e)) :=
  middlePath_baseForward_of_coverShare (coverShare_mul_edgePerm σ e) hσ hswap

/-- `A` and `B` lie below two parity covers of one supported word.  The
cardinality and detection fields make every intermediate common-superset
Johnson step detected. -/
def SupportedCoverLink (A B : Finset (Fin (2 * q))) : Prop :=
  A.card ≤ q ∧ B.card ≤ q ∧ Detected α A ∧ Detected α B ∧
    ∃ σ : Equiv.Perm (Fin (2 * q)), α σ ≠ 0 ∧
      ∃ k l : ℕ, k ≤ q ∧ l ≤ q ∧
        A ⊆ parityCover σ k ∧ B ⊆ parityCover σ l

/-- Connectivity of inclusion-minimal detected sets under supported-cover
hubs.  No connectivity is asserted here; this is the precise remaining
combinatorial premise used by the reduction below. -/
def SupportedMinimalConnected : Prop :=
  ∀ A B : Finset (Fin (2 * q)),
    MinimalDetected α A → MinimalDetected α B →
      Relation.ReflTransGen (SupportedCoverLink (q := q) (α := α)) A B

/-- The canonical balanced minimal-complement path is a supported-cover link.
This supplies concrete complement edges for `SupportedMinimalConnected`. -/
lemma supportedCoverLink_compl_of_minimalDetected_balanced
    {A : Finset (Fin (2 * q))} (hAcard : A.card = q)
    (hAmin : MinimalDetected α A) :
    SupportedCoverLink (q := q) (α := α) A Aᶜ := by
  have hminErase : ∀ a ∈ A, ¬ Detected α (A.erase a) :=
    Zpd.PaperM2.ComplementBoundary.not_detected_erase_of_minimalDetected hAmin
  obtain ⟨σ, hAisol, hCisol, hAne, hCne⟩ :=
    Zpd.PaperM2.ComplementBoundary.exists_isolates_compl_of_minimalDetected_balanced
      hAcard hAmin.1 hminErase
  have hσ : α σ ≠ 0 := by
    rw [partSum_of_singleton α hAisol] at hAne
    exact hAne
  have hCcard : Aᶜ.card = q := by
    rw [Finset.card_compl, Fintype.card_fin, hAcard]
    exact by omega
  obtain ⟨k, hk, hAk⟩ := eq_parityCover_of_positionCover_of_card σ
    (positionCover_of_isolates hAisol) hAcard
  obtain ⟨l, hl, hCl⟩ := eq_parityCover_of_positionCover_of_card σ
    (positionCover_of_isolates hCisol) hCcard
  refine ⟨Nat.le_of_eq hAcard, Nat.le_of_eq hCcard, hAmin.1, ⟨σ, hCne⟩,
    σ, hσ, k, l, hk, hl, ?_, ?_⟩
  · rw [hAk]
  · rw [hCl]

/-- All detected middle supersets of one detected set lie in one component. -/
lemma middlePath_of_common_detected_subset {A T V : Finset (Fin (2 * q))}
    (hAdet : Detected α A) (hAT : A ⊆ T) (hAV : A ⊆ V)
    (hTcard : T.card = q) (hVcard : V.card = q) :
    Relation.ReflTransGen (MiddleStep α q (q + 1)) T V := by
  have hcommon : Relation.ReflTransGen (CommonStep A q (q + 1)) T V :=
    johnsonConnected_common A T V (Nat.le_refl (q + 1)) hAT hAV hTcard hVcard
  refine Relation.ReflTransGen.mono
    (r := CommonStep A q (q + 1)) (p := MiddleStep α q (q + 1)) ?_ T V hcommon
  intro S R hSR
  rcases hSR with ⟨⟨hScard, hRcard, hunion⟩, hAS, hAR⟩
  exact ⟨hScard, hRcard, Detected.mono hAS hAdet,
    Detected.mono hAR hAdet, hunion⟩

/-- One supported-cover link joins an arbitrary middle superset of its source
set to the target parity cover. -/
lemma middlePath_of_supportedCoverLink {A B T : Finset (Fin (2 * q))}
    (hlink : SupportedCoverLink (q := q) (α := α) A B)
    (hAT : A ⊆ T) (hTcard : T.card = q) :
    ∃ σ : Equiv.Perm (Fin (2 * q)), ∃ k l : ℕ,
      k ≤ q ∧ l ≤ q ∧ B ⊆ parityCover σ l ∧ α σ ≠ 0 ∧
        Relation.ReflTransGen (MiddleStep α q (q + 1)) T (parityCover σ l) := by
  rcases hlink with ⟨hAcard, hBcard, hAdet, hBdet, σ, hσ, k, l, hk, hl, hAk, hBl⟩
  have hcommon : Relation.ReflTransGen (MiddleStep α q (q + 1)) T (parityCover σ k) :=
    middlePath_of_common_detected_subset hAdet hAT hAk hTcard (card_parityCover σ k)
  have hsupported : Relation.ReflTransGen (MiddleStep α q (q + 1))
      (parityCover σ k) (parityCover σ l) :=
    detected_parityCover_path_of_le σ hσ hk hl
  exact ⟨σ, k, l, hk, hl, hBl, hσ, hcommon.trans hsupported⟩

/-- Head induction lifts a chain of supported-cover links to arbitrary middle
supersets of its endpoints. -/
lemma middlePath_of_supportedCoverLink_chain {A B : Finset (Fin (2 * q))}
    (hpath : Relation.ReflTransGen (SupportedCoverLink (q := q) (α := α)) A B) :
    ∀ {T V : Finset (Fin (2 * q))},
      Detected α A → Detected α B → A ⊆ T → B ⊆ V →
        T.card = q → V.card = q →
          Relation.ReflTransGen (MiddleStep α q (q + 1)) T V := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro T V hAdet _hBdet hAT hAV hTcard hVcard
      exact middlePath_of_common_detected_subset hAdet hAT hAV hTcard hVcard
  | @head A C hAC hCB ih =>
      intro T V hAdet hBdet hAT hBV hTcard hVcard
      obtain ⟨σ, k, l, hk, hl, hCl, hσ, hTL⟩ :=
        middlePath_of_supportedCoverLink hAC hAT hTcard
      have hCdet : Detected α C := hAC.2.2.2.1
      have hLV : Relation.ReflTransGen (MiddleStep α q (q + 1))
          (parityCover σ l) V :=
        ih hCdet hBdet hCl hBV (card_parityCover σ l) hVcard
      exact hTL.trans hLV

/-- **Supported-minimal reduction of middle connectivity.**  It remains to
connect inclusion-minimal detected sets by parity covers of supported words;
no support surgery, zero-total decomposition, or detection-union equality is
used. -/
theorem middleConnected_of_supportedMinimalConnected
    (hconn : SupportedMinimalConnected (q := q) (α := α)) :
    MiddleConnected α q (q + 1) := by
  intro T V hTcard hVcard hTdet hVdet
  obtain ⟨A, hAT, hAmin⟩ := exists_minimalDetected_subset hTdet
  obtain ⟨B, hBV, hBmin⟩ := exists_minimalDetected_subset hVdet
  have hpath : Relation.ReflTransGen (SupportedCoverLink (q := q) (α := α)) A B :=
    hconn A B hAmin hBmin
  exact middlePath_of_supportedCoverLink_chain hpath hAmin.1 hBmin.1
    hAT hBV hTcard hVcard

end MiddlePaths

end Zpd.PaperM2.SupportedParityPath
