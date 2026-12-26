import Research.Zpd.AffineRankN11MaskSound

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

namespace MaskN11

/-- A hint stores a clause database index and a unit-propagation tag. -/
structure DHint where
  id : Nat
  tag : Nat

/-- A RUP step stores its derived clause mask and its hint list. -/
structure DStep where
  target : Nat
  hints : List DHint

/-- RUP propagation where hint clause masks are obtained from `maskAt`. -/
def rupLoopD (maskAt : Nat → Nat) (A : Nat) : List DHint → Bool
  | [] => false
  | h :: hs =>
      let m := maskAt h.id
      if Nat.beq h.tag 0 then Nat.beq (m &&& A) m
      else
        let code := h.tag - 1
        if Nat.beq (m ^^^ (m &&& A)) (litBit code) then
          rupLoopD maskAt (A ||| negBit code) hs
        else false

/-- RUP check for one derived clause. -/
def rupCheckD (maskAt : Nat → Nat) (target : Nat) (hs : List DHint) : Bool :=
  rupLoopD maskAt target hs

/-- A hint index is earlier than the current database boundary. -/
def hintIdOK (cur : Nat) (h : DHint) : Bool :=
  Nat.ble 1 h.id && Nat.ble h.id cur

/-- Check all steps sequentially, updating the database boundary and requiring
the derived target to match the stored clause at the new index. -/
def checkSteps (maskAt : Nat → Nat) (cur : Nat) : List DStep → Bool
  | [] => true
  | s :: ss =>
      rupCheckD maskAt s.target s.hints &&
      s.hints.all (hintIdOK cur) &&
      Nat.beq (maskAt (cur + 1)) s.target &&
      checkSteps maskAt (cur + 1) ss

/-- The last step must derive the empty clause. -/
def lastZero : List DStep → Bool
  | [] => false
  | [s] => Nat.beq s.target 0
  | _ :: ss => lastZero ss

/-- Complete proof certificate check. -/
def checkProof (maskAt : Nat → Nat) (origMax : Nat) (steps : List DStep) : Bool :=
  checkSteps maskAt origMax steps && lastZero steps

/-- Soundness of mask lookup based RUP propagation. -/
theorem rupLoopD_sound {v : Nat → Prop} {maskAt : Nat → Nat} {A : Nat}
    {hs : List DHint}
    (hA : AllFalse v A)
    (hsat : ∀ h ∈ hs, MaskSat v (maskAt h.id))
    (hrun : rupLoopD maskAt A hs = true) : False := by
  induction hs generalizing A with
  | nil =>
      rw [rupLoopD] at hrun
      exact Bool.noConfusion hrun
  | cons h hs ih =>
      have hhead : MaskSat v (maskAt h.id) := hsat h (List.Mem.head _)
      have htail : ∀ x ∈ hs, MaskSat v (maskAt x.id) :=
        fun x hx => hsat x (List.Mem.tail _ hx)
      rw [rupLoopD] at hrun
      by_cases htag : h.tag = 0
      · have hbeq : Nat.beq h.tag 0 = true := by
          rw [Nat.beq_eq]
          exact htag
        rw [if_pos hbeq] at hrun
        have heq : (maskAt h.id &&& A) = maskAt h.id :=
          Nat.eq_of_beq_eq_true hrun
        obtain ⟨l, hbit, htrue⟩ := hhead
        exact hA l (and_eq_left_bits heq hbit) htrue
      · have hbeq : Nat.beq h.tag 0 = false := by
          cases hb : Nat.beq h.tag 0 with
          | false => rfl
          | true =>
              rw [Nat.beq_eq] at hb
              exact (htag hb).elim
        have hbeqF : ¬ (Nat.beq h.tag 0 = true) := by
          intro hb
          rw [hbeq] at hb
          exact Bool.noConfusion hb
        rw [if_neg hbeqF] at hrun
        let code := h.tag - 1
        by_cases hcond : Nat.beq (maskAt h.id ^^^ (maskAt h.id &&& A)) (litBit code) = true
        · rw [if_pos hcond] at hrun
          have heq : (maskAt h.id ^^^ (maskAt h.id &&& A)) = litBit code :=
            Nat.eq_of_beq_eq_true hcond
          have hunit := xor_and_unit_bits (m := maskAt h.id) (A := A) (c := code) heq
          have hcodeTrue : litTrue v code := by
            obtain ⟨l, hbit, htrue⟩ := hhead
            by_cases hlc : l = code
            · rw [← hlc]
              exact htrue
            · have hAlem := hunit.1 l hlc hbit
              exact (hA l hAlem htrue).elim
          have hA' : AllFalse v (A ||| negBit code) := by
            intro l hbit htrue
            rw [Nat.testBit_or] at hbit
            cases hAl : A.testBit l
            · simp only [hAl, Bool.false_or] at hbit
              have hl : l = (code ^^^ 1) := by
                unfold negBit at hbit
                exact litBit_bound hbit
              rw [hl] at htrue
              exact (litTrue_neg v code).mp htrue hcodeTrue
            · exact hA l hAl htrue
          exact ih hA' htail hrun
        · have hcondFalse :
              Nat.beq (maskAt h.id ^^^ (maskAt h.id &&& A)) (litBit code) = false := by
            cases hb : Nat.beq (maskAt h.id ^^^ (maskAt h.id &&& A)) (litBit code) with
            | false => rfl
            | true => exact (hcond hb).elim
          have hcondF :
              ¬ (Nat.beq (maskAt h.id ^^^ (maskAt h.id &&& A)) (litBit code) = true) := by
            intro hb
            rw [hcondFalse] at hb
            exact Bool.noConfusion hb
          rw [if_neg hcondF] at hrun
          exact Bool.noConfusion hrun

/-- Soundness of a single RUP check with database lookup. -/
theorem rupCheckD_sound {v : Nat → Prop} {maskAt : Nat → Nat}
    {target : Nat} {hs : List DHint}
    (hrun : rupCheckD maskAt target hs = true)
    (hsat : ∀ h ∈ hs, MaskSat v (maskAt h.id)) : MaskSat v target := by
  apply Classical.byContradiction
  intro hnot
  exact rupLoopD_sound (not_maskSat_all_false hnot) hsat hrun

/-- The last-zero check yields a step deriving the empty clause. -/
theorem lastZero_sound {steps : List DStep} (h : lastZero steps = true) :
    ∃ s, s ∈ steps ∧ s.target = 0 := by
  induction steps with
  | nil =>
      rw [lastZero] at h
      exact Bool.noConfusion h
  | cons a as ih =>
      cases as with
      | nil =>
          have h0 : Nat.beq a.target 0 = true := by
            simpa only [lastZero] using h
          exact ⟨a, List.Mem.head _, Nat.eq_of_beq_eq_true h0⟩
      | cons b bs =>
          have h' : lastZero (b :: bs) = true := by
            simpa only [lastZero] using h
          obtain ⟨s, hs, ht⟩ := ih h'
          exact ⟨s, List.Mem.tail _ hs, ht⟩

/-- Sequential soundness of the certificate checker: all derived clauses and
all database entries up to the final boundary are satisfied. -/
theorem checkSteps_sound (v : Nat → Prop) (maskAt : Nat → Nat)
    (origMax : Nat) :
    ∀ (steps : List DStep) (cur : Nat),
      (∀ id, 1 ≤ id → id ≤ cur → MaskSat v (maskAt id)) →
      checkSteps maskAt cur steps = true →
      (∀ id, 1 ≤ id → id ≤ cur + steps.length → MaskSat v (maskAt id)) ∧
      (∀ s ∈ steps, MaskSat v s.target) := by
  intro steps
  induction steps with
  | nil =>
      intro cur hInv hcheck
      constructor
      · intro id h1 hle
        have hle' : id ≤ cur := by
          simpa only [List.length_nil, Nat.add_zero] using hle
        exact hInv id h1 hle'
      · intro s hs
        cases hs
  | cons s ss ih =>
      intro cur hInv hcheck
      rw [checkSteps] at hcheck
      simp only [Bool.and_eq_true] at hcheck
      rcases hcheck with ⟨⟨⟨hrup, hidok⟩, hmask⟩, hrest⟩
      have hall := List.all_eq_true.mp hidok
      have hHintSat : ∀ h ∈ s.hints, MaskSat v (maskAt h.id) := by
        intro h hmem
        have hb := hall h hmem
        rw [hintIdOK, Bool.and_eq_true] at hb
        have h1 : 1 ≤ h.id := Nat.ble_eq.mp hb.1
        have hle : h.id ≤ cur := Nat.ble_eq.mp hb.2
        exact hInv h.id h1 hle
      have htarget : MaskSat v s.target := rupCheckD_sound hrup hHintSat
      have hmaskEq : maskAt (cur + 1) = s.target :=
        Nat.eq_of_beq_eq_true hmask
      have hInv1 : ∀ id, 1 ≤ id → id ≤ cur + 1 → MaskSat v (maskAt id) := by
        intro id hid hle
        cases Nat.lt_or_ge id (cur + 1) with
        | inl hlt =>
            exact hInv id hid (Nat.le_of_lt_succ hlt)
        | inr hge =>
            have heq : id = cur + 1 := Nat.le_antisymm hle hge
            rw [heq, hmaskEq]
            exact htarget
      obtain ⟨hInvTail, hTargetsTail⟩ := ih (cur + 1) hInv1 hrest
      constructor
      · intro id h1 hle
        have hle' : id ≤ cur + (ss.length + 1) := by
          simpa only [List.length_cons] using hle
        have hadd : cur + (ss.length + 1) = (cur + 1) + ss.length := by
          rw [← Nat.add_assoc, Nat.add_right_comm]
        exact hInvTail id h1 (hadd ▸ hle')
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | hmem
        · exact htarget
        · exact hTargetsTail t hmem

/-- Splitting a sequential check across two concatenated step lists. -/
theorem checkSteps_append (maskAt : Nat → Nat) (cur : Nat)
    (s₁ s₂ : List DStep) :
    checkSteps maskAt cur (s₁ ++ s₂) = true ↔
      checkSteps maskAt cur s₁ = true ∧
        checkSteps maskAt (cur + s₁.length) s₂ = true := by
  induction s₁ generalizing cur with
  | nil => simp [checkSteps]
  | cons s ss ih =>
      rw [List.cons_append]
      have hlen : cur + (ss.length + 1) = (cur + 1) + ss.length := by
        rw [Nat.add_comm ss.length 1, Nat.add_assoc]
      simp only [checkSteps, List.length_cons, Bool.and_eq_true, and_assoc,
        ih (cur + 1), hlen]

/-- `lastZero` of a concatenation with a nonempty right factor is the
`lastZero` of that factor. -/
theorem lastZero_append_of_nonempty (l₁ l₂ : List DStep) (h : l₂ ≠ []) :
    lastZero (l₁ ++ l₂) = lastZero l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a as ih =>
      rw [List.cons_append]
      have hne : as ++ l₂ ≠ [] := by
        cases as with
        | nil => simpa using h
        | cons d ds => simp
      cases hrest : as ++ l₂ with
      | nil => exact absurd hrest hne
      | cons c cs =>
          change lastZero (c :: cs) = lastZero l₂
          rw [← hrest]
          exact ih

/-- Soundness of the complete certificate: no assignment can satisfy all
original clauses. -/
theorem checkProof_sound {v : Nat → Prop} {maskAt : Nat → Nat}
    {origMax : Nat} {steps : List DStep}
    (hbase : ∀ id, 1 ≤ id → id ≤ origMax → MaskSat v (maskAt id))
    (hrun : checkProof maskAt origMax steps = true) : False := by
  rw [checkProof, Bool.and_eq_true] at hrun
  obtain ⟨hsteps, hlast⟩ := hrun
  obtain ⟨_, htargets⟩ :=
    checkSteps_sound v maskAt origMax steps origMax hbase hsteps
  obtain ⟨s, hmem, hzero⟩ := lastZero_sound hlast
  have hsat := htargets s hmem
  rw [hzero] at hsat
  exact maskSat_zero v hsat

end MaskN11
