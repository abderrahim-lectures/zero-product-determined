import Research.Zpd.F2BatchWideSemantics

/-!
# Soundness of the batched first-valid solver

The proof never evaluates the solver.  A lane-local invariant says that after
any prefix of candidates, an unset state has no valid candidate and zero output,
while a set state stores a valid candidate from that prefix.  Thus existence of
one checked candidate is enough to prove the solver's row equations.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.Squarefree4

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Zpd.FZPDM2.F2NegCert

/-- On a full lane, `laneNot` complements the input bit. -/
lemma testBit_laneNot_of_full {full x i : Nat} (hf : full.testBit i = true) :
    (laneNot full x).testBit i = !(x.testBit i) := by
  rw [laneNot, Nat.testBit_xor, hf]
  cases x.testBit i <;> rfl

/-- Outside the full lanes, `laneNot` leaves the input bit unchanged. -/
lemma testBit_laneNot_of_not_full {full x i : Nat} (hf : full.testBit i = false) :
    (laneNot full x).testBit i = x.testBit i := by
  rw [laneNot, Nat.testBit_xor, hf]
  cases x.testBit i <;> rfl

/-- Bitwise specification of a constant-nibble row combination. -/
lemma testBit_rowCombNibble (u : Fin 16) (M : Fin 4 → Fin 4 → Nat)
    (r : Fin 4) (i : Nat) :
    (rowCombNibble u M r).testBit i =
      xorFin 4 (fun s => u.val.testBit s.val && (M s r).testBit i) := by
  rw [rowCombNibble, testBit_xorNatFin]
  apply congrArg (xorFin 4)
  funext s
  cases hs : u.val.testBit s.val <;>
    simp only [hs, Bool.false_eq_true, ↓reduceIte, ite_true, Nat.zero_testBit,
      Bool.false_and, Bool.true_and]

/-- A valid nibble is exactly a solution of all four row equations on a full
lane. -/
lemma nibbleValid_true_iff {full : Nat} {u : Fin 16} {M : Fin 4 → Fin 4 → Nat}
    {ell : Fin 4 → Nat} {i : Nat} (hf : full.testBit i = true) :
    (nibbleValid full u M ell).testBit i = true ↔
      ∀ r, (rowCombNibble u M r).testBit i = (ell r).testBit i := by
  have hdiff (x y : Nat) :
      (laneNot full (x ^^^ y)).testBit i = true ↔ x.testBit i = y.testBit i := by
    rw [testBit_laneNot_of_full hf, Nat.testBit_xor]
    cases x.testBit i <;> cases y.testBit i <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, iff_true, iff_false]
  simp only [nibbleValid, Nat.testBit_and, Bool.and_eq_true]
  rw [hdiff, hdiff, hdiff, hdiff]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ r
    fin_cases r
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro h
    exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩

/-- The solver state on one lane after processing `seen`. -/
def GoodState (full : Nat) (M : Fin 4 → Fin 4 → Nat) (ell : Fin 4 → Nat)
    (i : Nat) (seen : List (Fin 16)) (state : Nat × (Fin 4 → Nat)) : Prop :=
  (state.1.testBit i = false →
      (∀ u ∈ seen, (nibbleValid full u M ell).testBit i = false) ∧
      ∀ s, (state.2 s).testBit i = false) ∧
    (state.1.testBit i = true →
      ∃ u ∈ seen, (nibbleValid full u M ell).testBit i = true ∧
        ∀ s, (state.2 s).testBit i = u.val.testBit s.val)

/-- The empty solver state satisfies the invariant. -/
lemma goodState_nil (full : Nat) (M : Fin 4 → Fin 4 → Nat) (ell : Fin 4 → Nat)
    (i : Nat) : GoodState full M ell i [] (0, fun _ => 0) := by
  constructor
  · intro _
    exact ⟨by intro u hu; contradiction, by intro s; exact Nat.zero_testBit i⟩
  · intro h
    simp only [Nat.zero_testBit, Bool.false_eq_true] at h

/-- One candidate-processing step preserves the lane-local invariant. -/
lemma goodState_step {full : Nat} {M : Fin 4 → Fin 4 → Nat} {ell : Fin 4 → Nat}
    {i : Nat} (hf : full.testBit i = true) {seen : List (Fin 16)}
    {state : Nat × (Fin 4 → Nat)} (h : GoodState full M ell i seen state)
    (u : Fin 16) :
    GoodState full M ell i (seen ++ [u]) (chooseNibbleStep full M ell u state) := by
  rcases h with ⟨hzero, hset⟩
  by_cases hs : state.1.testBit i = true
  · obtain ⟨v, hvseen, hvvalid, hvout⟩ := hset hs
    have htake : (laneNot full state.1 &&& nibbleValid full u M ell).testBit i = false := by
      rw [Nat.testBit_and, testBit_laneNot_of_full hf, hs]
      rfl
    constructor
    · intro hfalse
      simp only [chooseNibbleStep, Nat.testBit_or, hs, Bool.true_or] at hfalse
      contradiction
    · intro _
      refine ⟨v, List.mem_append_left _ hvseen, hvvalid, ?_⟩
      intro s
      rw [← hvout s]
      cases hbit : u.val.testBit s.val <;>
        simp only [chooseNibbleStep, Nat.testBit_xor, hbit, Bool.false_eq_true,
          ↓reduceIte, ite_true, Nat.zero_testBit, htake, Bool.xor_false]
  · have hsfalse : state.1.testBit i = false := by
      cases hbit : state.1.testBit i
      · rfl
      · exact False.elim (hs hbit)
    obtain ⟨hnoseen, houtzero⟩ := hzero hsfalse
    by_cases hu : (nibbleValid full u M ell).testBit i = true
    · have htake : (laneNot full state.1 &&& nibbleValid full u M ell).testBit i = true := by
        rw [Nat.testBit_and, testBit_laneNot_of_full hf, hsfalse, hu]
        rfl
      constructor
      · intro hfalse
        simp only [chooseNibbleStep, Nat.testBit_or, hsfalse, hu,
          Bool.false_or, Bool.true_eq_false] at hfalse
      · intro _
        refine ⟨u, by simp only [List.mem_append, List.mem_singleton,
          or_true], hu, ?_⟩
        intro s
        have hzero := houtzero s
        cases hbit : u.val.testBit s.val <;>
          simp only [chooseNibbleStep, Nat.testBit_xor, hbit, Bool.false_eq_true,
            ↓reduceIte, ite_true, Nat.zero_testBit, htake, hzero, Bool.false_xor]
    · have hufalse : (nibbleValid full u M ell).testBit i = false := by
        cases hbit : (nibbleValid full u M ell).testBit i
        · rfl
        · exact False.elim (hu hbit)
      have htake : (laneNot full state.1 &&& nibbleValid full u M ell).testBit i = false := by
        rw [Nat.testBit_and, testBit_laneNot_of_full hf, hsfalse, hufalse]
        rfl
      constructor
      · intro _
        constructor
        · intro v hv
          rw [List.mem_append, List.mem_singleton] at hv
          rcases hv with hv | rfl
          · exact hnoseen v hv
          · exact hufalse
        · intro s
          have hzero := houtzero s
          cases hbit : u.val.testBit s.val <;>
            simp only [chooseNibbleStep, Nat.testBit_xor, hbit, Bool.false_eq_true,
              ↓reduceIte, ite_true, Nat.zero_testBit, htake, hzero, Bool.false_xor]
      · intro htrue
        simp only [chooseNibbleStep, Nat.testBit_or, hsfalse, hufalse,
          Bool.or_false, Bool.false_eq_true] at htrue

/-- Folding any candidate list preserves the invariant. -/
lemma goodState_foldl (full : Nat) (M : Fin 4 → Fin 4 → Nat) (ell : Fin 4 → Nat)
    (i : Nat) (hf : full.testBit i = true) (seen l : List (Fin 16))
    (state : Nat × (Fin 4 → Nat)) (h : GoodState full M ell i seen state) :
    GoodState full M ell i (seen ++ l)
      (l.foldl (fun state u => chooseNibbleStep full M ell u state) state) := by
  induction l generalizing seen state with
  | nil => simpa using h
  | cons u l ih =>
      have hstep := goodState_step hf h u
      have hfold := ih (seen ++ [u])
        (chooseNibbleStep full M ell u state) hstep
      simpa [List.foldl, List.append_assoc] using hfold

/-- On a full lane, one valid candidate makes the batched solver satisfy every
row equation. -/
lemma solveBatched_rowComb_testBit_of_valid {full : Nat} {M : Fin 4 → Fin 4 → Nat}
    {ell : Fin 4 → Nat} {i : Nat} (hf : full.testBit i = true)
    {u : Fin 16} (hu : (nibbleValid full u M ell).testBit i = true) (r : Fin 4) :
    (rowCombBatched (solveBatched full M ell) M r).testBit i = (ell r).testBit i := by
  let state := (List.finRange 16).foldl
    (fun state u => chooseNibbleStep full M ell u state) (0, fun _ => 0)
  have hg : GoodState full M ell i ([] ++ List.finRange 16) state :=
    goodState_foldl full M ell i hf [] (List.finRange 16) (0, fun _ => 0)
      (goodState_nil full M ell i)
  have hfound : state.1.testBit i = true := by
    cases hbit : state.1.testBit i with
    | true => rfl
    | false =>
        have humem : u ∈ [] ++ List.finRange 16 := by
          simp only [List.nil_append, List.mem_finRange]
        have hno := (hg.1 hbit).1 u humem
        rw [hu] at hno
        contradiction
  obtain ⟨v, hvseen, hvvalid, hvout⟩ := hg.2 hfound
  have hrows := (nibbleValid_true_iff hf).mp hvvalid r
  change (rowCombBatched state.2 M r).testBit i = (ell r).testBit i
  rw [testBit_rowCombBatched]
  rw [testBit_rowCombNibble] at hrows
  rw [← hrows]
  apply congrArg (xorFin 4)
  funext s
  rw [hvout s]

/-- A zero solver state on a lane outside the supplied mask. -/
def ZeroState (full : Nat) (i : Nat) (state : Nat × (Fin 4 → Nat)) : Prop :=
  state.1.testBit i = false ∧ ∀ s, (state.2 s).testBit i = false

/-- If both inputs are zero on a non-full lane, one solver step preserves the
zero state. -/
lemma zeroState_step {full : Nat} {M : Fin 4 → Fin 4 → Nat} {ell : Fin 4 → Nat}
    {i : Nat} (hf : full.testBit i = false)
    (hM : ∀ s r, (M s r).testBit i = false)
    (hell : ∀ r, (ell r).testBit i = false)
    {state : Nat × (Fin 4 → Nat)} (h : ZeroState full i state) (u : Fin 16) :
    ZeroState full i (chooseNibbleStep full M ell u state) := by
  have hrow (r : Fin 4) : (rowCombNibble u M r).testBit i = false := by
    rw [testBit_rowCombNibble]
    apply xorFin_eq_false
    intro s
    rw [hM s r, Bool.and_false]
  have hdiff (r : Fin 4) :
      (laneNot full (rowCombNibble u M r ^^^ ell r)).testBit i = false := by
    rw [testBit_laneNot_of_not_full hf, Nat.testBit_xor, hrow, hell]
    rfl
  have hvalid : (nibbleValid full u M ell).testBit i = false := by
    simp only [nibbleValid, Nat.testBit_and, hdiff, Bool.false_and]
  have htake : (laneNot full state.1 &&& nibbleValid full u M ell).testBit i = false := by
    rw [Nat.testBit_and, testBit_laneNot_of_not_full hf, h.1, hvalid]
    rfl
  constructor
  · simp only [chooseNibbleStep, Nat.testBit_or, h.1, hvalid, Bool.or_false]
  · intro s
    have hzero := h.2 s
    cases hbit : u.val.testBit s.val <;>
      simp only [chooseNibbleStep, Nat.testBit_xor, hbit, Bool.false_eq_true,
        ↓reduceIte, ite_true, Nat.zero_testBit, htake, hzero, Bool.xor_false]

/-- The zero-state invariant survives the complete candidate fold. -/
lemma zeroState_foldl (full : Nat) (M : Fin 4 → Fin 4 → Nat) (ell : Fin 4 → Nat)
    (i : Nat) (hf : full.testBit i = false)
    (hM : ∀ s r, (M s r).testBit i = false)
    (hell : ∀ r, (ell r).testBit i = false) (l : List (Fin 16))
    (state : Nat × (Fin 4 → Nat)) (h : ZeroState full i state) :
    ZeroState full i
      (l.foldl (fun state u => chooseNibbleStep full M ell u state) state) := by
  induction l generalizing state with
  | nil => exact h
  | cons u l ih =>
      exact ih (chooseNibbleStep full M ell u state) (zeroState_step hf hM hell h u)

/-- Solver output is zero above the supplied nonzero input lanes. -/
lemma solveBatched_testBit_of_high {full : Nat} {M : Fin 4 → Fin 4 → Nat}
    {ell : Fin 4 → Nat} {i : Nat} (hf : full.testBit i = false)
    (hM : ∀ s r, (M s r).testBit i = false)
    (hell : ∀ r, (ell r).testBit i = false) (s : Fin 4) :
    (solveBatched full M ell s).testBit i = false := by
  have hz : ZeroState full i (0, fun _ => 0) :=
    ⟨Nat.zero_testBit i, fun _ => Nat.zero_testBit i⟩
  have hfold := zeroState_foldl full M ell i hf hM hell (List.finRange 16)
    (0, fun _ => 0) hz
  exact hfold.2 s

/-- The batched solver equals the supplied right side as a natural number when
all low lanes have a valid candidate and all high input lanes vanish. -/
lemma solveBatched_rowComb_eq_of_valid {N : Nat} {M : Fin 4 → Fin 4 → Nat}
    {ell : Fin 4 → Nat}
    (hvalid : ∀ i, i < N → ∃ u : Fin 16,
      (nibbleValid (laneMask N) u M ell).testBit i = true)
    (hM : ∀ i, N ≤ i → ∀ s r, (M s r).testBit i = false)
    (hell : ∀ i, N ≤ i → ∀ r, (ell r).testBit i = false) (r : Fin 4) :
    rowCombBatched (solveBatched (laneMask N) M ell) M r = ell r := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < N
  · have hf : (laneMask N).testBit i = true := by
      rw [testBit_laneMask, decide_eq_true hi]
    obtain ⟨u, hu⟩ := hvalid i hi
    exact solveBatched_rowComb_testBit_of_valid hf hu r
  · have hi' : N ≤ i := Nat.le_of_not_gt hi
    have hf : (laneMask N).testBit i = false := by
      rw [testBit_laneMask, decide_eq_false hi]
    have hout := solveBatched_testBit_of_high hf (hM i hi') (hell i hi')
    rw [testBit_rowCombBatched]
    calc
      xorFin 4 (fun s => (solveBatched (laneMask N) M ell s).testBit i &&
          (M s r).testBit i) = false := by
        apply xorFin_eq_false
        intro s
        rw [hout s, Bool.false_and]
      _ = (ell r).testBit i := (hell i hi' r).symm

/-- Table reconstruction of one word slice; unlike `directPack`, this avoids
all generic matrix operations during kernel reduction. -/
def directPackFast (j : Fin 24) (a b d : Fin 16) : Nat :=
  packFromTable unitPackTable j a b d

/-- Table reconstruction and direct evaluation agree on every bit that
`spreadWord` can read. -/
lemma directPackFast_low (j : Fin 24) (a b d : Fin 16) (k : Fin 16) :
    (directPackFast j a b d).testBit k.val = (directPack j a b d).testBit k.val := by
  let r : Fin 4 := ⟨k.val % 4, Nat.mod_lt _ (by exact Nat.zero_lt_succ 3)⟩
  let s : Fin 4 := ⟨k.val / 4, Nat.div_lt_of_lt_mul (by
    have hk := k.isLt
    exact hk)⟩
  have hidx : 4 * s.val + r.val = k.val := by
    change 4 * (k.val / 4) + k.val % 4 = k.val
    rw [Nat.add_comm]
    exact Nat.mod_add_div k.val 4
  calc
    (directPackFast j a b d).testBit k.val =
        wordBits4 j (Z4 a.val b.val d.val (codeUnit s)) (row4 r) (col4 r) := by
      rw [← hidx, directPackFast, packFromTable_unitPackTable]
    _ = (directPack j a b d).testBit k.val := by
      rw [← hidx, directPack_spec]

/-- Replacing direct evaluation by table reconstruction leaves every spread
word unchanged. -/
lemma spreadWord_directPackFast (N c : Nat) (j : Fin 24) (a b d : Fin 16) :
    spreadWord N c (directPackFast j a b d) = spreadWord N c (directPack j a b d) := by
  unfold spreadWord
  apply congrArg (xorNatFin 16)
  funext k
  rw [directPackFast_low]

/-- Wide packing with the table-based word evaluator. -/
def packWordsWideFast (N : Nat) : (n : Nat) → (Fin n → Nat) → (Fin n → Fin 24) →
    Fin 16 → Fin 16 → Fin 16 → Nat
  | 0, _, _, _, _, _ => 0
  | n + 1, c, w, a, b, d =>
      packWordsWideFast N n (fun i => c i.castSucc) (fun i => w i.castSucc) a b d ^^^
        spreadWord N (c (Fin.last n)) (directPackFast (w (Fin.last n)) a b d)

/-- The fast and original wide word folds are definitionally equal after the
proved low-bit word equality. -/
lemma packWordsWideFast_eq (N : Nat) : ∀ (n : Nat) (c : Fin n → Nat)
    (w : Fin n → Fin 24) (a b d : Fin 16),
    packWordsWideFast N n c w a b d = packWordsWide N n c w a b d := by
  intro n
  induction n with
  | zero => intro c w a b d; rfl
  | succ n ih =>
      intro c w a b d
      rw [packWordsWideFast, packWordsWide, ih, spreadWord_directPackFast]

/-- All word slices, evaluated by the fast table reconstruction. -/
def codedPackWideFast (N : Nat) (c : Fin 24 → Nat) (a b d : Fin 16) : Nat :=
  packWordsWideFast N 24 c id a b d

/-- The supplied checker may use the fast pack without changing any bit. -/
lemma codedPackWideFast_eq (N : Nat) (c : Fin 24 → Nat) (a b d : Fin 16) :
    codedPackWideFast N c a b d = codedPackWide N c a b d := by
  exact packWordsWideFast_eq N 24 c id a b d

/-- A packed wide entry is zero outside its `N` lanes. -/
lemma wideEntry_testBit_high {N packed k i : Nat} (hi : N ≤ i) :
    (wideEntry N packed (laneMask N) k).testBit i = false := by
  rw [wideEntry, Nat.testBit_and, testBit_laneMask,
    decide_eq_false (Nat.not_lt_of_ge hi), Bool.and_false]

/-- Packed support evaluation is zero above every support's lane bound. -/
lemma rawFormBatch_testBit_high {N : Nat} {phi : Fin 256 → Nat}
    (hphi : ∀ q, phi q < 2 ^ N) (z : Fin 4 → Nat) {i : Nat} (hi : N ≤ i) :
    (rawFormBatch phi z).testBit i = false := by
  rw [rawFormBatch, testBit_xorNatFin]
  apply xorFin_eq_false
  intro q
  cases h : rawMonBit q z <;>
    simp only [h, Bool.false_eq_true, ↓reduceIte, ite_true, Nat.zero_testBit,
      testBit_high (hphi q) hi]

/-- Encode four Boolean factor bits as a numeral below sixteen. -/
def boolCode4 (v : Fin 4 → Bool) : Nat :=
  (if v 0 then 1 else 0) + (if v 1 then 2 else 0) +
    (if v 2 then 4 else 0) + (if v 3 then 8 else 0)

lemma boolCode4_lt (v : Fin 4 → Bool) : boolCode4 v < 16 := by
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
    simp only [boolCode4, h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, ite_true] <;>
    exact of_decide_eq_true rfl

lemma testBit_boolCode4 (v : Fin 4 → Bool) (s : Fin 4) :
    (boolCode4 v).testBit s.val = v s := by
  fin_cases s
  · change (boolCode4 v).testBit 0 = v 0
    cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
      simp only [boolCode4, h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, ite_true] <;>
      exact of_decide_eq_true rfl
  · change (boolCode4 v).testBit 1 = v 1
    cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
      simp only [boolCode4, h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, ite_true] <;>
      exact of_decide_eq_true rfl
  · change (boolCode4 v).testBit 2 = v 2
    cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
      simp only [boolCode4, h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, ite_true] <;>
      exact of_decide_eq_true rfl
  · change (boolCode4 v).testBit 3 = v 3
    cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;>
      simp only [boolCode4, h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, ite_true] <;>
      exact of_decide_eq_true rfl

/-- The four-bit candidate encoded by a Boolean vector. -/
def nibbleOfBools (v : Fin 4 → Bool) : Fin 16 := ⟨boolCode4 v, boolCode4_lt v⟩

lemma nibbleOfBools_testBit (v : Fin 4 → Bool) (s : Fin 4) :
    (nibbleOfBools v).val.testBit s.val = v s := by
  exact testBit_boolCode4 v s

/-- A finite Boolean predicate holds if every entry holds. -/
lemma allFin_true_of_forall_wide {n : Nat} {p : Fin n → Bool}
    (h : ∀ i, p i = true) : allFin n p = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [allFin, ih (fun i => h i.castSucc), h (Fin.last n)]
      rfl

/-- Extract one supplied row-factor vector from sixteen first-matrix tables. -/
def wideFactorAt (N : Nat) (tables : Fin 16 → Nat) (a b d : Fin 16) (s : Fin 4) : Nat :=
  wideEntry N (tables a) (laneMask N) (4 * (b.val * 16 + d.val) + s.val)

/-- The original wide check with externally supplied, rather than searched,
row factors. -/
def suppliedFactorCheckWideAt (N : Nat) (a : Fin 16) (c : Fin 24 → Nat)
    (phi : Fin 256 → Nat) (tables : Fin 16 → Nat) : Bool :=
  allFin 16 fun b => allFin 16 fun d =>
    let packed := codedPackWideFast N c a b d
    let mask := laneMask N
    let M : Fin 4 → Fin 4 → Nat := fun s r => wideEntry N packed mask (4 * r.val + s.val)
    let ell : Fin 4 → Nat := fun r => rawFormBatch phi ![a.val, b.val, d.val, codeUnit r]
    let u := wideFactorAt N tables a b d
    allFin 4 fun r => decide (rowCombBatched u M r = ell r)

/-- Supplied-factor check restricted to one `(a,b)` pair: sixteen `d` values. -/
def suppliedFactorCheckWideAtB (N : Nat) (a b : Fin 16) (c : Fin 24 → Nat)
    (phi : Fin 256 → Nat) (tables : Fin 16 → Nat) : Bool :=
  allFin 16 fun d =>
    let packed := codedPackWideFast N c a b d
    let mask := laneMask N
    let M : Fin 4 → Fin 4 → Nat := fun s r => wideEntry N packed mask (4 * r.val + s.val)
    let ell : Fin 4 → Nat := fun r => rawFormBatch phi ![a.val, b.val, d.val, codeUnit r]
    let u := wideFactorAt N tables a b d
    allFin 4 fun r => decide (rowCombBatched u M r = ell r)

/-- Recombine the sixteen second-matrix slices of one first-matrix slice. -/
theorem suppliedFactorCheckWideAt_of_b {N : Nat} {a : Fin 16} {c : Fin 24 → Nat}
    {phi : Fin 256 → Nat} {tables : Fin 16 → Nat}
    (h : ∀ b, suppliedFactorCheckWideAtB N a b c phi tables = true) :
    suppliedFactorCheckWideAt N a c phi tables = true := by
  exact allFin_true_of_forall_wide h

/-- A checked supplied factor at every triple makes the original solver-based
wide first-matrix slice true, without reducing the solver. -/
theorem batchFactorCheckWideAt_of_supplied {N : Nat} {a : Fin 16}
    {c : Fin 24 → Nat} {phi : Fin 256 → Nat} {tables : Fin 16 → Nat}
    (hphi : ∀ q, phi q < 2 ^ N)
    (h : suppliedFactorCheckWideAt N a c phi tables = true) :
    batchFactorCheckWideAt N a c phi = true := by
  apply allFin_true_of_forall_wide
  intro b
  apply allFin_true_of_forall_wide
  intro d
  let packed := codedPackWide N c a b d
  let M : Fin 4 → Fin 4 → Nat := fun s r =>
    wideEntry N packed (laneMask N) (4 * r.val + s.val)
  let ell : Fin 4 → Nat := fun r => rawFormBatch phi ![a.val, b.val, d.val, codeUnit r]
  have hsup (r : Fin 4) :
      rowCombBatched (wideFactorAt N tables a b d) M r = ell r := by
    simpa only [M, packed, ell, ← codedPackWideFast_eq] using
      (of_decide_eq_true (allFin_spec (allFin_spec (allFin_spec h b) d) r))
  apply allFin_true_of_forall_wide
  intro r
  apply decide_eq_true
  apply solveBatched_rowComb_eq_of_valid
  · intro i hi
    have hf : (laneMask N).testBit i = true := by
      rw [testBit_laneMask, decide_eq_true hi]
    let v : Fin 4 → Bool := fun s => (wideFactorAt N tables a b d s).testBit i
    let u : Fin 16 := nibbleOfBools v
    refine ⟨u, (nibbleValid_true_iff hf).mpr ?_⟩
    intro r'
    rw [testBit_rowCombNibble]
    have hb := congrArg (fun x : Nat => x.testBit i) (hsup r')
    rw [testBit_rowCombBatched] at hb
    rw [← hb]
    apply congrArg (xorFin 4)
    funext s
    rw [nibbleOfBools_testBit]
  · intro i hi s r'
    exact wideEntry_testBit_high hi
  · intro i hi r'
    exact rawFormBatch_testBit_high hphi _ hi

/-- Assemble all sixteen supplied first-matrix slices into the original wide
batch check. -/
theorem batchFactorCheckWide_of_supplied {N : Nat} {c : Fin 24 → Nat}
    {phi : Fin 256 → Nat} {tables : Fin 16 → Nat}
    (hphi : ∀ q, phi q < 2 ^ N)
    (h : ∀ a, suppliedFactorCheckWideAt N a c phi tables = true) :
    batchFactorCheckWide N c phi = true := by
  apply allFin_true_of_forall_wide
  intro a
  exact batchFactorCheckWideAt_of_supplied hphi (h a)

/-- Assemble the 256 `(a,b)` supplied slices into the original wide check. -/
theorem batchFactorCheckWide_of_suppliedB {N : Nat} {c : Fin 24 → Nat}
    {phi : Fin 256 → Nat} {tables : Fin 16 → Nat}
    (hphi : ∀ q, phi q < 2 ^ N)
    (h : ∀ a b, suppliedFactorCheckWideAtB N a b c phi tables = true) :
    batchFactorCheckWide N c phi = true := by
  apply batchFactorCheckWide_of_supplied hphi
  intro a
  exact suppliedFactorCheckWideAt_of_b (h a)

end Zpd.FZPDM2.F2NegCert
