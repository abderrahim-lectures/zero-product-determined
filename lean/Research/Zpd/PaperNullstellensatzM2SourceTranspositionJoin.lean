import Research.Zpd.PaperNullstellensatzM2LongJoin
import Research.Zpd.PaperNullstellensatzM2CycleLensMinimalPair

/-!
# An all-depth joining calculus for disjoint transposition blocks

Labels `0,1,2,3` carry the repaired four-variable gadget.  Every later pair
`2*j,2*j+1` carries `step (j-1) j`.  The matrix assignment is independent
of the number of blocks, so induction uses a fixed dimension buffer.
-/

open scoped BigOperators
open Matrix
open Classical

namespace Zpd.PaperM2.SourceTranspositionJoin

open Zpd.PaperM2.RepairedJoinGadget
open Zpd.PaperM2.FixedPointJoin
open Zpd.PaperM2.LongJoin

noncomputable section

variable {F : Type*} [Field F]

/-- Ordered product of matrices selected by a list of natural labels. -/
def joinEval (x : ℕ → Matrix (Fin (d + 1)) (Fin (d + 1)) F) (w : List ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
  (w.map x).prod

/-- The list form of `wordProd`, with the same head-first order. -/
theorem listProd_ofFn_eq_wordProd {M : Type*} [Monoid M] :
    ∀ (m : ℕ) (x : Fin m → M), (List.ofFn x).prod = Zpd.PaperM2.wordProd m x
  | 0, _ => rfl
  | m + 1, x => by
      rw [List.ofFn_succ]
      change x 0 * (List.ofFn (fun i => x i.succ)).prod = _
      rw [listProd_ofFn_eq_wordProd m]
      rfl

/-- A total vertex constructor; semantic hypotheses exclude the fallback. -/
def vtx (d j : ℕ) : Fin (d + 1) :=
  if hj : j < d + 1 then ⟨j, hj⟩ else 0

/-- The depth-independent matrix assignment. -/
def joinMatrix (γ : F) (d i : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
  if i = 0 then mu F (d + 1) (vtx d 0) (vtx d 0)
  else if i = 1 then
    mu F (d + 1) (vtx d 0) (vtx d 0) + γ • mu F (d + 1) (vtx d 0) (vtx d 1)
  else if i = 2 then mu F (d + 1) (vtx d 1) (vtx d 1)
  else if i = 3 then
    mu F (d + 1) (vtx d 0) (vtx d 1) + mu F (d + 1) (vtx d 1) (vtx d 1)
  else step (F := F) (vtx d (i / 2 - 1)) (vtx d (i / 2))

/-- Evaluation of a natural-label word under `joinMatrix`. -/
def evalWord (γ : F) (d : ℕ) (w : List ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
  joinEval (joinMatrix γ d) w

/-- A valid vertex is just its natural value. -/
theorem vtx_eq_of_lt {d j : ℕ} (hj : j < d + 1) : vtx d j = ⟨j, hj⟩ := by
  unfold vtx
  rw [dif_pos hj]

/-- Distinct natural bounds give distinct vertices. -/
theorem vtx_ne_vtx_of_lt {d a b : ℕ} (ha : a < d + 1) (hb : b < d + 1)
    (hab : a ≠ b) : vtx d a ≠ vtx d b := by
  rw [vtx_eq_of_lt ha, vtx_eq_of_lt hb]
  intro h
  apply hab
  exact congrArg Fin.val h

/-- Matrix units away from a vertex avoid that vertex. -/
theorem avoid_mu {d : ℕ} {a b c : Fin (d + 1)} (hac : a ≠ c) (hbc : b ≠ c) :
    Avoid c (mu F (d + 1) a b) := by
  constructor
  · intro j
    simp only [mu_apply]
    rw [if_neg]
    intro h
    exact hac h.1
  · intro i
    simp only [mu_apply]
    rw [if_neg]
    intro h
    exact hbc h.2

/-- The identity list of labels used by the construction. -/
def idWord : ℕ → List ℕ
  | 0 => [0, 1, 2, 3]
  | k + 1 => idWord k ++ [2 * (k + 2), 2 * (k + 2) + 1]

/-- The product of all adjacent transpositions in recursive form. -/
def fullWord : ℕ → List ℕ
  | 0 => [1, 0, 3, 2]
  | k + 1 => fullWord k ++ [2 * (k + 2) + 1, 2 * (k + 2)]

/-- At the minimal dimension the base assignment is the repaired tuple. -/
theorem joinMatrix_base (γ : F) (i : Fin 4) :
    joinMatrix γ 2 i.val = RepairedJoinGadget.tuple γ i := by
  fin_cases i <;>
    simp [joinMatrix, vtx_eq_of_lt, RepairedJoinGadget.tuple,
      RepairedJoinGadget.A, RepairedJoinGadget.B,
      RepairedJoinGadget.C, RepairedJoinGadget.D]

/-- Evaluation on a permutation word is the ordinary `wordEvalPm`. -/
theorem evalWord_ofFn (γ : F) (d : ℕ) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    evalWord γ d (List.ofFn (fun i => (σ i).val)) =
      Zpd.PaperM2.wordEvalPm F m (d + 1) σ (fun i => joinMatrix γ d i.val) := by
  unfold evalWord joinEval Zpd.PaperM2.wordEvalPm
  rw [← List.ofFn_comp']
  exact listProd_ofFn_eq_wordProd m (fun i => joinMatrix γ d (σ i).val)

/-- A complete word is nodup and has exactly the labels below its bound. -/
def Complete (n : ℕ) (w : List ℕ) : Prop :=
  w.Nodup ∧ ∀ i, i ∈ w ↔ i < n

/-- Completeness forces the expected length. -/
theorem Complete.length {n : ℕ} {w : List ℕ} (hw : Complete n w) : w.length = n := by
  have hrange : w.toFinset = Finset.range n := by
    ext i
    rw [List.mem_toFinset, Finset.mem_range]
    exact hw.2 i
  have hcard := List.toFinset_card_of_nodup hw.1
  rw [hrange, Finset.card_range] at hcard
  exact hcard.symm

/-- Every complete natural-label word is the value list of a permutation. -/
theorem Complete.exists_perm {n : ℕ} {w : List ℕ} (hw : Complete n w) :
    ∃ σ : Equiv.Perm (Fin n), w = List.ofFn (fun i => (σ i).val) := by
  have hlen : w.length = n := hw.length
  let f : Fin n → Fin n := fun i =>
    ⟨w.get (Fin.cast hlen.symm i),
      (hw.2 _).mp (List.get_mem w (Fin.cast hlen.symm i))⟩
  have hinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have hget : w.get (Fin.cast hlen.symm i) = w.get (Fin.cast hlen.symm j) :=
      congrArg Fin.val hij
    have hidx := hw.1.get_inj_iff.mp hget
    exact congrArg Fin.val ((Fin.cast_injective hlen.symm) hidx)
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((hw.2 x.val).mpr x.isLt)
    refine ⟨Fin.cast hlen i, Fin.ext ?_⟩
    simpa [f] using hi
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨σ, ?_⟩
  symm
  apply List.ext_get (by simp [hlen])
  intro j hj₁ hj₂
  rw [List.get_ofFn]
  have hj : j < n := by simpa using hj₁
  change (f ⟨j, hj⟩).val = w.get ⟨j, hj₂⟩
  rfl

/-- The over-approximating language of nonzero joining words. -/
def Allowed : ℕ → List ℕ → Prop
  | 0, w => w = [0, 1, 2, 3] ∨ w = [0, 1, 3, 2] ∨ w = [1, 0, 3, 2]
  | k + 1, w => ∃ p, Allowed k p ∧
      (w = p ++ [2 * (k + 2), 2 * (k + 2) + 1] ∨
       w = p ++ [2 * (k + 2) + 1, 2 * (k + 2)])

/-- The identity word belongs to the language. -/
theorem allowed_idWord : ∀ k, Allowed k (idWord k)
  | 0 => Or.inl rfl
  | k + 1 => ⟨idWord k, allowed_idWord k, Or.inl rfl⟩

/-- The full transposition product belongs to the language. -/
theorem allowed_fullWord : ∀ k, Allowed k (fullWord k)
  | 0 => Or.inr (Or.inr rfl)
  | k + 1 => ⟨fullWord k, allowed_fullWord k, Or.inr rfl⟩

/-- Vertex zero needs no dimension hypothesis. -/
theorem vtx_zero (d : ℕ) : vtx d 0 = 0 := by
  rw [vtx_eq_of_lt (Nat.zero_lt_succ d)]
  rfl

/-- Vertex one exists in every dimension used by the base gadget. -/
theorem vtx_one {d : ℕ} (hd : 2 ≤ d) : vtx d 1 = 1 := by
  have hlt : 1 < d + 1 := by omega
  rw [vtx_eq_of_lt hlt]
  apply Fin.ext
  exact (Nat.mod_eq_of_lt hlt).symm

/-- The arbitrary-dimension form of the four-label vanishing theorem. -/
theorem base_wordEval_eq_zero (γ : F) {d : ℕ} (hd : 2 ≤ d)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ ≠ 1)
    (hρ : σ ≠ RepairedJoinGadget.rho) (hη : σ ≠ RepairedJoinGadget.lens) :
    Zpd.PaperM2.wordEvalPm F 4 (d + 1) σ (fun i => joinMatrix γ d i.val) = 0 := by
  have hd0 : d ≠ 0 := by omega
  obtain ⟨j, rfl⟩ := RepairedJoinGadget.perm4_bijective.2 σ
  fin_cases j <;>
    simp [Zpd.PaperM2.wordEvalPm, Zpd.PaperM2.wordProd, joinMatrix,
      vtx_zero, vtx_one hd, hd0, mu_mul, mul_add, add_mul, smul_add, smul_smul,
      mul_assoc, Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4,
      RepairedJoinGadget.perm4_zero, RepairedJoinGadget.perm4_one,
      RepairedJoinGadget.perm4_seven] at hσ hρ hη ⊢

/-- The identity value list is the base identity word. -/
theorem ofFn_identity_four :
    List.ofFn (fun i => ((1 : Equiv.Perm (Fin 4)) i).val) = idWord 0 := by
  exact of_decide_eq_true rfl

/-- The value list of `rho` is the base full word. -/
theorem ofFn_rho_four :
    List.ofFn (fun i => (RepairedJoinGadget.rho i).val) = fullWord 0 := by
  exact of_decide_eq_true rfl

/-- The value list of `lens` is the other base language word. -/
theorem ofFn_lens_four :
    List.ofFn (fun i => (RepairedJoinGadget.lens i).val) = [0, 1, 3, 2] := by
  exact of_decide_eq_true rfl

/-- Every nonzero complete four-label word lies in the base language. -/
theorem allowed_zero_of_eval_ne_zero (γ : F) {d : ℕ} (hd : 2 ≤ d)
    {w : List ℕ} (hw : Complete 4 w) (hprod : evalWord γ d w ≠ 0) : Allowed 0 w := by
  obtain ⟨σ, rfl⟩ := hw.exists_perm
  by_cases hσ : σ = 1
  · subst σ
    exact Or.inl ofFn_identity_four
  by_cases hρ : σ = RepairedJoinGadget.rho
  · subst σ
    exact Or.inr (Or.inr ofFn_rho_four)
  by_cases hη : σ = RepairedJoinGadget.lens
  · subst σ
    exact Or.inr (Or.inl ofFn_lens_four)
  exfalso
  apply hprod
  rw [evalWord_ofFn]
  exact base_wordEval_eq_zero γ hd σ hσ hρ hη

/-- Every old matrix avoids the vertex introduced by the newest pair. -/
theorem avoid_joinMatrix (γ : F) {d h i : ℕ} (hh : 2 ≤ h) (hd : h ≤ d)
    (hi : i < 2 * h) : Avoid (vtx d h) (joinMatrix γ d i) := by
  have hh0 : 0 < d + 1 := by omega
  have hh1 : 1 < d + 1 := by omega
  have hhd : h < d + 1 := by omega
  have h0 : vtx d 0 ≠ vtx d h := vtx_ne_vtx_of_lt hh0 hhd (by omega)
  have h1 : vtx d 1 ≠ vtx d h := vtx_ne_vtx_of_lt hh1 hhd (by omega)
  unfold joinMatrix
  split_ifs with hi0 hi1 hi2 hi3
  · exact avoid_mu h0 h0
  · exact avoid_add (avoid_mu h0 h0) (avoid_smul γ (avoid_mu h0 h1))
  · exact avoid_mu h1 h1
  · exact avoid_add (avoid_mu h0 h1) (avoid_mu h1 h1)
  · have hj : i / 2 < h := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2)).mpr
      exact by omega
    have hj0 : i / 2 - 1 < d + 1 := by omega
    have hj1 : i / 2 < d + 1 := by omega
    have hja : vtx d (i / 2 - 1) ≠ vtx d h :=
      vtx_ne_vtx_of_lt hj0 hhd (by omega)
    have hjb : vtx d (i / 2) ≠ vtx d h :=
      vtx_ne_vtx_of_lt hj1 hhd (by omega)
    exact avoid_add (avoid_mu hja hjb) (avoid_mu hjb hjb)

/-- The first label of the newest pair carries its connector. -/
theorem joinMatrix_firstNew (γ : F) (d h : ℕ) (hh : 2 ≤ h) :
    joinMatrix γ d (2 * h) = step (F := F) (vtx d (h - 1)) (vtx d h) := by
  have hdiv : 2 * h / 2 = h := by
    exact Nat.mul_div_right h (by omega)
  simp [joinMatrix, hdiv, show 2 * h ≠ 0 by omega,
    show 2 * h ≠ 1 by omega, show 2 * h ≠ 2 by omega,
    show 2 * h ≠ 3 by omega]

/-- The second label of the newest pair carries the same connector. -/
theorem joinMatrix_secondNew (γ : F) (d h : ℕ) (hh : 2 ≤ h) :
    joinMatrix γ d (2 * h + 1) = step (F := F) (vtx d (h - 1)) (vtx d h) := by
  have hdiv : (2 * h + 1) / 2 = h := by
    rw [Nat.mul_add_div (by omega : 0 < 2)]
    have hzero : 1 / 2 = 0 := by exact of_decide_eq_true rfl
    rw [hzero, add_zero]
  simp [joinMatrix, hdiv, show h ≠ 0 by omega, show 2 * h + 1 ≠ 0 by omega,
    show 2 * h + 1 ≠ 1 by omega, show 2 * h + 1 ≠ 2 by omega,
    show 2 * h + 1 ≠ 3 by omega]

/-- A nonempty product of old matrices avoids the newest vertex. -/
theorem avoid_evalWord_cons (γ : F) {d h : ℕ} (hh : 2 ≤ h) (hd : h ≤ d) :
    ∀ (a : ℕ) (p : List ℕ), (∀ i ∈ a :: p, i < 2 * h) →
      Avoid (vtx d h) (evalWord γ d (a :: p))
  | a, [], hb => by
      change Avoid (vtx d h) (joinMatrix γ d a * 1)
      rw [mul_one]
      exact avoid_joinMatrix γ hh hd (hb a (by simp))
  | a, b :: p, hb => by
      change Avoid (vtx d h) (joinMatrix γ d a * evalWord γ d (b :: p))
      apply avoid_mul
      · exact avoid_joinMatrix γ hh hd (hb a (by simp))
      · exact avoid_evalWord_cons γ hh hd b p (fun i hi => hb i (by simp [hi]))

/-- Complete old words are nonempty and their products avoid the new vertex. -/
theorem avoid_evalWord_of_complete (γ : F) {d h : ℕ} (hh : 2 ≤ h) (hd : h ≤ d)
    {w : List ℕ} (hw : Complete (2 * h) w) : Avoid (vtx d h) (evalWord γ d w) := by
  have hne : w ≠ [] := by
    intro hnil
    subst w
    have hmem := (hw.2 0).mpr (by omega : 0 < 2 * h)
    simpa using hmem
  cases w with
  | nil => exact (hne rfl).elim
  | cons a p =>
      exact avoid_evalWord_cons γ hh hd a p (fun i hi => (hw.2 i).mp hi)

/-- Separate labels older than `2*h` from the two new Boolean labels. -/
def splitNew (h i : ℕ) : ℕ ⊕ Bool :=
  if i < 2 * h then Sum.inl i else Sum.inr (if i = 2 * h + 1 then true else false)

/-- Reassemble old and new labels, with `false` first and `true` second. -/
def unsplitNew (h : ℕ) : ℕ ⊕ Bool → ℕ
  | Sum.inl i => i
  | Sum.inr false => 2 * h
  | Sum.inr true => 2 * h + 1

/-- Splitting followed by reassembly is the identity on every valid label. -/
theorem unsplit_splitNew_of_lt {h i : ℕ} (hi : i < 2 * (h + 1)) :
    unsplitNew h (splitNew h i) = i := by
  by_cases hold : i < 2 * h
  · simp [splitNew, unsplitNew, hold]
  · have hcases : i = 2 * h ∨ i = 2 * h + 1 := by omega
    rcases hcases with rfl | rfl <;> simp [splitNew, unsplitNew, hold]

/-- The first new label is mapped to `false`. -/
theorem splitNew_first (h : ℕ) (hh : 2 ≤ h) :
    splitNew h (2 * h) = Sum.inr false := by
  simp [splitNew, show ¬2 * h < 2 * h by omega,
    show 2 * h ≠ 2 * h + 1 by omega]

/-- The second new label is mapped to `true`. -/
theorem splitNew_second (h : ℕ) (hh : 2 ≤ h) :
    splitNew h (2 * h + 1) = Sum.inr true := by
  simp [splitNew, show ¬2 * h + 1 < 2 * h by omega]

/-- An old label in the split word comes from exactly that old natural label. -/
theorem mem_inl_splitNew {h a : ℕ} {w : List ℕ}
    (ha : Sum.inl a ∈ w.map (splitNew h)) : a ∈ w ∧ a < 2 * h := by
  obtain ⟨i, hi, heq⟩ := List.mem_map.mp ha
  by_cases hold : i < 2 * h
  · simp [splitNew, hold] at heq
    subst i
    exact ⟨hi, hold⟩
  · simp [splitNew, hold] at heq

/-- The split matrices agree with the original matrix assignment. -/
theorem blockMatrix_splitNew (γ : F) {d h i : ℕ} (hh : 2 ≤ h)
    (hi : i < 2 * (h + 1)) :
    blockMatrix (joinMatrix γ d)
      (boolJoinMatrix (step (F := F) (vtx d (h - 1)) (vtx d h))
        (step (F := F) (vtx d (h - 1)) (vtx d h)))
      (splitNew h i) = joinMatrix γ d i := by
  by_cases hold : i < 2 * h
  · simp [splitNew, blockMatrix, hold]
  · have hcases : i = 2 * h ∨ i = 2 * h + 1 := by omega
    rcases hcases with rfl | rfl
    · rw [splitNew_first h hh]
      exact (joinMatrix_firstNew γ d h hh).symm
    · rw [splitNew_second h hh]
      exact (joinMatrix_secondNew γ d h hh).symm

/-- The old/new block product is the original joining evaluation. -/
theorem blockProd_splitNew (γ : F) {d h : ℕ} (hh : 2 ≤ h)
    {w : List ℕ} (hw : Complete (2 * (h + 1)) w) :
    blockProd (joinMatrix γ d)
      (boolJoinMatrix (step (F := F) (vtx d (h - 1)) (vtx d h))
        (step (F := F) (vtx d (h - 1)) (vtx d h)))
      (w.map (splitNew h)) = evalWord γ d w := by
  unfold blockProd evalWord joinEval
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  exact blockMatrix_splitNew γ hh ((hw.2 i).mp hi)

/-- A local old-avoidance hypothesis is enough for the old/new decomposition. -/
theorem exists_old_prefix_new_suffix_on {α β : Type*} {d : ℕ} {b : Fin d}
    {x : α → Matrix (Fin d) (Fin d) F}
    {y : β → Matrix (Fin d) (Fin d) F}
    {w : List (α ⊕ β)}
    (hOld : ∀ a, Sum.inl a ∈ w → Avoid b (x a))
    (hNew : ∀ c, ColumnSupport b (y c))
    (hprod : blockProd x y w ≠ 0) :
    ∃ P : List α, ∃ N : List β,
      w = P.map Sum.inl ++ N.map Sum.inr ∧
      blockProd x y w = (P.map x).prod * (N.map y).prod := by
  induction w with
  | nil =>
      refine ⟨[], [], rfl, ?_⟩
      change (1 : Matrix (Fin d) (Fin d) F) = 1 * 1
      rw [mul_one]
  | cons z zs ih =>
      have htail : blockProd x y zs ≠ 0 := by
        intro hz
        apply hprod
        change blockMatrix x y z * blockProd x y zs = 0
        rw [hz, mul_zero]
      have hOldTail : ∀ a, Sum.inl a ∈ zs → Avoid b (x a) := by
        intro a ha
        exact hOld a (List.mem_cons_of_mem z ha)
      obtain ⟨P, N, hsplit, hprodTail⟩ := ih hOldTail htail
      cases z with
      | inl a =>
          refine ⟨a :: P, N, ?_, ?_⟩
          · rw [hsplit]
            rfl
          · change x a * blockProd x y zs = ((a :: P).map x).prod * (N.map y).prod
            rw [hprodTail]
            change x a * ((P.map x).prod * (N.map y).prod) =
              (x a * (P.map x).prod) * (N.map y).prod
            rw [mul_assoc]
      | inr c =>
          have hP : P = [] := by
            cases P with
            | nil => rfl
            | cons a P =>
                exfalso
                apply hprod
                change y c * blockProd x y zs = 0
                rw [hprodTail]
                change y c * ((x a * (P.map x).prod) * (N.map y).prod) = 0
                have haZs : Sum.inl a ∈ zs := by
                  rw [hsplit]
                  exact List.mem_append_left _ (by simp)
                have ha : Avoid b (x a) := hOld a (List.mem_cons_of_mem (Sum.inr c) haZs)
                have hzero : y c * x a = 0 :=
                  mul_eq_zero_of_columnSupport_of_avoid (hNew c) ha
                rw [← mul_assoc, ← mul_assoc, hzero, zero_mul, zero_mul]
          subst P
          refine ⟨[], c :: N, ?_, ?_⟩
          · rw [hsplit]
            rfl
          · change y c * blockProd x y zs = (1 : Matrix (Fin d) (Fin d) F) *
              ((y c * (N.map y).prod))
            rw [hprodTail]
            change y c * ((1 : Matrix (Fin d) (Fin d) F) * (N.map y).prod) =
              1 * (y c * (N.map y).prod)
            rw [one_mul, one_mul]

/-- Nonvanishing gives a complete old prefix and a full Boolean suffix. -/
theorem exists_complete_split_of_eval_ne_zero (γ : F) {d h : ℕ}
    (hh : 2 ≤ h) (hd : h ≤ d) {w : List ℕ}
    (hw : Complete (2 * (h + 1)) w) (hprod : evalWord γ d w ≠ 0) :
    ∃ P : List ℕ, ∃ N : List Bool,
      evalWord γ d w = (P.map (joinMatrix γ d)).prod *
          (N.map (boolJoinMatrix (step (F := F) (vtx d (h - 1)) (vtx d h))
            (step (F := F) (vtx d (h - 1)) (vtx d h)))).prod ∧
      Complete (2 * h) P ∧ N.Nodup ∧ (∀ c, c ∈ N) ∧
      w = P ++ N.map (fun c => unsplitNew h (Sum.inr c)) := by
  have hOld : ∀ a, Sum.inl a ∈ w.map (splitNew h) → Avoid (vtx d h) (joinMatrix γ d a) := by
    intro a ha
    exact avoid_joinMatrix γ hh hd (mem_inl_splitNew ha).2
  have hNew : ∀ c : Bool, ColumnSupport (vtx d h)
      (boolJoinMatrix (step (F := F) (vtx d (h - 1)) (vtx d h))
        (step (F := F) (vtx d (h - 1)) (vtx d h)) c) := by
    intro c
    cases c <;> exact columnSupport_step _ _
  have hblock : blockProd (joinMatrix γ d)
      (boolJoinMatrix (step (F := F) (vtx d (h - 1)) (vtx d h))
        (step (F := F) (vtx d (h - 1)) (vtx d h)))
      (w.map (splitNew h)) ≠ 0 := by
    rw [blockProd_splitNew γ hh hw]
    exact hprod
  obtain ⟨P, N, hsplit, hproduct⟩ :=
    exists_old_prefix_new_suffix_on hOld hNew hblock
  rw [blockProd_splitNew γ hh hw] at hproduct
  have hnodupMap : (w.map (splitNew h)).Nodup := by
    apply hw.1.map_on
    intro x hx y hy heq
    have hu := congrArg (unsplitNew h) heq
    rw [unsplit_splitNew_of_lt ((hw.2 x).mp hx),
      unsplit_splitNew_of_lt ((hw.2 y).mp hy)] at hu
    exact hu
  have hnodupSplit : (P.map Sum.inl ++ N.map Sum.inr).Nodup := by
    rwa [← hsplit]
  have hnodupParts := List.nodup_append.mp hnodupSplit
  have hPnodup : P.Nodup := List.Nodup.of_map Sum.inl hnodupParts.1
  have hNnodup : N.Nodup := List.Nodup.of_map Sum.inr hnodupParts.2.1
  have hPcomplete : Complete (2 * h) P := by
    refine ⟨hPnodup, ?_⟩
    intro i
    constructor
    · intro hiP
      have ha : Sum.inl i ∈ w.map (splitNew h) := by
        rw [hsplit]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨i, hiP, rfl⟩)
      exact (mem_inl_splitNew ha).2
    · intro hi
      have hiw : i ∈ w := (hw.2 i).mpr (by omega)
      have ha : Sum.inl i ∈ w.map (splitNew h) := by
        apply List.mem_map.mpr
        exact ⟨i, hiw, by simp [splitNew, hi]⟩
      rw [hsplit] at ha
      rcases List.mem_append.mp ha with hp | hn
      · obtain ⟨j, hj, heq⟩ := List.mem_map.mp hp
        cases heq
        exact hj
      · obtain ⟨c, _hc, heq⟩ := List.mem_map.mp hn
        cases heq
  have hNall : ∀ c, c ∈ N := by
    intro c
    cases c with
    | false =>
        have hiw : 2 * h ∈ w := (hw.2 _).mpr (by omega)
        have hc : Sum.inr false ∈ w.map (splitNew h) :=
          List.mem_map.mpr ⟨2 * h, hiw, splitNew_first h hh⟩
        rw [hsplit] at hc
        rcases List.mem_append.mp hc with hp | hn
        · obtain ⟨j, _hj, heq⟩ := List.mem_map.mp hp
          cases heq
        · obtain ⟨e, he, heq⟩ := List.mem_map.mp hn
          cases heq
          exact he
    | true =>
        have hiw : 2 * h + 1 ∈ w := (hw.2 _).mpr (by omega)
        have hc : Sum.inr true ∈ w.map (splitNew h) :=
          List.mem_map.mpr ⟨2 * h + 1, hiw, splitNew_second h hh⟩
        rw [hsplit] at hc
        rcases List.mem_append.mp hc with hp | hn
        · obtain ⟨j, _hj, heq⟩ := List.mem_map.mp hp
          cases heq
        · obtain ⟨e, he, heq⟩ := List.mem_map.mp hn
          cases heq
          exact he
  have hwEq : w = P ++ N.map (fun c => unsplitNew h (Sum.inr c)) := by
    have hu := congrArg (fun L => L.map (unsplitNew h)) hsplit
    have hleft : (w.map (splitNew h)).map (unsplitNew h) = w := by
      rw [List.map_map]
      calc
        w.map (unsplitNew h ∘ splitNew h) = w.map id := by
          apply List.map_congr_left
          intro i hi
          exact unsplit_splitNew_of_lt ((hw.2 i).mp hi)
        _ = w := List.map_id w
    rw [hleft] at hu
    simpa [List.map_map, Function.comp_def, unsplitNew] using hu
  exact ⟨P, N, hproduct, hPcomplete, hNnodup, hNall, hwEq⟩

/-- A nodup Boolean list containing both values is one of the two pairs. -/
theorem bool_pair_of_nodup_of_forall_mem {N : List Bool}
    (hN : N.Nodup) (hall : ∀ c, c ∈ N) :
    N = [false, true] ∨ N = [true, false] := by
  have huniv : N.toFinset = Finset.univ := by
    ext c
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hall c
  have hlen := List.toFinset_card_of_nodup hN
  rw [huniv, Finset.card_univ] at hlen
  have hlenTwo : N.length = 2 := by
    simpa using hlen.symm
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlenTwo
  cases a <;> cases b
  · exfalso
    exact (List.nodup_cons.mp hN).1 (by simp)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso
    exact (List.nodup_cons.mp hN).1 (by simp)

/-- **All-depth language bound.**  Every nonzero complete word lies in the
recursive language whose last block is a transposition pair in either order. -/
theorem allowed_of_eval_ne_zero (γ : F) :
    ∀ (k : ℕ) {d : ℕ}, k + 2 ≤ d → ∀ {w : List ℕ},
      Complete (2 * (k + 2)) w → evalWord γ d w ≠ 0 → Allowed k w
  | 0, d, hd, w, hw, hprod =>
      allowed_zero_of_eval_ne_zero γ (by omega) hw hprod
  | k + 1, d, hd, w, hw, hprod => by
      obtain ⟨P, N, hproduct, hP, hN, hNall, hwEq⟩ :=
        exists_complete_split_of_eval_ne_zero γ (h := k + 2)
          (by omega) (by omega) hw hprod
      have hPprod : (P.map (joinMatrix γ d)).prod ≠ 0 := by
        intro hzero
        apply hprod
        rw [hproduct, hzero, zero_mul]
      have hPallowed : Allowed k P := allowed_of_eval_ne_zero γ k (by omega) hP hPprod
      refine ⟨P, hPallowed, ?_⟩
      rcases bool_pair_of_nodup_of_forall_mem hN hNall with hNpair | hNpair
      · subst N
        left
        simpa [unsplitNew] using hwEq
      · subst N
        right
        simpa [unsplitNew] using hwEq

/-- Appending two fresh labels preserves completeness. -/
theorem complete_append_pair {n : ℕ} {w : List ℕ} (hw : Complete n w) :
    Complete (n + 2) (w ++ [n, n + 1]) := by
  have hnodup : (w ++ [n, n + 1]).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hw.1, by simp, ?_⟩
    intro a ha b hb
    have haBound := (hw.2 a).mp ha
    simp at hb
    rcases hb with rfl | rfl <;> exact by omega
  refine ⟨hnodup, ?_⟩
  intro i
  constructor
  · intro hi
    rcases List.mem_append.mp hi with hiw | hip
    · have hiBound := (hw.2 i).mp hiw
      exact by omega
    · simp at hip
      rcases hip with rfl | rfl <;> exact by omega
  · intro hi
    by_cases hiw : i < n
    · exact List.mem_append_left _ ((hw.2 i).mpr hiw)
    · have hcases : i = n ∨ i = n + 1 := by omega
      rcases hcases with rfl | rfl <;> simp

/-- Completeness is preserved by reordering the word. -/
theorem Complete.of_perm {n : ℕ} {w v : List ℕ} (p : w.Perm v)
    (hw : Complete n w) : Complete n v := by
  refine ⟨p.nodup hw.1, ?_⟩
  intro i
  exact p.mem_iff.symm.trans (hw.2 i)

/-- Appending the reversed fresh pair also preserves completeness. -/
theorem complete_append_reverse {n : ℕ} {w : List ℕ} (hw : Complete n w) :
    Complete (n + 2) (w ++ [n + 1, n]) := by
  have hp : (w ++ [n, n + 1]).Perm (w ++ [n + 1, n]) :=
    List.Perm.append_left w (List.Perm.swap n (n + 1) []).symm
  exact Complete.of_perm hp (complete_append_pair hw)

/-- The identity endpoint word is complete. -/
theorem complete_idWord : ∀ k, Complete (2 * (k + 2)) (idWord k)
  | 0 => by
      refine ⟨?_, ?_⟩
      · exact of_decide_eq_true rfl
      · intro i
        have hi : (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) ↔ i < 4 := by omega
        simpa [idWord] using hi
  | k + 1 => by
      have heq : 2 * (k + 2) + 2 = 2 * ((k + 1) + 2) := by omega
      rw [← heq]
      exact complete_append_pair (complete_idWord k)

/-- The full-transposition endpoint word is complete. -/
theorem complete_fullWord : ∀ k, Complete (2 * (k + 2)) (fullWord k)
  | 0 => by
      refine ⟨?_, ?_⟩
      · exact of_decide_eq_true rfl
      · intro i
        have hi : (i = 1 ∨ i = 0 ∨ i = 3 ∨ i = 2) ↔ i < 4 := by omega
        simpa [fullWord] using hi
  | k + 1 => by
      have heq : 2 * (k + 2) + 2 = 2 * ((k + 1) + 2) := by omega
      rw [← heq]
      exact complete_append_reverse (complete_fullWord k)

/-- Base identity evaluation. -/
theorem evalWord_id_zero (γ : F) {d : ℕ} (hd : 2 ≤ d) :
    evalWord γ d (idWord 0) = γ • mu F (d + 1) (vtx d 0) (vtx d 1) := by
  have hd0 : d ≠ 0 := by omega
  simp [evalWord, joinEval, idWord, joinMatrix, vtx_zero, vtx_one hd, hd0,
    mu_mul, mul_add, add_mul, smul_add, smul_smul, mul_assoc]

/-- Base full-transposition evaluation. -/
theorem evalWord_full_zero (γ : F) {d : ℕ} (hd : 2 ≤ d) :
    evalWord γ d (fullWord 0) = mu F (d + 1) (vtx d 0) (vtx d 1) := by
  have hd0 : d ≠ 0 := by omega
  simp [evalWord, joinEval, fullWord, joinMatrix, vtx_zero, vtx_one hd, hd0,
    mu_mul, mul_add, add_mul, smul_add, smul_smul, mul_assoc]

/-- Appending the forward new pair adds one forward matrix unit. -/
theorem evalWord_append_first (γ : F) {d h : ℕ} (hh : 2 ≤ h) (hd : h ≤ d)
    {w : List ℕ} (hw : Complete (2 * h) w) :
    evalWord γ d (w ++ [2 * h, 2 * h + 1]) =
      evalWord γ d w * mu F (d + 1) (vtx d (h - 1)) (vtx d h) := by
  have hAvoid := avoid_evalWord_of_complete γ hh hd hw
  have hab : vtx d (h - 1) ≠ vtx d h := by
    apply vtx_ne_vtx_of_lt (by omega) (by omega) (by omega)
  unfold evalWord joinEval
  rw [List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    joinMatrix_firstNew γ d h hh, joinMatrix_secondNew γ d h hh]
  rw [← mul_assoc]
  exact pair_step_of_avoid hAvoid hab

/-- Appending the reversed new pair adds the same forward matrix unit. -/
theorem evalWord_append_second (γ : F) {d h : ℕ} (hh : 2 ≤ h) (hd : h ≤ d)
    {w : List ℕ} (hw : Complete (2 * h) w) :
    evalWord γ d (w ++ [2 * h + 1, 2 * h]) =
      evalWord γ d w * mu F (d + 1) (vtx d (h - 1)) (vtx d h) := by
  have hAvoid := avoid_evalWord_of_complete γ hh hd hw
  have hab : vtx d (h - 1) ≠ vtx d h := by
    apply vtx_ne_vtx_of_lt (by omega) (by omega) (by omega)
  unfold evalWord joinEval
  rw [List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    joinMatrix_firstNew γ d h hh, joinMatrix_secondNew γ d h hh]
  rw [← mul_assoc]
  exact pair_step_of_avoid hAvoid hab

/-- Exact identity evaluation at every depth. -/
theorem evalWord_id (γ : F) : ∀ (k : ℕ) {d : ℕ}, k + 2 ≤ d →
    evalWord γ d (idWord k) = γ • mu F (d + 1) (vtx d 0) (vtx d (k + 1))
  | 0, d, hd => evalWord_id_zero γ (by omega)
  | k + 1, d, hd => by
      change evalWord γ d (idWord k ++ [2 * (k + 2), 2 * (k + 2) + 1]) = _
      rw [evalWord_append_first γ (h := k + 2) (by omega) (by omega) (complete_idWord k)]
      rw [evalWord_id γ k (by omega)]
      simp [smul_mul_assoc, mu_mul]

/-- Exact full-transposition evaluation at every depth. -/
theorem evalWord_full (γ : F) : ∀ (k : ℕ) {d : ℕ}, k + 2 ≤ d →
    evalWord γ d (fullWord k) = mu F (d + 1) (vtx d 0) (vtx d (k + 1))
  | 0, d, hd => evalWord_full_zero γ (by omega)
  | k + 1, d, hd => by
      change evalWord γ d (fullWord k ++ [2 * (k + 2) + 1, 2 * (k + 2)]) = _
      rw [evalWord_append_second γ (h := k + 2) (by omega) (by omega) (complete_fullWord k)]
      rw [evalWord_full γ k (by omega)]
      simp [mu_mul]

/-- The full-transposition endpoint never vanishes. -/
theorem evalWord_full_ne_zero (γ : F) {k d : ℕ} (hd : k + 2 ≤ d) :
    evalWord γ d (fullWord k) ≠ 0 := by
  rw [evalWord_full γ k hd]
  exact mu_ne_zero F _ _

/-- The identity endpoint is nonzero whenever its parameter is nonzero. -/
theorem evalWord_id_ne_zero (γ : F) (hγ : γ ≠ 0) {k d : ℕ} (hd : k + 2 ≤ d) :
    evalWord γ d (idWord k) ≠ 0 := by
  rw [evalWord_id γ k hd]
  exact smul_ne_zero hγ (mu_ne_zero F _ _)

/-- Choose a permutation for a complete word, with a default otherwise. -/
def wordPerm (n : ℕ) (w : List ℕ) : Equiv.Perm (Fin n) :=
  if h : Complete n w then Classical.choose h.exists_perm else 1

/-- The chosen permutation has the given value list. -/
theorem wordPerm_spec {n : ℕ} {w : List ℕ} (hw : Complete n w) :
    w = List.ofFn (fun i => (wordPerm n w i).val) := by
  unfold wordPerm
  rw [dif_pos hw]
  exact Classical.choose_spec hw.exists_perm

/-- Equality of value lists implies equality of permutations. -/
theorem perm_eq_of_value_words {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (h : List.ofFn (fun i => (σ i).val) = List.ofFn (fun i => (τ i).val)) : σ = τ := by
  have hf := List.ofFn_injective h
  ext i
  exact congrFun hf i

/-- Apply a label transposition throughout a word. -/
def swapWord (p : ℕ × ℕ) (w : List ℕ) : List ℕ :=
  w.map (Equiv.swap p.1 p.2)

/-- Apply a list of label transpositions from right to left. -/
def swapWords : List (ℕ × ℕ) → List ℕ → List ℕ
  | [], w => w
  | p :: ps, w => swapWord p (swapWords ps w)

/-- A bounded natural index, using modulo only outside the valid range. -/
def finOfNat (n a : ℕ) [NeZero n] : Fin n := Fin.ofNat n a

/-- A valid natural index has the expected finite representative. -/
theorem finOfNat_eq {n a : ℕ} [NeZero n] (ha : a < n) :
    finOfNat n a = ⟨a, ha⟩ := by
  apply Fin.ext
  simp [finOfNat, Fin.val_ofNat, Nat.mod_eq_of_lt ha]

/-- Two valid indices remain distinct after conversion to `Fin n`. -/
theorem finOfNat_ne {n a b : ℕ} [NeZero n] (ha : a < n) (hb : b < n)
    (hab : a ≠ b) : finOfNat n a ≠ finOfNat n b := by
  rw [finOfNat_eq ha, finOfNat_eq hb]
  intro h
  apply hab
  exact congrArg Fin.val h

/-- The transposition on finite indices associated with a natural pair. -/
def finSwapPair (n : ℕ) [NeZero n] (p : ℕ × ℕ) : Equiv.Perm (Fin n) :=
  Equiv.swap (finOfNat n p.1) (finOfNat n p.2)

/-- Values of the finite transposition agree with the natural-label swap. -/
theorem finSwapPair_val {n : ℕ} [NeZero n] {p : ℕ × ℕ}
    (hp : p.1 < n ∧ p.2 < n) (x : Fin n) :
    ((finSwapPair n p) x).val = Equiv.swap p.1 p.2 x.val := by
  by_cases hx1 : x.val = p.1
  · have hx : x = finOfNat n p.1 := by
      apply Fin.ext
      rw [finOfNat_eq hp.1]
      exact hx1
    rw [hx]
    simp [finSwapPair, finOfNat_eq hp.1, finOfNat_eq hp.2, Equiv.swap_apply_left]
  · by_cases hx2 : x.val = p.2
    · have hx : x = finOfNat n p.2 := by
        apply Fin.ext
        rw [finOfNat_eq hp.2]
        exact hx2
      rw [hx]
      simp [finSwapPair, finOfNat_eq hp.1, finOfNat_eq hp.2, Equiv.swap_apply_right]
    · have hxfin1 : x ≠ finOfNat n p.1 := by
        intro h
        apply hx1
        have hv := congrArg Fin.val h
        simpa [finOfNat_eq hp.1] using hv
      have hxfin2 : x ≠ finOfNat n p.2 := by
        intro h
        apply hx2
        have hv := congrArg Fin.val h
        simpa [finOfNat_eq hp.2] using hv
      rw [finSwapPair, Equiv.swap_apply_of_ne_of_ne hxfin1 hxfin2,
        Equiv.swap_apply_of_ne_of_ne hx1 hx2]

/-- Swapping labels preserves the size constraint in both directions. -/
theorem swap_lt_iff {n a b i : ℕ} (ha : a < n) (hb : b < n) :
    Equiv.swap a b i < n ↔ i < n := by
  by_cases hia : i = a
  · subst i
    rw [Equiv.swap_apply_left]
    exact iff_of_true hb ha
  · by_cases hib : i = b
    · subst i
      rw [Equiv.swap_apply_right]
      exact iff_of_true ha hb
    · rw [Equiv.swap_apply_of_ne_of_ne hia hib]

/-- A global value swap preserves completeness. -/
theorem complete_swapWord {n : ℕ} {p : ℕ × ℕ} {w : List ℕ}
    (hp : p.1 < n ∧ p.2 < n) (hw : Complete n w) : Complete n (swapWord p w) := by
  refine ⟨hw.1.map (Equiv.swap p.1 p.2).injective, ?_⟩
  intro i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact (swap_lt_iff hp.1 hp.2).mpr ((hw.2 j).mp hj)
  · intro hi
    apply List.mem_map.mpr
    refine ⟨Equiv.swap p.1 p.2 i, ?_, ?_⟩
    · exact (hw.2 _).mpr ((swap_lt_iff hp.1 hp.2).mpr hi)
    · exact Equiv.swap_apply_self p.1 p.2 i

/-- A global value swap is left multiplication by the corresponding
transposition on the permutation represented by a complete word. -/
theorem wordPerm_swapWord {n : ℕ} [NeZero n] {p : ℕ × ℕ} {w : List ℕ}
    (hw : Complete n w) (hp : p.1 < n ∧ p.2 < n) :
    wordPerm n (swapWord p w) = finSwapPair n p * wordPerm n w := by
  apply perm_eq_of_value_words
  calc
    List.ofFn (fun i => (wordPerm n (swapWord p w) i).val) = swapWord p w :=
      (wordPerm_spec (complete_swapWord hp hw)).symm
    _ = List.ofFn (fun i => ((finSwapPair n p * wordPerm n w) i).val) := by
      calc
        swapWord p w = swapWord p (List.ofFn (fun i => (wordPerm n w i).val)) :=
          congrArg (swapWord p) (wordPerm_spec hw)
        _ = List.ofFn (fun i => Equiv.swap p.1 p.2 ((wordPerm n w i).val)) := by
          unfold swapWord
          exact (List.ofFn_comp' (fun i => (wordPerm n w i).val)
            (Equiv.swap p.1 p.2)).symm
        _ = List.ofFn (fun i => ((finSwapPair n p * wordPerm n w) i).val) := by
          apply congrArg List.ofFn
          funext i
          exact (finSwapPair_val hp (wordPerm n w i)).symm

/-- Every list of bounded swaps preserves completeness. -/
theorem complete_swapWords {n : ℕ} {ps : List (ℕ × ℕ)} {w : List ℕ}
    (hw : Complete n w) (hp : ∀ p ∈ ps, p.1 < n ∧ p.2 < n) :
    Complete n (swapWords ps w) := by
  induction ps generalizing w with
  | nil => exact hw
  | cons p ps ih =>
      exact complete_swapWord (hp p List.mem_cons_self)
        (ih hw (fun q hq => hp q (List.mem_cons_of_mem p hq)))

/-- The permutation represented by a list of swaps has the explicit product
factorization, in the same order as the canonical product on permutations. -/
theorem wordPerm_swapWords {n : ℕ} [NeZero n] {ps : List (ℕ × ℕ)} {w : List ℕ}
    (hw : Complete n w) (hp : ∀ p ∈ ps, p.1 < n ∧ p.2 < n) :
    wordPerm n (swapWords ps w) =
      (ps.map (finSwapPair n)).prod * wordPerm n w := by
  induction ps generalizing w with
  | nil =>
      change wordPerm n w = (1 : Equiv.Perm (Fin n)) * wordPerm n w
      rw [one_mul]
  | cons p ps ih =>
      have hpTail : ∀ q ∈ ps, q.1 < n ∧ q.2 < n := by
        intro q hq
        exact hp q (List.mem_cons_of_mem p hq)
      change wordPerm n (swapWord p (swapWords ps w)) = _
      rw [wordPerm_swapWord (complete_swapWords hw hpTail) (hp p List.mem_cons_self)]
      rw [ih hw hpTail]
      simp only [List.map_cons, List.prod_cons]
      rw [mul_assoc]

/-- A displayed swap factorization bounds the exact transposition distance. -/
theorem transpositionDistance_wordPerm_swapWords {n : ℕ} [NeZero n]
    {ps : List (ℕ × ℕ)} {w : List ℕ} (hw : Complete n w)
    (hp : ∀ p ∈ ps, p.1 < n ∧ p.2 < n) (hne : ∀ p ∈ ps, p.1 ≠ p.2) :
    Zpd.PaperM2.JoinDistance.transpositionDistance (wordPerm n w)
      (wordPerm n (swapWords ps w)) ≤ ps.length := by
  have hperm := wordPerm_swapWords hw hp
  have hrelative : wordPerm n (swapWords ps w) * (wordPerm n w)⁻¹ =
      (ps.map (finSwapPair n)).prod := by
    rw [hperm]
    group
  unfold Zpd.PaperM2.JoinDistance.transpositionDistance
  rw [hrelative]
  have hswaps : ∀ g ∈ ps.map (finSwapPair n), g.IsSwap := by
    intro g hg
    obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp hg
    exact Equiv.Perm.swap_isSwap_iff.mpr
      (finOfNat_ne (hp p hpMem).1 (hp p hpMem).2 (hne p hpMem))
  have hbound :=
    Zpd.PaperM2.JoinDistance.transpositionRank_le_length_of_isSwap_factorization
      (L := ps.map (finSwapPair n)) rfl hswaps
  simpa using hbound

/-- The middle base word is complete. -/
theorem complete_lens_zero : Complete 4 [0, 1, 3, 2] := by
  refine ⟨?_, ?_⟩
  · exact of_decide_eq_true rfl
  · intro i
    have hi : (i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 2) ↔ i < 4 := by omega
    simpa using hi

/-- Every word in the joining language is complete. -/
theorem Allowed.complete {k : ℕ} {w : List ℕ} (hw : Allowed k w) :
    Complete (2 * (k + 2)) w := by
  induction k generalizing w with
  | zero =>
      rcases hw with rfl | rfl | rfl
      · exact complete_idWord 0
      · exact complete_lens_zero
      · exact complete_fullWord 0
  | succ k ih =>
      obtain ⟨P, hP, horient⟩ := hw
      have hPc : Complete (2 * (k + 2)) P := ih hP
      rcases horient with rfl | rfl
      · exact complete_append_pair hPc
      · exact complete_append_reverse hPc

/-- Validity and nontriviality of a list of natural-label swaps. -/
def GoodSwaps (n : ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ ps, p.1 < n ∧ p.2 < n) ∧ (∀ p ∈ ps, p.1 ≠ p.2)

/-- The empty swap list is valid. -/
theorem goodSwaps_nil (n : ℕ) : GoodSwaps n [] := by
  constructor <;> intro p hp <;> simp at hp

/-- One bounded nontrivial pair is a valid swap list. -/
theorem goodSwaps_pair {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    GoodSwaps n [(a, b)] := by
  constructor
  · intro p hp
    have heq : p = (a, b) := by simpa using hp
    subst p
    exact ⟨ha, hb⟩
  · intro p hp
    have heq : p = (a, b) := by simpa using hp
    subst p
    exact hab

/-- Concatenating valid swap lists preserves validity. -/
theorem goodSwaps_append {n : ℕ} {ps qs : List (ℕ × ℕ)}
    (hps : GoodSwaps n ps) (hqs : GoodSwaps n qs) : GoodSwaps n (ps ++ qs) := by
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with hpP | hpQ
    · exact hps.1 p hpP
    · exact hqs.1 p hpQ
  · intro p hp
    rcases List.mem_append.mp hp with hpP | hpQ
    · exact hps.2 p hpP
    · exact hqs.2 p hpQ

/-- Valid swap lists lift to a larger label bound. -/
theorem goodSwaps_lift {n N : ℕ} {ps : List (ℕ × ℕ)} (hN : n ≤ N)
    (hps : GoodSwaps n ps) : GoodSwaps N ps := by
  constructor
  · intro p hp
    have hb := hps.1 p hp
    exact by omega
  · exact hps.2

/-- Appending the newest pair preserves validity after lifting. -/
theorem goodSwaps_add_new_pair {n : ℕ} {ps : List (ℕ × ℕ)}
    (hps : GoodSwaps n ps) : GoodSwaps (n + 2) (ps ++ [(n, n + 1)]) := by
  apply goodSwaps_append (goodSwaps_lift (by omega) hps)
  exact goodSwaps_pair (by omega) (by omega) (by omega)

/-- Old swaps do not change a suffix whose labels are all fresh. -/
theorem swapWords_append_fresh {n : ℕ} {ps : List (ℕ × ℕ)} {w v : List ℕ}
    (hp : ∀ p ∈ ps, p.1 < n ∧ p.2 < n) (hv : ∀ x ∈ v, n ≤ x) :
    swapWords ps (w ++ v) = swapWords ps w ++ v := by
  induction ps generalizing w with
  | nil => rfl
  | cons p ps ih =>
      have hpTail : ∀ q ∈ ps, q.1 < n ∧ q.2 < n := by
        intro q hq
        exact hp q (List.mem_cons_of_mem p hq)
      change swapWord p (swapWords ps (w ++ v)) = _
      rw [ih hpTail]
      unfold swapWord
      rw [List.map_append]
      have hfresh : v.map (Equiv.swap p.1 p.2) = v := by
        calc
          v.map (Equiv.swap p.1 p.2) = v.map id := by
            apply List.map_congr_left
            intro x hx
            apply Equiv.swap_apply_of_ne_of_ne
            · have hx' := hv x hx
              have hp' := (hp p List.mem_cons_self).1
              exact by omega
            · have hx' := hv x hx
              have hp' := (hp p List.mem_cons_self).2
              exact by omega
          _ = v := List.map_id v
      rw [hfresh]
      rfl

/-- Swap lists compose by appending their programs. -/
theorem swapWords_append_program (ps qs : List (ℕ × ℕ)) (w : List ℕ) :
    swapWords (ps ++ qs) w = swapWords ps (swapWords qs w) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      change swapWord p (swapWords (ps ++ qs) w) = swapWord p (swapWords ps (swapWords qs w))
      rw [ih]

/-- A swap acts trivially on a word avoiding its two labels. -/
theorem swapWord_eq_self {p : ℕ × ℕ} {w : List ℕ}
    (hw : ∀ x ∈ w, x ≠ p.1 ∧ x ≠ p.2) : swapWord p w = w := by
  unfold swapWord
  calc
    w.map (Equiv.swap p.1 p.2) = w.map id := by
      apply List.map_congr_left
      intro x hx
      exact Equiv.swap_apply_of_ne_of_ne (hw x hx).1 (hw x hx).2
    _ = w := List.map_id w

/-- Swapping the forward newest pair reverses it. -/
theorem swapWord_forward_pair (n : ℕ) :
    swapWord (n, n + 1) [n, n + 1] = [n + 1, n] := by
  change [Equiv.swap n (n + 1) n, Equiv.swap n (n + 1) (n + 1)] = [n + 1, n]
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- Swapping the reversed newest pair puts it forward. -/
theorem swapWord_reverse_pair (n : ℕ) :
    swapWord (n, n + 1) [n + 1, n] = [n, n + 1] := by
  change [Equiv.swap n (n + 1) (n + 1), Equiv.swap n (n + 1) n] = [n, n + 1]
  rw [Equiv.swap_apply_right, Equiv.swap_apply_left]

/-- Both labels of the newest pair are fresh. -/
theorem fresh_pair (n : ℕ) : ∀ x ∈ [n, n + 1], n ≤ x := by
  intro x hx
  simp at hx
  exact by omega

/-- Both labels of the reversed newest pair are fresh. -/
theorem fresh_reverse_pair (n : ℕ) : ∀ x ∈ [n + 1, n], n ≤ x := by
  intro x hx
  simp at hx
  exact by omega

/-- Old labels differ from both labels of the newest pair. -/
theorem old_ne_new {n : ℕ} {w : List ℕ} (hw : Complete n w) :
    ∀ x ∈ w, x ≠ n ∧ x ≠ n + 1 := by
  intro x hx
  have hbound := (hw.2 x).mp hx
  exact by omega

/-- The newest swap fixes the old prefix and reverses the forward pair. -/
theorem swapWord_old_forward {n : ℕ} {w : List ℕ} (hw : Complete n w) :
    swapWord (n, n + 1) (w ++ [n, n + 1]) = w ++ [n + 1, n] := by
  have hOld : swapWord (n, n + 1) w = w :=
    swapWord_eq_self (fun x hx => old_ne_new hw x hx)
  have hPair := swapWord_forward_pair n
  unfold swapWord at *
  rw [List.map_append, hOld, hPair]

/-- The newest swap fixes the old prefix and advances the reversed pair. -/
theorem swapWord_old_reverse {n : ℕ} {w : List ℕ} (hw : Complete n w) :
    swapWord (n, n + 1) (w ++ [n + 1, n]) = w ++ [n, n + 1] := by
  have hOld : swapWord (n, n + 1) w = w :=
    swapWord_eq_self (fun x hx => old_ne_new hw x hx)
  have hPair := swapWord_reverse_pair n
  unfold swapWord at *
  rw [List.map_append, hOld, hPair]

/-- Explicit swap programs to the identity, with a strict bound away from
the full-transposition endpoint. -/
theorem exists_swaps_to_id {k : ℕ} {w : List ℕ} (hw : Allowed k w) :
    ∃ ps : List (ℕ × ℕ), swapWords ps w = idWord k ∧
      GoodSwaps (2 * (k + 2)) ps ∧ ps.length ≤ k + 2 ∧
      (w ≠ fullWord k → ps.length < k + 2) := by
  induction k generalizing w with
  | zero =>
      rcases hw with rfl | rfl | rfl
      · refine ⟨[], rfl, goodSwaps_nil 4, Nat.zero_le 2, ?_⟩
        intro _
        exact Nat.zero_lt_succ 1
      · refine ⟨[(2, 3)], ?_, goodSwaps_pair (by omega) (by omega) (by omega),
          Nat.le_succ 1, ?_⟩
        · exact of_decide_eq_true rfl
        · intro _
          exact Nat.lt_succ_self 1
      · refine ⟨[(0, 1), (2, 3)], ?_, goodSwaps_append
          (goodSwaps_pair (by omega) (by omega) (by omega))
          (goodSwaps_pair (by omega) (by omega) (by omega)), Nat.le_refl 2, ?_⟩
        · exact of_decide_eq_true rfl
        · intro h
          exact (h rfl).elim
  | succ k ih =>
      obtain ⟨P, hP, horient⟩ := hw
      obtain ⟨ps, hps, hgood, hlen, hlt⟩ := ih hP
      have hPc : Complete (2 * (k + 2)) P := hP.complete
      let n := 2 * (k + 2)
      have hn : 2 * ((k + 1) + 2) = n + 2 := by
        dsimp [n]
        exact by omega
      rcases horient with rfl | rfl
      · refine ⟨ps, ?_, goodSwaps_lift (n := n) (N := n + 2) (by omega) hgood, ?_, ?_⟩
        · change swapWords ps (P ++ [n, n + 1]) = idWord k ++ [n, n + 1]
          rw [swapWords_append_fresh hgood.1 (fresh_pair n), hps]
        · change ps.length ≤ k + 1 + 2
          exact by omega
        · intro hne
          change ps.length < k + 1 + 2
          by_cases hPfull : P = fullWord k
          · exact by omega
          · have hshort := hlt hPfull
            exact by omega
      · refine ⟨ps ++ [(n, n + 1)], ?_, goodSwaps_add_new_pair hgood, ?_, ?_⟩
        · rw [swapWords_append_program]
          change swapWords ps (swapWord (n, n + 1) (P ++ [n + 1, n])) = idWord (k + 1)
          rw [swapWord_old_reverse hPc, swapWords_append_fresh hgood.1 (fresh_pair n), hps]
          rfl
        · simp only [List.length_append, List.length_cons, List.length_nil]
          exact by omega
        · intro hne
          by_cases hPfull : P = fullWord k
          · exfalso
            apply hne
            subst P
            rfl
          · have hshort := hlt hPfull
            simp only [List.length_append, List.length_cons, List.length_nil]
            exact by omega

/-- Explicit swap programs to the full-transposition endpoint, with a
strict bound away from the identity endpoint. -/
theorem exists_swaps_to_full {k : ℕ} {w : List ℕ} (hw : Allowed k w) :
    ∃ ps : List (ℕ × ℕ), swapWords ps w = fullWord k ∧
      GoodSwaps (2 * (k + 2)) ps ∧ ps.length ≤ k + 2 ∧
      (w ≠ idWord k → ps.length < k + 2) := by
  induction k generalizing w with
  | zero =>
      rcases hw with rfl | rfl | rfl
      · refine ⟨[(0, 1), (2, 3)], ?_, goodSwaps_append
          (goodSwaps_pair (by omega) (by omega) (by omega))
          (goodSwaps_pair (by omega) (by omega) (by omega)), Nat.le_refl 2, ?_⟩
        · exact of_decide_eq_true rfl
        · intro h
          exact (h rfl).elim
      · refine ⟨[(0, 1)], ?_, goodSwaps_pair (by omega) (by omega) (by omega),
          Nat.le_succ 1, ?_⟩
        · exact of_decide_eq_true rfl
        · intro _
          exact Nat.lt_succ_self 1
      · refine ⟨[], rfl, goodSwaps_nil 4, Nat.zero_le 2, ?_⟩
        intro _
        exact Nat.zero_lt_succ 1
  | succ k ih =>
      obtain ⟨P, hP, horient⟩ := hw
      obtain ⟨ps, hps, hgood, hlen, hlt⟩ := ih hP
      have hPc : Complete (2 * (k + 2)) P := hP.complete
      let n := 2 * (k + 2)
      have hn : 2 * ((k + 1) + 2) = n + 2 := by
        dsimp [n]
        exact by omega
      rcases horient with rfl | rfl
      · refine ⟨ps ++ [(n, n + 1)], ?_, goodSwaps_add_new_pair hgood, ?_, ?_⟩
        · rw [swapWords_append_program]
          change swapWords ps (swapWord (n, n + 1) (P ++ [n, n + 1])) = fullWord (k + 1)
          rw [swapWord_old_forward hPc, swapWords_append_fresh hgood.1 (fresh_reverse_pair n), hps]
          rfl
        · simp only [List.length_append, List.length_cons, List.length_nil]
          exact by omega
        · intro hne
          by_cases hPid : P = idWord k
          · exfalso
            apply hne
            subst P
            rfl
          · have hshort := hlt hPid
            simp only [List.length_append, List.length_cons, List.length_nil]
            exact by omega
      · refine ⟨ps, ?_, goodSwaps_lift (n := n) (N := n + 2) (by omega) hgood, ?_, ?_⟩
        · change swapWords ps (P ++ [n + 1, n]) = fullWord k ++ [n + 1, n]
          rw [swapWords_append_fresh hgood.1 (fresh_reverse_pair n), hps]
        · change ps.length ≤ k + 1 + 2
          exact by omega
        · intro hne
          change ps.length < k + 1 + 2
          by_cases hPid : P = idWord k
          · exact by omega
          · have hshort := hlt hPid
            exact by omega

/-- Values of the literal identity permutation form the natural range. -/
theorem ofFn_one_values (n : ℕ) :
    List.ofFn (fun i => ((1 : Equiv.Perm (Fin n)) i).val) = List.range n := by
  apply List.ext_getElem (List.length_ofFn.trans List.length_range.symm)
  intro j hj₁ hj₂
  rw [List.getElem_ofFn, List.getElem_range, Equiv.Perm.one_apply]

/-- The natural range is the recursive identity word. -/
theorem range_idWord : ∀ k, List.range (2 * (k + 2)) = idWord k
  | 0 => rfl
  | k + 1 => by
      change List.range (2 * (k + 2) + 2) = idWord k ++ [2 * (k + 2), 2 * (k + 2) + 1]
      rw [show 2 * (k + 2) + 2 = (2 * (k + 2) + 1) + 1 by omega,
        List.range_succ, List.range_succ, range_idWord, List.append_assoc]
      rfl

/-- The permutation of the identity word is literally `1`. -/
theorem wordPerm_idWord (k : ℕ) : wordPerm (2 * (k + 2)) (idWord k) = 1 := by
  apply perm_eq_of_value_words
  rw [← wordPerm_spec (complete_idWord k), ofFn_one_values, range_idWord]

/-- **Strict lens bound for the all-transposition construction.**  Every
allowed word other than the two endpoints is strictly closer to both. -/
theorem strict_lens_of_allowed {k : ℕ} {w : List ℕ} (hw : Allowed k w)
    (hid : w ≠ idWord k) (hfull : w ≠ fullWord k) :
    Zpd.PaperM2.JoinDistance.transpositionDistance
        (wordPerm (2 * (k + 2)) w) 1 < k + 2 ∧
      Zpd.PaperM2.JoinDistance.transpositionDistance
        (wordPerm (2 * (k + 2)) w)
        (wordPerm (2 * (k + 2)) (fullWord k)) < k + 2 := by
  letI : NeZero (2 * (k + 2)) := ⟨by omega⟩
  constructor
  · obtain ⟨ps, hps, hgood, _hlen, hlt⟩ := exists_swaps_to_id hw
    have hdist := transpositionDistance_wordPerm_swapWords hw.complete hgood.1 hgood.2
    rw [hps, wordPerm_idWord] at hdist
    exact lt_of_le_of_lt hdist (hlt hfull)
  · obtain ⟨ps, hps, hgood, _hlen, hlt⟩ := exists_swaps_to_full hw
    have hdist := transpositionDistance_wordPerm_swapWords hw.complete hgood.1 hgood.2
    rw [hps] at hdist
    exact lt_of_le_of_lt hdist (hlt hid)

/-- The canonical program of all adjacent transpositions. -/
def pairProgram (k : ℕ) : List (ℕ × ℕ) :=
  List.ofFn (fun j : Fin (k + 2) => (2 * j.val, 2 * j.val + 1))

/-- The next program appends precisely the next transposition. -/
theorem pairProgram_succ (k : ℕ) :
    pairProgram (k + 1) = pairProgram k ++ [(2 * (k + 2), 2 * (k + 2) + 1)] := by
  unfold pairProgram
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

/-- The canonical program has one pair per block. -/
theorem pairProgram_length (k : ℕ) : (pairProgram k).length = k + 2 := by
  unfold pairProgram
  exact List.length_ofFn

/-- Every pair in the canonical program is bounded and nontrivial. -/
theorem goodSwaps_pairProgram (k : ℕ) : GoodSwaps (2 * (k + 2)) (pairProgram k) := by
  constructor
  · intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    dsimp
    exact by omega
  · intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    dsimp
    exact by omega

/-- The canonical program transforms the identity into the full word. -/
theorem swapWords_pairProgram_id (k : ℕ) :
    swapWords (pairProgram k) (idWord k) = fullWord k := by
  induction k with
  | zero => exact of_decide_eq_true rfl
  | succ k ih =>
      rw [pairProgram_succ, swapWords_append_program]
      change swapWords (pairProgram k)
        (swapWord (2 * (k + 2), 2 * (k + 2) + 1)
          (idWord k ++ [2 * (k + 2), 2 * (k + 2) + 1])) = fullWord (k + 1)
      rw [swapWord_old_forward (complete_idWord k),
        swapWords_append_fresh (goodSwaps_pairProgram k).1 (fresh_reverse_pair _), ih]
      rfl

/-- The full endpoint permutation is exactly the canonical swap product. -/
theorem wordPerm_full_eq_pairProgram (k : ℕ) :
    letI : NeZero (2 * (k + 2)) := ⟨by omega⟩
    wordPerm (2 * (k + 2)) (fullWord k) =
      ((pairProgram k).map (finSwapPair (2 * (k + 2)))).prod := by
  letI : NeZero (2 * (k + 2)) := ⟨by omega⟩
  have h := wordPerm_swapWords (complete_idWord k) (goodSwaps_pairProgram k).1
  rw [swapWords_pairProgram_id, wordPerm_idWord, mul_one] at h
  exact h

/-- The four indices of two distinct program pairs are nodup. -/
theorem pairProgram_four_nodup {k : ℕ} (i j : Fin (k + 2)) (hij : i < j) :
    [2 * i.val, 2 * i.val + 1, 2 * j.val, 2 * j.val + 1].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact by omega

/-- Distinct program pairs give disjoint finite transpositions. -/
theorem disjoint_pairProgram_indices {k : ℕ} (i j : Fin (k + 2)) (hij : i < j) :
    Equiv.Perm.Disjoint
      (finSwapPair (2 * (k + 2)) (2 * i.val, 2 * i.val + 1))
      (finSwapPair (2 * (k + 2)) (2 * j.val, 2 * j.val + 1)) := by
  letI : NeZero (2 * (k + 2)) := ⟨by omega⟩
  change Equiv.Perm.Disjoint
    (Equiv.swap (finOfNat _ (2 * i.val)) (finOfNat _ (2 * i.val + 1)))
    (Equiv.swap (finOfNat _ (2 * j.val)) (finOfNat _ (2 * j.val + 1)))
  apply Equiv.Perm.disjoint_swap_swap
  apply (pairProgram_four_nodup i j hij).map_on
  intro x hx y hy heq
  have hxn : x < 2 * (k + 2) := by
    simp at hx
    exact by omega
  have hyn : y < 2 * (k + 2) := by
    simp at hy
    exact by omega
  by_contra hxy
  exact (finOfNat_ne hxn hyn hxy) heq

/-- The finite swaps in the canonical program are pairwise disjoint. -/
theorem pairwise_pairProgram (k : ℕ) :
    ((pairProgram k).map (finSwapPair (2 * (k + 2)))).Pairwise
      Equiv.Perm.Disjoint := by
  letI : NeZero (2 * (k + 2)) := ⟨by omega⟩
  apply List.pairwise_map.mpr
  apply List.pairwise_ofFn.mpr
  intro i j hij
  exact disjoint_pairProgram_indices i j hij

/-- A bounded nontrivial finite swap has transposition rank one. -/
theorem transpositionRank_finSwapPair {n : ℕ} [NeZero n] {p : ℕ × ℕ}
    (hp : p.1 < n ∧ p.2 < n) (hne : p.1 ≠ p.2) :
    Zpd.PaperM2.JoinDistance.transpositionRank (finSwapPair n p) = 1 := by
  have hneFin := finOfNat_ne hp.1 hp.2 hne
  change Zpd.PaperM2.JoinDistance.transpositionRank
    (Equiv.swap (finOfNat n p.1) (finOfNat n p.2)) = 1
  have hc := Zpd.PaperM2.JoinDistance.transpositionRank_of_isCycle
    (f := Equiv.swap (finOfNat n p.1) (finOfNat n p.2))
    (Equiv.Perm.isCycle_swap hneFin)
  rw [Equiv.Perm.card_supportFinset_swap hneFin] at hc
  exact by omega

/-- The ranks of a valid list of swaps sum to its length. -/
theorem sum_transpositionRank_swapProgram {n : ℕ} [NeZero n]
    {ps : List (ℕ × ℕ)} (hps : GoodSwaps n ps) :
    ((ps.map (finSwapPair n)).map Zpd.PaperM2.JoinDistance.transpositionRank).sum =
      ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      have htail : GoodSwaps n ps := by
        constructor
        · intro q hq
          exact hps.1 q (List.mem_cons_of_mem p hq)
        · intro q hq
          exact hps.2 q (List.mem_cons_of_mem p hq)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [transpositionRank_finSwapPair (hps.1 p List.mem_cons_self)
        (hps.2 p List.mem_cons_self), ih htail]
      exact Nat.add_comm 1 ps.length

/-- The canonical swap product has exact rank `k+2`. -/
theorem transpositionRank_pairProgram (k : ℕ) :
    Zpd.PaperM2.JoinDistance.transpositionRank
      ((pairProgram k).map (finSwapPair (2 * (k + 2)))).prod = k + 2 := by
  letI : NeZero (2 * (k + 2)) := ⟨by omega⟩
  rw [Zpd.PaperM2.JoinDistance.transpositionRank_listProd_eq_sum _
    (pairwise_pairProgram k)]
  have hsum := sum_transpositionRank_swapProgram (goodSwaps_pairProgram k)
  rw [hsum, pairProgram_length]

/-- The distance from the identity to the full endpoint is exactly `k+2`. -/
theorem transpositionDistance_one_full (k : ℕ) :
    Zpd.PaperM2.JoinDistance.transpositionDistance
      (1 : Equiv.Perm (Fin (2 * (k + 2))))
      (wordPerm (2 * (k + 2)) (fullWord k)) = k + 2 := by
  letI : NeZero (2 * (k + 2)) := ⟨by omega⟩
  unfold Zpd.PaperM2.JoinDistance.transpositionDistance
  rw [wordPerm_full_eq_pairProgram]
  simp only [mul_one, inv_one]
  exact transpositionRank_pairProgram k

/-- The value list of every permutation is complete. -/
theorem complete_ofFn {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Complete n (List.ofFn (fun i => (σ i).val)) := by
  constructor
  · apply List.nodup_ofFn.mpr
    intro i j hij
    apply σ.injective
    exact Fin.ext hij
  · intro i
    constructor
    · intro hi
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp hi
      rw [← hj]
      exact (σ j).isLt
    · intro hi
      apply List.mem_ofFn.mpr
      refine ⟨σ⁻¹ ⟨i, hi⟩, ?_⟩
      exact congrArg Fin.val (Equiv.apply_symm_apply σ ⟨i, hi⟩)

/-- Every permutation is the chosen permutation of its value list. -/
theorem wordPerm_ofFn {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    wordPerm n (List.ofFn (fun i => (σ i).val)) = σ := by
  apply perm_eq_of_value_words
  exact (wordPerm_spec (complete_ofFn σ)).symm

/-- Evaluation of a complete word agrees with evaluation of its permutation. -/
theorem wordEval_wordPerm (γ : F) {d n : ℕ} {w : List ℕ} (hw : Complete n w) :
    Zpd.PaperM2.wordEvalPm F n (d + 1) (wordPerm n w)
      (fun i => joinMatrix γ d i.val) = evalWord γ d w := by
  have h := evalWord_ofFn γ d (wordPerm n w)
  rw [← wordPerm_spec hw] at h
  exact h.symm

/-- Permutation form of the strict-lens consequence of nonvanishing. -/
theorem strict_lens_of_wordEval_ne_zero (γ : F) {k d : ℕ} (hd : k + 2 ≤ d)
    (σ : Equiv.Perm (Fin (2 * (k + 2))))
    (hprod : Zpd.PaperM2.wordEvalPm F (2 * (k + 2)) (d + 1) σ
      (fun i => joinMatrix γ d i.val) ≠ 0)
    (hid : σ ≠ 1) (hfull : σ ≠ wordPerm (2 * (k + 2)) (fullWord k)) :
    Zpd.PaperM2.JoinDistance.transpositionDistance σ 1 < k + 2 ∧
      Zpd.PaperM2.JoinDistance.transpositionDistance σ
        (wordPerm (2 * (k + 2)) (fullWord k)) < k + 2 := by
  let w := List.ofFn (fun i => (σ i).val)
  have hw : Complete (2 * (k + 2)) w := complete_ofFn σ
  have hprod' : evalWord γ d w ≠ 0 := by
    rw [evalWord_ofFn]
    exact hprod
  have hAllowed : Allowed k w := allowed_of_eval_ne_zero γ k hd hw hprod'
  have hwId : w ≠ idWord k := by
    intro heq
    apply hid
    have hp := wordPerm_ofFn σ
    change wordPerm (2 * (k + 2)) w = σ at hp
    rw [heq, wordPerm_idWord] at hp
    exact hp.symm
  have hwFull : w ≠ fullWord k := by
    intro heq
    apply hfull
    have hp := wordPerm_ofFn σ
    change wordPerm (2 * (k + 2)) w = σ at hp
    rw [heq] at hp
    exact hp.symm
  have hlens := strict_lens_of_allowed hAllowed hwId hwFull
  rw [wordPerm_ofFn] at hlens
  exact hlens

/-- The identity endpoint has its scalar matrix-unit evaluation. -/
theorem wordEval_id (γ : F) {k d : ℕ} (hd : k + 2 ≤ d) :
    Zpd.PaperM2.wordEvalPm F (2 * (k + 2)) (d + 1) 1
      (fun i => joinMatrix γ d i.val) = γ • mu F (d + 1) (vtx d 0) (vtx d (k + 1)) := by
  rw [← wordPerm_idWord k]
  exact (wordEval_wordPerm γ (complete_idWord k)).trans (evalWord_id γ k hd)

/-- The full endpoint has the unscaled matrix-unit evaluation. -/
theorem wordEval_full (γ : F) {k d : ℕ} (hd : k + 2 ≤ d) :
    Zpd.PaperM2.wordEvalPm F (2 * (k + 2)) (d + 1)
      (wordPerm (2 * (k + 2)) (fullWord k)) (fun i => joinMatrix γ d i.val) =
      mu F (d + 1) (vtx d 0) (vtx d (k + 1)) := by
  exact (wordEval_wordPerm γ (complete_fullWord k)).trans (evalWord_full γ k hd)

/-- The two endpoints are distinct at every depth. -/
theorem one_ne_full (k : ℕ) :
    (1 : Equiv.Perm (Fin (2 * (k + 2)))) ≠ wordPerm (2 * (k + 2)) (fullWord k) := by
  have hdist := transpositionDistance_one_full k
  intro h
  rw [← h, Zpd.PaperM2.JoinDistance.transpositionDistance_self] at hdist
  have hk : 0 ≠ k + 2 := by omega
  exact hk hdist

/-- If all nonendpoint terms vanish, the whole evaluation is one matrix unit
with the displayed endpoint coefficient. -/
theorem evalPm_eq_endpoint_of_extra (γ : F) {k d : ℕ} (hd : k + 2 ≤ d)
    (δ : Equiv.Perm (Fin (2 * (k + 2))) → F)
    (hzero : ∀ η, η ≠ 1 → η ≠ wordPerm (2 * (k + 2)) (fullWord k) →
      δ η • Zpd.PaperM2.wordEvalPm F (2 * (k + 2)) (d + 1) η
        (fun i => joinMatrix γ d i.val) = 0) :
    Zpd.PaperM2.evalPm F (2 * (k + 2)) (d + 1) δ
        (fun i => joinMatrix γ d i.val) =
      (δ 1 * γ + δ (wordPerm (2 * (k + 2)) (fullWord k))) •
        mu F (d + 1) (vtx d 0) (vtx d (k + 1)) := by
  have hsum : (∑ η, δ η • Zpd.PaperM2.wordEvalPm F (2 * (k + 2)) (d + 1) η
      (fun i => joinMatrix γ d i.val)) =
      δ 1 • Zpd.PaperM2.wordEvalPm F (2 * (k + 2)) (d + 1) 1
          (fun i => joinMatrix γ d i.val) +
        δ (wordPerm (2 * (k + 2)) (fullWord k)) •
          Zpd.PaperM2.wordEvalPm F (2 * (k + 2)) (d + 1)
            (wordPerm (2 * (k + 2)) (fullWord k)) (fun i => joinMatrix γ d i.val) := by
    have hsub : ({1, wordPerm (2 * (k + 2)) (fullWord k)} :
        Finset (Equiv.Perm (Fin (2 * (k + 2))))) ⊆ Finset.univ := Finset.subset_univ _
    have htwo := Finset.sum_subset hsub (fun η _hηuniv hηpair => by
      have hη1 : η ≠ 1 := by
        intro h
        subst η
        exact hηpair (Finset.mem_insert_self 1 {wordPerm (2 * (k + 2)) (fullWord k)})
      have hητ : η ≠ wordPerm (2 * (k + 2)) (fullWord k) := by
        intro h
        subst η
        exact hηpair (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact hzero η hη1 hητ)
    rw [Finset.sum_pair (one_ne_full k)] at htwo
    exact htwo.symm
  unfold Zpd.PaperM2.evalPm
  rw [hsum, wordEval_id γ hd, wordEval_full γ hd, smul_smul, add_smul]

/-- **All-transposition minimal-pair exclusion.**  No closest unequal-scalar
pair can have the identity and the full adjacent-transposition product as its
endpoints. -/
theorem false_of_minimal_scalar_pair_allTranspositions
    {k d : ℕ} (hd : k + 2 ≤ d)
    (α β lam : Equiv.Perm (Fin (2 * (k + 2))) → F)
    (hσ : α 1 ≠ 0) (hτ : α (wordPerm (2 * (k + 2)) (fullWord k)) ≠ 0)
    (hst : lam 1 ≠ lam (wordPerm (2 * (k + 2)) (fullWord k)))
    (hmin : ∀ π₁ π₂, α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
      k + 2 ≤ Zpd.PaperM2.JoinDistance.transpositionDistance π₁ π₂)
    (hβ : ∀ η, β η = lam η * α η)
    (hZ : Zpd.PaperM2.ZPm F (2 * (k + 2)) (d + 1) α ⊆
      Zpd.PaperM2.ZPm F (2 * (k + 2)) (d + 1) β) : False := by
  let γ : F := -(α (wordPerm (2 * (k + 2)) (fullWord k)) / α 1)
  have hcoef : ∀ η, η ≠ 1 → η ≠ wordPerm (2 * (k + 2)) (fullWord k) →
      Zpd.PaperM2.wordEvalPm F (2 * (k + 2)) (d + 1) η
        (fun i => joinMatrix γ d i.val) ≠ 0 → α η = 0 := by
    intro η hη1 hητ hEval
    have hlens := strict_lens_of_wordEval_ne_zero γ hd η hEval hη1 hητ
    exact Zpd.PaperM2.TranspositionSync.eq_zero_of_minimal_scalar_pair_of_dist_lt_of_dist_lt
      α lam (fun σ τ => Zpd.PaperM2.JoinDistance.transpositionDistance σ τ)
      hmin hσ hτ hst hlens.1 hlens.2
  have hzeroα : ∀ η, η ≠ 1 → η ≠ wordPerm (2 * (k + 2)) (fullWord k) →
      α η • Zpd.PaperM2.wordEvalPm F (2 * (k + 2)) (d + 1) η
        (fun i => joinMatrix γ d i.val) = 0 := by
    intro η hη1 hητ
    by_cases hEval : Zpd.PaperM2.wordEvalPm F (2 * (k + 2)) (d + 1) η
        (fun i => joinMatrix γ d i.val) = 0
    · rw [hEval, smul_zero]
    · rw [hcoef η hη1 hητ hEval, zero_smul]
  have hzeroβ : ∀ η, η ≠ 1 → η ≠ wordPerm (2 * (k + 2)) (fullWord k) →
      β η • Zpd.PaperM2.wordEvalPm F (2 * (k + 2)) (d + 1) η
        (fun i => joinMatrix γ d i.val) = 0 := by
    intro η hη1 hητ
    by_cases hEval : Zpd.PaperM2.wordEvalPm F (2 * (k + 2)) (d + 1) η
        (fun i => joinMatrix γ d i.val) = 0
    · rw [hEval, smul_zero]
    · rw [hβ η, hcoef η hη1 hητ hEval, mul_zero, zero_smul]
  have hscalarα : α 1 * γ + α (wordPerm (2 * (k + 2)) (fullWord k)) = 0 := by
    dsimp [γ]
    field_simp [hσ]
    ring
  have hαzero : Zpd.PaperM2.evalPm F (2 * (k + 2)) (d + 1) α
      (fun i => joinMatrix γ d i.val) = 0 := by
    rw [evalPm_eq_endpoint_of_extra γ hd α hzeroα, hscalarα, zero_smul]
  have hβzero : Zpd.PaperM2.evalPm F (2 * (k + 2)) (d + 1) β
      (fun i => joinMatrix γ d i.val) = 0 := hZ hαzero
  rw [evalPm_eq_endpoint_of_extra γ hd β hzeroβ] at hβzero
  have hscalarβ : β 1 * γ + β (wordPerm (2 * (k + 2)) (fullWord k)) = 0 :=
    smul_mu_eq_zero F hβzero
  rw [hβ 1, hβ (wordPerm (2 * (k + 2)) (fullWord k))] at hscalarβ
  have hfactor : (lam 1 - lam (wordPerm (2 * (k + 2)) (fullWord k))) *
      (α 1 * γ) = 0 := by
    linear_combination hscalarβ - lam (wordPerm (2 * (k + 2)) (fullWord k)) * hscalarα
  have hαγ : α 1 * γ ≠ 0 := by
    intro hzero
    have hzeroτ : α (wordPerm (2 * (k + 2)) (fullWord k)) = 0 := by
      rw [hzero, zero_add] at hscalarα
      exact hscalarα
    exact hτ hzeroτ
  have hdiff : lam 1 - lam (wordPerm (2 * (k + 2)) (fullWord k)) = 0 :=
    (mul_eq_zero.mp hfactor).resolve_right hαγ
  exact hst (sub_eq_zero.mp hdiff)

end

end Zpd.PaperM2.SourceTranspositionJoin
