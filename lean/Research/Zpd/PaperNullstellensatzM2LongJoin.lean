import Research.Zpd.PaperNullstellensatzM2FixedPointJoin

/-!
# Arbitrary-length joining blocks

The two-label recurrence in `LabelledJoin` is a special case of a simpler
old/new list decomposition. If every new matrix kills every old matrix on
its right, then a nonzero product cannot contain an old label after a new
label. No duplicate-freeness or two-label hypothesis is needed.

We use a concrete column-support criterion for the annihilation premise. It
is satisfied simultaneously by all fixed-point and transposition connectors
at one new matrix vertex, so arbitrarily many such connectors can be joined
in one old prefix/new suffix recurrence.
-/

open scoped BigOperators
open Matrix
open Classical

namespace Zpd.PaperM2.LongJoin

open Zpd.PaperM2.RepairedJoinGadget
open Zpd.PaperM2.FixedPointJoin

noncomputable section

variable {F : Type*} [Field F]

/-- Every nonzero entry of `X` lies in column `b`. -/
def ColumnSupport {d : ℕ} (b : Fin d) (X : Matrix (Fin d) (Fin d) F) : Prop :=
  ∀ i j, j ≠ b → X i j = 0

/-- A matrix supported in column `b` kills every old matrix avoiding `b`. -/
theorem mul_eq_zero_of_columnSupport_of_avoid {d : ℕ} {b : Fin d}
    {U X : Matrix (Fin d) (Fin d) F}
    (hU : ColumnSupport b U) (hX : Avoid b X) : U * X = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _hk
  by_cases hk : k = b
  · subst k
    rw [hX.1, mul_zero]
  · rw [hU i k hk, zero_mul]

/-- Matrices assigned to old labels and to an arbitrary type of new labels. -/
def blockMatrix {α β : Type*} {d : ℕ}
    (x : α → Matrix (Fin d) (Fin d) F)
    (y : β → Matrix (Fin d) (Fin d) F) :
    (α ⊕ β) → Matrix (Fin d) (Fin d) F
  | Sum.inl a => x a
  | Sum.inr c => y c

/-- Product of the matrices selected by an old/new labelled word. -/
def blockProd {α β : Type*} {d : ℕ}
    (x : α → Matrix (Fin d) (Fin d) F)
    (y : β → Matrix (Fin d) (Fin d) F) (w : List (α ⊕ β)) :
    Matrix (Fin d) (Fin d) F :=
  (w.map (blockMatrix x y)).prod

/-- Products distribute over concatenation of labelled words. -/
theorem blockProd_append {α β : Type*} {d : ℕ}
    (x : α → Matrix (Fin d) (Fin d) F)
    (y : β → Matrix (Fin d) (Fin d) F) (w v : List (α ⊕ β)) :
    blockProd x y (w ++ v) = blockProd x y w * blockProd x y v := by
  unfold blockProd
  rw [List.map_append, List.prod_append]

/-- An all-old labelled product is the product of the old matrices. -/
theorem blockProd_old {α β : Type*} {d : ℕ}
    (x : α → Matrix (Fin d) (Fin d) F)
    (y : β → Matrix (Fin d) (Fin d) F) (P : List α) :
    blockProd x y (P.map Sum.inl) = (P.map x).prod := by
  unfold blockProd
  rw [List.map_map]
  rfl

/-- An all-new labelled product is the product of the new matrices. -/
theorem blockProd_new {α β : Type*} {d : ℕ}
    (x : α → Matrix (Fin d) (Fin d) F)
    (y : β → Matrix (Fin d) (Fin d) F) (N : List β) :
    blockProd x y (N.map Sum.inr) = (N.map y).prod := by
  unfold blockProd
  rw [List.map_map]
  rfl

/-- **Arbitrary joining-block decomposition.** A nonzero old/new product is
an old prefix followed by a new suffix, with the displayed product formula.
In particular, every old label occurs before every new label. -/
theorem exists_old_prefix_new_suffix_of_blockProd_ne_zero
    {α β : Type*} {d : ℕ} {b : Fin d}
    {x : α → Matrix (Fin d) (Fin d) F}
    {y : β → Matrix (Fin d) (Fin d) F}
    (hOld : ∀ a, Avoid b (x a))
    (hNew : ∀ c {X : Matrix (Fin d) (Fin d) F}, Avoid b X → y c * X = 0)
    {w : List (α ⊕ β)} (hprod : blockProd x y w ≠ 0) :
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
      obtain ⟨P, N, hsplit, hprodTail⟩ := ih htail
      cases z with
      | inl a =>
          refine ⟨a :: P, N, ?_, ?_⟩
          · rw [hsplit]
            rfl
          · change x a * blockProd x y zs =
              ((a :: P).map x).prod * (N.map y).prod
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
                have hzero : y c * x a = 0 := hNew c (hOld a)
                rw [← mul_assoc, ← mul_assoc, hzero, zero_mul, zero_mul]
          subst P
          refine ⟨[], c :: N, ?_, ?_⟩
          · rw [hsplit]
            rfl
          · change y c * blockProd x y zs =
              ([].map x).prod * ((c :: N).map y).prod
            rw [hprodTail]
            change y c * ((1 : Matrix (Fin d) (Fin d) F) * (N.map y).prod) =
              (1 : Matrix (Fin d) (Fin d) F) * (y c * (N.map y).prod)
            rw [one_mul, one_mul]

/-- The new suffix in the decomposition contains precisely the new labels of
the original word, and the old prefix contains precisely its old labels. -/
theorem exists_old_prefix_new_suffix_filter
    {α β : Type*} {d : ℕ} {b : Fin d}
    {x : α → Matrix (Fin d) (Fin d) F}
    {y : β → Matrix (Fin d) (Fin d) F}
    (hOld : ∀ a, Avoid b (x a))
    (hNew : ∀ c {X : Matrix (Fin d) (Fin d) F}, Avoid b X → y c * X = 0)
    {w : List (α ⊕ β)} (hprod : blockProd x y w ≠ 0) :
    ∃ P : List α, ∃ N : List β,
      w = P.map Sum.inl ++ N.map Sum.inr ∧
      blockProd x y w = (P.map x).prod * (N.map y).prod ∧
      P.map Sum.inl = w.filter (fun z => z.isLeft) ∧
      N.map Sum.inr = w.filter (fun z => z.isRight) := by
  obtain ⟨P, N, hsplit, hproduct⟩ :=
    exists_old_prefix_new_suffix_of_blockProd_ne_zero hOld hNew hprod
  refine ⟨P, N, hsplit, hproduct, ?_, ?_⟩
  · rw [hsplit]
    simp [List.filter_map, Function.comp_def]
  · rw [hsplit]
    simp [List.filter_map, Function.comp_def]

/-- Column support supplies the annihilation hypothesis used by the general
old/new decomposition. -/
theorem exists_old_prefix_new_suffix_of_columnSupport
    {α β : Type*} {d : ℕ} {b : Fin d}
    {x : α → Matrix (Fin d) (Fin d) F}
    {y : β → Matrix (Fin d) (Fin d) F}
    (hOld : ∀ a, Avoid b (x a))
    (hNew : ∀ c, ColumnSupport b (y c))
    {w : List (α ⊕ β)} (hprod : blockProd x y w ≠ 0) :
    ∃ P : List α, ∃ N : List β,
      w = P.map Sum.inl ++ N.map Sum.inr ∧
      blockProd x y w = (P.map x).prod * (N.map y).prod := by
  exact exists_old_prefix_new_suffix_of_blockProd_ne_zero hOld
    (fun c {X} hX => mul_eq_zero_of_columnSupport_of_avoid (hNew c) hX) hprod

/-- A full finite joining block occurs exactly once in the new suffix.  Its
length is exactly the number of new labels, independently of their original
positions in the nonzero word. -/
theorem exists_old_prefix_new_suffix_finite
    {α β : Type*} [Fintype β] {d : ℕ} {b : Fin d}
    {x : α → Matrix (Fin d) (Fin d) F}
    {y : β → Matrix (Fin d) (Fin d) F}
    (hOld : ∀ a, Avoid b (x a))
    (hNew : ∀ c {X : Matrix (Fin d) (Fin d) F}, Avoid b X → y c * X = 0)
    {w : List (α ⊕ β)} (hnodup : w.Nodup) (hall : ∀ c, Sum.inr c ∈ w)
    (hprod : blockProd x y w ≠ 0) :
    ∃ P : List α, ∃ N : List β,
      w = P.map Sum.inl ++ N.map Sum.inr ∧
      blockProd x y w = (P.map x).prod * (N.map y).prod ∧
      P.Nodup ∧ N.Nodup ∧ (∀ c, c ∈ N) ∧
      N.length = Fintype.card β ∧ w.length = P.length + Fintype.card β := by
  obtain ⟨P, N, hsplit, hproduct⟩ :=
    exists_old_prefix_new_suffix_of_blockProd_ne_zero hOld hNew hprod
  have hnodupSplit : (P.map Sum.inl ++ N.map Sum.inr).Nodup := by
    rwa [← hsplit]
  have hnodupParts := List.nodup_append.mp hnodupSplit
  have hP : P.Nodup := List.Nodup.of_map Sum.inl hnodupParts.1
  have hN : N.Nodup := List.Nodup.of_map Sum.inr hnodupParts.2.1
  have hmem : ∀ c, c ∈ N := by
    intro c
    have hc := hall c
    rw [hsplit, List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨a, _ha, heq⟩ := List.mem_map.mp hc
      cases heq
    · obtain ⟨e, he, heq⟩ := List.mem_map.mp hc
      cases heq
      exact he
  have hfin : N.toFinset = Finset.univ := by
    ext c
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hmem c
  have hlength : N.length = Fintype.card β := by
    rw [← List.toFinset_card_of_nodup hN, hfin, Finset.card_univ]
  have htotal : w.length = P.length + Fintype.card β := by
    rw [hsplit, List.length_append, List.length_map, List.length_map, hlength]
  exact ⟨P, N, hsplit, hproduct, hP, hN, hmem, hlength, htotal⟩

/-- Two new matrices indexed by their Boolean variable label. -/
def boolJoinMatrix {d : ℕ} (U V : Matrix (Fin d) (Fin d) F) :
    Bool → Matrix (Fin d) (Fin d) F
  | false => U
  | true => V

/-- **Two-label recurrence without collapse hypotheses.**  Unlike the earlier
pair theorem, no annihilation assumption on `U * V` or `V * U` is needed.
The old prefix contains only old labels, and the two possible suffixes give
exactly the two displayed products. -/
theorem exists_append_pair_without_collapse
    {α : Type*} {d : ℕ} {b : Fin d}
    {x : α → Matrix (Fin d) (Fin d) F}
    {U V Ruv Rvu : Matrix (Fin d) (Fin d) F}
    (hOld : ∀ a, Avoid b (x a))
    (hU : ∀ {X : Matrix (Fin d) (Fin d) F}, Avoid b X → U * X = 0)
    (hV : ∀ {X : Matrix (Fin d) (Fin d) F}, Avoid b X → V * X = 0)
    (hUV : U * V = Ruv) (hVU : V * U = Rvu)
    {w : List (α ⊕ Bool)} (hnodup : w.Nodup)
    (hfirst : Sum.inr false ∈ w) (hsecond : Sum.inr true ∈ w)
    (hprod : blockProd x (boolJoinMatrix U V) w ≠ 0) :
    ∃ P : List α,
      (w = P.map Sum.inl ++ [Sum.inr false, Sum.inr true] ∧
        blockProd x (boolJoinMatrix U V) w = (P.map x).prod * Ruv) ∨
      (w = P.map Sum.inl ++ [Sum.inr true, Sum.inr false] ∧
        blockProd x (boolJoinMatrix U V) w = (P.map x).prod * Rvu) := by
  have hkill : ∀ c {X : Matrix (Fin d) (Fin d) F},
      Avoid b X → boolJoinMatrix U V c * X = 0 := by
    intro c X hX
    cases c with
    | false => exact hU hX
    | true => exact hV hX
  have hall : ∀ c : Bool, Sum.inr c ∈ w := by
    intro c
    cases c with
    | false => exact hfirst
    | true => exact hsecond
  obtain ⟨P, N, hsplit, hproduct, _hP, hN, _hmem, hlength, _htotal⟩ :=
    exists_old_prefix_new_suffix_finite hOld hkill hnodup hall hprod
  have hlengthTwo : N.length = 2 := by
    simpa using hlength
  obtain ⟨c, e, rfl⟩ := List.length_eq_two.mp hlengthTwo
  cases c with
  | false =>
      cases e with
      | false => simp at hN
      | true =>
          refine ⟨P, Or.inl ⟨hsplit, ?_⟩⟩
          rw [hproduct, ← hUV]
          change (P.map x).prod * (U * (V * 1)) = (P.map x).prod * (U * V)
          rw [mul_one]
  | true =>
      cases e with
      | false =>
          refine ⟨P, Or.inr ⟨hsplit, ?_⟩⟩
          rw [hproduct, ← hVU]
          change (P.map x).prod * (V * (U * 1)) = (P.map x).prod * (V * U)
          rw [mul_one]
      | true => simp at hN

/-- Matrix units have the column support used by every concrete connector. -/
theorem columnSupport_mu {d : ℕ} (a b : Fin d) :
    ColumnSupport b (mu F d a b) := by
  intro i j hj
  rw [mu_apply]
  split_ifs with h
  · exact (hj h.2.symm).elim
  · rfl

/-- Column support is preserved by left multiplication on the right factor. -/
theorem columnSupport_mul_of_right {d : ℕ} {b : Fin d}
    {U V : Matrix (Fin d) (Fin d) F} (hV : ColumnSupport b V) :
    ColumnSupport b (U * V) := by
  intro i j hj
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _hk
  rw [hV k j hj, mul_zero]

/-- The first fixed-point connector has the required column support. -/
theorem columnSupport_fixedFirst {d : ℕ} (a b : Fin d) :
    ColumnSupport b (fixedFirst (F := F) a b) := by
  exact columnSupport_mu a b

/-- The second fixed-point connector has the required column support. -/
theorem columnSupport_fixedSecond {d : ℕ} (b : Fin d) :
    ColumnSupport b (fixedSecond (F := F) b) := by
  exact columnSupport_mu b b

/-- A transposition connector has the required column support. -/
theorem columnSupport_step {d : ℕ} (a b : Fin d) :
    ColumnSupport b (step (F := F) a b) := by
  intro i j hj
  rw [step, Matrix.add_apply, columnSupport_mu a b i j hj,
    columnSupport_mu b b i j hj, add_zero]

/-- An arbitrary family of fixed-point pairs at one new vertex.  The Boolean
bit distinguishes the first and second variable of each pair. -/
def fixedFamily {β : Type*} {d : ℕ} (a : β → Fin d) (b : Fin d) :
    β × Bool → Matrix (Fin d) (Fin d) F :=
  fun z => if z.2 then fixedSecond b else fixedFirst (a z.1) b

/-- Every member of a fixed-point family has the same new-column support. -/
theorem columnSupport_fixedFamily {β : Type*} {d : ℕ}
    (a : β → Fin d) (b : Fin d) (z : β × Bool) :
    ColumnSupport b (fixedFamily (F := F) a b z) := by
  rcases z with ⟨c, flag⟩
  cases flag with
  | false => exact columnSupport_fixedFirst (a c) b
  | true => exact columnSupport_fixedSecond b

/-- An arbitrary family of transposition connectors at one new vertex. -/
def stepFamily {β : Type*} {d : ℕ} (a : β → Fin d) (b : Fin d) :
    β → Matrix (Fin d) (Fin d) F :=
  fun c => step (a c) b

/-- Every member of a transposition family has the same new-column support. -/
theorem columnSupport_stepFamily {β : Type*} {d : ℕ}
    (a : β → Fin d) (b : Fin d) (c : β) :
    ColumnSupport b (stepFamily (F := F) a b c) := by
  exact columnSupport_step (a c) b

/-- A step at `a` absorbs every later step at the same new vertex `b`. -/
theorem step_mul_step_of_ne {d : ℕ} {a e b : Fin d} (heb : e ≠ b) :
    step (F := F) a b * step e b = step a b := by
  simp [step, mul_add, add_mul, mu_mul, heb.symm]

/-- One step, not only a pair, appends a forward matrix unit after any old
product avoiding the new vertex. -/
theorem mul_step_single_of_avoid {d : ℕ} {a b : Fin d}
    {P : Matrix (Fin d) (Fin d) F} (hP : Avoid b P) :
    P * step (F := F) a b = P * mu F d a b := by
  rw [step, mul_add, mul_loop_of_avoid hP, add_zero]

/-- **Arbitrary-length step product.**  A nonempty family product is exactly
its leftmost connector, independently of the length and later labels. -/
theorem listProd_stepFamily_cons {β : Type*} {d : ℕ}
    (a : β → Fin d) (b : Fin d) (ha : ∀ c, a c ≠ b) :
    ∀ (c : β) (N : List β),
      ((c :: N).map (stepFamily (F := F) a b)).prod = stepFamily a b c := by
  intro c N
  induction N generalizing c with
  | nil =>
      change step (a c) b * 1 = step (a c) b
      rw [mul_one]
  | cons e N ih =>
      change step (a c) b * ((e :: N).map (stepFamily a b)).prod = step (a c) b
      rw [ih]
      exact step_mul_step_of_ne (ha e)

/-- A complete old-prefix/new-suffix step block contributes exactly the
forward edge selected by the first new label. -/
theorem blockProd_old_new_stepFamily_cons
    {α β : Type*} {d : ℕ} {b : Fin d}
    (x : α → Matrix (Fin d) (Fin d) F) (a : β → Fin d)
    (P : List α) (c : β) (N : List β)
    (hP : Avoid b (P.map x).prod) (ha : ∀ e, a e ≠ b) :
    blockProd x (stepFamily a b)
      (P.map Sum.inl ++ (c :: N).map Sum.inr) =
        (P.map x).prod * mu F d (a c) b := by
  rw [blockProd_append, blockProd_old, blockProd_new,
    listProd_stepFamily_cons a b ha, stepFamily, mul_step_single_of_avoid hP]

/-- Every nonempty product of old matrices avoids the new vertex. -/
theorem avoid_oldListProd_cons {α : Type*} {d : ℕ} {b : Fin d}
    {x : α → Matrix (Fin d) (Fin d) F}
    (hOld : ∀ a, Avoid b (x a)) :
    ∀ (a : α) (P : List α), Avoid b (((a :: P).map x).prod) := by
  intro a P
  induction P generalizing a with
  | nil =>
      change Avoid b (x a * 1)
      rw [mul_one]
      exact hOld a
  | cons c P ih =>
      change Avoid b (x a * ((c :: P).map x).prod)
      exact avoid_mul (hOld a) (ih c)

/-- **Long joining recurrence at arbitrary positions.**  If a nonzero word
contains an old label and any number of new transposition labels, it is a
nonempty old prefix followed by a nonempty new suffix.  The whole product is
one forward matrix unit beyond the old product; the first new label selects
that edge, and the remaining new labels have no further effect. -/
theorem exists_old_cons_new_cons_stepFamily_of_blockProd_ne_zero
    {α β : Type*} {d : ℕ} {b : Fin d}
    {x : α → Matrix (Fin d) (Fin d) F} (a : β → Fin d)
    (hOld : ∀ z, Avoid b (x z)) (ha : ∀ c, a c ≠ b)
    {w : List (α ⊕ β)} (hprod : blockProd x (stepFamily a b) w ≠ 0)
    (hold : ∃ z, Sum.inl z ∈ w) (hnew : ∃ c, Sum.inr c ∈ w) :
    ∃ z : α, ∃ P : List α, ∃ c : β, ∃ N : List β,
      w = (z :: P).map Sum.inl ++ (c :: N).map Sum.inr ∧
      blockProd x (stepFamily a b) w =
        ((z :: P).map x).prod * mu F d (a c) b := by
  obtain ⟨P, N, hsplit, _hproduct⟩ :=
    exists_old_prefix_new_suffix_of_columnSupport hOld
      (columnSupport_stepFamily a b) hprod
  have hPne : P ≠ [] := by
    intro hP
    subst P
    obtain ⟨z, hz⟩ := hold
    rw [hsplit] at hz
    simp only [List.map_nil, List.nil_append, List.mem_map] at hz
    obtain ⟨c, _hc, heq⟩ := hz
    cases heq
  have hNne : N ≠ [] := by
    intro hN
    subst N
    obtain ⟨c, hc⟩ := hnew
    rw [hsplit] at hc
    simp only [List.map_nil, List.append_nil, List.mem_map] at hc
    obtain ⟨z, _hz, heq⟩ := hc
    cases heq
  cases P with
  | nil => exact (hPne rfl).elim
  | cons z P =>
      cases N with
      | nil => exact (hNne rfl).elim
      | cons c N =>
          refine ⟨z, P, c, N, hsplit, ?_⟩
          rw [hsplit]
          exact blockProd_old_new_stepFamily_cons x a (z :: P) c N
            (avoid_oldListProd_cons hOld z P) ha

/-- Arbitrarily many transposition connectors occurring at arbitrary positions
are forced into one suffix by nonvanishing of the product. -/
theorem exists_old_prefix_new_suffix_stepFamily
    {α β : Type*} {d : ℕ} {b : Fin d}
    {x : α → Matrix (Fin d) (Fin d) F} (a : β → Fin d)
    (hOld : ∀ c, Avoid b (x c)) {w : List (α ⊕ β)}
    (hprod : blockProd x (stepFamily a b) w ≠ 0) :
    ∃ P : List α, ∃ N : List β,
      w = P.map Sum.inl ++ N.map Sum.inr ∧
      blockProd x (stepFamily a b) w =
        (P.map x).prod * (N.map (stepFamily a b)).prod := by
  exact exists_old_prefix_new_suffix_of_columnSupport hOld
    (columnSupport_stepFamily a b) hprod

/-- Arbitrarily many fixed-point pairs occurring at arbitrary positions are
forced into one suffix by nonvanishing of the product. -/
theorem exists_old_prefix_new_suffix_fixedFamily
    {α β : Type*} {d : ℕ} {b : Fin d}
    {x : α → Matrix (Fin d) (Fin d) F} (a : β → Fin d)
    (hOld : ∀ c, Avoid b (x c)) {w : List (α ⊕ (β × Bool))}
    (hprod : blockProd x (fixedFamily a b) w ≠ 0) :
    ∃ P : List α, ∃ N : List (β × Bool),
      w = P.map Sum.inl ++ N.map Sum.inr ∧
      blockProd x (fixedFamily a b) w =
        (P.map x).prod * (N.map (fixedFamily a b)).prod := by
  exact exists_old_prefix_new_suffix_of_columnSupport hOld
    (columnSupport_fixedFamily a b) hprod

end

end Zpd.PaperM2.LongJoin

namespace Zpd.PaperM2.LongJoin

open Zpd.PaperM2.RepairedJoinGadget

noncomputable section

variable {F : Type*} [Field F]

/-- The arbitrary-label implementation specializes definitionally to the
canonical Boolean-labelled product. -/
theorem labelledProd_eq_blockProd {α : Type*} {d : ℕ}
    (x : α → Matrix (Fin d) (Fin d) F)
    (U V : Matrix (Fin d) (Fin d) F) (w : List (α ⊕ Bool)) :
    Zpd.PaperM2.LabelledJoin.labelledProd x U V w =
      blockProd x (boolJoinMatrix U V) w := by
  induction w with
  | nil => rfl
  | cons z zs ih =>
      cases z with
      | inl a =>
          change x a * Zpd.PaperM2.LabelledJoin.labelledProd x U V zs =
            x a * blockProd x (boolJoinMatrix U V) zs
          rw [ih]
      | inr c =>
          cases c with
          | false =>
              change U * Zpd.PaperM2.LabelledJoin.labelledProd x U V zs =
                U * blockProd x (boolJoinMatrix U V) zs
              rw [ih]
          | true =>
              change V * Zpd.PaperM2.LabelledJoin.labelledProd x U V zs =
                V * blockProd x (boolJoinMatrix U V) zs
              rw [ih]

/-- Canonical-product form of the two-label recurrence without either
collapsed-product annihilation premise. -/
theorem exists_append_pair_and_labelledProd_without_collapse
    {α : Type*} {d : ℕ} {b : Fin d}
    {x : α → Matrix (Fin d) (Fin d) F}
    {U V Ruv Rvu : Matrix (Fin d) (Fin d) F}
    (hOld : ∀ a, Avoid b (x a))
    (hU : ∀ {X : Matrix (Fin d) (Fin d) F}, Avoid b X → U * X = 0)
    (hV : ∀ {X : Matrix (Fin d) (Fin d) F}, Avoid b X → V * X = 0)
    (hUV : U * V = Ruv) (hVU : V * U = Rvu)
    {w : List (α ⊕ Bool)} (hnodup : w.Nodup)
    (hfirst : Sum.inr false ∈ w) (hsecond : Sum.inr true ∈ w)
    (hprod : Zpd.PaperM2.LabelledJoin.labelledProd x U V w ≠ 0) :
    ∃ P : List α,
      (w = P.map Sum.inl ++ [Sum.inr false, Sum.inr true] ∧
        Zpd.PaperM2.LabelledJoin.labelledProd x U V w =
          (P.map x).prod * Ruv) ∨
      (w = P.map Sum.inl ++ [Sum.inr true, Sum.inr false] ∧
        Zpd.PaperM2.LabelledJoin.labelledProd x U V w =
          (P.map x).prod * Rvu) := by
  rw [labelledProd_eq_blockProd] at hprod ⊢
  exact exists_append_pair_without_collapse hOld hU hV hUV hVU
    hnodup hfirst hsecond hprod

end

end Zpd.PaperM2.LongJoin

/-!
# Exact support-sensitive transposition-distance bounds

The joining induction can use the canonical `swapFactorsAux` factorization.
Its length is bounded by the exact supplied support list, rather than by a
fresh existential with no quantitative information.
-/

namespace Zpd.PaperM2.JoinDistance

open Equiv
open Classical

/-- The canonical transposition factorization uses at most one transposition
for each point of the supplied support list. -/
theorem length_swapFactorsAux_le {α : Type*} [DecidableEq α] :
    ∀ (l : List α) (f : Perm α)
      (h : ∀ {x}, f x ≠ x → x ∈ l),
      (Perm.swapFactorsAux l f h).val.length ≤ l.length := by
  intro l
  induction l with
  | nil =>
      intro f h
      exact Nat.zero_le _
  | cons a l ih =>
      intro f h
      unfold Perm.swapFactorsAux
      split_ifs with hfa
      · have htail : ∀ {x}, f x ≠ x → x ∈ l := by
          intro x hx
          apply List.mem_of_ne_of_mem _ (h hx)
          intro hxa
          subst x
          exact hx hfa.symm
        exact le_trans (ih f htail) (Nat.le_add_right _ _)
      · have htail : ∀ {x}, (swap a (f a) * f) x ≠ x → x ∈ l := by
          intro x hx
          have hne := Perm.ne_and_ne_of_swap_mul_apply_ne_self hx
          exact List.mem_of_ne_of_mem hne.2 (h hne.1)
        exact Nat.add_le_add_right (ih _ htail) 1

/-- Every permutation of a finite linearly ordered type is a product of at
most `Fintype.card α` transpositions. -/
theorem length_swapFactors_le {α : Type*} [Fintype α] [LinearOrder α]
    (f : Perm α) : (Perm.swapFactors f).val.length ≤ Fintype.card α := by
  let h : ∀ {x}, f x ≠ x → x ∈ (@Finset.univ α _).sort := by
    intro x _hx
    exact (Finset.mem_sort _).2 (Finset.mem_univ _)
  have hbound := length_swapFactorsAux_le ((@Finset.univ α _).sort) f h
  simpa [Perm.swapFactors] using hbound

/-- Relative transposition distance is bounded by the size of the underlying
finite type: `τ * σ⁻¹` has the canonical short factorization. -/
theorem exists_relative_swap_factorization
    {α : Type*} [Fintype α] [LinearOrder α] (σ τ : Perm α) :
    ∃ L : List (Perm α), L.prod = τ * σ⁻¹ ∧
      L.length ≤ Fintype.card α ∧ ∀ g ∈ L, g.IsSwap := by
  refine ⟨(Perm.swapFactors (τ * σ⁻¹)).val,
    (Perm.swapFactors (τ * σ⁻¹)).property.1,
    length_swapFactors_le _, (Perm.swapFactors (τ * σ⁻¹)).property.2⟩

end Zpd.PaperM2.JoinDistance
