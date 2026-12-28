import Research.Zpd.PaperNullstellensatzM2RepairedJoinGadget

/-!
# Fixed-point connectors for the repaired source-paper joining calculus

The P128 `Avoid` recurrence appends a disjoint transposition using two copies
of `step a b`.  This module supplies the complementary fixed-point operation.
Two new variables are assigned `E_{a,b}` and `E_{b,b}`.  In a nonzero word
they must occur after every old matrix and in this order; their product is
`E_{a,b}`.  Thus two fixed points are appended using one new matrix vertex,
without the extra transposition word produced by `step a b`.

Only algebraic joining identities are proved here.  Packaging the language of
all permutation words, longer cycles, and the final source wrapper remains
open.
-/

open scoped BigOperators
open Matrix
open Classical

namespace Zpd.PaperM2.FixedPointJoin

open Zpd.PaperM2.RepairedJoinGadget

noncomputable section

variable {F : Type*} [Field F]

/-- The forward matrix assigned to the first of two new fixed variables. -/
def fixedFirst {d : ℕ} (a b : Fin d) : Matrix (Fin d) (Fin d) F :=
  mu F d a b

/-- The loop assigned to the second of two new fixed variables. -/
def fixedSecond {d : ℕ} (b : Fin d) : Matrix (Fin d) (Fin d) F :=
  mu F d b b

/-- The first fixed matrix kills every old matrix on its right. -/
theorem fixedFirst_mul_of_avoid {d : ℕ} {a b : Fin d}
    {X : Matrix (Fin d) (Fin d) F} (hX : Avoid b X) :
    fixedFirst (F := F) a b * X = 0 := by
  exact mu_mul_eq_zero_of_row hX.1

/-- The second fixed matrix also kills every old matrix on its right. -/
theorem fixedSecond_mul_of_avoid {d : ℕ} {b : Fin d}
    {X : Matrix (Fin d) (Fin d) F} (hX : Avoid b X) :
    fixedSecond (F := F) b * X = 0 := by
  exact mu_mul_eq_zero_of_row hX.1

/-- No old matrix can follow the first fixed matrix in a nonzero product. -/
theorem fixedFirst_middle_of_avoid {d : ℕ} {a b : Fin d}
    {P X Q : Matrix (Fin d) (Fin d) F} (hX : Avoid b X) :
    P * fixedFirst (F := F) a b * X * Q = 0 := by
  calc
    P * fixedFirst (F := F) a b * X * Q =
        P * (fixedFirst (F := F) a b * X) * Q := by
      rw [mul_assoc P (fixedFirst (F := F) a b) X]
    _ = 0 := by rw [fixedFirst_mul_of_avoid hX, mul_zero, zero_mul]

/-- No old matrix can follow the second fixed matrix in a nonzero product. -/
theorem fixedSecond_middle_of_avoid {d : ℕ} {b : Fin d}
    {P X Q : Matrix (Fin d) (Fin d) F} (hX : Avoid b X) :
    P * fixedSecond (F := F) b * X * Q = 0 := by
  calc
    P * fixedSecond (F := F) b * X * Q =
        P * (fixedSecond (F := F) b * X) * Q := by
      rw [mul_assoc P (fixedSecond (F := F) b) X]
    _ = 0 := by rw [fixedSecond_mul_of_avoid hX, mul_zero, zero_mul]

/-- The ordered fixed pair collapses to the single forward matrix unit. -/
theorem fixedFirst_mul_fixedSecond {d : ℕ} {a b : Fin d} :
    fixedFirst (F := F) a b * fixedSecond (F := F) b = mu F d a b := by
  simp [fixedFirst, fixedSecond, mu_mul]

/-- The reversed fixed pair is zero, so it cannot occur in a nonzero word. -/
theorem fixedSecond_mul_fixedFirst {d : ℕ} {a b : Fin d} (hab : a ≠ b) :
    fixedSecond (F := F) b * fixedFirst (F := F) a b = 0 := by
  simp [fixedFirst, fixedSecond, mu_mul, hab.symm]

/-- After an old product, the ordered fixed pair appends exactly one edge. -/
theorem pair_fixed_of_avoid {d : ℕ} {a b : Fin d}
    {P : Matrix (Fin d) (Fin d) F} :
    P * fixedFirst (F := F) a b * fixedSecond (F := F) b =
      P * mu F d a b := by
  rw [mul_assoc, fixedFirst_mul_fixedSecond]

/-- After an old product, the reversed fixed pair vanishes. -/
theorem pair_fixed_reverse {d : ℕ} {a b : Fin d}
    {P : Matrix (Fin d) (Fin d) F} (hab : a ≠ b) :
    P * fixedSecond (F := F) b * fixedFirst (F := F) a b = 0 := by
  rw [mul_assoc, fixedSecond_mul_fixedFirst hab, mul_zero]

/-- The first fixed matrix avoids every vertex fresh for its endpoints. -/
lemma avoid_fixedFirst {d : ℕ} {a b c : Fin d}
    (hac : a ≠ c) (hbc : b ≠ c) :
    Avoid c (fixedFirst (F := F) a b) := by
  constructor
  · intro j
    simp [fixedFirst, mu_apply, hac]
  · intro i
    simp [fixedFirst, mu_apply, hbc]

/-- The second fixed matrix avoids every vertex fresh for its loop. -/
lemma avoid_fixedSecond {d : ℕ} {b c : Fin d} (hbc : b ≠ c) :
    Avoid c (fixedSecond (F := F) b) := by
  constructor
  · intro j
    simp [fixedSecond, mu_apply, hbc]
  · intro i
    simp [fixedSecond, mu_apply, hbc]

/-- The forward fixed matrix is not in the old-matrix `Avoid` class. -/
lemma not_avoid_fixedFirst {d : ℕ} {a b : Fin d} :
    ¬ Avoid b (fixedFirst (F := F) a b) := by
  intro h
  have hz : (1 : F) = 0 := by
    simpa [fixedFirst, mu_apply] using h.2 a
  exact one_ne_zero hz

/-- The loop fixed matrix is not in the old-matrix `Avoid` class. -/
lemma not_avoid_fixedSecond {d : ℕ} {b : Fin d} :
    ¬ Avoid b (fixedSecond (F := F) b) := by
  intro h
  have hz : (1 : F) = 0 := by
    simpa [fixedSecond, mu_apply] using h.1 b
  exact one_ne_zero hz

/-- The two fixed matrices are distinct when their forward edge is genuine. -/
lemma fixedFirst_ne_fixedSecond {d : ℕ} {a b : Fin d} (hab : a ≠ b) :
    fixedFirst (F := F) a b ≠ fixedSecond (F := F) b := by
  intro h
  have hentry := congr_fun (congr_fun h a) b
  simp [fixedFirst, fixedSecond, mu_apply, hab.symm] at hentry

/-- **Fixed-pair suffix theorem.**  Let every entry of a duplicate-free word
be either an old matrix avoiding `b`, `fixedFirst a b`, or `fixedSecond b`.
If both fixed matrices occur and the product is nonzero, the word ends with
`fixedFirst a b, fixedSecond b` in that order.  Consequently no old matrix
occurs after either new variable, and the reversed pair cannot occur. -/
theorem exists_append_fixedPair_of_prod_ne_zero {d : ℕ} {a b : Fin d}
    (hab : a ≠ b) {w : List (Matrix (Fin d) (Fin d) F)}
    (hw : ∀ X ∈ w, Avoid b X ∨
      X = fixedFirst (F := F) a b ∨ X = fixedSecond (F := F) b)
    (hnodup : w.Nodup)
    (hfirst : fixedFirst (F := F) a b ∈ w)
    (hsecond : fixedSecond (F := F) b ∈ w)
    (hprod : w.prod ≠ 0) :
    ∃ P : List (Matrix (Fin d) (Fin d) F),
      w = P ++ [fixedFirst (F := F) a b, fixedSecond (F := F) b] := by
  induction w with
  | nil => simp only [List.not_mem_nil] at hfirst
  | cons X xs ih =>
      have hn := List.nodup_cons.mp hnodup
      by_cases hX : Avoid b X
      · have hfirstXs : fixedFirst (F := F) a b ∈ xs := by
          rcases List.mem_cons.mp hfirst with heq | hmem
          · subst X
            exact (not_avoid_fixedFirst hX).elim
          · exact hmem
        have hsecondXs : fixedSecond (F := F) b ∈ xs := by
          rcases List.mem_cons.mp hsecond with heq | hmem
          · subst X
            exact (not_avoid_fixedSecond hX).elim
          · exact hmem
        have hprodXs : xs.prod ≠ 0 := by
          intro hz
          apply hprod
          rw [List.prod_cons, hz, mul_zero]
        obtain ⟨P, hP⟩ := ih
          (fun Y hY => hw Y (List.mem_cons_of_mem X hY)) hn.2
          hfirstXs hsecondXs hprodXs
        refine ⟨X :: P, ?_⟩
        rw [hP]
        rfl
      · have hXcases := hw X (List.mem_cons_self)
        have hXnew : X = fixedFirst (F := F) a b ∨
            X = fixedSecond (F := F) b := by
          rcases hXcases with hold | hnew
          · exact (hX hold).elim
          · exact hnew
        rcases hXnew with hfirstEq | hsecondEq
        · subst X
          have hsecondXs : fixedSecond (F := F) b ∈ xs := by
            rcases List.mem_cons.mp hsecond with heq | hmem
            · exact (fixedFirst_ne_fixedSecond hab heq.symm).elim
            · exact hmem
          cases xs with
          | nil => simp only [List.not_mem_nil] at hsecondXs
          | cons Y ys =>
              have hYcases := hw Y (by simp)
              by_cases hY : Avoid b Y
              · exfalso
                apply hprod
                rw [List.prod_cons, List.prod_cons, ← mul_assoc,
                  fixedFirst_mul_of_avoid hY, zero_mul]
              · have hYsecond : Y = fixedSecond (F := F) b := by
                  rcases hYcases with hold | hYfirst | hYsecond
                  · exact (hY hold).elim
                  · exfalso
                    apply hn.1
                    rw [hYfirst]
                    exact List.mem_cons_self
                  · exact hYsecond
                subst Y
                cases ys with
                | nil => exact ⟨[], rfl⟩
                | cons Z zs =>
                    have hZcases := hw Z (by simp)
                    have hZavoid : Avoid b Z := by
                      rcases hZcases with hold | hZfirst | hZsecond
                      · exact hold
                      · exfalso
                        apply hn.1
                        rw [hZfirst]
                        exact List.mem_cons_of_mem (fixedSecond (F := F) b)
                          (List.mem_cons_self)
                      · exfalso
                        apply (List.nodup_cons.mp hn.2).1
                        rw [hZsecond]
                        exact List.mem_cons_self
                    exfalso
                    apply hprod
                    simp only [List.prod_cons, ← mul_assoc]
                    rw [fixedFirst_mul_fixedSecond]
                    change fixedFirst (F := F) a b * Z * zs.prod = 0
                    rw [fixedFirst_mul_of_avoid hZavoid, zero_mul]
        · subst X
          have hfirstXs : fixedFirst (F := F) a b ∈ xs := by
            rcases List.mem_cons.mp hfirst with heq | hmem
            · exact (fixedFirst_ne_fixedSecond hab heq).elim
            · exact hmem
          cases xs with
          | nil => simp only [List.not_mem_nil] at hfirstXs
          | cons Y ys =>
              have hYcases := hw Y (by simp)
              by_cases hY : Avoid b Y
              · exfalso
                apply hprod
                rw [List.prod_cons, List.prod_cons, ← mul_assoc,
                  fixedSecond_mul_of_avoid hY, zero_mul]
              · have hYfirst : Y = fixedFirst (F := F) a b := by
                  rcases hYcases with hold | hYfirst | hYsecond
                  · exact (hY hold).elim
                  · exact hYfirst
                  · exfalso
                    apply hn.1
                    rw [hYsecond]
                    exact List.mem_cons_self
                subst Y
                exfalso
                apply hprod
                rw [List.prod_cons, List.prod_cons, ← mul_assoc,
                  fixedSecond_mul_fixedFirst hab, zero_mul]

/-- List-product form of the first middle cancellation, for a later
permutation-language induction. -/
theorem listProd_fixedFirst_middle {d : ℕ} {a b : Fin d}
    (P Q : List (Matrix (Fin d) (Fin d) F))
    {X : Matrix (Fin d) (Fin d) F} (hX : Avoid b X) :
    (P ++ fixedFirst (F := F) a b :: X :: Q).prod = 0 := by
  simpa only [List.prod_append, List.prod_cons, List.prod_nil, mul_one,
    mul_assoc] using
    (fixedFirst_middle_of_avoid (P := P.prod) (Q := Q.prod) hX)

/-- List-product form of the second middle cancellation. -/
theorem listProd_fixedSecond_middle {d : ℕ} {b : Fin d}
    (P Q : List (Matrix (Fin d) (Fin d) F))
    {X : Matrix (Fin d) (Fin d) F} (hX : Avoid b X) :
    (P ++ fixedSecond (F := F) b :: X :: Q).prod = 0 := by
  simpa only [List.prod_append, List.prod_cons, List.prod_nil, mul_one,
    mul_assoc] using
    (fixedSecond_middle_of_avoid (P := P.prod) (Q := Q.prod) hX)

/-- List-product form of the ordered-pair recurrence. -/
theorem listProd_pair_fixed {d : ℕ} {a b : Fin d}
    (P : List (Matrix (Fin d) (Fin d) F)) :
    (P ++ [fixedFirst (F := F) a b, fixedSecond (F := F) b]).prod =
      P.prod * mu F d a b := by
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one]
  rw [fixedFirst_mul_fixedSecond]


/-- **Fixed-pair language/product recurrence.**  A nonzero word with the
fixed-pair hypotheses is an old prefix followed by the ordered pair, and its
product is the old product times one forward matrix unit. -/
theorem exists_append_and_prod_eq_of_prod_ne_zero {d : ℕ} {a b : Fin d}
    (hab : a ≠ b) {w : List (Matrix (Fin d) (Fin d) F)}
    (hw : ∀ X ∈ w, Avoid b X ∨
      X = fixedFirst (F := F) a b ∨ X = fixedSecond (F := F) b)
    (hnodup : w.Nodup)
    (hfirst : fixedFirst (F := F) a b ∈ w)
    (hsecond : fixedSecond (F := F) b ∈ w)
    (hprod : w.prod ≠ 0) :
    ∃ P : List (Matrix (Fin d) (Fin d) F),
      w = P ++ [fixedFirst (F := F) a b, fixedSecond (F := F) b] ∧
      w.prod = P.prod * mu F d a b := by
  obtain ⟨P, hP⟩ := exists_append_fixedPair_of_prod_ne_zero
    hab hw hnodup hfirst hsecond hprod
  refine ⟨P, hP, ?_⟩
  rw [hP]
  exact listProd_pair_fixed P

end

end Zpd.PaperM2.FixedPointJoin

/-!
# Labelled joining pairs and their exact nonzero-word recurrence

Matrix equality is not a reliable way to distinguish the two new variables:
the transposition connector deliberately uses the same matrix twice.  This
module therefore labels variables by `Sum α Bool`.  The two `Bool` labels are
the first and second new variables, while `Sum.inl` labels all old variables.

The main theorem says that every nonzero duplicate-free word containing both
new labels ends with those labels.  Both orders are allowed, and each has an
explicit product recurrence.  The fixed-point instance eliminates the reversed
order.  The transposition instance retains both orders with the same forward
edge.  No assertion about longer cycles or the final source theorem is made.
-/

open scoped BigOperators
open Matrix
open Classical

namespace Zpd.PaperM2.LabelledJoin

open Zpd.PaperM2.RepairedJoinGadget
open Zpd.PaperM2.FixedPointJoin

noncomputable section

variable {F : Type*} [Field F]

/-- Matrices assigned to old labels and to the two new Boolean labels. -/
def joinMatrix {α : Type*} {d : ℕ} (x : α → Matrix (Fin d) (Fin d) F)
    (U V : Matrix (Fin d) (Fin d) F) :
    (α ⊕ Bool) → Matrix (Fin d) (Fin d) F
  | Sum.inl a => x a
  | Sum.inr false => U
  | Sum.inr true => V

/-- Product of the matrices selected by a list of labelled variables. -/
def labelledProd {α : Type*} {d : ℕ} (x : α → Matrix (Fin d) (Fin d) F)
    (U V : Matrix (Fin d) (Fin d) F) (w : List (α ⊕ Bool)) :
    Matrix (Fin d) (Fin d) F :=
  (w.map (joinMatrix x U V)).prod

/-- **Exact joining-pair recurrence.**  Assume old matrices avoid `b`, either
new matrix kills an old matrix on its right, and each order of the new pair
collapses to a matrix which also kills old matrices.  Then every nonzero
duplicate-free labelled word containing both new labels ends with the two new
labels.  The two possible orders give the two displayed product formulas. -/
theorem exists_append_pair_and_labelledProd_eq {α : Type*} {d : ℕ}
    {b : Fin d} {x : α → Matrix (Fin d) (Fin d) F}
    {U V Ruv Rvu : Matrix (Fin d) (Fin d) F}
    (hOld : ∀ a, Avoid b (x a))
    (hU : ∀ {X : Matrix (Fin d) (Fin d) F}, Avoid b X → U * X = 0)
    (hV : ∀ {X : Matrix (Fin d) (Fin d) F}, Avoid b X → V * X = 0)
    (hUV : U * V = Ruv) (hVU : V * U = Rvu)
    (hRuv : ∀ {X : Matrix (Fin d) (Fin d) F}, Avoid b X → Ruv * X = 0)
    (hRvu : ∀ {X : Matrix (Fin d) (Fin d) F}, Avoid b X → Rvu * X = 0)
    {w : List (α ⊕ Bool)} (hnodup : w.Nodup)
    (hfirst : Sum.inr false ∈ w) (hsecond : Sum.inr true ∈ w)
    (hprod : labelledProd x U V w ≠ 0) :
    ∃ P : List (α ⊕ Bool),
      (w = P ++ [Sum.inr false, Sum.inr true] ∧
        labelledProd x U V w = labelledProd x U V P * Ruv) ∨
      (w = P ++ [Sum.inr true, Sum.inr false] ∧
        labelledProd x U V w = labelledProd x U V P * Rvu) := by
  induction w with
  | nil => simp only [List.not_mem_nil] at hfirst
  | cons Y ys ih =>
      have hn := List.nodup_cons.mp hnodup
      cases Y with
      | inl c =>
          have hfirstYs : Sum.inr false ∈ ys := by
            rcases List.mem_cons.mp hfirst with heq | hmem
            · cases heq
            · exact hmem
          have hsecondYs : Sum.inr true ∈ ys := by
            rcases List.mem_cons.mp hsecond with heq | hmem
            · cases heq
            · exact hmem
          have hprodYs : labelledProd x U V ys ≠ 0 := by
            intro hz
            apply hprod
            change x c * (List.map (joinMatrix x U V) ys).prod = 0
            change (List.map (joinMatrix x U V) ys).prod = 0 at hz
            rw [hz, mul_zero]
          obtain ⟨P, hP⟩ := ih hn.2 hfirstYs hsecondYs hprodYs
          refine ⟨Sum.inl c :: P, ?_⟩
          rcases hP with hforward | hreverse
          · left
            refine ⟨?_, ?_⟩
            · rw [hforward.1]
              rfl
            · change x c * labelledProd x U V ys =
                (x c * labelledProd x U V P) * Ruv
              rw [hforward.2, mul_assoc]
          · right
            refine ⟨?_, ?_⟩
            · rw [hreverse.1]
              rfl
            · change x c * labelledProd x U V ys =
                (x c * labelledProd x U V P) * Rvu
              rw [hreverse.2, mul_assoc]
      | inr first =>
          cases first with
          | false =>
              have hsecondYs : Sum.inr true ∈ ys := by
                rcases List.mem_cons.mp hsecond with heq | hmem
                · cases heq
                · exact hmem
              cases ys with
              | nil => simp only [List.not_mem_nil] at hsecondYs
              | cons Z zs =>
                  cases Z with
                  | inl c =>
                      exfalso
                      apply hprod
                      simp only [labelledProd, List.map_cons, List.prod_cons,
                        joinMatrix, ← mul_assoc]
                      rw [hU (hOld c), zero_mul]
                  | inr second =>
                      cases second with
                      | false =>
                          exfalso
                          apply hn.1
                          exact List.mem_cons_self
                      | true =>
                          cases zs with
                          | nil =>
                              refine ⟨[], Or.inl ⟨rfl, ?_⟩⟩
                              simp only [labelledProd, List.map_cons, List.map_nil,
                                List.prod_cons, List.prod_nil, joinMatrix, hUV,
                                mul_one, one_mul]
                          | cons W ws =>
                              cases W with
                              | inl c =>
                                  exfalso
                                  apply hprod
                                  simp only [labelledProd, List.map_cons,
                                    List.prod_cons, joinMatrix, ← mul_assoc]
                                  rw [hUV, hRuv (hOld c), zero_mul]
                              | inr third =>
                                  cases third with
                                  | false =>
                                      exfalso
                                      apply hn.1
                                      exact List.mem_cons_of_mem (Sum.inr true)
                                        List.mem_cons_self
                                  | true =>
                                      exfalso
                                      apply (List.nodup_cons.mp hn.2).1
                                      exact List.mem_cons_self
          | true =>
              have hfirstYs : Sum.inr false ∈ ys := by
                rcases List.mem_cons.mp hfirst with heq | hmem
                · cases heq
                · exact hmem
              cases ys with
              | nil => simp only [List.not_mem_nil] at hfirstYs
              | cons Z zs =>
                  cases Z with
                  | inl c =>
                      exfalso
                      apply hprod
                      simp only [labelledProd, List.map_cons, List.prod_cons,
                        joinMatrix, ← mul_assoc]
                      rw [hV (hOld c), zero_mul]
                  | inr second =>
                      cases second with
                      | false =>
                          cases zs with
                          | nil =>
                              refine ⟨[], Or.inr ⟨rfl, ?_⟩⟩
                              simp only [labelledProd, List.map_cons, List.map_nil,
                                List.prod_cons, List.prod_nil, joinMatrix, hVU,
                                mul_one, one_mul]
                          | cons W ws =>
                              cases W with
                              | inl c =>
                                  exfalso
                                  apply hprod
                                  simp only [labelledProd, List.map_cons,
                                    List.prod_cons, joinMatrix, ← mul_assoc]
                                  rw [hVU, hRvu (hOld c), zero_mul]
                              | inr third =>
                                  cases third with
                                  | false =>
                                      exfalso
                                      apply (List.nodup_cons.mp hn.2).1
                                      exact List.mem_cons_self
                                  | true =>
                                      exfalso
                                      apply hn.1
                                      exact List.mem_cons_of_mem (Sum.inr false)
                                        List.mem_cons_self
                      | true =>
                          exfalso
                          apply hn.1
                          exact List.mem_cons_self

/-- Fixed-point specialization: the reversed order has zero product, so only
`false, true` survives and its product appends `mu F d a b`. -/
theorem exists_append_fixedPair_and_labelledProd_eq {α : Type*} {d : ℕ}
    {a b : Fin d} {x : α → Matrix (Fin d) (Fin d) F} (hab : a ≠ b)
    (hOld : ∀ c, Avoid b (x c))
    {w : List (α ⊕ Bool)} (hnodup : w.Nodup)
    (hfirst : Sum.inr false ∈ w) (hsecond : Sum.inr true ∈ w)
    (hprod : labelledProd x (fixedFirst a b) (fixedSecond b) w ≠ 0) :
    ∃ P : List (α ⊕ Bool),
      w = P ++ [Sum.inr false, Sum.inr true] ∧
      labelledProd x (fixedFirst a b) (fixedSecond b) w =
        labelledProd x (fixedFirst a b) (fixedSecond b) P * mu F d a b := by
  obtain ⟨P, hP⟩ := exists_append_pair_and_labelledProd_eq
    (Ruv := mu F d a b) (Rvu := 0) hOld
    (fun hX => fixedFirst_mul_of_avoid hX)
    (fun hX => fixedSecond_mul_of_avoid hX)
    fixedFirst_mul_fixedSecond (fixedSecond_mul_fixedFirst hab)
    (fun hX => mu_mul_eq_zero_of_row hX.1)
    (fun hX => by rw [zero_mul]) hnodup hfirst hsecond hprod
  rcases hP with hforward | hreverse
  · exact ⟨P, hforward⟩
  · exfalso
    apply hprod
    rw [hreverse.2, mul_zero]

/-- Transposition specialization: both new-label orders survive, with the
same collapsed joining matrix.  If the old product avoids `b`, the canonical
`pair_step_of_avoid` theorem subsequently converts it to one forward edge. -/
theorem exists_append_stepPair_and_labelledProd_eq {α : Type*} {d : ℕ}
    {a b : Fin d} {x : α → Matrix (Fin d) (Fin d) F} (hab : a ≠ b)
    (hOld : ∀ c, Avoid b (x c))
    {w : List (α ⊕ Bool)} (hnodup : w.Nodup)
    (hfirst : Sum.inr false ∈ w) (hsecond : Sum.inr true ∈ w)
    (hprod : labelledProd x (step a b) (step a b) w ≠ 0) :
    ∃ P : List (α ⊕ Bool),
      (w = P ++ [Sum.inr false, Sum.inr true] ∨
        w = P ++ [Sum.inr true, Sum.inr false]) ∧
      labelledProd x (step a b) (step a b) w =
        labelledProd x (step a b) (step a b) P * step a b := by
  obtain ⟨P, hP⟩ := exists_append_pair_and_labelledProd_eq
    (Ruv := step a b) (Rvu := step a b) hOld
    (fun hX => step_mul_of_avoid hX)
    (fun hX => step_mul_of_avoid hX)
    (step_sq hab) (step_sq hab)
    (fun hX => step_mul_of_avoid hX)
    (fun hX => step_mul_of_avoid hX)
    hnodup hfirst hsecond hprod
  rcases hP with hforward | hreverse
  · exact ⟨P, Or.inl hforward.1, hforward.2⟩
  · exact ⟨P, Or.inr hreverse.1, hreverse.2⟩


/-- Forward-edge product for the ordered transposition pair, under the old
product's `Avoid` hypothesis. -/
theorem labelledProd_stepPair_forward_of_avoid {α : Type*} {d : ℕ}
    {a b : Fin d} {x : α → Matrix (Fin d) (Fin d) F} (hab : a ≠ b)
    {P : List (α ⊕ Bool)}
    (hP : Avoid b (labelledProd x (step a b) (step a b) P)) :
    labelledProd x (step a b) (step a b)
      (P ++ [Sum.inr false, Sum.inr true]) =
        labelledProd x (step a b) (step a b) P * mu F d a b := by
  simpa only [labelledProd, List.map_append, List.map_cons, List.map_nil,
    List.prod_append, List.prod_cons, List.prod_nil, joinMatrix, mul_one,
    mul_assoc] using pair_step_of_avoid hP hab

/-- The reversed transposition labels have the same forward-edge product. -/
theorem labelledProd_stepPair_reverse_of_avoid {α : Type*} {d : ℕ}
    {a b : Fin d} {x : α → Matrix (Fin d) (Fin d) F} (hab : a ≠ b)
    {P : List (α ⊕ Bool)}
    (hP : Avoid b (labelledProd x (step a b) (step a b) P)) :
    labelledProd x (step a b) (step a b)
      (P ++ [Sum.inr true, Sum.inr false]) =
        labelledProd x (step a b) (step a b) P * mu F d a b := by
  simpa only [labelledProd, List.map_append, List.map_cons, List.map_nil,
    List.prod_append, List.prod_cons, List.prod_nil, joinMatrix, mul_one,
    mul_assoc] using pair_step_of_avoid hP hab


end

end Zpd.PaperM2.LabelledJoin
