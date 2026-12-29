import Research.Zpd.PaperNullstellensatzM2TwoCycleIntegration

/-!
# Scalar integration for two nondegenerate cycle gadgets

The local ordered-word theorem and the cycle-lens distance theorem are
combined at the permutation level. Left and right cycles are extended along
the two summands of `Fin (n₁ + n₂)`. Every mixed aligned product has source
coefficient zero for a closest unequal-scalar pair. The two remaining
endpoint evaluations then force the two scalars to agree.
-/

open scoped BigOperators
open Equiv Matrix
open Classical

namespace Zpd.PaperM2.TwoCycleJoin

noncomputable section

variable {F : Type*} [Field F]

/-- The nondegenerate cycle length supplies the ordinary label bound without
an anonymous arithmetic proof term. -/
lemma two_le_of_three_le {n : ℕ} (hn : 3 ≤ n) : 2 ≤ n := by
  have h23 : 2 ≤ 3 := of_decide_eq_true rfl
  exact Nat.le_trans h23 hn

/-- A nondegenerate cycle has a nonzero midpoint. -/
lemma zero_ne_div_two_of_three_le {n : ℕ} (hn : 3 ≤ n) : 0 ≠ n / 2 := by
  have h2n : 2 ≤ n := two_le_of_three_le hn
  have hpos : 0 < n / 2 := Nat.div_pos h2n (of_decide_eq_true rfl)
  have hne : n / 2 ≠ 0 := Nat.pos_iff_ne_zero.mp hpos
  exact hne.symm

/-- Extend a permutation along an embedding into a finite type. -/
def liftPerm {ι : Type*} [Fintype ι] {m : ℕ}
    (e : ι ↪ Fin m) (p : Equiv.Perm ι) : Equiv.Perm (Fin m) :=
  p.viaFintypeEmbedding e

@[simp] lemma liftPerm_apply_image {ι : Type*} [Fintype ι] {m : ℕ}
    (e : ι ↪ Fin m) (p : Equiv.Perm ι) (x : ι) :
    liftPerm e p (e x) = e (p x) := by
  exact Equiv.Perm.viaFintypeEmbedding_apply_image p e x

lemma liftPerm_apply_notMem {ι : Type*} [Fintype ι] {m : ℕ}
    (e : ι ↪ Fin m) (p : Equiv.Perm ι) {z : Fin m}
    (hz : z ∉ Set.range e) : liftPerm e p z = z := by
  exact Equiv.Perm.viaFintypeEmbedding_apply_notMem_range p e hz

@[simp] lemma liftPerm_one {ι : Type*} [Fintype ι] {m : ℕ}
    (e : ι ↪ Fin m) : liftPerm e (1 : Equiv.Perm ι) = 1 := by
  unfold liftPerm Equiv.Perm.viaFintypeEmbedding
  exact Equiv.Perm.extendDomain_one _

lemma liftPerm_mul {ι : Type*} [Fintype ι] {m : ℕ}
    (e : ι ↪ Fin m) (p q : Equiv.Perm ι) :
    liftPerm e (p * q) = liftPerm e p * liftPerm e q := by
  unfold liftPerm Equiv.Perm.viaFintypeEmbedding
  exact (Equiv.Perm.extendDomain_mul e.toEquivRange p q).symm

lemma liftPerm_injective {ι : Type*} [Fintype ι] {m : ℕ}
    (e : ι ↪ Fin m) : Function.Injective (liftPerm e) := by
  intro p q hpq
  apply Equiv.ext
  intro x
  apply e.injective
  have hx := congrArg (fun r : Equiv.Perm (Fin m) => r (e x)) hpq
  simpa only [liftPerm_apply_image] using hx

lemma liftPerm_isCycle {ι : Type*} [Fintype ι] {m : ℕ}
    (e : ι ↪ Fin m) {p : Equiv.Perm ι} (hp : p.IsCycle) :
    (liftPerm e p).IsCycle := by
  unfold liftPerm Equiv.Perm.viaFintypeEmbedding
  exact hp.extendDomain _

lemma liftPerm_swap {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (e : ι ↪ Fin m) (x y : ι) :
    liftPerm e (Equiv.swap x y) = Equiv.swap (e x) (e y) := by
  apply Equiv.ext
  intro z
  by_cases hz : z ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hz
    by_cases hxa : a = x
    · subst a
      rw [liftPerm_apply_image, Equiv.swap_apply_left, Equiv.swap_apply_left]
    by_cases hya : a = y
    · subst a
      rw [liftPerm_apply_image, Equiv.swap_apply_right, Equiv.swap_apply_right]
    have hxe : e a ≠ e x := e.injective.ne hxa
    have hye : e a ≠ e y := e.injective.ne hya
    rw [liftPerm_apply_image, Equiv.swap_apply_of_ne_of_ne hxa hya,
      Equiv.swap_apply_of_ne_of_ne hxe hye]
  · have hzx : z ≠ e x := by
      intro heq
      exact hz ⟨x, heq.symm⟩
    have hzy : z ≠ e y := by
      intro heq
      exact hz ⟨y, heq.symm⟩
    rw [liftPerm_apply_notMem e (Equiv.swap x y) hz,
      Equiv.swap_apply_of_ne_of_ne hzx hzy]

/-- Extension preserves the identity/full/shortened-cycle alternatives. -/
lemma liftPerm_cycleLensChoice {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (e : ι ↪ Fin m) {c g : Equiv.Perm ι}
    (h : JoinDistance.CycleLensChoice c g) :
    JoinDistance.CycleLensChoice (liftPerm e c) (liftPerm e g) := by
  rcases h with rfl | rfl | hshort
  · exact Or.inl (liftPerm_one e)
  · exact Or.inr (Or.inl rfl)
  · obtain ⟨x, hx, hxx, rfl⟩ := hshort
    apply Or.inr
    apply Or.inr
    refine ⟨e x, ?_, ?_, ?_⟩
    · rw [liftPerm_apply_image]
      exact e.injective.ne hx
    · rw [liftPerm_apply_image, liftPerm_apply_image]
      exact e.injective.ne hxx
    · rw [liftPerm_mul, liftPerm_swap, liftPerm_apply_image]

/-- Extensions along disjoint-range embeddings are disjoint. -/
lemma liftPerm_disjoint_of_forall_notMem
    {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ℕ}
    (e : ι ↪ Fin m) (f : κ ↪ Fin m)
    (hdisj : ∀ z, z ∈ Set.range e → z ∉ Set.range f)
    (p : Equiv.Perm ι) (q : Equiv.Perm κ) :
    Equiv.Perm.Disjoint (liftPerm e p) (liftPerm f q) := by
  intro z
  by_cases hz : z ∈ Set.range e
  · exact Or.inr (liftPerm_apply_notMem f q (hdisj z hz))
  · exact Or.inl (liftPerm_apply_notMem e p hz)

/-- The left label embedding in a two-block word. -/
def leftLabelEmb {n₁ n₂ : ℕ} : Fin n₁ ↪ Fin (n₁ + n₂) :=
  Function.Embedding.inl.trans finSumFinEquiv.toEmbedding

/-- The right label embedding in a two-block word. -/
def rightLabelEmb {n₁ n₂ : ℕ} : Fin n₂ ↪ Fin (n₁ + n₂) :=
  Function.Embedding.inr.trans finSumFinEquiv.toEmbedding

lemma notMem_rightRange_of_leftRange {n₁ n₂ : ℕ} {z : Fin (n₁ + n₂)}
    (hz : z ∈ Set.range (leftLabelEmb (n₁ := n₁) (n₂ := n₂))) :
    z ∉ Set.range (rightLabelEmb (n₁ := n₁) (n₂ := n₂)) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, hx⟩ := hz
  have heq : (finSumFinEquiv (Sum.inl x) : Fin (n₁ + n₂)) =
      finSumFinEquiv (Sum.inr y) := by
    exact hx.trans hy.symm
  have hsum := finSumFinEquiv.injective heq
  cases hsum

lemma notMem_leftRange_of_rightRange {n₁ n₂ : ℕ} {z : Fin (n₁ + n₂)}
    (hz : z ∈ Set.range (rightLabelEmb (n₁ := n₁) (n₂ := n₂))) :
    z ∉ Set.range (leftLabelEmb (n₁ := n₁) (n₂ := n₂)) := by
  intro hleft
  exact notMem_rightRange_of_leftRange hleft hz

/-- The permutation acting independently on the two blocks. -/
def alignedPerm {n₁ n₂ : ℕ} (p : Equiv.Perm (Fin n₁))
    (q : Equiv.Perm (Fin n₂)) : Equiv.Perm (Fin (n₁ + n₂)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p q)

lemma alignedPerm_apply_left {n₁ n₂ : ℕ} (p : Equiv.Perm (Fin n₁))
    (q : Equiv.Perm (Fin n₂)) (x : Fin n₁) :
    alignedPerm p q (leftLabelEmb x) = leftLabelEmb (p x) := by
  unfold alignedPerm
  rw [Equiv.permCongr_apply]
  rw [show leftLabelEmb x = finSumFinEquiv (Sum.inl x) from rfl,
    Equiv.symm_apply_apply]
  rfl

lemma alignedPerm_apply_right {n₁ n₂ : ℕ} (p : Equiv.Perm (Fin n₁))
    (q : Equiv.Perm (Fin n₂)) (y : Fin n₂) :
    alignedPerm p q (rightLabelEmb y) = rightLabelEmb (q y) := by
  unfold alignedPerm
  rw [Equiv.permCongr_apply]
  rw [show rightLabelEmb y = finSumFinEquiv (Sum.inr y) from rfl,
    Equiv.symm_apply_apply]
  rfl

lemma alignedPerm_injective {n₁ n₂ : ℕ} :
    Function.Injective (fun z : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂) =>
      alignedPerm z.1 z.2) := by
  rintro ⟨p, q⟩ ⟨p', q'⟩ heq
  have hp : p = p' := by
    apply Equiv.ext
    intro x
    apply leftLabelEmb.injective
    have hx := congrArg (fun r : Equiv.Perm (Fin (n₁ + n₂)) => r (leftLabelEmb x)) heq
    simpa only [alignedPerm_apply_left] using hx
  have hq : q = q' := by
    apply Equiv.ext
    intro y
    apply rightLabelEmb.injective
    have hy := congrArg (fun r : Equiv.Perm (Fin (n₁ + n₂)) => r (rightLabelEmb y)) heq
    simpa only [alignedPerm_apply_right] using hy
  exact Prod.ext hp hq

lemma alignedPerm_one_one {n₁ n₂ : ℕ} :
    alignedPerm (1 : Equiv.Perm (Fin n₁)) (1 : Equiv.Perm (Fin n₂)) = 1 := by
  unfold alignedPerm
  rw [Equiv.Perm.sumCongr_one]
  exact finSumFinEquiv.permCongr_refl

lemma alignedPerm_eq_lift_mul {n₁ n₂ : ℕ} (p : Equiv.Perm (Fin n₁))
    (q : Equiv.Perm (Fin n₂)) :
    alignedPerm p q = liftPerm leftLabelEmb p * liftPerm rightLabelEmb q := by
  apply Equiv.ext
  intro z
  by_cases hz : z ∈ Set.range (leftLabelEmb (n₁ := n₁) (n₂ := n₂))
  · obtain ⟨x, rfl⟩ := hz
    rw [alignedPerm_apply_left, Equiv.Perm.mul_apply,
      liftPerm_apply_notMem rightLabelEmb q
        (notMem_rightRange_of_leftRange ⟨x, rfl⟩),
      liftPerm_apply_image]
  · have hzr : z ∈ Set.range (rightLabelEmb (n₁ := n₁) (n₂ := n₂)) := by
      generalize hw : finSumFinEquiv.symm z = w
      cases w with
      | inl x =>
          exfalso
          apply hz
          refine ⟨x, ?_⟩
          apply finSumFinEquiv.symm.injective
          change finSumFinEquiv.symm (finSumFinEquiv (Sum.inl x)) =
            finSumFinEquiv.symm z
          rw [Equiv.symm_apply_apply]
          exact hw.symm
      | inr y =>
          refine ⟨y, ?_⟩
          apply finSumFinEquiv.symm.injective
          change finSumFinEquiv.symm (finSumFinEquiv (Sum.inr y)) =
            finSumFinEquiv.symm z
          rw [Equiv.symm_apply_apply]
          exact hw.symm
    obtain ⟨y, rfl⟩ := hzr
    rw [alignedPerm_apply_right, Equiv.Perm.mul_apply, liftPerm_apply_image,
      liftPerm_apply_notMem leftLabelEmb p
        (notMem_leftRange_of_rightRange ⟨q y, rfl⟩)]

/-- The value word of an aligned permutation is the concatenation of its two
local value words, after pulling the global labels back to the sum type. -/
lemma alignedPerm_word {n₁ n₂ : ℕ} (p : Equiv.Perm (Fin n₁))
    (q : Equiv.Perm (Fin n₂)) :
    (List.ofFn fun i => finSumFinEquiv.symm (alignedPerm p q i)) =
      (List.ofFn fun x => Sum.inl (p x)) ++ (List.ofFn fun y => Sum.inr (q y)) := by
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  induction i using Fin.addCases with
  | left x =>
      change finSumFinEquiv.symm (alignedPerm p q (leftLabelEmb x)) =
        Fin.append (fun x => Sum.inl (p x)) (fun y => Sum.inr (q y))
          (Fin.castAdd n₂ x)
      rw [alignedPerm_apply_left]
      rw [show leftLabelEmb (p x) = finSumFinEquiv (Sum.inl (p x)) from rfl,
        Equiv.symm_apply_apply, Fin.append_left]
  | right y =>
      change finSumFinEquiv.symm (alignedPerm p q (rightLabelEmb y)) =
        Fin.append (fun x => Sum.inl (p x)) (fun y => Sum.inr (q y))
          (Fin.natAdd n₁ y)
      rw [alignedPerm_apply_right]
      rw [show rightLabelEmb (q y) = finSumFinEquiv (Sum.inr (q y)) from rfl,
        Equiv.symm_apply_apply, Fin.append_right]

lemma eq_alignedPerm_of_ordered_split {n₁ n₂ : ℕ}
    {σ : Equiv.Perm (Fin (n₁ + n₂))}
    {P : List (Fin n₁)} {N : List (Fin n₂)}
    {p : Equiv.Perm (Fin n₁)} {q : Equiv.Perm (Fin n₂)}
    (hsplit : (List.ofFn fun i => finSumFinEquiv.symm (σ i)) =
      P.map Sum.inl ++ N.map Sum.inr)
    (hP : P = List.ofFn p) (hN : N = List.ofFn q) :
    σ = alignedPerm p q := by
  apply Equiv.ext
  intro i
  apply finSumFinEquiv.symm.injective
  have hlists : (List.ofFn fun j => finSumFinEquiv.symm (σ j)) =
      (List.ofFn fun j => finSumFinEquiv.symm (alignedPerm p q j)) := by
    rw [hsplit, hP, hN, alignedPerm_word, List.map_ofFn, List.map_ofFn]
    rfl
  have hfun := List.ofFn_injective hlists
  exact congrFun hfun i



end

end Zpd.PaperM2.TwoCycleJoin

namespace Zpd.PaperM2.TwoCycleJoin

noncomputable section

variable {F : Type*} [Field F]

lemma left_mu_mul_tail_eq_mul_zero {d n : ℕ} (v : ℕ → Fin d) (γ : F)
    (a : Fin d) (hn : 3 ≤ n) (rest : List (Fin n)) :
    mu F d a (v 0) * (rest.map (singleCycle n v γ)).prod =
      mu F d a (v 0) * (singleCycle n v γ (zeroLabel n (two_le_of_three_le hn)) *
        (rest.map (singleCycle n v γ)).prod) := by
  rw [singleCycle_zero v γ hn, ← mul_assoc, Zpd.PaperM2.mu_mul, if_pos rfl]

lemma disjoint_singleton_cycleVertices {d n : ℕ} (v : ℕ → Fin d) (entry : Fin d)
    (hentry : entry ∉ cycleVertices n v) :
    Disjoint ({entry} : Finset (Fin d)) (cycleVertices n v) := by
  rw [Finset.disjoint_left]
  intro x hxentry hxcycle
  rw [Finset.mem_singleton] at hxentry
  subst x
  exact hentry hxcycle

lemma left_mu_ported_zero {d n : ℕ} (v : ℕ → Fin d) (γ : F)
    (entry a : Fin d) (hn : 3 ≤ n) (hentry : entry ∉ cycleVertices n v) :
    mu F d a entry * portedSingleCycle n v γ entry (zeroLabel n (two_le_of_three_le hn)) =
      mu F d a (v 0) := by
  have hkill : mu F d a entry *
      singleCycle n v γ (zeroLabel n (two_le_of_three_le hn)) = 0 :=
    mul_eq_zero_of_colsWithin_of_rowsWithin
      (colsWithin_mu {entry} a entry (Finset.mem_singleton_self entry))
      (singleCycle_rowsWithin (two_le_of_three_le hn) γ (zeroLabel n (two_le_of_three_le hn)))
      (disjoint_singleton_cycleVertices v entry hentry).symm
  have hconn : portConnector n v γ entry (zeroLabel n (two_le_of_three_le hn)) =
      mu F d entry (v 0) := by
    unfold portConnector
    have hzval : (zeroLabel n (two_le_of_three_le hn)).val = 0 := rfl
    have hzne : (zeroLabel n (two_le_of_three_le hn)).val ≠ n - 1 := by
      change 0 ≠ n - 1
      have h1n : 1 < n := Nat.lt_of_lt_of_le (of_decide_eq_true rfl) hn
      have hpos : 0 < n - 1 := Nat.sub_pos_of_lt h1n
      have hne : n - 1 ≠ 0 := Nat.pos_iff_ne_zero.mp hpos
      exact hne.symm
    rw [if_pos hzval, if_neg hzne, add_zero]
  rw [portedSingleCycle_eq_add_connector, mul_add, hkill, hconn, zero_add,
    Zpd.PaperM2.mu_mul, if_pos rfl]

lemma left_mu_ported_terminal {d n : ℕ} (v : ℕ → Fin d) (γ : F)
    (entry a : Fin d) (hn : 3 ≤ n) (hentry : entry ∉ cycleVertices n v) :
    mu F d a entry * portedSingleCycle n v γ entry (terminalLabel n (two_le_of_three_le hn)) =
      γ • mu F d a (v 0) := by
  have hkill : mu F d a entry *
      singleCycle n v γ (terminalLabel n (two_le_of_three_le hn)) = 0 :=
    mul_eq_zero_of_colsWithin_of_rowsWithin
      (colsWithin_mu {entry} a entry (Finset.mem_singleton_self entry))
      (singleCycle_rowsWithin (two_le_of_three_le hn) γ (terminalLabel n (two_le_of_three_le hn)))
      (disjoint_singleton_cycleVertices v entry hentry).symm
  have hconn : portConnector n v γ entry (terminalLabel n (two_le_of_three_le hn)) =
      γ • mu F d entry (v 0) := by
    unfold portConnector
    have htval : (terminalLabel n (two_le_of_three_le hn)).val = n - 1 := rfl
    have htne : (terminalLabel n (two_le_of_three_le hn)).val ≠ 0 := by
      change n - 1 ≠ 0
      have h1n : 1 < n := Nat.lt_of_lt_of_le (of_decide_eq_true rfl) hn
      have hpos : 0 < n - 1 := Nat.sub_pos_of_lt h1n
      have hne : n - 1 ≠ 0 := Nat.pos_iff_ne_zero.mp hpos
      exact hne
    rw [if_neg htne, if_pos htval, zero_add]
  rw [portedSingleCycle_eq_add_connector, mul_add, hkill, hconn, zero_add,
    mul_smul_comm, Zpd.PaperM2.mu_mul, if_pos rfl]

/-- The ported identity word has the same endpoint as the unported identity. -/
theorem left_mu_identityLabels_ported {d n : ℕ} (v : ℕ → Fin d) (γ : F)
    (entry a : Fin d) (hn : 3 ≤ n) (hv : Set.InjOn v (Set.Iic (n / 2)))
    (hentry : entry ∉ cycleVertices n v) :
    mu F d a entry * ((identityLabels n (two_le_of_three_le hn)).map
      (portedSingleCycle n v γ entry)).prod = mu F d a (v (n / 2)) := by
  have hn2 : 2 ≤ n := two_le_of_three_le hn
  have hv0 : v 0 ≠ v (n / 2) := by
    have hq0 : 0 ≠ n / 2 := zero_ne_div_two_of_three_le hn
    intro heq
    have hindex := hv (Nat.zero_le _) (Nat.le_refl _) heq
    exact hq0 hindex
  have hN : identityLabels n hn2 = zeroLabel n hn2 ::
      (tailLabels n hn2 ++ [terminalLabel n hn2]) := by
    unfold identityLabels
    rw [earlyLabels_eq_zero_tail hn]
    rfl
  have hX : ColsWithin (cycleVertices n v) (mu F d a (v 0)) :=
    colsWithin_mu _ _ _ (mem_cycleVertices (Nat.zero_le _))
  calc
    mu F d a entry * ((identityLabels n (two_le_of_three_le hn)).map
        (portedSingleCycle n v γ entry)).prod =
        mu F d a (v 0) * (((tailLabels n hn2 ++ [terminalLabel n hn2]).map
          (portedSingleCycle n v γ entry)).prod) := by
      rw [hN, List.map_cons, List.prod_cons, ← mul_assoc,
        left_mu_ported_zero v γ entry a hn hentry]
    _ = mu F d a (v 0) * (((tailLabels n hn2 ++ [terminalLabel n hn2]).map
          (singleCycle n v γ)).prod) :=
      mul_ported_tail_eq_mul_single_tail hn2 v γ entry hentry _ hX
    _ = mu F d a (v 0) * (singleCycle n v γ (zeroLabel n hn2) *
        (((tailLabels n hn2 ++ [terminalLabel n hn2]).map
          (singleCycle n v γ)).prod)) :=
      left_mu_mul_tail_eq_mul_zero v γ a hn _
    _ = mu F d a (v 0) * ((identityLabels n hn2).map
        (singleCycle n v γ)).prod := by
      rw [hN, List.map_cons, List.prod_cons]
    _ = mu F d a (v 0) * mu F d (v 0) (v (n / 2)) := by
      rw [identityLabels_eval v γ hn2 hv0]
    _ = mu F d a (v (n / 2)) := by
      rw [Zpd.PaperM2.mu_mul, if_pos rfl]

/-- The ported full-cycle word contributes exactly its block parameter. -/
theorem left_mu_fullLabels_ported {d n : ℕ} (v : ℕ → Fin d) (γ : F)
    (entry a : Fin d) (hn : 3 ≤ n) (hv : Set.InjOn v (Set.Iic (n / 2)))
    (hentry : entry ∉ cycleVertices n v) :
    mu F d a entry * ((fullLabels n (two_le_of_three_le hn)).map
      (portedSingleCycle n v γ entry)).prod = γ • mu F d a (v (n / 2)) := by
  have hn2 : 2 ≤ n := two_le_of_three_le hn
  have hv0 : v 0 ≠ v (n / 2) := by
    have hq0 : 0 ≠ n / 2 := zero_ne_div_two_of_three_le hn
    intro heq
    have hindex := hv (Nat.zero_le _) (Nat.le_refl _) heq
    exact hq0 hindex
  have hN : fullLabels n hn2 = terminalLabel n hn2 :: earlyLabels n hn2 := rfl
  have hX : ColsWithin (cycleVertices n v) (mu F d a (v 0)) :=
    colsWithin_mu _ _ _ (mem_cycleVertices (Nat.zero_le _))
  calc
    mu F d a entry * ((fullLabels n (two_le_of_three_le hn)).map
        (portedSingleCycle n v γ entry)).prod =
        (γ • mu F d a (v 0)) * ((earlyLabels n hn2).map
          (portedSingleCycle n v γ entry)).prod := by
      rw [hN, List.map_cons, List.prod_cons, ← mul_assoc,
        left_mu_ported_terminal v γ entry a hn hentry]
    _ = γ • (mu F d a (v 0) * ((earlyLabels n hn2).map
          (portedSingleCycle n v γ entry)).prod) := by
      rw [smul_mul_assoc]
    _ = γ • (mu F d a (v 0) * ((earlyLabels n hn2).map
          (singleCycle n v γ)).prod) := by
      rw [mul_ported_tail_eq_mul_single_tail hn2 v γ entry hentry _ hX]
    _ = γ • (mu F d a (v 0) * cyclePath (F := F) n v) := by
      rw [earlyLabels_prod v γ hn2]
    _ = γ • (mu F d a (v 0) * mu F d (v 0) (v (n / 2))) := by
      rw [cyclePath_eq_mu v hn2]
    _ = γ • mu F d a (v (n / 2)) := by
      rw [Zpd.PaperM2.mu_mul, if_pos rfl]

/-- The ported strict-lens word has the same value as the full cycle. -/
theorem left_mu_lensLabels_ported {d n : ℕ} (v : ℕ → Fin d) (γ : F)
    (entry a : Fin d) (hn : 3 ≤ n) (hv : Set.InjOn v (Set.Iic (n / 2)))
    (hentry : entry ∉ cycleVertices n v) :
    mu F d a entry * ((lensLabels n (two_le_of_three_le hn)).map
      (portedSingleCycle n v γ entry)).prod = γ • mu F d a (v (n / 2)) := by
  have hn2 : 2 ≤ n := two_le_of_three_le hn
  have hv0 : v 0 ≠ v (n / 2) := by
    have hq0 : 0 ≠ n / 2 := zero_ne_div_two_of_three_le hn
    intro heq
    have hindex := hv (Nat.zero_le _) (Nat.le_refl _) heq
    exact hq0 hindex
  have hN : lensLabels n hn2 = zeroLabel n hn2 ::
      (terminalLabel n hn2 :: tailLabels n hn2) := rfl
  have hX : ColsWithin (cycleVertices n v) (mu F d a (v 0)) :=
    colsWithin_mu _ _ _ (mem_cycleVertices (Nat.zero_le _))
  calc
    mu F d a entry * ((lensLabels n (two_le_of_three_le hn)).map
        (portedSingleCycle n v γ entry)).prod =
        mu F d a (v 0) * (((terminalLabel n hn2 :: tailLabels n hn2).map
          (portedSingleCycle n v γ entry)).prod) := by
      rw [hN, List.map_cons, List.prod_cons, ← mul_assoc,
        left_mu_ported_zero v γ entry a hn hentry]
    _ = mu F d a (v 0) * (((terminalLabel n hn2 :: tailLabels n hn2).map
          (singleCycle n v γ)).prod) :=
      mul_ported_tail_eq_mul_single_tail hn2 v γ entry hentry _ hX
    _ = mu F d a (v 0) * (singleCycle n v γ (zeroLabel n hn2) *
        (((terminalLabel n hn2 :: tailLabels n hn2).map
          (singleCycle n v γ)).prod)) :=
      left_mu_mul_tail_eq_mul_zero v γ a hn _
    _ = mu F d a (v 0) * ((lensLabels n hn2).map
        (singleCycle n v γ)).prod := by
      rw [hN]
      rfl
    _ = mu F d a (v 0) * (γ • mu F d (v 0) (v (n / 2))) := by
      rw [lensLabels_eval v γ hn hv0]
    _ = γ • mu F d a (v (n / 2)) := by
      rw [mul_smul_comm, Zpd.PaperM2.mu_mul, if_pos rfl]

/-- Evaluation at an aligned permutation is the product of its two local
matrix-word products. -/
lemma wordEvalPm_alignedPerm {n₁ n₂ d : ℕ}
    (x : Fin n₁ → Matrix (Fin d) (Fin d) F)
    (y : Fin n₂ → Matrix (Fin d) (Fin d) F)
    (p : Equiv.Perm (Fin n₁)) (q : Equiv.Perm (Fin n₂)) :
    wordEvalPm F (n₁ + n₂) d (alignedPerm p q) (twoBlockTuple x y) =
      ((List.ofFn p).map x).prod * ((List.ofFn q).map y).prod := by
  have hP : (List.ofFn fun a => (Sum.inl (p a) : Fin n₁ ⊕ Fin n₂)) =
      (List.ofFn p).map (Sum.inl : Fin n₁ → Fin n₁ ⊕ Fin n₂) := by
    rw [List.map_ofFn]
    rfl
  have hN : (List.ofFn fun b => (Sum.inr (q b) : Fin n₁ ⊕ Fin n₂)) =
      (List.ofFn q).map (Sum.inr : Fin n₂ → Fin n₁ ⊕ Fin n₂) := by
    rw [List.map_ofFn]
    rfl
  rw [wordEvalPm_twoBlockTuple, alignedPerm_word, hP, hN,
    LongJoin.blockProd_append, LongJoin.blockProd_old, LongJoin.blockProd_new]

end

end Zpd.PaperM2.TwoCycleJoin

namespace Zpd.PaperM2.TwoCycleJoin

noncomputable section

variable {F : Type*} [Field F]

/-- The product of the two full cycles in the joined word. -/
def twoCycleFull {n₁ n₂ : ℕ} : Equiv.Perm (Fin (n₁ + n₂)) :=
  alignedPerm (localFullCycle n₁) (localFullCycle n₂)

lemma twoCycleFull_ne_one {n₁ n₂ : ℕ} (hn₁ : 3 ≤ n₁) :
    twoCycleFull (n₁ := n₁) (n₂ := n₂) ≠ 1 := by
  intro heq
  have heq' : alignedPerm (localFullCycle n₁) (localFullCycle n₂) =
      alignedPerm (1 : Equiv.Perm (Fin n₁)) (1 : Equiv.Perm (Fin n₂)) := by
    rw [alignedPerm_one_one]
    exact heq
  have hpair : ((localFullCycle n₁, localFullCycle n₂) :
      Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) = (1, 1) :=
    alignedPerm_injective heq'
  have hfirst : localFullCycle n₁ = 1 := congrArg Prod.fst hpair
  exact (localFullCycle_isCycle (two_le_of_three_le hn₁)).ne_one hfirst

/-- Package an ordered local normal form as a permutation and a cycle-lens
choice. -/
lemma exists_perm_cycleLensChoice_of_local_word {n : ℕ} (hn : 3 ≤ n)
    {P : List (Fin n)}
    (hP : P = identityLabels n (two_le_of_three_le hn) ∨ P = fullLabels n (two_le_of_three_le hn) ∨
      P = lensLabels n (two_le_of_three_le hn)) :
    ∃ p : Equiv.Perm (Fin n), P = List.ofFn p ∧
      JoinDistance.CycleLensChoice (localFullCycle n) p := by
  rcases hP with hid | hfull | hlens
  · exact ⟨1, hid.trans (identityLabels_eq_ofFn (two_le_of_three_le hn)), Or.inl rfl⟩
  · exact ⟨localFullCycle n, hfull.trans (fullLabels_eq_ofFn (two_le_of_three_le hn)),
      Or.inr (Or.inl rfl)⟩
  · exact ⟨localLensCycle (two_le_of_three_le hn),
      hlens.trans (lensLabels_eq_ofFn hn), localLensCycle_choice hn⟩

/-- **Two-block minimal-pair support exclusion.** Every nonendpoint aligned
identity/full/lens product has coefficient zero for a closest unequal-scalar
identity/full-cycle pair. -/
theorem eq_zero_of_minimal_scalar_pair_twoCycle_aligned {n₁ n₂ : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (α lam : Equiv.Perm (Fin (n₁ + n₂)) → F)
    (hαid : α 1 ≠ 0) (hαfull : α (twoCycleFull (n₁ := n₁) (n₂ := n₂)) ≠ 0)
    (hst : lam 1 ≠ lam (twoCycleFull (n₁ := n₁) (n₂ := n₂)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂)), α π₁ ≠ 0 → α π₂ ≠ 0 →
      lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank (twoCycleFull (n₁ := n₁) (n₂ := n₂)) ≤
          JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    {g₁ : Equiv.Perm (Fin n₁)} {g₂ : Equiv.Perm (Fin n₂)}
    (hchoice₁ : JoinDistance.CycleLensChoice (localFullCycle n₁) g₁)
    (hchoice₂ : JoinDistance.CycleLensChoice (localFullCycle n₂) g₂)
    (hnonid : alignedPerm g₁ g₂ ≠ 1)
    (hnonfull : alignedPerm g₁ g₂ ≠ twoCycleFull) :
    α (alignedPerm g₁ g₂) = 0 := by
  let c₁ : Equiv.Perm (Fin n₁) := localFullCycle n₁
  let c₂ : Equiv.Perm (Fin n₂) := localFullCycle n₂
  let L : List (Equiv.Perm (Fin (n₁ + n₂)) × Equiv.Perm (Fin (n₁ + n₂))) :=
    [(liftPerm leftLabelEmb c₁, liftPerm leftLabelEmb g₁),
      (liftPerm rightLabelEmb c₂, liftPerm rightLabelEmb g₂)]
  have hcycle : ∀ p ∈ L, p.1.IsCycle := by
    intro p hp
    dsimp only [L] at hp
    rw [List.mem_cons, List.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact liftPerm_isCycle _ (localFullCycle_isCycle (two_le_of_three_le hn₁))
    · exact liftPerm_isCycle _ (localFullCycle_isCycle (two_le_of_three_le hn₂))
  have hchoice : ∀ p ∈ L, JoinDistance.CycleLensChoice p.1 p.2 := by
    intro p hp
    dsimp only [L] at hp
    rw [List.mem_cons, List.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact liftPerm_cycleLensChoice _ hchoice₁
    · exact liftPerm_cycleLensChoice _ hchoice₂
  have hdisjoint : L.Pairwise fun p q => Equiv.Perm.Disjoint p.1 q.1 := by
    dsimp only [L]
    rw [List.pairwise_cons]
    constructor
    · intro p hp
      rw [List.mem_singleton] at hp
      subst p
      exact liftPerm_disjoint_of_forall_notMem leftLabelEmb rightLabelEmb
        (fun z hz => notMem_rightRange_of_leftRange hz) _ _
    · exact List.pairwise_singleton _ _
  have hfst : (L.map Prod.fst).prod = twoCycleFull := by
    dsimp only [L, twoCycleFull]
    rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_cons, List.prod_nil, mul_one]
    exact (alignedPerm_eq_lift_mul c₁ c₂).symm
  have hsnd : (L.map Prod.snd).prod = alignedPerm g₁ g₂ := by
    dsimp only [L]
    rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_cons, List.prod_nil, mul_one]
    exact (alignedPerm_eq_lift_mul g₁ g₂).symm
  have hδfull : α (L.map Prod.fst).prod ≠ 0 := by
    rw [hfst]
    exact hαfull
  have hstL : lam 1 ≠ lam (L.map Prod.fst).prod := by
    rw [hfst]
    exact hst
  have hminL : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂)), α π₁ ≠ 0 → α π₂ ≠ 0 →
      lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank (L.map Prod.fst).prod ≤
          JoinDistance.transpositionRank (π₂ * π₁⁻¹) := by
    intro π₁ π₂ hπ₁ hπ₂ hlam
    rw [hfst]
    exact hmin π₁ π₂ hπ₁ hπ₂ hlam
  have hnonfullL : (L.map Prod.snd).prod ≠ (L.map Prod.fst).prod := by
    rw [hfst, hsnd]
    exact hnonfull
  have hnonidL : (L.map Prod.snd).prod ≠ 1 := by
    rw [hsnd]
    exact hnonid
  have hzero := JoinDistance.eq_zero_of_minimal_scalar_pair_of_cycleLens
    hcycle hchoice hdisjoint α lam hαid hδfull hstL hminL hnonfullL hnonidL
  rw [hsnd] at hzero
  exact hzero

/-- The standard two-cycle matrix tuple kills every nonendpoint source word
with nonzero evaluation. -/
theorem eq_zero_of_minimal_scalar_pair_standardTwoCycle_word {n₁ n₂ d : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hd : 0 < d) (γ₁ γ₂ : F)
    (hm : n₁ + n₂ < 2 * d - 3)
    (α lam : Equiv.Perm (Fin (n₁ + n₂)) → F)
    (hαid : α 1 ≠ 0) (hαfull : α (twoCycleFull (n₁ := n₁) (n₂ := n₂)) ≠ 0)
    (hst : lam 1 ≠ lam (twoCycleFull (n₁ := n₁) (n₂ := n₂)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂)), α π₁ ≠ 0 → α π₂ ≠ 0 →
      lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank (twoCycleFull (n₁ := n₁) (n₂ := n₂)) ≤
          JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    (σ : Equiv.Perm (Fin (n₁ + n₂)))
    (hσid : σ ≠ 1) (hσfull : σ ≠ twoCycleFull)
    (hprod : wordEvalPm F (n₁ + n₂) d σ
      (standardTwoCycleTuple (n₁ := n₁) (n₂ := n₂) hd γ₁ γ₂) ≠ 0) :
    α σ = 0 := by
  obtain ⟨P, N, hsplit, hPclass, hNclass⟩ :=
    exists_local_words_standardTwoCycle_wordEvalPm (two_le_of_three_le hn₁) hn₂ γ₁ γ₂ hm σ hprod
  obtain ⟨p, hP, hchoiceP⟩ := exists_perm_cycleLensChoice_of_local_word hn₁ hPclass
  obtain ⟨q, hN, hchoiceQ⟩ := exists_perm_cycleLensChoice_of_local_word hn₂ hNclass
  have hσ : σ = alignedPerm p q := eq_alignedPerm_of_ordered_split hsplit hP hN
  have hnonid : alignedPerm p q ≠ 1 := by
    rw [← hσ]
    exact hσid
  have hnonfull : alignedPerm p q ≠ twoCycleFull := by
    rw [← hσ]
    exact hσfull
  rw [hσ]
  exact eq_zero_of_minimal_scalar_pair_twoCycle_aligned hn₁ hn₂ α lam
    hαid hαfull hst hmin hchoiceP hchoiceQ hnonid hnonfull

end

end Zpd.PaperM2.TwoCycleJoin

namespace Zpd.PaperM2.TwoCycleJoin

noncomputable section

variable {F : Type*} [Field F]

/-- Identity evaluation of the joined two-cycle tuple. -/
theorem wordEvalPm_twoCycle_aligned_identity {n₁ n₂ d : ℕ}
    (v₁ v₂ : ℕ → Fin d) (γ₁ γ₂ : F) (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (hv₁ : Set.InjOn v₁ (Set.Iic (n₁ / 2)))
    (hv₂ : Set.InjOn v₂ (Set.Iic (n₂ / 2)))
    (hentry : v₁ (n₁ / 2) ∉ cycleVertices n₂ v₂) :
    wordEvalPm F (n₁ + n₂) d
      (alignedPerm (1 : Equiv.Perm (Fin n₁)) (1 : Equiv.Perm (Fin n₂)))
      (twoBlockTuple (singleCycle n₁ v₁ γ₁)
        (portedSingleCycle n₂ v₂ γ₂ (v₁ (n₁ / 2)))) =
      mu F d (v₁ 0) (v₂ (n₂ / 2)) := by
  have hP : (List.ofFn (1 : Equiv.Perm (Fin n₁))) = identityLabels n₁ (two_le_of_three_le hn₁) :=
    (identityLabels_eq_ofFn (two_le_of_three_le hn₁)).symm
  have hN : (List.ofFn (1 : Equiv.Perm (Fin n₂))) = identityLabels n₂ (two_le_of_three_le hn₂) :=
    (identityLabels_eq_ofFn (two_le_of_three_le hn₂)).symm
  rw [wordEvalPm_alignedPerm, hP, hN,
    identityLabels_eval v₁ γ₁ (two_le_of_three_le hn₁) (ne_zero_terminal_of_injOn v₁ (two_le_of_three_le hn₁) hv₁),
    left_mu_identityLabels_ported v₂ γ₂ (v₁ (n₁ / 2)) (v₁ 0) hn₂ hv₂ hentry]

/-- Full-cycle evaluation of the joined tuple: the two block parameters
multiply. -/
theorem wordEvalPm_twoCycle_aligned_full {n₁ n₂ d : ℕ}
    (v₁ v₂ : ℕ → Fin d) (γ₁ γ₂ : F) (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (hv₁ : Set.InjOn v₁ (Set.Iic (n₁ / 2)))
    (hv₂ : Set.InjOn v₂ (Set.Iic (n₂ / 2)))
    (hentry : v₁ (n₁ / 2) ∉ cycleVertices n₂ v₂) :
    wordEvalPm F (n₁ + n₂) d twoCycleFull
      (twoBlockTuple (singleCycle n₁ v₁ γ₁)
        (portedSingleCycle n₂ v₂ γ₂ (v₁ (n₁ / 2)))) =
      (γ₁ * γ₂) • mu F d (v₁ 0) (v₂ (n₂ / 2)) := by
  have hP : (List.ofFn (localFullCycle n₁)) = fullLabels n₁ (two_le_of_three_le hn₁) :=
    (fullLabels_eq_ofFn (two_le_of_three_le hn₁)).symm
  have hN : (List.ofFn (localFullCycle n₂)) = fullLabels n₂ (two_le_of_three_le hn₂) :=
    (fullLabels_eq_ofFn (two_le_of_three_le hn₂)).symm
  unfold twoCycleFull
  rw [wordEvalPm_alignedPerm, hP, hN,
    fullLabels_eval v₁ γ₁ (two_le_of_three_le hn₁) (ne_zero_terminal_of_injOn v₁ (two_le_of_three_le hn₁) hv₁),
    smul_mul_assoc, left_mu_fullLabels_ported v₂ γ₂ (v₁ (n₁ / 2)) (v₁ 0) hn₂ hv₂ hentry,
    smul_smul]

/-- After all nonendpoint coefficients are killed, the joined tuple has only
its identity and full-cycle contributions. -/
theorem evalPm_twoCycle_eq_endpoints {n₁ n₂ d : ℕ}
    (v₁ v₂ : ℕ → Fin d) (γ₁ γ₂ : F) (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (hv₁ : Set.InjOn v₁ (Set.Iic (n₁ / 2)))
    (hv₂ : Set.InjOn v₂ (Set.Iic (n₂ / 2)))
    (hentry : v₁ (n₁ / 2) ∉ cycleVertices n₂ v₂)
    (δ : Equiv.Perm (Fin (n₁ + n₂)) → F)
    (hzero : ∀ σ : Equiv.Perm (Fin (n₁ + n₂)), σ ≠ 1 → σ ≠ twoCycleFull →
      wordEvalPm F (n₁ + n₂) d σ
        (twoBlockTuple (singleCycle n₁ v₁ γ₁)
          (portedSingleCycle n₂ v₂ γ₂ (v₁ (n₁ / 2)))) ≠ 0 → δ σ = 0) :
    evalPm F (n₁ + n₂) d δ
      (twoBlockTuple (singleCycle n₁ v₁ γ₁)
        (portedSingleCycle n₂ v₂ γ₂ (v₁ (n₁ / 2)))) =
      (δ 1 + δ twoCycleFull * (γ₁ * γ₂)) • mu F d (v₁ 0) (v₂ (n₂ / 2)) := by
  let T := twoBlockTuple (singleCycle n₁ v₁ γ₁)
    (portedSingleCycle n₂ v₂ γ₂ (v₁ (n₁ / 2)))
  have hidfull : (1 : Equiv.Perm (Fin (n₁ + n₂))) ≠ twoCycleFull :=
    (twoCycleFull_ne_one hn₁).symm
  have hsub : ({1, twoCycleFull} : Finset (Equiv.Perm (Fin (n₁ + n₂)))) ⊆
      Finset.univ := Finset.subset_univ _
  have hsum :
      (∑ σ ∈ ({1, twoCycleFull} : Finset (Equiv.Perm (Fin (n₁ + n₂)))),
          δ σ • wordEvalPm F (n₁ + n₂) d σ T) =
        ∑ σ : Equiv.Perm (Fin (n₁ + n₂)), δ σ • wordEvalPm F (n₁ + n₂) d σ T :=
    Finset.sum_subset hsub (fun σ _hσuniv hσpair => by
      have hσid : σ ≠ 1 := by
        intro h
        subst σ
        exact hσpair (Finset.mem_insert_self 1 {twoCycleFull})
      have hσfull : σ ≠ twoCycleFull := by
        intro h
        subst σ
        exact hσpair (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      by_cases hprod : wordEvalPm F (n₁ + n₂) d σ T = 0
      · rw [hprod, smul_zero]
      · rw [hzero σ hσid hσfull hprod, zero_smul])
  have hidEval : wordEvalPm F (n₁ + n₂) d 1 T = mu F d (v₁ 0) (v₂ (n₂ / 2)) := by
    dsimp only [T]
    rw [← alignedPerm_one_one]
    exact wordEvalPm_twoCycle_aligned_identity v₁ v₂ γ₁ γ₂ hn₁ hn₂ hv₁ hv₂ hentry
  have hfullEval : wordEvalPm F (n₁ + n₂) d twoCycleFull T =
      (γ₁ * γ₂) • mu F d (v₁ 0) (v₂ (n₂ / 2)) := by
    dsimp only [T]
    exact wordEvalPm_twoCycle_aligned_full v₁ v₂ γ₁ γ₂ hn₁ hn₂ hv₁ hv₂ hentry
  rw [evalPm, ← hsum, Finset.sum_pair hidfull, hidEval, hfullEval,
    smul_smul, ← add_smul]

/-- Zero-locus inclusion synchronizes the two endpoint scalars once every
nonendpoint source word with nonzero evaluation has coefficient zero. -/
theorem lam_eq_of_zeroLocus_twoCycle {n₁ n₂ d : ℕ}
    (v₁ v₂ : ℕ → Fin d) (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (hv₁ : Set.InjOn v₁ (Set.Iic (n₁ / 2)))
    (hv₂ : Set.InjOn v₂ (Set.Iic (n₂ / 2)))
    (hentry : v₁ (n₁ / 2) ∉ cycleVertices n₂ v₂)
    (α β lam : Equiv.Perm (Fin (n₁ + n₂)) → F)
    (hαid : α 1 ≠ 0) (hαfull : α twoCycleFull ≠ 0)
    (hzero : ∀ (γ₁ γ₂ : F) (σ : Equiv.Perm (Fin (n₁ + n₂))), σ ≠ 1 →
      σ ≠ twoCycleFull →
      wordEvalPm F (n₁ + n₂) d σ
        (twoBlockTuple (singleCycle n₁ v₁ γ₁)
          (portedSingleCycle n₂ v₂ γ₂ (v₁ (n₁ / 2)))) ≠ 0 → α σ = 0)
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F (n₁ + n₂) d α ⊆ ZPm F (n₁ + n₂) d β) :
    lam 1 = lam twoCycleFull := by
  let γ₁ : F := 1
  let γ₂ : F := -(α 1 / α twoCycleFull)
  let T := twoBlockTuple (singleCycle n₁ v₁ γ₁)
    (portedSingleCycle n₂ v₂ γ₂ (v₁ (n₁ / 2)))
  have hscalarα : α 1 + α twoCycleFull * (γ₁ * γ₂) = 0 := by
    dsimp only [γ₁, γ₂]
    field_simp [hαfull]
    ring
  have hαzero : evalPm F (n₁ + n₂) d α T = 0 := by
    rw [evalPm_twoCycle_eq_endpoints v₁ v₂ γ₁ γ₂ hn₁ hn₂ hv₁ hv₂ hentry α
      (hzero γ₁ γ₂), hscalarα, zero_smul]
  have hβzero : evalPm F (n₁ + n₂) d β T = 0 := hZ hαzero
  have hzeroβ : ∀ σ : Equiv.Perm (Fin (n₁ + n₂)), σ ≠ 1 → σ ≠ twoCycleFull →
      wordEvalPm F (n₁ + n₂) d σ T ≠ 0 → β σ = 0 := by
    intro σ hσid hσfull hprod
    rw [hβ σ, hzero γ₁ γ₂ σ hσid hσfull hprod, mul_zero]
  rw [evalPm_twoCycle_eq_endpoints v₁ v₂ γ₁ γ₂ hn₁ hn₂ hv₁ hv₂ hentry β
    hzeroβ] at hβzero
  have hscalarβ : β 1 + β twoCycleFull * (γ₁ * γ₂) = 0 := smul_mu_eq_zero F hβzero
  rw [hβ 1, hβ twoCycleFull] at hscalarβ
  have hfactor : (lam 1 - lam twoCycleFull) *
      (α twoCycleFull * (γ₁ * γ₂)) = 0 := by
    linear_combination lam 1 * hscalarα - hscalarβ
  have hαγ : α twoCycleFull * (γ₁ * γ₂) ≠ 0 := by
    intro hzeroFactor
    have hsum : α 1 = 0 := by
      rw [hzeroFactor, add_zero] at hscalarα
      exact hscalarα
    exact hαid hsum
  have hdiff : lam 1 - lam twoCycleFull = 0 :=
    (mul_eq_zero.mp hfactor).resolve_right hαγ
  exact sub_eq_zero.mp hdiff

end

end Zpd.PaperM2.TwoCycleJoin

namespace Zpd.PaperM2.TwoCycleJoin

noncomputable section

variable {F : Type*} [Field F]

/-- **Nondegenerate two-cycle minimal-pair exclusion in the source range.**
A closest unequal-scalar pair consisting of the identity and the product of
two full cycles is impossible for every `n₁,n₂ ≥ 3`.  In particular this
covers the two odd cycles in Theorem 4.5's joining argument. -/
theorem false_of_minimal_scalar_pair_standardTwoCycle_exactDistance {n₁ n₂ d : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hm : n₁ + n₂ < 2 * d - 3)
    (α β lam : Equiv.Perm (Fin (n₁ + n₂)) → F)
    (hαid : α 1 ≠ 0) (hαfull : α (twoCycleFull (n₁ := n₁) (n₂ := n₂)) ≠ 0)
    (hst : lam 1 ≠ lam (twoCycleFull (n₁ := n₁) (n₂ := n₂)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂)), α π₁ ≠ 0 → α π₂ ≠ 0 →
      lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank (twoCycleFull (n₁ := n₁) (n₂ := n₂)) ≤
          JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F (n₁ + n₂) d α ⊆ ZPm F (n₁ + n₂) d β) : False := by
  have hsum : 6 ≤ n₁ + n₂ := Nat.add_le_add hn₁ hn₂
  have hdne : d ≠ 0 := by
    intro hd0
    subst d
    have hbad : 6 < 0 := Nat.lt_of_le_of_lt hsum hm
    exact (Nat.not_lt_zero 6) hbad
  have hd : 0 < d := Nat.pos_of_ne_zero hdne
  have hterminal : n₁ / 2 + 1 + n₂ / 2 < d := twoCycle_terminal_lt_of_sourceRange hm
  have hle : n₁ / 2 ≤ n₁ / 2 + 1 + n₂ / 2 :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hq₁ : n₁ / 2 < d := Nat.lt_of_le_of_lt hle hterminal
  have hv₁ : Set.InjOn (vertex hd) (Set.Iic (n₁ / 2)) := vertex_injOn hd hq₁
  have hv₂ : Set.InjOn (fun k => vertex hd (n₁ / 2 + 1 + k))
      (Set.Iic (n₂ / 2)) := by
    apply vertex_shift_injOn hd
    have hshift : n₁ / 2 + 1 + n₂ / 2 = (n₁ / 2 + 1) + n₂ / 2 := rfl
    rw [← hshift]
    exact hterminal
  have hdisjoint := standard_cycleVertices_disjoint (n₁ := n₁) (n₂ := n₂) hd hm
  have hentry : vertex hd (n₁ / 2) ∉
      cycleVertices n₂ (fun k => vertex hd (n₁ / 2 + 1 + k)) := by
    intro hmem
    have hfirst : vertex hd (n₁ / 2) ∈ cycleVertices n₁ (vertex hd) :=
      mem_cycleVertices (Nat.le_refl _)
    exact (Finset.disjoint_left.mp hdisjoint hfirst) hmem
  have hzero : ∀ (γ₁ γ₂ : F) (σ : Equiv.Perm (Fin (n₁ + n₂))), σ ≠ 1 →
      σ ≠ twoCycleFull →
      wordEvalPm F (n₁ + n₂) d σ
        (twoBlockTuple (singleCycle n₁ (vertex hd) γ₁)
          (portedSingleCycle n₂ (fun k => vertex hd (n₁ / 2 + 1 + k)) γ₂
            (vertex hd (n₁ / 2)))) ≠ 0 → α σ = 0 := by
    intro γ₁ γ₂ σ hσid hσfull hprod
    apply eq_zero_of_minimal_scalar_pair_standardTwoCycle_word
      hn₁ hn₂ hd γ₁ γ₂ hm α lam hαid hαfull hst hmin σ hσid hσfull
    rw [standardTwoCycleTuple]
    exact hprod
  have hsame : lam 1 = lam twoCycleFull :=
    lam_eq_of_zeroLocus_twoCycle (vertex hd)
      (fun k => vertex hd (n₁ / 2 + 1 + k)) hn₁ hn₂ hv₁ hv₂ hentry
      α β lam hαid hαfull hzero hβ hZ
  exact hst hsame

end

end Zpd.PaperM2.TwoCycleJoin
