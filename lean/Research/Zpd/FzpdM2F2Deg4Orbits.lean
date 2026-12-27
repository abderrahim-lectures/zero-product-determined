import Research.Zpd.FzpdM2OrbitInfrastructure
import Research.Zpd.FzpdM2Support
import Research.Zpd.FzpdBaseChange

/-!
# The total degree-four orbit count over `F₂`

This module isolates the Burnside computation for the corrected degree-four
action. It does not assert anything about the negative-orbit census.
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

namespace Zpd.FZPDM2.OrbitDeg4F2

noncomputable section

/-- A certified description of the cycles of a permutation of the 24 words.
`rank` decreases along `τ`, except at the selected representative of a cycle. -/
structure CycleCert where
  τ : Fin 24 → Fin 24
  c : ℕ
  label : Fin 24 → Fin c
  rep : Fin c → Fin 24
  rank : Fin 24 → ℕ
  label_step : ∀ i, label (τ i) = label i
  base : ∀ i, rank i = 0 → rep (label i) = i
  step : ∀ i, rank i ≠ 0 → rank (τ i) + 1 = rank i
  label_rep : ∀ k, label (rep k) = k

/-- The part of an affine certificate which either gives one fixed point or
rules one out using a point of period dividing three. -/
inductive AffineCert (τ : Fin 24 → Fin 24) where
  | solution (a : Fin 24 → ZMod 2)
      (spec : ∀ i, a i + 1 = a (τ i))
  | period3 (i : Fin 24) (spec : τ (τ (τ i)) = i)

/-- The complete certificate attached to one linear word permutation. -/
structure FullCert extends CycleCert where
  affine : AffineCert τ

/-- Functions fixed by pullback along `τ`. -/
def FixedLin (τ : Fin 24 → Fin 24) (F : Type*) :=
  {v : Fin 24 → F // ∀ i, v (τ i) = v i}

/-- Fixed points of the affine pullback relation `v i + 1 = v (τ i)`. -/
def FixedAff (τ : Fin 24 → Fin 24) (F : Type*) [One F] [Add F] :=
  {v : Fin 24 → F // ∀ i, v i + 1 = v (τ i)}

/-- Explicit finite instance for the invariant-function subtype. -/
noncomputable instance fixedLinFintype (τ : Fin 24 → Fin 24) (F : Type*)
    [Fintype F] [DecidableEq F] : Fintype (FixedLin τ F) := by
  unfold FixedLin
  infer_instance

/-- Explicit finite instance for the affine-fixed-point subtype. -/
noncomputable instance fixedAffFintype (τ : Fin 24 → Fin 24) (F : Type*)
    [One F] [Add F] [Fintype F] [DecidableEq F] : Fintype (FixedAff τ F) := by
  unfold FixedAff
  infer_instance

namespace CycleCert

variable (C : CycleCert)

/-- An invariant function is determined by its values at the selected cycle
representatives. -/
lemma eq_section {F : Type*} (v : Fin 24 → F)
    (hv : ∀ i, v (C.τ i) = v i) (i : Fin 24) :
    v i = v (C.rep (C.label i)) := by
  have aux : ∀ k : ℕ, ∀ j : Fin 24, C.rank j = k →
      v j = v (C.rep (C.label j)) := by
    intro k
    induction k with
    | zero =>
        intro j hj
        rw [C.base j hj]
    | succ k ih =>
        intro j hj
        have hj0 : C.rank j ≠ 0 := by
          rw [hj]
          exact Nat.succ_ne_zero k
        have hstep := C.step j hj0
        have hrank : C.rank (C.τ j) = k := Nat.succ.inj (hstep.trans hj)
        calc
          v j = v (C.τ j) := (hv j).symm
          _ = v (C.rep (C.label (C.τ j))) := ih (C.τ j) hrank
          _ = v (C.rep (C.label j)) := by rw [C.label_step]
  exact aux (C.rank i) i rfl

/-- Invariant functions are equivalent to arbitrary functions on the cycle
representatives. -/
def fixedLinEquiv (F : Type*) :
    FixedLin C.τ F ≃ (Fin C.c → F) where
  toFun v k := v.1 (C.rep k)
  invFun x := ⟨fun i => x (C.label i), by
    intro i
    change x (C.label (C.τ i)) = x (C.label i)
    rw [C.label_step]⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    exact (C.eq_section v.1 v.2 i).symm
  right_inv x := by
    funext k
    change x (C.label (C.rep k)) = x k
    rw [C.label_rep]

lemma card_fixedLin (F : Type*) [Fintype F] [DecidableEq F] :
    Fintype.card (FixedLin C.τ F) = Fintype.card F ^ C.c := by
  classical
  rw [Fintype.card_congr (C.fixedLinEquiv F), Fintype.card_fun,
    Fintype.card_fin]

end CycleCert

/-- Translation by a particular affine fixed point identifies affine fixed
points with linear fixed points. -/
def fixedAffEquivFixedLin (C : CycleCert) (a : Fin 24 → ZMod 2)
    (ha : ∀ i, a i + 1 = a (C.τ i)) :
    FixedAff C.τ (ZMod 2) ≃ FixedLin C.τ (ZMod 2) where
  toFun v := ⟨v.1 - a, by
    intro i
    change v.1 (C.τ i) - a (C.τ i) = v.1 i - a i
    have hv : v.1 i = v.1 (C.τ i) - 1 := eq_sub_of_add_eq (v.2 i)
    have ha' : a i = a (C.τ i) - 1 := eq_sub_of_add_eq (ha i)
    rw [hv, ha']
    abel⟩
  invFun u := ⟨u.1 + a, by
    intro i
    change (u.1 i + a i) + 1 = u.1 (C.τ i) + a (C.τ i)
    rw [u.2 i]
    simpa only [add_assoc] using congrArg (fun t => u.1 i + t) (ha i)⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    exact sub_add_cancel (v.1 i) (a i)
  right_inv u := by
    apply Subtype.ext
    funext i
    exact add_sub_cancel_right (u.1 i) (a i)

lemma card_fixedAff_of_solution (C : CycleCert) (a : Fin 24 → ZMod 2)
    (ha : ∀ i, a i + 1 = a (C.τ i)) :
    Fintype.card (FixedAff C.τ (ZMod 2)) = 2 ^ C.c := by
  classical
  rw [Fintype.card_congr (fixedAffEquivFixedLin C a ha), C.card_fixedLin]
  norm_num

/-- Three affine fixed-point equations around a period-three point telescope
to `1 = 0` in characteristic two. -/
lemma card_fixedAff_of_period3 (C : CycleCert) (i : Fin 24)
    (hi : C.τ (C.τ (C.τ i)) = i) :
    Fintype.card (FixedAff C.τ (ZMod 2)) = 0 := by
  classical
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun v => ?_⟩
  have h0 := v.2 i
  have h1 := v.2 (C.τ i)
  have h2 := v.2 (C.τ (C.τ i))
  rw [hi] at h2
  have h30 : (3 : ZMod 2) = 0 := by
    linear_combination h0 + h1 + h2
  have h10 : (1 : ZMod 2) = 0 := by
    calc
      (1 : ZMod 2) = 3 := by exact of_decide_eq_true rfl
      _ = 0 := h30
  exact one_ne_zero h10

/-- The affine contribution is either the full linear fixed-space cardinality
or zero. -/
def affineContribution (C : FullCert) : ℕ :=
  match C.affine with
  | .solution _ _ => 2 ^ C.c
  | .period3 _ _ => 0

lemma card_fixedAff (C : FullCert) :
    Fintype.card (FixedAff C.τ (ZMod 2)) = affineContribution C := by
  classical
  rcases C with ⟨C, a⟩
  cases a with
  | solution a ha => exact card_fixedAff_of_solution C a ha
  | period3 i hi => exact card_fixedAff_of_period3 C i hi

/-! ## A computable model of the degree-four word action -/

abbrev C2 := Equiv.Perm (Fin 2)
abbrev G4Paper := Equiv.Perm (Fin 4) × C2
abbrev H4Paper := G4Paper × C2

/-- Identity or reversal as a permutation of the four variable positions. -/
def revPow4 (ε : C2) : Equiv.Perm (Fin 4) :=
  if ε = 1 then 1 else Fin.revPerm

lemma C2_eq_one_or_swap (ε : C2) : ε = 1 ∨ ε = Equiv.swap 0 1 :=
  OrbitDeg3.C2_eq_one_or_swap ε

lemma revPow4_one : revPow4 (1 : C2) = 1 := by
  rw [revPow4, if_pos rfl]

lemma revPow4_swap : revPow4 (Equiv.swap (0 : Fin 2) 1) = Fin.revPerm := by
  have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by
    intro h
    have h0 := congrFun (congrArg (fun e : C2 => (e : Fin 2 → Fin 2)) h) 0
    exact (zero_ne_one : (0 : Fin 2) ≠ 1) (by simpa using h0)
  rw [revPow4, if_neg hne]

lemma revPow4_mul (ε₁ ε₂ : C2) :
    revPow4 (ε₁ * ε₂) = revPow4 ε₁ * revPow4 ε₂ := by
  rcases C2_eq_one_or_swap ε₁ with rfl | rfl <;>
  rcases C2_eq_one_or_swap ε₂ with rfl | rfl
  · rw [one_mul, revPow4_one, mul_one]
  · rw [one_mul, revPow4_one, revPow4_swap, one_mul]
  · rw [mul_one, revPow4_one, revPow4_swap, mul_one]
  · have hsq : (Equiv.swap (0 : Fin 2) 1) * (Equiv.swap (0 : Fin 2) 1) = 1 := by
      ext i
      fin_cases i <;> rfl
    have hrev : Fin.revPerm * Fin.revPerm = (1 : Equiv.Perm (Fin 4)) := by
      ext i
      fin_cases i <;> rfl
    rw [hsq, revPow4_one, revPow4_swap, hrev]

lemma revPow4_comm (ε₁ ε₂ : C2) :
    revPow4 ε₁ * revPow4 ε₂ = revPow4 ε₂ * revPow4 ε₁ := by
  rcases C2_eq_one_or_swap ε₁ with rfl | rfl <;>
  rcases C2_eq_one_or_swap ε₂ with rfl | rfl
  · rfl
  · rw [revPow4_one, one_mul, mul_one]
  · rw [revPow4_one, one_mul, mul_one]
  · rfl

/-- Computable inverse of the lexicographic permutation enumeration. -/
def permIndex4 (σ : Equiv.Perm (Fin 4)) : Fin 24 :=
  w4decode (σ : Fin 4 → Fin 4)

lemma permIndex4_perm4Of (j : Fin 24) :
    permIndex4 (Zpd.M2Paper.perm4Of j) = j := by
  exact w4decode_w4 j

lemma perm4Of_permIndex4 (σ : Equiv.Perm (Fin 4)) :
    Zpd.M2Paper.perm4Of (permIndex4 σ) = σ := by
  fin_cases σ <;> exact of_decide_eq_true rfl

/-- The computable permutation of the 24 lexicographic word indices. -/
def g4IdxComp (g : G4Paper) : Equiv.Perm (Fin 24) where
  toFun k := permIndex4 (g.1 * Zpd.M2Paper.perm4Of k * revPow4 g.2)
  invFun k := permIndex4 (g.1⁻¹ * Zpd.M2Paper.perm4Of k * (revPow4 g.2)⁻¹)
  left_inv k := by
    change permIndex4 (g.1⁻¹ * Zpd.M2Paper.perm4Of
      (permIndex4 (g.1 * Zpd.M2Paper.perm4Of k * revPow4 g.2)) *
      (revPow4 g.2)⁻¹) = k
    rw [perm4Of_permIndex4]
    have hg : g.1⁻¹ * (g.1 * Zpd.M2Paper.perm4Of k * revPow4 g.2) *
        (revPow4 g.2)⁻¹ = Zpd.M2Paper.perm4Of k := by group
    rw [hg, permIndex4_perm4Of]
  right_inv k := by
    change permIndex4 (g.1 * Zpd.M2Paper.perm4Of
      (permIndex4 (g.1⁻¹ * Zpd.M2Paper.perm4Of k * (revPow4 g.2)⁻¹)) *
      revPow4 g.2) = k
    rw [perm4Of_permIndex4]
    have hg : g.1 * (g.1⁻¹ * Zpd.M2Paper.perm4Of k * (revPow4 g.2)⁻¹) *
        revPow4 g.2 = Zpd.M2Paper.perm4Of k := by group
    rw [hg, permIndex4_perm4Of]

lemma g4IdxComp_mul (g h : G4Paper) :
    g4IdxComp (g * h) = g4IdxComp g * g4IdxComp h := by
  apply Equiv.ext
  intro k
  change permIndex4 ((g.1 * h.1) * Zpd.M2Paper.perm4Of k * revPow4 (g.2 * h.2)) =
    permIndex4 (g.1 * Zpd.M2Paper.perm4Of
      (permIndex4 (h.1 * Zpd.M2Paper.perm4Of k * revPow4 h.2)) * revPow4 g.2)
  rw [perm4Of_permIndex4, revPow4_mul]
  apply congrArg permIndex4
  calc
    (g.1 * h.1) * Zpd.M2Paper.perm4Of k * (revPow4 g.2 * revPow4 h.2) =
        (g.1 * h.1) * Zpd.M2Paper.perm4Of k *
          (revPow4 h.2 * revPow4 g.2) := by rw [revPow4_comm]
    _ = g.1 * (h.1 * Zpd.M2Paper.perm4Of k * revPow4 h.2) * revPow4 g.2 := by
      group

/-- Pullback action on coefficient vectors. -/
def actG4 (g : G4Paper) (v : P4c (ZMod 2)) : P4c (ZMod 2) :=
  fun i => v ((g4IdxComp g).symm i)

instance mulActionG4 : MulAction G4Paper (P4c (ZMod 2)) where
  smul := actG4
  one_smul v := by
    ext i
    change v ((g4IdxComp 1).symm i) = v i
    have h1 : g4IdxComp (1 : G4Paper) = 1 := by
      apply Equiv.ext
      intro k
      change permIndex4 (Zpd.M2Paper.perm4Of k) = k
      exact permIndex4_perm4Of k
    rw [h1]
    rfl
  mul_smul g h v := by
    ext i
    change v ((g4IdxComp (g * h))⁻¹ i) =
      v ((g4IdxComp h)⁻¹ ((g4IdxComp g)⁻¹ i))
    rw [g4IdxComp_mul, mul_inv_rev]
    rfl

lemma actG4_mul_apply (g h : G4Paper) (v : P4c (ZMod 2)) :
    actG4 (g * h) v = actG4 g (actG4 h v) := by
  exact mul_smul g h v

lemma actG4_one_apply (v : P4c (ZMod 2)) : actG4 1 v = v := by
  exact one_smul G4Paper v

lemma actG4_add (g : G4Paper) (v w : P4c (ZMod 2)) :
    actG4 g (v + w) = actG4 g v + actG4 g w := by
  ext i
  rfl

/-- `w4idx` agrees with the computable decoder on an actual permutation. -/
lemma w4idx_eq_permIndex4 (σ : Equiv.Perm (Fin 4)) :
    w4idx (σ : Fin 4 → Fin 4) = permIndex4 σ := by
  have hcoe : (Zpd.M2Deg4.w4 (permIndex4 σ) : Fin 4 → Fin 4) =
      (σ : Fin 4 → Fin 4) := by
    change (Zpd.M2Paper.perm4Of (permIndex4 σ) : Fin 4 → Fin 4) =
      (σ : Fin 4 → Fin 4)
    rw [perm4Of_permIndex4]
  calc
    w4idx (σ : Fin 4 → Fin 4) = w4idx (Zpd.M2Deg4.w4 (permIndex4 σ)) := by
      rw [hcoe]
    _ = permIndex4 σ := w4idx_w4 (permIndex4 σ)

lemma paperRelabel4_eq_actG4 (π : Equiv.Perm (Fin 4)) (v : P4c (ZMod 2)) :
    paperRelabel4 π v = actG4 (π, 1) v := by
  ext i
  change v (w4idx (fun k => π⁻¹ (Zpd.M2Deg4.w4 i k))) =
    v ((g4IdxComp (π, 1)).symm i)
  have hperm : (fun k => π⁻¹ (Zpd.M2Deg4.w4 i k)) =
      ((π⁻¹ * Zpd.M2Paper.perm4Of i : Equiv.Perm (Fin 4)) : Fin 4 → Fin 4) := rfl
  rw [hperm, w4idx_eq_permIndex4]
  rfl

lemma rev4_eq_actG4 (v : P4c (ZMod 2)) :
    rev4 v = actG4 (1, Equiv.swap (0 : Fin 2) 1) v := by
  ext i
  change v (w4idx (fun k => Zpd.M2Deg4.w4 i (Fin.revPerm k))) =
    v ((g4IdxComp (1, Equiv.swap (0 : Fin 2) 1)).symm i)
  have hperm : (fun k => Zpd.M2Deg4.w4 i (Fin.revPerm k)) =
      ((Zpd.M2Paper.perm4Of i * Fin.revPerm : Equiv.Perm (Fin 4)) :
        Fin 4 → Fin 4) := rfl
  rw [hperm, w4idx_eq_permIndex4]
  have hrev : (Fin.revPerm : Equiv.Perm (Fin 4))⁻¹ = Fin.revPerm := by
    ext k
    fin_cases k <;> rfl
  apply congrArg v
  change permIndex4 (Zpd.M2Paper.perm4Of i * Fin.revPerm) =
    permIndex4 (Zpd.M2Paper.perm4Of i * (revPow4 (Equiv.swap (0 : Fin 2) 1))⁻¹)
  rw [revPow4_swap, hrev]

/-- Over `F₂`, `s₄` is the all-one coefficient vector. -/
lemma s4_eq_one : s4Coeff (ZMod 2) = (fun _ => 1) := by
  funext j
  fin_cases j <;> exact of_decide_eq_true rfl

lemma actG4_s4 (g : G4Paper) : actG4 g (s4Coeff (ZMod 2)) = s4Coeff (ZMod 2) := by
  ext i
  change s4Coeff (ZMod 2) ((g4IdxComp g).symm i) = s4Coeff (ZMod 2) i
  rw [s4_eq_one]

/-- The translation part of the affine action. -/
def transPow4 (ε : C2) : P4c (ZMod 2) :=
  if ε = 1 then 0 else s4Coeff (ZMod 2)

lemma transPow4_one : transPow4 (1 : C2) = 0 := by
  rw [transPow4, if_pos rfl]

lemma transPow4_swap : transPow4 (Equiv.swap (0 : Fin 2) 1) = s4Coeff (ZMod 2) := by
  have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by
    intro h
    have h0 := congrFun (congrArg (fun e : C2 => (e : Fin 2 → Fin 2)) h) 0
    exact (zero_ne_one : (0 : Fin 2) ≠ 1) (by simpa using h0)
  rw [transPow4, if_neg hne]

lemma transPow4_mul (ε₁ ε₂ : C2) :
    transPow4 (ε₁ * ε₂) = transPow4 ε₁ + transPow4 ε₂ := by
  rcases C2_eq_one_or_swap ε₁ with rfl | rfl <;>
  rcases C2_eq_one_or_swap ε₂ with rfl | rfl
  · rw [one_mul, transPow4_one, zero_add]
  · rw [one_mul, transPow4_one, transPow4_swap, zero_add]
  · rw [mul_one, transPow4_one, transPow4_swap, add_zero]
  · have hsq : (Equiv.swap (0 : Fin 2) 1) * (Equiv.swap (0 : Fin 2) 1) = 1 := by
      ext i
      fin_cases i <;> rfl
    rw [hsq, transPow4_one, transPow4_swap]
    ext i
    change 0 = s4Coeff (ZMod 2) i + s4Coeff (ZMod 2) i
    rw [s4_eq_one]
    exact of_decide_eq_true rfl

/-- The affine action of relabelling, reversal and translation by `s₄`. -/
def actH4 (h : H4Paper) (v : P4c (ZMod 2)) : P4c (ZMod 2) :=
  actG4 h.1 v + transPow4 h.2

instance mulActionH4 : MulAction H4Paper (P4c (ZMod 2)) where
  smul := actH4
  one_smul v := by
    change actG4 1 v + transPow4 1 = v
    rw [actG4_one_apply, transPow4_one, add_zero]
  mul_smul h k v := by
    change actG4 (h.1 * k.1) v + transPow4 (h.2 * k.2) =
      actG4 h.1 (actG4 k.1 v + transPow4 k.2) + transPow4 h.2
    rw [actG4_mul_apply, actG4_add, transPow4_mul, add_assoc]
    have ht : actG4 h.1 (transPow4 k.2) = transPow4 k.2 := by
      rcases C2_eq_one_or_swap k.2 with he | he
      · rw [he, transPow4_one]
        ext i
        rfl
      · rw [he, transPow4_swap, actG4_s4]
    rw [ht]
    ac_rfl

/-- Cardinality of computable fixed points, in the form used by Burnside. -/
def fixedCardComp (h : H4Paper) : ℕ :=
  Fintype.card (MulAction.fixedBy (P4c (ZMod 2)) h)

@[simp] lemma s4_apply (j : Fin 24) : s4Coeff (ZMod 2) j = 1 := by
  rw [s4_eq_one]

/-- Enumerate the two elements of the reversal group. -/
def c2OfIndex : Fin 2 → C2 := ![1, Equiv.swap 0 1]

/-- Inverse of `c2OfIndex`. -/
def c2Index (ε : C2) : Fin 2 := if ε = 1 then 0 else 1

/-- A computable enumeration of `C₂`. -/
def c2Enumeration : Fin 2 ≃ C2 where
  toFun := c2OfIndex
  invFun := c2Index
  left_inv i := by
    fin_cases i <;> exact of_decide_eq_true rfl
  right_inv ε := by
    rcases C2_eq_one_or_swap ε with rfl | rfl
    · exact of_decide_eq_true rfl
    · exact of_decide_eq_true rfl

/-- The lexicographic enumeration of `S₄`. -/
def perm4Enumeration : Fin 24 ≃ Equiv.Perm (Fin 4) where
  toFun := Zpd.M2Paper.perm4Of
  invFun := permIndex4
  left_inv := permIndex4_perm4Of
  right_inv := perm4Of_permIndex4

/-- Enumerate the 48 linear word symmetries: first without reversal, then
with reversal. -/
def g4Enumeration : Fin 48 ≃ G4Paper :=
  (finProdFinEquiv (m := 2) (n := 24)).symm.trans
    ((Equiv.prodCongr c2Enumeration perm4Enumeration).trans
      (Equiv.prodComm C2 (Equiv.Perm (Fin 4))))

/-- The linear group element at one of the 48 indices. -/
abbrev g4OfIndex (i : Fin 48) : G4Paper := g4Enumeration i

/-- Fixed points of a linear group element are invariant functions on the
cycles of its word permutation. -/
def fixedByLinearEquiv (g : G4Paper) :
    MulAction.fixedBy (P4c (ZMod 2)) ((g, 1) : H4Paper) ≃
      FixedLin (g4IdxComp g) (ZMod 2) := by
  apply Equiv.subtypeEquivRight
  intro v
  change actG4 g v + transPow4 1 = v ↔ _
  rw [transPow4_one, add_zero]
  constructor
  · intro h i
    have hi := congrFun h ((g4IdxComp g) i)
    change v ((g4IdxComp g).symm ((g4IdxComp g) i)) =
      v ((g4IdxComp g) i) at hi
    rw [Equiv.symm_apply_apply] at hi
    exact hi.symm
  · intro h
    funext i
    change v ((g4IdxComp g).symm i) = v i
    have hi := h ((g4IdxComp g).symm i)
    rw [Equiv.apply_symm_apply] at hi
    exact hi.symm

/-- Fixed points with the `s₄` translation satisfy the affine cycle
relations. -/
def fixedByAffineEquiv (g : G4Paper) :
    MulAction.fixedBy (P4c (ZMod 2))
      ((g, Equiv.swap (0 : Fin 2) 1) : H4Paper) ≃
      FixedAff (g4IdxComp g) (ZMod 2) := by
  apply Equiv.subtypeEquivRight
  intro v
  change actG4 g v + transPow4 (Equiv.swap (0 : Fin 2) 1) = v ↔ _
  rw [transPow4_swap]
  constructor
  · intro h i
    have hi := congrFun h ((g4IdxComp g) i)
    change v ((g4IdxComp g).symm ((g4IdxComp g) i)) +
      s4Coeff (ZMod 2) ((g4IdxComp g) i) = v ((g4IdxComp g) i) at hi
    rw [s4_apply, Equiv.symm_apply_apply] at hi
    exact hi
  · intro h
    funext i
    change v ((g4IdxComp g).symm i) + s4Coeff (ZMod 2) i = v i
    rw [s4_apply]
    have hi := h ((g4IdxComp g).symm i)
    rw [Equiv.apply_symm_apply] at hi
    exact hi

section Certificates

variable (cert : Fin 48 → FullCert)
variable (cert_tau : ∀ i, (cert i).τ = (g4IdxComp (g4OfIndex i) : Fin 24 → Fin 24))

include cert_tau

lemma fixedCard_linear_of_index (i : Fin 48) :
    fixedCardComp ((g4OfIndex i, 1) : H4Paper) = 2 ^ (cert i).c := by
  rw [fixedCardComp, Fintype.card_congr (fixedByLinearEquiv (g4OfIndex i))]
  have hcard := CycleCert.card_fixedLin (cert i).toCycleCert (ZMod 2)
  norm_num only [ZMod.card] at hcard
  simpa only [cert_tau] using hcard

lemma fixedCard_affine_of_index (i : Fin 48) :
    fixedCardComp ((g4OfIndex i, Equiv.swap (0 : Fin 2) 1) : H4Paper) =
      affineContribution (cert i) := by
  rw [fixedCardComp, Fintype.card_congr (fixedByAffineEquiv (g4OfIndex i))]
  simpa only [cert_tau] using card_fixedAff (cert i)

end Certificates

/-! ## Identifying the paper relation with the affine group orbits -/

lemma eqvGen_paperRelabel (π : Equiv.Perm (Fin 4)) (v : P4c (ZMod 2)) :
    Relation.EqvGen (g4StepPaper (ZMod 2)) (paperRelabel4 π v) v :=
  Relation.EqvGen.symm v (paperRelabel4 π v)
    (Relation.EqvGen.rel v (paperRelabel4 π v) (Or.inr (Or.inl ⟨π, rfl⟩)))

lemma eqvGen_rev (v : P4c (ZMod 2)) :
    Relation.EqvGen (g4StepPaper (ZMod 2)) (rev4 v) v :=
  Relation.EqvGen.symm v (rev4 v)
    (Relation.EqvGen.rel v (rev4 v) (Or.inr (Or.inr (Or.inl rfl))))

lemma eqvGen_translation (v : P4c (ZMod 2)) :
    Relation.EqvGen (g4StepPaper (ZMod 2)) (v + s4Coeff (ZMod 2)) v :=
  Relation.EqvGen.symm v (v + s4Coeff (ZMod 2))
    (Relation.EqvGen.rel v (v + s4Coeff (ZMod 2))
      (Or.inr (Or.inr (Or.inr rfl))))

lemma eqvGen_actG4 (g : G4Paper) (v : P4c (ZMod 2)) :
    Relation.EqvGen (g4StepPaper (ZMod 2)) (actG4 g v) v := by
  rcases g with ⟨π, ε⟩
  have hdecomp : actG4 (π, ε) v =
      actG4 (π, (1 : C2)) (actG4 ((1 : Equiv.Perm (Fin 4)), ε) v) := by
    rw [← actG4_mul_apply]
    congr 1
  rw [hdecomp, ← paperRelabel4_eq_actG4]
  rcases C2_eq_one_or_swap ε with rfl | rfl
  · have h1 : actG4 ((1 : Equiv.Perm (Fin 4)), (1 : C2)) v = v :=
      actG4_one_apply v
    rw [h1]
    exact eqvGen_paperRelabel π v
  · rw [← rev4_eq_actG4]
    exact Relation.EqvGen.trans _ _ _
      (eqvGen_paperRelabel π (rev4 v)) (eqvGen_rev v)

lemma eqvGen_actH4 (h : H4Paper) (v : P4c (ZMod 2)) :
    Relation.EqvGen (g4StepPaper (ZMod 2)) (actH4 h v) v := by
  rcases h with ⟨g, ε⟩
  rcases C2_eq_one_or_swap ε with rfl | rfl
  · change Relation.EqvGen (g4StepPaper (ZMod 2))
      (actG4 g v + transPow4 1) v
    rw [transPow4_one, add_zero]
    exact eqvGen_actG4 g v
  · change Relation.EqvGen (g4StepPaper (ZMod 2))
      (actG4 g v + transPow4 (Equiv.swap (0 : Fin 2) 1)) v
    rw [transPow4_swap]
    exact Relation.EqvGen.trans _ _ _
      (eqvGen_translation (actG4 g v)) (eqvGen_actG4 g v)

lemma s4_add_self : s4Coeff (ZMod 2) + s4Coeff (ZMod 2) = 0 := by
  ext i
  change s4Coeff (ZMod 2) i + s4Coeff (ZMod 2) i = 0
  rw [s4_apply]
  exact of_decide_eq_true rfl

/-- Every one-step paper relation is contained in an affine group orbit. -/
lemma step_orbit {a b : P4c (ZMod 2)} (h : g4StepPaper (ZMod 2) a b) :
    a ∈ MulAction.orbit H4Paper b := by
  rcases h with ⟨c, hc, rfl⟩ | ⟨π, rfl⟩ | rfl | rfl
  · have hc1 : c = 1 := by
      fin_cases c
      · exact (hc rfl).elim
      · rfl
    rw [hc1, one_smul]
    exact MulAction.mem_orbit_self a
  · refine ⟨(((π⁻¹, 1) : G4Paper), (1 : C2)), ?_⟩
    change actG4 (π⁻¹, 1) (paperRelabel4 π a) + transPow4 1 = a
    rw [paperRelabel4_eq_actG4, ← actG4_mul_apply]
    have hp : (π⁻¹, (1 : C2)) * (π, (1 : C2)) = (1 : G4Paper) := by
      apply Prod.ext
      · change π⁻¹ * π = 1
        exact inv_mul_cancel π
      · rfl
    rw [hp, actG4_one_apply, transPow4_one, add_zero]
  · refine ⟨(((1 : Equiv.Perm (Fin 4)), Equiv.swap (0 : Fin 2) 1), (1 : C2)), ?_⟩
    change actG4 (1, Equiv.swap (0 : Fin 2) 1) (rev4 a) + transPow4 1 = a
    rw [rev4_eq_actG4, ← actG4_mul_apply]
    have hsq : ((1 : Equiv.Perm (Fin 4)), Equiv.swap (0 : Fin 2) 1) *
        ((1 : Equiv.Perm (Fin 4)), Equiv.swap (0 : Fin 2) 1) = (1 : G4Paper) := by
      apply Prod.ext
      · rfl
      · ext i
        fin_cases i <;> rfl
    rw [hsq, actG4_one_apply, transPow4_one, add_zero]
  · refine ⟨(((1 : Equiv.Perm (Fin 4)), (1 : C2)),
      Equiv.swap (0 : Fin 2) 1), ?_⟩
    change actG4 1 (a + s4Coeff (ZMod 2)) +
      transPow4 (Equiv.swap (0 : Fin 2) 1) = a
    rw [actG4_one_apply, transPow4_swap, add_assoc, s4_add_self, add_zero]

lemma eqvGen_imp_orbit {a b : P4c (ZMod 2)}
    (h : Relation.EqvGen (g4StepPaper (ZMod 2)) a b) :
    a ∈ MulAction.orbit H4Paper b := by
  induction h with
  | rel x y hxy => exact step_orbit hxy
  | refl x => exact MulAction.mem_orbit_self x
  | symm x y hxy ih => exact MulAction.mem_orbit_symm.mpr ih
  | trans x y z hxy hyz ih1 ih2 => exact MulAction.mem_orbit_trans ih1 ih2

lemma orbit_imp_eqvGen (a b : P4c (ZMod 2))
    (h : a ∈ MulAction.orbit H4Paper b) :
    Relation.EqvGen (g4StepPaper (ZMod 2)) a b := by
  rcases MulAction.mem_orbit_iff.mp h with ⟨g, rfl⟩
  exact eqvGen_actH4 g b

lemma eqvGen_iff_orbit (a b : P4c (ZMod 2)) :
    Relation.EqvGen (g4StepPaper (ZMod 2)) a b ↔
      a ∈ MulAction.orbit H4Paper b :=
  ⟨eqvGen_imp_orbit, orbit_imp_eqvGen a b⟩

/-- The corrected paper setoid is precisely the affine orbit relation. -/
lemma paperSetoid_eq_orbitRel :
    g4OrbitSetoidPaper (ZMod 2) =
      MulAction.orbitRel H4Paper (P4c (ZMod 2)) := by
  apply Setoid.ext
  intro a b
  exact eqvGen_iff_orbit a b

/-- Burnside's formula for the corrected paper quotient. -/
lemma paperOrbitCount_mul_card_group :
    g4OrbitCountPaper (ZMod 2) * Fintype.card H4Paper =
      ∑ h : H4Paper, fixedCardComp h := by
  classical
  have hcard : g4OrbitCountPaper (ZMod 2) =
      Fintype.card (Quotient (MulAction.orbitRel H4Paper (P4c (ZMod 2)))) := by
    rw [g4OrbitCountPaper, paperSetoid_eq_orbitRel, Nat.card_eq_fintype_card]
  rw [hcard]
  simpa only [fixedCardComp] using
    (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      H4Paper (P4c (ZMod 2))).symm

lemma card_H4 : Fintype.card H4Paper = 96 := by
  norm_num [Fintype.card_prod, H4Paper, G4Paper, C2,
    Fintype.card_perm, Fintype.card_fin]

/-- Split the Burnside sum into the linear and translated contributions. -/
lemma fixedSum_expand (cert : Fin 48 → FullCert)
    (cert_tau : ∀ i, (cert i).τ = (g4IdxComp (g4OfIndex i) : Fin 24 → Fin 24)) :
    (∑ h : H4Paper, fixedCardComp h) =
      (∑ i : Fin 48, 2 ^ (cert i).c) +
        ∑ i : Fin 48, affineContribution (cert i) := by
  rw [Fintype.sum_prod_type, ← Equiv.sum_comp g4Enumeration,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp c2Enumeration
    (fun ε : C2 => fixedCardComp (g4OfIndex i, ε)), Fin.sum_univ_two]
  change fixedCardComp ((g4OfIndex i, 1) : H4Paper) +
    fixedCardComp ((g4OfIndex i, Equiv.swap (0 : Fin 2) 1) : H4Paper) = _
  rw [fixedCard_linear_of_index cert cert_tau,
    fixedCard_affine_of_index cert cert_tau]

/-! ## Exact certificates and the total count -/

/-- Certificate 0: cycle lengths [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]. -/
def cert0 : FullCert :=
  { τ := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
    c := 24
    label := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
    rep := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
    rank := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.period3 0 (by exact of_decide_eq_true rfl) }

/-- Certificate 1: cycle lengths [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]. -/
def cert1 : FullCert :=
  { τ := ![1, 0, 4, 5, 2, 3, 7, 6, 10, 11, 8, 9, 18, 19, 20, 21, 22, 23, 12, 13, 14, 15, 16, 17]
    c := 12
    label := ![0, 0, 1, 2, 1, 2, 3, 3, 4, 5, 4, 5, 6, 7, 8, 9, 10, 11, 6, 7, 8, 9, 10, 11]
    rep := ![0, 2, 3, 6, 8, 9, 12, 13, 14, 15, 16, 17]
    rank := ![0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 2: cycle lengths [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]. -/
def cert2 : FullCert :=
  { τ := ![2, 3, 0, 1, 5, 4, 12, 13, 14, 15, 16, 17, 6, 7, 8, 9, 10, 11, 19, 18, 22, 23, 20, 21]
    c := 12
    label := ![0, 1, 0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 3, 4, 5, 6, 7, 8, 9, 9, 10, 11, 10, 11]
    rep := ![0, 1, 4, 6, 7, 8, 9, 10, 11, 18, 20, 21]
    rank := ![0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 3: cycle lengths [3, 3, 3, 3, 3, 3, 3, 3]. -/
def cert3 : FullCert :=
  { τ := ![3, 2, 5, 4, 0, 1, 13, 12, 16, 17, 14, 15, 19, 18, 22, 23, 20, 21, 6, 7, 8, 9, 10, 11]
    c := 8
    label := ![0, 1, 1, 0, 0, 1, 2, 3, 4, 5, 6, 7, 3, 2, 6, 7, 4, 5, 2, 3, 4, 5, 6, 7]
    rep := ![0, 1, 6, 7, 8, 9, 10, 11]
    rank := ![0, 0, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.period3 0 (by exact of_decide_eq_true rfl) }

/-- Certificate 4: cycle lengths [3, 3, 3, 3, 3, 3, 3, 3]. -/
def cert4 : FullCert :=
  { τ := ![4, 5, 1, 0, 3, 2, 18, 19, 20, 21, 22, 23, 7, 6, 10, 11, 8, 9, 13, 12, 16, 17, 14, 15]
    c := 8
    label := ![0, 1, 1, 0, 0, 1, 2, 3, 4, 5, 6, 7, 3, 2, 6, 7, 4, 5, 2, 3, 4, 5, 6, 7]
    rep := ![0, 1, 6, 7, 8, 9, 10, 11]
    rank := ![0, 0, 1, 1, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.period3 0 (by exact of_decide_eq_true rfl) }

/-- Certificate 5: cycle lengths [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]. -/
def cert5 : FullCert :=
  { τ := ![5, 4, 3, 2, 1, 0, 19, 18, 22, 23, 20, 21, 13, 12, 16, 17, 14, 15, 7, 6, 10, 11, 8, 9]
    c := 12
    label := ![0, 1, 2, 2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 9, 10, 11, 10, 11, 4, 3, 7, 8, 5, 6]
    rep := ![0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 14, 15]
    rank := ![0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 6: cycle lengths [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]. -/
def cert6 : FullCert :=
  { τ := ![6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 14, 15, 12, 13, 17, 16, 20, 21, 18, 19, 23, 22]
    c := 12
    label := ![0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 6, 7, 6, 7, 8, 8, 9, 10, 9, 10, 11, 11]
    rep := ![0, 1, 2, 3, 4, 5, 12, 13, 16, 18, 19, 22]
    rank := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 7: cycle lengths [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]. -/
def cert7 : FullCert :=
  { τ := ![7, 6, 10, 11, 8, 9, 1, 0, 4, 5, 2, 3, 20, 21, 18, 19, 23, 22, 14, 15, 12, 13, 17, 16]
    c := 12
    label := ![0, 1, 2, 3, 4, 5, 1, 0, 4, 5, 2, 3, 6, 7, 8, 9, 10, 11, 8, 9, 6, 7, 11, 10]
    rep := ![0, 1, 2, 3, 4, 5, 12, 13, 14, 15, 16, 17]
    rank := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 8: cycle lengths [3, 3, 3, 3, 3, 3, 3, 3]. -/
def cert8 : FullCert :=
  { τ := ![8, 9, 6, 7, 11, 10, 14, 15, 12, 13, 17, 16, 0, 1, 2, 3, 4, 5, 21, 20, 23, 22, 18, 19]
    c := 8
    label := ![0, 1, 2, 3, 4, 5, 2, 3, 0, 1, 5, 4, 0, 1, 2, 3, 4, 5, 6, 7, 7, 6, 6, 7]
    rep := ![0, 1, 2, 3, 4, 5, 18, 19]
    rank := ![0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 2, 2, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.period3 0 (by exact of_decide_eq_true rfl) }

/-- Certificate 9: cycle lengths [4, 4, 4, 4, 4, 4]. -/
def cert9 : FullCert :=
  { τ := ![9, 8, 11, 10, 6, 7, 15, 14, 17, 16, 12, 13, 21, 20, 23, 22, 18, 19, 0, 1, 2, 3, 4, 5]
    c := 6
    label := ![0, 1, 2, 3, 4, 5, 4, 5, 1, 0, 3, 2, 3, 2, 5, 4, 0, 1, 0, 1, 2, 3, 4, 5]
    rep := ![0, 1, 2, 3, 4, 5]
    rank := ![0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 10: cycle lengths [4, 4, 4, 4, 4, 4]. -/
def cert10 : FullCert :=
  { τ := ![10, 11, 7, 6, 9, 8, 20, 21, 18, 19, 23, 22, 1, 0, 4, 5, 2, 3, 15, 14, 17, 16, 12, 13]
    c := 6
    label := ![0, 1, 2, 3, 4, 5, 3, 2, 5, 4, 0, 1, 1, 0, 4, 5, 2, 3, 5, 4, 3, 2, 1, 0]
    rep := ![0, 1, 2, 3, 4, 5]
    rank := ![0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] (by exact of_decide_eq_true rfl) }

/-- Certificate 11: cycle lengths [3, 3, 3, 3, 3, 3, 3, 3]. -/
def cert11 : FullCert :=
  { τ := ![11, 10, 9, 8, 7, 6, 21, 20, 23, 22, 18, 19, 15, 14, 17, 16, 12, 13, 1, 0, 4, 5, 2, 3]
    c := 8
    label := ![0, 1, 2, 3, 4, 5, 5, 4, 3, 2, 1, 0, 6, 7, 7, 6, 6, 7, 1, 0, 4, 5, 2, 3]
    rep := ![0, 1, 2, 3, 4, 5, 12, 13]
    rank := ![0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.period3 0 (by exact of_decide_eq_true rfl) }

/-- Certificate 12: cycle lengths [3, 3, 3, 3, 3, 3, 3, 3]. -/
def cert12 : FullCert :=
  { τ := ![12, 13, 14, 15, 16, 17, 2, 3, 0, 1, 5, 4, 8, 9, 6, 7, 11, 10, 22, 23, 19, 18, 21, 20]
    c := 8
    label := ![0, 1, 2, 3, 4, 5, 2, 3, 0, 1, 5, 4, 0, 1, 2, 3, 4, 5, 6, 7, 7, 6, 6, 7]
    rep := ![0, 1, 2, 3, 4, 5, 18, 19]
    rank := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 0, 0, 1, 1, 2, 2]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.period3 0 (by exact of_decide_eq_true rfl) }

/-- Certificate 13: cycle lengths [4, 4, 4, 4, 4, 4]. -/
def cert13 : FullCert :=
  { τ := ![13, 12, 16, 17, 14, 15, 3, 2, 5, 4, 0, 1, 22, 23, 19, 18, 21, 20, 8, 9, 6, 7, 11, 10]
    c := 6
    label := ![0, 1, 2, 3, 4, 5, 3, 2, 5, 4, 0, 1, 1, 0, 4, 5, 2, 3, 5, 4, 3, 2, 1, 0]
    rep := ![0, 1, 2, 3, 4, 5]
    rank := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] (by exact of_decide_eq_true rfl) }

/-- Certificate 14: cycle lengths [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]. -/
def cert14 : FullCert :=
  { τ := ![14, 15, 12, 13, 17, 16, 8, 9, 6, 7, 11, 10, 2, 3, 0, 1, 5, 4, 23, 22, 21, 20, 19, 18]
    c := 12
    label := ![0, 1, 2, 3, 4, 5, 6, 7, 6, 7, 8, 8, 2, 3, 0, 1, 5, 4, 9, 10, 11, 11, 10, 9]
    rep := ![0, 1, 2, 3, 4, 5, 6, 7, 10, 18, 19, 20]
    rank := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 15: cycle lengths [3, 3, 3, 3, 3, 3, 3, 3]. -/
def cert15 : FullCert :=
  { τ := ![15, 14, 17, 16, 12, 13, 9, 8, 11, 10, 6, 7, 23, 22, 21, 20, 19, 18, 2, 3, 0, 1, 5, 4]
    c := 8
    label := ![0, 1, 2, 3, 4, 5, 6, 7, 7, 6, 6, 7, 4, 5, 1, 0, 3, 2, 2, 3, 0, 1, 5, 4]
    rep := ![0, 1, 2, 3, 4, 5, 6, 7]
    rank := ![0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.period3 0 (by exact of_decide_eq_true rfl) }

/-- Certificate 16: cycle lengths [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]. -/
def cert16 : FullCert :=
  { τ := ![16, 17, 13, 12, 15, 14, 22, 23, 19, 18, 21, 20, 3, 2, 5, 4, 0, 1, 9, 8, 11, 10, 6, 7]
    c := 12
    label := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 3, 2, 5, 4, 0, 1, 9, 8, 11, 10, 6, 7]
    rep := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
    rank := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 17: cycle lengths [4, 4, 4, 4, 4, 4]. -/
def cert17 : FullCert :=
  { τ := ![17, 16, 15, 14, 13, 12, 23, 22, 21, 20, 19, 18, 9, 8, 11, 10, 6, 7, 3, 2, 5, 4, 0, 1]
    c := 6
    label := ![0, 1, 2, 3, 4, 5, 1, 0, 4, 5, 2, 3, 5, 4, 3, 2, 1, 0, 3, 2, 5, 4, 0, 1]
    rep := ![0, 1, 2, 3, 4, 5]
    rank := ![0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 18: cycle lengths [4, 4, 4, 4, 4, 4]. -/
def cert18 : FullCert :=
  { τ := ![18, 19, 20, 21, 22, 23, 4, 5, 1, 0, 3, 2, 10, 11, 7, 6, 9, 8, 16, 17, 13, 12, 15, 14]
    c := 6
    label := ![0, 1, 2, 3, 4, 5, 4, 5, 1, 0, 3, 2, 3, 2, 5, 4, 0, 1, 0, 1, 2, 3, 4, 5]
    rep := ![0, 1, 2, 3, 4, 5]
    rank := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 19: cycle lengths [3, 3, 3, 3, 3, 3, 3, 3]. -/
def cert19 : FullCert :=
  { τ := ![19, 18, 22, 23, 20, 21, 5, 4, 3, 2, 1, 0, 16, 17, 13, 12, 15, 14, 10, 11, 7, 6, 9, 8]
    c := 8
    label := ![0, 1, 2, 3, 4, 5, 5, 4, 3, 2, 1, 0, 6, 7, 7, 6, 6, 7, 1, 0, 4, 5, 2, 3]
    rep := ![0, 1, 2, 3, 4, 5, 12, 13]
    rank := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.period3 0 (by exact of_decide_eq_true rfl) }

/-- Certificate 20: cycle lengths [3, 3, 3, 3, 3, 3, 3, 3]. -/
def cert20 : FullCert :=
  { τ := ![20, 21, 18, 19, 23, 22, 10, 11, 7, 6, 9, 8, 4, 5, 1, 0, 3, 2, 17, 16, 15, 14, 13, 12]
    c := 8
    label := ![0, 1, 2, 3, 4, 5, 6, 7, 7, 6, 6, 7, 4, 5, 1, 0, 3, 2, 2, 3, 0, 1, 5, 4]
    rep := ![0, 1, 2, 3, 4, 5, 6, 7]
    rank := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.period3 0 (by exact of_decide_eq_true rfl) }

/-- Certificate 21: cycle lengths [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]. -/
def cert21 : FullCert :=
  { τ := ![21, 20, 23, 22, 18, 19, 11, 10, 9, 8, 7, 6, 17, 16, 15, 14, 13, 12, 4, 5, 1, 0, 3, 2]
    c := 12
    label := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 7, 6, 9, 10, 11, 11, 10, 9, 4, 5, 1, 0, 3, 2]
    rep := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14]
    rank := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 22: cycle lengths [4, 4, 4, 4, 4, 4]. -/
def cert22 : FullCert :=
  { τ := ![22, 23, 19, 18, 21, 20, 16, 17, 13, 12, 15, 14, 5, 4, 3, 2, 1, 0, 11, 10, 9, 8, 7, 6]
    c := 6
    label := ![0, 1, 2, 3, 4, 5, 1, 0, 4, 5, 2, 3, 5, 4, 3, 2, 1, 0, 3, 2, 5, 4, 0, 1]
    rep := ![0, 1, 2, 3, 4, 5]
    rank := ![0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 23: cycle lengths [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]. -/
def cert23 : FullCert :=
  { τ := ![23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
    c := 12
    label := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
    rep := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
    rank := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 24: cycle lengths [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]. -/
def cert24 : FullCert :=
  { τ := ![23, 17, 21, 11, 15, 9, 22, 16, 19, 5, 13, 3, 20, 10, 18, 4, 7, 1, 14, 8, 12, 2, 6, 0]
    c := 12
    label := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 5, 9, 3, 10, 9, 11, 4, 7, 1, 11, 8, 10, 2, 6, 0]
    rep := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14]
    rank := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 25: cycle lengths [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]. -/
def cert25 : FullCert :=
  { τ := ![17, 23, 15, 9, 21, 11, 16, 22, 13, 3, 19, 5, 14, 8, 12, 2, 6, 0, 20, 10, 18, 4, 7, 1]
    c := 12
    label := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 3, 9, 5, 10, 8, 10, 2, 6, 0, 11, 9, 11, 4, 7, 1]
    rep := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 18]
    rank := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 26: cycle lengths [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]. -/
def cert26 : FullCert :=
  { τ := ![21, 11, 23, 17, 9, 15, 20, 10, 18, 4, 7, 1, 22, 16, 19, 5, 13, 3, 8, 14, 6, 0, 12, 2]
    c := 12
    label := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 4, 7, 1, 9, 10, 11, 5, 10, 3, 8, 11, 6, 0, 9, 2]
    rep := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14]
    rank := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 27: cycle lengths [6, 6, 6, 6]. -/
def cert27 : FullCert :=
  { τ := ![11, 21, 9, 15, 23, 17, 10, 20, 7, 1, 18, 4, 8, 14, 6, 0, 12, 2, 22, 16, 19, 5, 13, 3]
    c := 4
    label := ![0, 1, 1, 0, 0, 1, 2, 3, 3, 1, 2, 0, 3, 2, 2, 0, 3, 1, 2, 3, 3, 1, 2, 0]
    rep := ![0, 1, 6, 7]
    rank := ![0, 0, 2, 2, 4, 4, 0, 0, 1, 1, 5, 5, 2, 2, 1, 1, 3, 3, 4, 4, 5, 5, 3, 3]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 28: cycle lengths [6, 6, 6, 6]. -/
def cert28 : FullCert :=
  { τ := ![15, 9, 17, 23, 11, 21, 14, 8, 12, 2, 6, 0, 16, 22, 13, 3, 19, 5, 10, 20, 7, 1, 18, 4]
    c := 4
    label := ![0, 1, 1, 0, 0, 1, 2, 3, 3, 1, 2, 0, 3, 2, 2, 0, 3, 1, 2, 3, 3, 1, 2, 0]
    rep := ![0, 1, 6, 7]
    rank := ![0, 0, 4, 4, 2, 2, 0, 0, 5, 5, 1, 1, 4, 4, 5, 5, 3, 3, 2, 2, 1, 1, 3, 3]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 29: cycle lengths [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]. -/
def cert29 : FullCert :=
  { τ := ![9, 15, 11, 21, 17, 23, 8, 14, 6, 0, 12, 2, 10, 20, 7, 1, 18, 4, 16, 22, 13, 3, 19, 5]
    c := 12
    label := ![0, 1, 2, 3, 4, 5, 6, 7, 6, 0, 8, 2, 8, 9, 7, 1, 10, 4, 10, 11, 9, 3, 11, 5]
    rep := ![0, 1, 2, 3, 4, 5, 6, 7, 10, 13, 16, 19]
    rank := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 30: cycle lengths [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]. -/
def cert30 : FullCert :=
  { τ := ![22, 16, 19, 5, 13, 3, 23, 17, 21, 11, 15, 9, 18, 4, 20, 10, 1, 7, 12, 2, 14, 8, 0, 6]
    c := 12
    label := ![0, 1, 2, 3, 4, 3, 5, 6, 7, 8, 9, 8, 10, 4, 11, 9, 1, 6, 10, 2, 11, 7, 0, 5]
    rep := ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 14]
    rank := ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 31: cycle lengths [2, 2, 2, 1, 2, 1, 2, 2, 2, 1, 2, 1, 1, 1, 1, 1]. -/
def cert31 : FullCert :=
  { τ := ![16, 22, 13, 3, 19, 5, 17, 23, 15, 9, 21, 11, 12, 2, 14, 8, 0, 6, 18, 4, 20, 10, 1, 7]
    c := 16
    label := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 2, 13, 8, 0, 6, 14, 4, 15, 10, 1, 7]
    rep := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 18, 20]
    rank := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.period3 3 (by exact of_decide_eq_true rfl) }

/-- Certificate 32: cycle lengths [6, 6, 6, 6]. -/
def cert32 : FullCert :=
  { τ := ![19, 5, 22, 16, 3, 13, 18, 4, 20, 10, 1, 7, 23, 17, 21, 11, 15, 9, 2, 12, 0, 6, 14, 8]
    c := 4
    label := ![0, 1, 2, 3, 3, 1, 2, 3, 0, 1, 1, 3, 0, 1, 2, 3, 3, 1, 2, 0, 0, 2, 2, 0]
    rep := ![0, 1, 2, 3]
    rank := ![0, 0, 0, 0, 1, 5, 2, 2, 2, 2, 1, 3, 4, 4, 4, 4, 5, 3, 1, 5, 1, 3, 5, 3]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 33: cycle lengths [4, 4, 4, 4, 4, 4]. -/
def cert33 : FullCert :=
  { τ := ![5, 19, 3, 13, 22, 16, 4, 18, 1, 7, 20, 10, 2, 12, 0, 6, 14, 8, 23, 17, 21, 11, 15, 9]
    c := 6
    label := ![0, 1, 2, 2, 3, 0, 3, 4, 1, 4, 5, 5, 2, 2, 0, 3, 0, 1, 4, 1, 5, 5, 3, 4]
    rep := ![0, 1, 2, 4, 7, 10]
    rank := ![0, 0, 0, 3, 0, 3, 1, 0, 1, 1, 0, 1, 1, 2, 1, 2, 2, 2, 3, 3, 3, 2, 3, 2]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0] (by exact of_decide_eq_true rfl) }

/-- Certificate 34: cycle lengths [4, 4, 4, 4, 4, 4]. -/
def cert34 : FullCert :=
  { τ := ![13, 3, 16, 22, 5, 19, 12, 2, 14, 8, 0, 6, 17, 23, 15, 9, 21, 11, 4, 18, 1, 7, 20, 10]
    c := 6
    label := ![0, 1, 2, 1, 3, 3, 4, 2, 5, 5, 0, 4, 4, 0, 5, 5, 2, 4, 3, 3, 1, 2, 1, 0]
    rep := ![0, 1, 2, 4, 6, 8]
    rank := ![0, 0, 0, 3, 0, 3, 0, 1, 0, 1, 1, 1, 3, 3, 3, 2, 3, 2, 1, 2, 1, 2, 2, 2]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0] (by exact of_decide_eq_true rfl) }

/-- Certificate 35: cycle lengths [6, 6, 6, 6]. -/
def cert35 : FullCert :=
  { τ := ![3, 13, 5, 19, 16, 22, 2, 12, 0, 6, 14, 8, 4, 18, 1, 7, 20, 10, 17, 23, 15, 9, 21, 11]
    c := 4
    label := ![0, 1, 2, 0, 3, 2, 2, 3, 0, 2, 1, 0, 3, 1, 1, 3, 3, 1, 1, 0, 3, 2, 2, 0]
    rep := ![0, 1, 2, 4]
    rank := ![0, 0, 0, 5, 0, 5, 1, 2, 1, 2, 2, 2, 1, 5, 1, 3, 5, 3, 4, 4, 4, 3, 4, 3]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 36: cycle lengths [6, 6, 6, 6]. -/
def cert36 : FullCert :=
  { τ := ![20, 10, 18, 4, 7, 1, 21, 11, 23, 17, 9, 15, 19, 5, 22, 16, 3, 13, 6, 0, 8, 14, 2, 12]
    c := 4
    label := ![0, 1, 2, 3, 3, 1, 2, 3, 0, 1, 1, 3, 0, 1, 2, 3, 3, 1, 2, 0, 0, 2, 2, 0]
    rep := ![0, 1, 2, 3]
    rank := ![0, 0, 0, 0, 5, 1, 4, 4, 4, 4, 5, 3, 2, 2, 2, 2, 1, 3, 5, 1, 5, 3, 1, 3]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 37: cycle lengths [4, 4, 4, 4, 4, 4]. -/
def cert37 : FullCert :=
  { τ := ![10, 20, 7, 1, 18, 4, 11, 21, 9, 15, 23, 17, 6, 0, 8, 14, 2, 12, 19, 5, 22, 16, 3, 13]
    c := 6
    label := ![0, 1, 2, 1, 3, 3, 4, 2, 5, 5, 0, 4, 4, 0, 5, 5, 2, 4, 3, 3, 1, 2, 1, 0]
    rep := ![0, 1, 2, 4, 6, 8]
    rank := ![0, 0, 0, 1, 0, 1, 0, 3, 0, 3, 3, 3, 1, 1, 1, 2, 1, 2, 3, 2, 3, 2, 2, 2]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0] (by exact of_decide_eq_true rfl) }

/-- Certificate 38: cycle lengths [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]. -/
def cert38 : FullCert :=
  { τ := ![18, 4, 20, 10, 1, 7, 19, 5, 22, 16, 3, 13, 21, 11, 23, 17, 9, 15, 0, 6, 2, 12, 8, 14]
    c := 12
    label := ![0, 1, 2, 3, 1, 4, 5, 4, 6, 7, 3, 8, 9, 8, 10, 11, 7, 11, 0, 5, 2, 9, 6, 10]
    rep := ![0, 1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15]
    rank := ![0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 39: cycle lengths [6, 6, 6, 6]. -/
def cert39 : FullCert :=
  { τ := ![4, 18, 1, 7, 20, 10, 5, 19, 3, 13, 22, 16, 0, 6, 2, 12, 8, 14, 21, 11, 23, 17, 9, 15]
    c := 4
    label := ![0, 1, 1, 2, 0, 3, 3, 2, 2, 3, 3, 2, 0, 3, 1, 0, 2, 1, 1, 2, 0, 1, 3, 0]
    rep := ![0, 1, 3, 5]
    rank := ![0, 0, 1, 0, 5, 0, 1, 5, 1, 3, 5, 3, 1, 2, 2, 2, 2, 3, 5, 4, 4, 4, 4, 3]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 40: cycle lengths [2, 1, 2, 2, 1, 2, 1, 1, 2, 2, 2, 1, 2, 1, 1, 1]. -/
def cert40 : FullCert :=
  { τ := ![7, 1, 10, 20, 4, 18, 6, 0, 8, 14, 2, 12, 11, 21, 9, 15, 23, 17, 5, 19, 3, 13, 22, 16]
    c := 16
    label := ![0, 1, 2, 3, 4, 5, 6, 0, 7, 8, 2, 9, 9, 10, 8, 11, 12, 13, 5, 14, 3, 10, 15, 12]
    rep := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 15, 16, 17, 19, 22]
    rank := ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.period3 1 (by exact of_decide_eq_true rfl) }

/-- Certificate 41: cycle lengths [4, 4, 4, 4, 4, 4]. -/
def cert41 : FullCert :=
  { τ := ![1, 7, 4, 18, 10, 20, 0, 6, 2, 12, 8, 14, 5, 19, 3, 13, 22, 16, 11, 21, 9, 15, 23, 17]
    c := 6
    label := ![0, 0, 1, 2, 1, 3, 0, 0, 1, 3, 1, 2, 3, 4, 2, 4, 5, 5, 2, 4, 3, 4, 5, 5]
    rep := ![0, 2, 3, 5, 13, 16]
    rank := ![0, 3, 0, 0, 3, 0, 1, 2, 1, 2, 2, 2, 1, 0, 1, 1, 0, 1, 3, 3, 3, 2, 3, 2]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0] (by exact of_decide_eq_true rfl) }

/-- Certificate 42: cycle lengths [4, 4, 4, 4, 4, 4]. -/
def cert42 : FullCert :=
  { τ := ![14, 8, 12, 2, 6, 0, 15, 9, 17, 23, 11, 21, 13, 3, 16, 22, 5, 19, 7, 1, 10, 20, 4, 18]
    c := 6
    label := ![0, 1, 2, 2, 3, 0, 3, 4, 1, 4, 5, 5, 2, 2, 0, 3, 0, 1, 4, 1, 5, 5, 3, 4]
    rep := ![0, 1, 2, 4, 7, 10]
    rank := ![0, 0, 0, 1, 0, 1, 3, 0, 3, 3, 0, 3, 3, 2, 3, 2, 2, 2, 1, 1, 1, 2, 1, 2]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0] (by exact of_decide_eq_true rfl) }

/-- Certificate 43: cycle lengths [6, 6, 6, 6]. -/
def cert43 : FullCert :=
  { τ := ![8, 14, 6, 0, 12, 2, 9, 15, 11, 21, 17, 23, 7, 1, 10, 20, 4, 18, 13, 3, 16, 22, 5, 19]
    c := 4
    label := ![0, 1, 2, 0, 3, 2, 2, 3, 0, 2, 1, 0, 3, 1, 1, 3, 3, 1, 1, 0, 3, 2, 2, 0]
    rep := ![0, 1, 2, 4]
    rank := ![0, 0, 0, 1, 0, 1, 5, 4, 5, 4, 4, 4, 5, 1, 5, 3, 1, 3, 2, 2, 2, 3, 2, 3]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 44: cycle lengths [6, 6, 6, 6]. -/
def cert44 : FullCert :=
  { τ := ![12, 2, 14, 8, 0, 6, 13, 3, 16, 22, 5, 19, 15, 9, 17, 23, 11, 21, 1, 7, 4, 18, 10, 20]
    c := 4
    label := ![0, 1, 1, 2, 0, 3, 3, 2, 2, 3, 3, 2, 0, 3, 1, 0, 2, 1, 1, 2, 0, 1, 3, 0]
    rep := ![0, 1, 3, 5]
    rank := ![0, 0, 5, 0, 1, 0, 5, 1, 5, 3, 1, 3, 5, 4, 4, 4, 4, 3, 1, 2, 2, 2, 2, 3]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 45: cycle lengths [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]. -/
def cert45 : FullCert :=
  { τ := ![2, 12, 0, 6, 14, 8, 3, 13, 5, 19, 16, 22, 1, 7, 4, 18, 10, 20, 15, 9, 17, 23, 11, 21]
    c := 12
    label := ![0, 1, 0, 2, 3, 4, 2, 5, 4, 6, 7, 8, 1, 5, 3, 9, 7, 10, 9, 6, 10, 11, 8, 11]
    rep := ![0, 1, 3, 4, 5, 7, 9, 10, 11, 15, 17, 21]
    rank := ![0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1] (by exact of_decide_eq_true rfl) }

/-- Certificate 46: cycle lengths [4, 4, 4, 4, 4, 4]. -/
def cert46 : FullCert :=
  { τ := ![6, 0, 8, 14, 2, 12, 7, 1, 10, 20, 4, 18, 9, 15, 11, 21, 17, 23, 3, 13, 5, 19, 16, 22]
    c := 6
    label := ![0, 0, 1, 2, 1, 3, 0, 0, 1, 3, 1, 2, 3, 4, 2, 4, 5, 5, 2, 4, 3, 4, 5, 5]
    rep := ![0, 2, 3, 5, 13, 16]
    rank := ![0, 1, 0, 0, 1, 0, 3, 2, 3, 2, 2, 2, 3, 0, 3, 3, 0, 3, 1, 1, 1, 2, 1, 2]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.solution ![0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0] (by exact of_decide_eq_true rfl) }

/-- Certificate 47: cycle lengths [1, 2, 1, 2, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1]. -/
def cert47 : FullCert :=
  { τ := ![0, 6, 2, 12, 8, 14, 1, 7, 4, 18, 10, 20, 3, 13, 5, 19, 16, 22, 9, 15, 11, 21, 17, 23]
    c := 16
    label := ![0, 1, 2, 3, 4, 5, 1, 6, 4, 7, 8, 9, 3, 10, 5, 11, 12, 13, 7, 11, 9, 14, 13, 15]
    rep := ![0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 13, 15, 16, 17, 21, 23]
    rank := ![0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0]
    label_step := by exact of_decide_eq_true rfl
    base := by exact of_decide_eq_true rfl
    step := by exact of_decide_eq_true rfl
    label_rep := by exact of_decide_eq_true rfl
    affine := AffineCert.period3 0 (by exact of_decide_eq_true rfl) }

/-- The 48 exact cycle and affine certificates. -/
def certificates : Fin 48 → FullCert :=
  ![cert0, cert1, cert2, cert3, cert4, cert5, cert6, cert7, cert8, cert9, cert10, cert11, cert12, cert13, cert14, cert15, cert16, cert17, cert18, cert19, cert20, cert21, cert22, cert23, cert24, cert25, cert26, cert27, cert28, cert29, cert30, cert31, cert32, cert33, cert34, cert35, cert36, cert37, cert38, cert39, cert40, cert41, cert42, cert43, cert44, cert45, cert46, cert47]

/-- Every generated word permutation agrees with the action used in the
quotient bridge. -/
lemma certificate_tau_0 :
    (certificates 0).τ = (g4IdxComp (g4OfIndex 0) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_1 :
    (certificates 1).τ = (g4IdxComp (g4OfIndex 1) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_2 :
    (certificates 2).τ = (g4IdxComp (g4OfIndex 2) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_3 :
    (certificates 3).τ = (g4IdxComp (g4OfIndex 3) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_4 :
    (certificates 4).τ = (g4IdxComp (g4OfIndex 4) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_5 :
    (certificates 5).τ = (g4IdxComp (g4OfIndex 5) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_6 :
    (certificates 6).τ = (g4IdxComp (g4OfIndex 6) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_7 :
    (certificates 7).τ = (g4IdxComp (g4OfIndex 7) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_8 :
    (certificates 8).τ = (g4IdxComp (g4OfIndex 8) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_9 :
    (certificates 9).τ = (g4IdxComp (g4OfIndex 9) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_10 :
    (certificates 10).τ = (g4IdxComp (g4OfIndex 10) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_11 :
    (certificates 11).τ = (g4IdxComp (g4OfIndex 11) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_12 :
    (certificates 12).τ = (g4IdxComp (g4OfIndex 12) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_13 :
    (certificates 13).τ = (g4IdxComp (g4OfIndex 13) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_14 :
    (certificates 14).τ = (g4IdxComp (g4OfIndex 14) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_15 :
    (certificates 15).τ = (g4IdxComp (g4OfIndex 15) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_16 :
    (certificates 16).τ = (g4IdxComp (g4OfIndex 16) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_17 :
    (certificates 17).τ = (g4IdxComp (g4OfIndex 17) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_18 :
    (certificates 18).τ = (g4IdxComp (g4OfIndex 18) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_19 :
    (certificates 19).τ = (g4IdxComp (g4OfIndex 19) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_20 :
    (certificates 20).τ = (g4IdxComp (g4OfIndex 20) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_21 :
    (certificates 21).τ = (g4IdxComp (g4OfIndex 21) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_22 :
    (certificates 22).τ = (g4IdxComp (g4OfIndex 22) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_23 :
    (certificates 23).τ = (g4IdxComp (g4OfIndex 23) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_24 :
    (certificates 24).τ = (g4IdxComp (g4OfIndex 24) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_25 :
    (certificates 25).τ = (g4IdxComp (g4OfIndex 25) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_26 :
    (certificates 26).τ = (g4IdxComp (g4OfIndex 26) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_27 :
    (certificates 27).τ = (g4IdxComp (g4OfIndex 27) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_28 :
    (certificates 28).τ = (g4IdxComp (g4OfIndex 28) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_29 :
    (certificates 29).τ = (g4IdxComp (g4OfIndex 29) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_30 :
    (certificates 30).τ = (g4IdxComp (g4OfIndex 30) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_31 :
    (certificates 31).τ = (g4IdxComp (g4OfIndex 31) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_32 :
    (certificates 32).τ = (g4IdxComp (g4OfIndex 32) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_33 :
    (certificates 33).τ = (g4IdxComp (g4OfIndex 33) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_34 :
    (certificates 34).τ = (g4IdxComp (g4OfIndex 34) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_35 :
    (certificates 35).τ = (g4IdxComp (g4OfIndex 35) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_36 :
    (certificates 36).τ = (g4IdxComp (g4OfIndex 36) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_37 :
    (certificates 37).τ = (g4IdxComp (g4OfIndex 37) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_38 :
    (certificates 38).τ = (g4IdxComp (g4OfIndex 38) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_39 :
    (certificates 39).τ = (g4IdxComp (g4OfIndex 39) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_40 :
    (certificates 40).τ = (g4IdxComp (g4OfIndex 40) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_41 :
    (certificates 41).τ = (g4IdxComp (g4OfIndex 41) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_42 :
    (certificates 42).τ = (g4IdxComp (g4OfIndex 42) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_43 :
    (certificates 43).τ = (g4IdxComp (g4OfIndex 43) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_44 :
    (certificates 44).τ = (g4IdxComp (g4OfIndex 44) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_45 :
    (certificates 45).τ = (g4IdxComp (g4OfIndex 45) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_46 :
    (certificates 46).τ = (g4IdxComp (g4OfIndex 46) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau_47 :
    (certificates 47).τ = (g4IdxComp (g4OfIndex 47) : Fin 24 → Fin 24) := by
  exact of_decide_eq_true rfl

lemma certificate_tau (i : Fin 48) :
    (certificates i).τ = (g4IdxComp (g4OfIndex i) : Fin 24 → Fin 24) := by
  fin_cases i
  · exact certificate_tau_0
  · exact certificate_tau_1
  · exact certificate_tau_2
  · exact certificate_tau_3
  · exact certificate_tau_4
  · exact certificate_tau_5
  · exact certificate_tau_6
  · exact certificate_tau_7
  · exact certificate_tau_8
  · exact certificate_tau_9
  · exact certificate_tau_10
  · exact certificate_tau_11
  · exact certificate_tau_12
  · exact certificate_tau_13
  · exact certificate_tau_14
  · exact certificate_tau_15
  · exact certificate_tau_16
  · exact certificate_tau_17
  · exact certificate_tau_18
  · exact certificate_tau_19
  · exact certificate_tau_20
  · exact certificate_tau_21
  · exact certificate_tau_22
  · exact certificate_tau_23
  · exact certificate_tau_24
  · exact certificate_tau_25
  · exact certificate_tau_26
  · exact certificate_tau_27
  · exact certificate_tau_28
  · exact certificate_tau_29
  · exact certificate_tau_30
  · exact certificate_tau_31
  · exact certificate_tau_32
  · exact certificate_tau_33
  · exact certificate_tau_34
  · exact certificate_tau_35
  · exact certificate_tau_36
  · exact certificate_tau_37
  · exact certificate_tau_38
  · exact certificate_tau_39
  · exact certificate_tau_40
  · exact certificate_tau_41
  · exact certificate_tau_42
  · exact certificate_tau_43
  · exact certificate_tau_44
  · exact certificate_tau_45
  · exact certificate_tau_46
  · exact certificate_tau_47

/-- The linear part of the Burnside sum. -/
lemma linearSum_eval :
    (∑ i : Fin 48, 2 ^ (certificates i).c) = 17042304 := by
  exact of_decide_eq_true rfl

/-- The translated part of the Burnside sum. -/
lemma affineSum_eval :
    (∑ i : Fin 48, affineContribution (certificates i)) = 66432 := by
  exact of_decide_eq_true rfl

/-- The total corrected `G₄`-orbit count over `F₂`.  This is the first half
of `Statement_f2_deg4_fixed`; the negative-orbit census is a separate item. -/
theorem paper_f2_deg4_total : g4OrbitCountPaper (ZMod 2) = 178216 := by
  have h := paperOrbitCount_mul_card_group
  rw [fixedSum_expand certificates certificate_tau, linearSum_eval,
    affineSum_eval, card_H4] at h
  exact Nat.mul_right_cancel (by norm_num : 0 < 96) h

end

end Zpd.FZPDM2.OrbitDeg4F2
