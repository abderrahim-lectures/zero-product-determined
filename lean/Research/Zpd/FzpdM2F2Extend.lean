import Research.Zpd.FzpdM2G3Invariance
import Research.Zpd.FzpdM2LieBoundary

/-!
# The two exceptional degree-three orbits extend positively

This file proves the corrected ledger statement `Statement_f2_extend_fixed`.
The two representatives have rank four.  For each representative we use 58
zero triples with entries in `{0,1}` and an invertible coordinate pairing.
The two additional zero triples from the paper depend on a parameter `t`.
Two explicit coordinate functionals vanish on the old span and put the two
new evaluation functionals in triangular form, with diagonal `t + t²`.
Consequently the 60 evaluation functionals are independent whenever
`t ≠ 0` and `t ≠ 1`.  The rank criterion and the accepted `G₃`-invariance
theorem finish the proof.
-/

open scoped BigOperators
open Matrix
open Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Zpd.FZPDM2.ExtensionCert

open Zpd Zpd.FzpdM2 Zpd.FZPDM2 Zpd.FZPDM2.PaperBits Zpd.FZPDM2.LieBoundary Zpd.FZPDM2.PaperDeg3

variable {F : Type*} [Field F]

/-- A family of coded Boolean matrix triples of arbitrary length.  The
accepted `ZOf` operation is specialized to length 61; this is the same
construction with the length left generic. -/
def ZOfN {N : ℕ} (z0 z1 z2 : Fin N → Nat) (i : Fin N) : Fin 3 → BitMat :=
  ZOfCodes (z0 i) (z1 i) (z2 i)

/-- The fast coordinate formula also applies to the generic-length family. -/
lemma coordBit3_ZOfN_eq_nat {N : ℕ} (q : Fin 64)
    (z0 z1 z2 : Fin N → Nat) (i : Fin N) :
    coordBit3 q (ZOfN z0 z1 z2 i) = coordBitNatQ q (z0 i) (z1 i) (z2 i) :=
  coordBit3_eq_nat q (z0 i) (z1 i) (z2 i)

/-- A functional in the double dual vanishes on a span if it vanishes on all
specified generators.  This is the separation step used to add two new
zero tensors without computing a large determinant. -/
lemma evalDual_eq_zero_of_mem_span {ι : Type*}
    (v : ι → Module.Dual F (WGen F 3)) (Φ : WGen F 3)
    (hv : ∀ i, v i Φ = 0) {w : Module.Dual F (WGen F 3)}
    (hw : w ∈ Submodule.span F (Set.range v)) :
    evalDual (F := F) Φ w = 0 := by
  -- Apply the defining induction principle for the span of the old tensors.
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨i, rfl⟩
    exact hv i
  · exact map_zero (evalDual (F := F) Φ)
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro c a _ ha
    rw [map_smul, ha, smul_zero]

/-- Rank-four positivity from 58 old bit zeros and two new zeros.  The old
pairing is the identity.  `Φ` and `Ψ` vanish on the old tensors and have the
upper-triangular new evaluations recorded in the hypotheses. -/
theorem isFZPD3_of_twoExtensionCertificate [CharP F 2]
    (c : Fin 6 → Bool) (z0 z1 z2 : Fin 58 → Nat)
    (D : Fin 58 → Fin 64 → Bool) (X Y : Fin 3 → M2 F)
    (Φ Ψ : WGen F 3)
    (hzero : ∀ i : Fin 58, evalBit3 c (ZOfN z0 z1 z2 i) = zeroBit)
    (hpair : ∀ i j : Fin 58, bitPair (D j) (ZOfN z0 z1 z2 i) = eqBit i j)
    (hX : eval3 (coeffOfBits (F := F) c) X = 0)
    (hY : eval3 (coeffOfBits (F := F) c) Y = 0)
    (hΦold : ∀ i : Fin 58,
      (evalAt (F := F) (fun k => matBits (ZOfN z0 z1 z2 i k))) Φ = 0)
    (hΨold : ∀ i : Fin 58,
      (evalAt (F := F) (fun k => matBits (ZOfN z0 z1 z2 i k))) Ψ = 0)
    (hΦX : (evalAt (F := F) X) Φ ≠ 0)
    (_hΦY : (evalAt (F := F) Y) Φ = 0)
    (hΨX : (evalAt (F := F) X) Ψ = 0)
    (hΨY : (evalAt (F := F) Y) Ψ ≠ 0)
    (hrf : Zpd.FZPDM2.rf (Zpd.FZPDM2.toML3
      (Zpd.FzpdM2.coeffP3 (coeffOfBits (F := F) c))) = 4) :
    Zpd.FzpdM2.IsFZPD3 (coeffOfBits (F := F) c) := by
  -- Name the form and the three groups of evaluation functionals.
  let α : P3c F := coeffOfBits (F := F) c
  let f : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => M2 F) (M2 F) :=
    Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α)
  let v0 : Fin 58 → Module.Dual F (WGen F 3) := fun i =>
    evalAt (F := F) (fun k => matBits (ZOfN z0 z1 z2 i k))
  let vx : Module.Dual F (WGen F 3) := evalAt (F := F) X
  let vy : Module.Dual F (WGen F 3) := evalAt (F := F) Y
  let V0 : Submodule F (Module.Dual F (WGen F 3)) :=
    Submodule.span F (Set.range v0)
  -- The Boolean zero certificates become zeros of the field-valued form.
  have hzero0 : ∀ i : Fin 58, f (fun k => matBits (ZOfN z0 z1 z2 i k)) = 0 := by
    intro i
    rw [Zpd.FZPDM2.toML3_apply]
    have hz := eval3_coeffOfBits (F := F) c (ZOfN z0 z1 z2 i)
    rw [hzero i, matBits_zeroBit] at hz
    exact hz
  have hX0 : f X = 0 := by
    rw [Zpd.FZPDM2.toML3_apply]
    exact hX
  have hY0 : f Y = 0 := by
    rw [Zpd.FZPDM2.toML3_apply]
    exact hY
  -- Every displayed evaluation functional belongs to `E_f`.
  have hv0mem : ∀ i, v0 i ∈ Zpd.FZPDM2.Ef f := by
    intro i
    exact Zpd.FZPDM2.mem_Ef_of_zero f (hzero0 i)
  have hxmem : vx ∈ Zpd.FZPDM2.Ef f :=
    Zpd.FZPDM2.mem_Ef_of_zero f hX0
  have hymem : vy ∈ Zpd.FZPDM2.Ef f :=
    Zpd.FZPDM2.mem_Ef_of_zero f hY0
  -- The identity pairing certifies independence and dimension 58 for `V0`.
  have hli0 : LinearIndependent F v0 :=
    linearIndependent_evAt_of_bitPair (F := F) (ZOfN z0 z1 z2) D hpair
  have hfinV0 : Module.finrank F V0 = 58 := by
    dsimp only [V0]
    rw [finrank_span_eq_card hli0]
    exact Fintype.card_fin 58
  -- `vx` is separated from `V0` by `Φ`.
  have hxnot : vx ∉ V0 := by
    intro hx
    have hz := evalDual_eq_zero_of_mem_span (F := F) v0 Φ hΦold hx
    exact hΦX hz
  have hfin1 : Module.finrank F
      (V0 ⊔ Submodule.span F {vx} : Submodule F (Module.Dual F (WGen F 3))) = 59 := by
    rw [Submodule.finrank_sup_span_singleton hxnot, hfinV0]
  -- `vy` is separated from the enlarged span by `Ψ`.
  have hynot : vy ∉ V0 ⊔ Submodule.span F {vx} := by
    intro hy
    rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, huv⟩
    have hΨu : evalDual (F := F) Ψ u = 0 :=
      evalDual_eq_zero_of_mem_span (F := F) v0 Ψ hΨold hu
    rcases Submodule.mem_span_singleton.mp hv with ⟨a, rfl⟩
    have hz : evalDual (F := F) Ψ (u + a • vx) = 0 := by
      rw [map_add, map_smul, hΨu]
      change 0 + a • (evalAt (F := F) X) Ψ = 0
      rw [hΨX, smul_zero, add_zero]
    have hzy : evalDual (F := F) Ψ vy = 0 := by
      rw [← huv]
      exact hz
    exact hΨY hzy
  -- The span of all 60 tensors therefore has dimension 60.
  let S : Submodule F (Module.Dual F (WGen F 3)) :=
    (V0 ⊔ Submodule.span F {vx}) ⊔ Submodule.span F {vy}
  have hfinS : Module.finrank F S = 60 := by
    dsimp only [S]
    rw [Submodule.finrank_sup_span_singleton hynot, hfin1]
  have hV0le : V0 ≤ Zpd.FZPDM2.Ef f := by
    dsimp only [V0]
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hv0mem i
  have hSle : S ≤ Zpd.FZPDM2.Ef f := by
    refine sup_le (sup_le hV0le ?_) ?_
    · rw [Submodule.span_le]
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      rw [hw]
      exact hxmem
    · rw [Submodule.span_le]
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      rw [hw]
      exact hymem
  have hfin_ge : 60 ≤ Module.finrank F (Zpd.FZPDM2.Ef f) := by
    rw [← hfinS]
    exact Submodule.finrank_mono hSle
  -- Duality gives the matching upper bound because `r_f = 4`.
  have hsum := Zpd.FZPDM2.finrank_Ef_add_ZFunc f
  have hmono : Module.finrank F (Zpd.FZPDM2.Uf f) ≤
      Module.finrank F (Zpd.FZPDM2.ZFunc f) :=
    Submodule.finrank_mono (Zpd.FZPDM2.Uf_le_ZFunc f)
  have hrfU := Zpd.FZPDM2.finrank_Uf_eq_rf f
  have hpow : (4 : ℕ) ^ 3 = 64 := by norm_num
  rw [hpow] at hsum
  have h64 : Module.finrank F (Zpd.FZPDM2.Ef f) + 4 ≤ 64 := by
    have h := Nat.add_le_add_left hmono (Module.finrank F (Zpd.FZPDM2.Ef f))
    rw [hrfU, hrf] at h
    exact le_trans h (le_of_eq hsum)
  have hfin_le : Module.finrank F (Zpd.FZPDM2.Ef f) ≤ 60 := by
    have h64' : Module.finrank F (Zpd.FZPDM2.Ef f) + 4 ≤ 60 + 4 := by
      norm_num only [Nat.reduceAdd]
      exact h64
    exact Nat.le_of_add_le_add_right h64'
  have hfin_eq : Module.finrank F (Zpd.FZPDM2.Ef f) = 60 :=
    le_antisymm hfin_le hfin_ge
  -- The accepted dimension form of the rank criterion concludes positivity.
  change Zpd.IsFZPD 3 f
  apply (Zpd.FZPDM2.isFZPD_iff_finrank_Ef_eq f).mpr
  rw [hfin_eq, hrf]
  norm_num

/-! ## Explicit matrices and coordinate functionals -/

@[simp] lemma repA_0 : repA3 F 0 = 1 := rfl
@[simp] lemma repA_1 : repA3 F 1 = 1 := rfl
@[simp] lemma repA_2 : repA3 F 2 = 0 := rfl
@[simp] lemma repA_3 : repA3 F 3 = 0 := rfl
@[simp] lemma repA_4 : repA3 F 4 = 0 := rfl
@[simp] lemma repA_5 : repA3 F 5 = 0 := rfl
@[simp] lemma repB_0 : repB3 F 0 = 0 := rfl
@[simp] lemma repB_1 : repB3 F 1 = 1 := rfl
@[simp] lemma repB_2 : repB3 F 2 = 1 := rfl
@[simp] lemma repB_3 : repB3 F 3 = 0 := rfl
@[simp] lemma repB_4 : repB3 F 4 = 1 := rfl
@[simp] lemma repB_5 : repB3 F 5 = 1 := rfl


/-- The matrix `N` from the extension proof. -/
def Nmat (t : F) : M2 F := Zpd.E 1 0 + t • Zpd.E 1 1
/-- The matrix `C'` from the extension proof. -/
def Cmat (t : F) : M2 F := Zpd.E 0 0 + t • Zpd.E 0 1
/-- First new zero for representative A. -/
def XA (t : F) : Fin 3 → M2 F := trip3 (Cmat t) (Nmat t) (Cmat t)
/-- Second new zero for representative A. -/
def YA (t : F) : Fin 3 → M2 F := trip3 (Nmat t) (Nmat t) (Cmat t)
/-- First new zero for representative B. -/
def XB (t : F) : Fin 3 → M2 F := trip3 (Nmat t) (Nmat t) (Cmat t)
/-- Second new zero for representative B. -/
def YB (t : F) : Fin 3 → M2 F := trip3 (Cmat t) (Cmat t) (Nmat t)

/-- The first separating coordinate functional for representative A. -/
noncomputable def phiA : WGen F 3 :=
  coordForm3 24 + coordForm3 26 + coordForm3 36 + coordForm3 38
/-- The second separating coordinate functional for representative A. -/
noncomputable def psiA : WGen F 3 :=
  coordForm3 25 + coordForm3 27 + coordForm3 37 + coordForm3 39
/-- The first separating coordinate functional for representative B. -/
noncomputable def phiB : WGen F 3 :=
  coordForm3 18 + coordForm3 24 + coordForm3 25 + coordForm3 30 +
    coordForm3 33 + coordForm3 36 + coordForm3 37 + coordForm3 45
/-- The second separating coordinate functional for representative B. -/
noncomputable def psiB : WGen F 3 :=
  coordForm3 18 + coordForm3 26 + coordForm3 27 + coordForm3 30 +
    coordForm3 33 + coordForm3 38 + coordForm3 39 + coordForm3 45

/-- Representative A is `a(bc + cb)` on a three-tuple. -/
lemma eval3_repA_trip (a b c : M2 F) :
    eval3 (repA3 F) (trip3 a b c) = a * (b * c + c * b) := by
  rw [eval3_eq_sum, Fin.sum_univ_six]
  simp only [repA_0, repA_1, repA_2, repA_3, repA_4, repA_5, PaperDeg3.lp0, PaperDeg3.lp1, PaperDeg3.lp2, PaperDeg3.lp3, PaperDeg3.lp4, PaperDeg3.lp5, Zpd.wordEval,
    Zpd.w_zero, Zpd.w_one, Zpd.w_two, Zpd.w_three, Zpd.w_four, Zpd.w_five,
    Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2, Zpd.pv2_0, Zpd.pv2_1, Zpd.pv2_2,
    Zpd.pv3_0, Zpd.pv3_1, Zpd.pv3_2, Zpd.pv4_0, Zpd.pv4_1, Zpd.pv4_2,
    Zpd.pv5_0, Zpd.pv5_1, Zpd.pv5_2, Zpd.pv6_0, Zpd.pv6_1, Zpd.pv6_2,
    trip3_zero, trip3_one, trip3_two, one_smul, zero_smul, add_zero, zero_add,
    Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val_succ, Matrix.cons_val_succ', Matrix.cons_val,]
  simp only [mul_add, mul_assoc]

/-- Representative B is `acb + bac + cab + cba` on a three-tuple. -/
lemma eval3_repB_trip (a b c : M2 F) :
    eval3 (repB3 F) (trip3 a b c) = a * c * b + b * a * c + c * a * b + c * b * a := by
  rw [eval3_eq_sum, Fin.sum_univ_six]
  simp only [repB_0, repB_1, repB_2, repB_3, repB_4, repB_5, PaperDeg3.lp0, PaperDeg3.lp1, PaperDeg3.lp2, PaperDeg3.lp3, PaperDeg3.lp4, PaperDeg3.lp5, Zpd.wordEval,
    Zpd.w_zero, Zpd.w_one, Zpd.w_two, Zpd.w_three, Zpd.w_four, Zpd.w_five,
    Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2, Zpd.pv2_0, Zpd.pv2_1, Zpd.pv2_2,
    Zpd.pv3_0, Zpd.pv3_1, Zpd.pv3_2, Zpd.pv4_0, Zpd.pv4_1, Zpd.pv4_2,
    Zpd.pv5_0, Zpd.pv5_1, Zpd.pv5_2, Zpd.pv6_0, Zpd.pv6_1, Zpd.pv6_2,
    trip3_zero, trip3_one, trip3_two, one_smul, zero_smul, add_zero, zero_add,
    Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val_succ, Matrix.cons_val_succ', Matrix.cons_val,]
  simp only [mul_assoc]
  ac_rfl

lemma eval3_repA_XA [CharP F 2] (t : F) : eval3 (repA3 F) (XA t) = 0 := by
  rw [XA, eval3_repA_trip]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Nmat, Cmat, Zpd.E, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (ring_nf; reduce_mod_char!)

lemma eval3_repA_YA [CharP F 2] (t : F) : eval3 (repA3 F) (YA t) = 0 := by
  rw [YA, eval3_repA_trip]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Nmat, Cmat, Zpd.E, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (ring_nf; reduce_mod_char!)

lemma eval3_repB_XB [CharP F 2] (t : F) : eval3 (repB3 F) (XB t) = 0 := by
  rw [XB, eval3_repB_trip]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Nmat, Cmat, Zpd.E, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (ring_nf; reduce_mod_char!)

lemma eval3_repB_YB [CharP F 2] (t : F) : eval3 (repB3 F) (YB t) = 0 := by
  rw [YB, eval3_repB_trip]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Nmat, Cmat, Zpd.E, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (ring_nf; reduce_mod_char!)


lemma add_self_char2 [CharP F 2] (x : F) : x + x = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  calc x + x = (2 : F) * x := by ring
    _ = 0 := by rw [h2, zero_mul]

@[simp] lemma slotCoord_zero (q : Fin 64) :
    slotCoord q 0 = (fin2OfBool (bitAt q.val 0), fin2OfBool (bitAt q.val 1)) := rfl
@[simp] lemma slotCoord_one (q : Fin 64) :
    slotCoord q 1 = (fin2OfBool (bitAt q.val 2), fin2OfBool (bitAt q.val 3)) := rfl
@[simp] lemma slotCoord_two (q : Fin 64) :
    slotCoord q 2 = (fin2OfBool (bitAt q.val 4), fin2OfBool (bitAt q.val 5)) := rfl


lemma phiA_XA (t : F) : phiA (F := F) (XA t) = t + t ^ 2 := by
  norm_num [phiA, XA, Nmat, Cmat, coordForm3, slotCoord_zero, slotCoord_one, slotCoord_two, bitAt, fin2OfBool,
    trip3_zero, trip3_one, trip3_two, Zpd.E]
  ring

lemma phiA_YA (t : F) : phiA (F := F) (YA t) = 0 := by
  norm_num [phiA, YA, Nmat, Cmat, coordForm3, slotCoord_zero, slotCoord_one, slotCoord_two, bitAt, fin2OfBool,
    trip3_zero, trip3_one, trip3_two, Zpd.E]

lemma psiA_XA (t : F) : psiA (F := F) (XA t) = 0 := by
  norm_num [psiA, XA, Nmat, Cmat, coordForm3, slotCoord_zero, slotCoord_one, slotCoord_two, bitAt, fin2OfBool,
    trip3_zero, trip3_one, trip3_two, Zpd.E]

lemma psiA_YA (t : F) : psiA (F := F) (YA t) = t + t ^ 2 := by
  norm_num [psiA, YA, Nmat, Cmat, coordForm3, slotCoord_zero, slotCoord_one, slotCoord_two, bitAt, fin2OfBool,
    trip3_zero, trip3_one, trip3_two, Zpd.E]
  ring

lemma phiB_XB (t : F) : phiB (F := F) (XB t) = t + t ^ 2 := by
  norm_num [phiB, XB, Nmat, Cmat, coordForm3, slotCoord_zero, slotCoord_one, slotCoord_two, bitAt, fin2OfBool,
    trip3_zero, trip3_one, trip3_two, Zpd.E]
  ring

lemma phiB_YB [CharP F 2] (t : F) : phiB (F := F) (YB t) = 0 := by
  norm_num [phiB, YB, Nmat, Cmat, coordForm3, slotCoord_zero, slotCoord_one, slotCoord_two, bitAt, fin2OfBool,
    trip3_zero, trip3_one, trip3_two, Zpd.E]
  exact add_self_char2 t

lemma psiB_XB [CharP F 2] (t : F) : psiB (F := F) (XB t) = 0 := by
  norm_num [psiB, XB, Nmat, Cmat, coordForm3, slotCoord_zero, slotCoord_one, slotCoord_two, bitAt, fin2OfBool,
    trip3_zero, trip3_one, trip3_two, Zpd.E]
  exact add_self_char2 (t * t)

lemma psiB_YB (t : F) : psiB (F := F) (YB t) = t + t ^ 2 := by
  norm_num [psiB, YB, Nmat, Cmat, coordForm3, slotCoord_zero, slotCoord_one, slotCoord_two, bitAt, fin2OfBool,
    trip3_zero, trip3_one, trip3_two, Zpd.E]
  ring


/-! ## Kernel-checkable Boolean certificates -/

/-- Zero check for a family of 58 coded triples. -/
def zeroCheck58 (c : Fin 6 → Bool) (z0 z1 z2 : Fin 58 → Nat) : Bool :=
  allFin 58 fun i => bitMatEq (evalBit3 c (ZOfN z0 z1 z2 i)) zeroBit

/-- A true zero check gives a zero of the Boolean evaluation at every row. -/
lemma evalBit3_eq_zero_of_zeroCheck58 {c : Fin 6 → Bool}
    {z0 z1 z2 : Fin 58 → Nat} (h : zeroCheck58 c z0 z1 z2 = true) (i : Fin 58) :
    evalBit3 c (ZOfN z0 z1 z2 i) = zeroBit :=
  bitMatEq_true (allFin_spec h i)

/-- Boolean functional with the given 64-bit support mask. -/
def maskForm (m : Nat) : Fin 64 → Bool := fun q => bitAt m q

/-- Fast Boolean pairing of a support mask with a coded triple. -/
def pairMask (m z0 z1 z2 : Nat) : Bool :=
  xorFin 64 fun q => bitAt m q && coordBitNatQ q z0 z1 z2

/-- The fast pairing is definitionally the original `bitPair`. -/
lemma bitPair_mask_eq_pairMask (m : Nat) {N : ℕ}
    (z0 z1 z2 : Fin N → Nat) (i : Fin N) :
    bitPair (maskForm m) (ZOfN z0 z1 z2 i) = pairMask m (z0 i) (z1 i) (z2 i) := rfl

/-- Check that the 58-by-58 pairing matrix is exactly the identity. -/
def pairCheck58 (D : Fin 58 → Nat) (z0 z1 z2 : Fin 58 → Nat) : Bool :=
  allFin 58 fun i => allFin 58 fun j =>
    boolEq (pairMask (D j) (z0 i) (z1 i) (z2 i)) (eqBit i j)

/-- Extract an identity-pairing entry from a successful certificate. -/
lemma bitPair_eq_of_pairCheck58 {D : Fin 58 → Nat} {z0 z1 z2 : Fin 58 → Nat}
    (h : pairCheck58 D z0 z1 z2 = true) (i j : Fin 58) :
    bitPair (maskForm (D j)) (ZOfN z0 z1 z2 i) = eqBit i j := by
  have hij := allFin_spec (allFin_spec h i) j
  exact boolEq_true hij

/-- The two exceptional coefficient vectors as Boolean data. -/
def coeffA : Fin 6 → Bool := ![true, true, false, false, false, false]
def coeffB : Fin 6 → Bool := ![false, true, true, false, true, true]

/-- Interpret the Boolean representatives over any characteristic-two field. -/
lemma coeffOfBits_coeffA [CharP F 2] : coeffOfBits (F := F) coeffA = repA3 F := by
  funext i
  fin_cases i <;> rfl
lemma coeffOfBits_coeffB [CharP F 2] : coeffOfBits (F := F) coeffB = repB3 F := by
  funext i
  fin_cases i <;> rfl

/-- Boolean versions of the four separating functionals. -/
def phiABit (x : Fin 3 → BitMat) : Bool := Bool.xor (Bool.xor (Bool.xor (coordBit3 24 x) (coordBit3 26 x)) (coordBit3 36 x)) (coordBit3 38 x)
def psiABit (x : Fin 3 → BitMat) : Bool := Bool.xor (Bool.xor (Bool.xor (coordBit3 25 x) (coordBit3 27 x)) (coordBit3 37 x)) (coordBit3 39 x)
def phiBBit (x : Fin 3 → BitMat) : Bool := Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (coordBit3 18 x) (coordBit3 24 x)) (coordBit3 25 x)) (coordBit3 30 x)) (coordBit3 33 x)) (coordBit3 36 x)) (coordBit3 37 x)) (coordBit3 45 x)
def psiBBit (x : Fin 3 → BitMat) : Bool := Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (coordBit3 18 x) (coordBit3 26 x)) (coordBit3 27 x)) (coordBit3 30 x)) (coordBit3 33 x)) (coordBit3 38 x)) (coordBit3 39 x)) (coordBit3 45 x)

/-- Field/Boolean compatibility of the separating functionals. -/
lemma phiA_apply_matBits [CharP F 2] (x : Fin 3 → BitMat) :
    phiA (F := F) (fun k => matBits (x k)) = bitF (phiABit x) := by
  simp only [phiA, phiABit, add_apply, coordForm3_apply_matBits, bitF_add]
lemma psiA_apply_matBits [CharP F 2] (x : Fin 3 → BitMat) :
    psiA (F := F) (fun k => matBits (x k)) = bitF (psiABit x) := by
  simp only [psiA, psiABit, add_apply, coordForm3_apply_matBits, bitF_add]
lemma phiB_apply_matBits [CharP F 2] (x : Fin 3 → BitMat) :
    phiB (F := F) (fun k => matBits (x k)) = bitF (phiBBit x) := by
  simp only [phiB, phiBBit, add_apply, coordForm3_apply_matBits, bitF_add]
lemma psiB_apply_matBits [CharP F 2] (x : Fin 3 → BitMat) :
    psiB (F := F) (fun k => matBits (x k)) = bitF (psiBBit x) := by
  simp only [psiB, psiBBit, add_apply, coordForm3_apply_matBits, bitF_add]

/-- Both Boolean functionals vanish on every old zero row. -/
def annCheckA (z0 z1 z2 : Fin 58 → Nat) : Bool :=
  allFin 58 fun i => boolEq (phiABit (ZOfN z0 z1 z2 i)) false &&
    boolEq (psiABit (ZOfN z0 z1 z2 i)) false
def annCheckB (z0 z1 z2 : Fin 58 → Nat) : Bool :=
  allFin 58 fun i => boolEq (phiBBit (ZOfN z0 z1 z2 i)) false &&
    boolEq (psiBBit (ZOfN z0 z1 z2 i)) false

/-- Convert the A annihilator certificate to field-valued vanishing. -/
lemma phiA_old_of_annCheckA [CharP F 2] {z0 z1 z2 : Fin 58 → Nat}
    (h : annCheckA z0 z1 z2 = true) (i : Fin 58) :
    (evalAt (F := F) (fun k => matBits (ZOfN z0 z1 z2 i k))) phiA = 0 := by
  have hi := bool_and_true (allFin_spec h i)
  change phiA (F := F) (fun k => matBits (ZOfN z0 z1 z2 i k)) = 0
  rw [phiA_apply_matBits, boolEq_true hi.1]
  rfl
lemma psiA_old_of_annCheckA [CharP F 2] {z0 z1 z2 : Fin 58 → Nat}
    (h : annCheckA z0 z1 z2 = true) (i : Fin 58) :
    (evalAt (F := F) (fun k => matBits (ZOfN z0 z1 z2 i k))) psiA = 0 := by
  have hi := bool_and_true (allFin_spec h i)
  change psiA (F := F) (fun k => matBits (ZOfN z0 z1 z2 i k)) = 0
  rw [psiA_apply_matBits, boolEq_true hi.2]
  rfl

/-- Convert the B annihilator certificate to field-valued vanishing. -/
lemma phiB_old_of_annCheckB [CharP F 2] {z0 z1 z2 : Fin 58 → Nat}
    (h : annCheckB z0 z1 z2 = true) (i : Fin 58) :
    (evalAt (F := F) (fun k => matBits (ZOfN z0 z1 z2 i k))) phiB = 0 := by
  have hi := bool_and_true (allFin_spec h i)
  change phiB (F := F) (fun k => matBits (ZOfN z0 z1 z2 i k)) = 0
  rw [phiB_apply_matBits, boolEq_true hi.1]
  rfl
lemma psiB_old_of_annCheckB [CharP F 2] {z0 z1 z2 : Fin 58 → Nat}
    (h : annCheckB z0 z1 z2 = true) (i : Fin 58) :
    (evalAt (F := F) (fun k => matBits (ZOfN z0 z1 z2 i k))) psiB = 0 := by
  have hi := bool_and_true (allFin_spec h i)
  change psiB (F := F) (fun k => matBits (ZOfN z0 z1 z2 i k)) = 0
  rw [psiB_apply_matBits, boolEq_true hi.2]
  rfl

/-- Old zero rows for representative A, in row-major 4-bit matrix codes. -/
def z0A : Fin 58 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 1
  | ⟨7, _⟩ => 1
  | ⟨8, _⟩ => 1
  | ⟨9, _⟩ => 1
  | ⟨10, _⟩ => 1
  | ⟨11, _⟩ => 1
  | ⟨12, _⟩ => 1
  | ⟨13, _⟩ => 1
  | ⟨14, _⟩ => 2
  | ⟨15, _⟩ => 2
  | ⟨16, _⟩ => 2
  | ⟨17, _⟩ => 2
  | ⟨18, _⟩ => 2
  | ⟨19, _⟩ => 2
  | ⟨20, _⟩ => 2
  | ⟨21, _⟩ => 2
  | ⟨22, _⟩ => 2
  | ⟨23, _⟩ => 2
  | ⟨24, _⟩ => 2
  | ⟨25, _⟩ => 2
  | ⟨26, _⟩ => 2
  | ⟨27, _⟩ => 2
  | ⟨28, _⟩ => 3
  | ⟨29, _⟩ => 4
  | ⟨30, _⟩ => 4
  | ⟨31, _⟩ => 4
  | ⟨32, _⟩ => 4
  | ⟨33, _⟩ => 4
  | ⟨34, _⟩ => 4
  | ⟨35, _⟩ => 4
  | ⟨36, _⟩ => 4
  | ⟨37, _⟩ => 4
  | ⟨38, _⟩ => 4
  | ⟨39, _⟩ => 4
  | ⟨40, _⟩ => 4
  | ⟨41, _⟩ => 4
  | ⟨42, _⟩ => 4
  | ⟨43, _⟩ => 8
  | ⟨44, _⟩ => 8
  | ⟨45, _⟩ => 8
  | ⟨46, _⟩ => 8
  | ⟨47, _⟩ => 8
  | ⟨48, _⟩ => 8
  | ⟨49, _⟩ => 8
  | ⟨50, _⟩ => 8
  | ⟨51, _⟩ => 8
  | ⟨52, _⟩ => 8
  | ⟨53, _⟩ => 8
  | ⟨54, _⟩ => 8
  | ⟨55, _⟩ => 8
  | ⟨56, _⟩ => 8
  | ⟨57, _⟩ => 12

  | _ => 0
def z1A : Fin 58 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 3
  | ⟨6, _⟩ => 4
  | ⟨7, _⟩ => 4
  | ⟨8, _⟩ => 4
  | ⟨9, _⟩ => 6
  | ⟨10, _⟩ => 8
  | ⟨11, _⟩ => 8
  | ⟨12, _⟩ => 8
  | ⟨13, _⟩ => 9
  | ⟨14, _⟩ => 1
  | ⟨15, _⟩ => 1
  | ⟨16, _⟩ => 1
  | ⟨17, _⟩ => 2
  | ⟨18, _⟩ => 2
  | ⟨19, _⟩ => 2
  | ⟨20, _⟩ => 4
  | ⟨21, _⟩ => 4
  | ⟨22, _⟩ => 5
  | ⟨23, _⟩ => 6
  | ⟨24, _⟩ => 8
  | ⟨25, _⟩ => 8
  | ⟨26, _⟩ => 8
  | ⟨27, _⟩ => 9
  | ⟨28, _⟩ => 3
  | ⟨29, _⟩ => 1
  | ⟨30, _⟩ => 1
  | ⟨31, _⟩ => 1
  | ⟨32, _⟩ => 2
  | ⟨33, _⟩ => 2
  | ⟨34, _⟩ => 3
  | ⟨35, _⟩ => 4
  | ⟨36, _⟩ => 4
  | ⟨37, _⟩ => 4
  | ⟨38, _⟩ => 6
  | ⟨39, _⟩ => 8
  | ⟨40, _⟩ => 8
  | ⟨41, _⟩ => 8
  | ⟨42, _⟩ => 9
  | ⟨43, _⟩ => 1
  | ⟨44, _⟩ => 1
  | ⟨45, _⟩ => 1
  | ⟨46, _⟩ => 2
  | ⟨47, _⟩ => 2
  | ⟨48, _⟩ => 2
  | ⟨49, _⟩ => 4
  | ⟨50, _⟩ => 4
  | ⟨51, _⟩ => 5
  | ⟨52, _⟩ => 6
  | ⟨53, _⟩ => 8
  | ⟨54, _⟩ => 8
  | ⟨55, _⟩ => 8
  | ⟨56, _⟩ => 9
  | ⟨57, _⟩ => 3

  | _ => 0
def z2A : Fin 58 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 8
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 9
  | ⟨5, _⟩ => 3
  | ⟨6, _⟩ => 1
  | ⟨7, _⟩ => 4
  | ⟨8, _⟩ => 8
  | ⟨9, _⟩ => 6
  | ⟨10, _⟩ => 1
  | ⟨11, _⟩ => 4
  | ⟨12, _⟩ => 8
  | ⟨13, _⟩ => 2
  | ⟨14, _⟩ => 1
  | ⟨15, _⟩ => 2
  | ⟨16, _⟩ => 8
  | ⟨17, _⟩ => 1
  | ⟨18, _⟩ => 2
  | ⟨19, _⟩ => 8
  | ⟨20, _⟩ => 4
  | ⟨21, _⟩ => 9
  | ⟨22, _⟩ => 5
  | ⟨23, _⟩ => 6
  | ⟨24, _⟩ => 1
  | ⟨25, _⟩ => 2
  | ⟨26, _⟩ => 8
  | ⟨27, _⟩ => 4
  | ⟨28, _⟩ => 5
  | ⟨29, _⟩ => 1
  | ⟨30, _⟩ => 4
  | ⟨31, _⟩ => 8
  | ⟨32, _⟩ => 2
  | ⟨33, _⟩ => 9
  | ⟨34, _⟩ => 3
  | ⟨35, _⟩ => 1
  | ⟨36, _⟩ => 4
  | ⟨37, _⟩ => 8
  | ⟨38, _⟩ => 6
  | ⟨39, _⟩ => 1
  | ⟨40, _⟩ => 4
  | ⟨41, _⟩ => 8
  | ⟨42, _⟩ => 2
  | ⟨43, _⟩ => 1
  | ⟨44, _⟩ => 2
  | ⟨45, _⟩ => 8
  | ⟨46, _⟩ => 1
  | ⟨47, _⟩ => 2
  | ⟨48, _⟩ => 8
  | ⟨49, _⟩ => 4
  | ⟨50, _⟩ => 9
  | ⟨51, _⟩ => 5
  | ⟨52, _⟩ => 6
  | ⟨53, _⟩ => 1
  | ⟨54, _⟩ => 2
  | ⟨55, _⟩ => 8
  | ⟨56, _⟩ => 4
  | ⟨57, _⟩ => 5

  | _ => 0
/-- Columns of the inverse coordinate minor for representative A. -/
def DA : Fin 58 → Nat
  | ⟨0, _⟩ => 17665217265665
  | ⟨1, _⟩ => 68736319488
  | ⟨2, _⟩ => 281474976710656
  | ⟨3, _⟩ => 18764712116224
  | ⟨4, _⟩ => 17665217265920
  | ⟨5, _⟩ => 17596481011712
  | ⟨6, _⟩ => 16
  | ⟨7, _⟩ => 68720525312
  | ⟨8, _⟩ => 4503599627370496
  | ⟨9, _⟩ => 68719476736
  | ⟨10, _⟩ => 4096
  | ⟨11, _⟩ => 268435456
  | ⟨12, _⟩ => 1152921504606846976
  | ⟨13, _⟩ => 17592186044416
  | ⟨14, _⟩ => 1074003972
  | ⟨15, _⟩ => 17179869184
  | ⟨16, _⟩ => 1125899906842624
  | ⟨17, _⟩ => 68736254976
  | ⟨18, _⟩ => 4466849873920
  | ⟨19, _⟩ => 288230376151711744
  | ⟨20, _⟩ => 1145307136
  | ⟨21, _⟩ => 69810257984
  | ⟨22, _⟩ => 69810257920
  | ⟨23, _⟩ => 68803362816
  | ⟨24, _⟩ => 16384
  | ⟨25, _⟩ => 70368744177664
  | ⟨26, _⟩ => 4611686018427387904
  | ⟨27, _⟩ => 1073741824
  | ⟨28, _⟩ => 68736253952
  | ⟨29, _⟩ => 35330434531330
  | ⟨30, _⟩ => 137472638976
  | ⟨31, _⟩ => 562949953421312
  | ⟨32, _⟩ => 37529424232448
  | ⟨33, _⟩ => 35330434531840
  | ⟨34, _⟩ => 35192962023424
  | ⟨35, _⟩ => 32
  | ⟨36, _⟩ => 137441050624
  | ⟨37, _⟩ => 9007199254740992
  | ⟨38, _⟩ => 137438953472
  | ⟨39, _⟩ => 8192
  | ⟨40, _⟩ => 536870912
  | ⟨41, _⟩ => 2305843009213693952
  | ⟨42, _⟩ => 35184372088832
  | ⟨43, _⟩ => 2148007944
  | ⟨44, _⟩ => 34359738368
  | ⟨45, _⟩ => 2251799813685248
  | ⟨46, _⟩ => 137472509952
  | ⟨47, _⟩ => 8933699747840
  | ⟨48, _⟩ => 576460752303423488
  | ⟨49, _⟩ => 2290614272
  | ⟨50, _⟩ => 139620515968
  | ⟨51, _⟩ => 139620515840
  | ⟨52, _⟩ => 137606725632
  | ⟨53, _⟩ => 32768
  | ⟨54, _⟩ => 140737488355328
  | ⟨55, _⟩ => 9223372036854775808
  | ⟨56, _⟩ => 2147483648
  | ⟨57, _⟩ => 137472507904

  | _ => 0
/-- All certificates for representative A are checked by kernel reduction. -/
lemma zeroCheckA_true : zeroCheck58 coeffA z0A z1A z2A = true := by rfl
lemma pairCheckA_true : pairCheck58 DA z0A z1A z2A = true := by rfl
lemma annCheckA_true : annCheckA z0A z1A z2A = true := by rfl

/-- Old zero rows for representative B, in row-major 4-bit matrix codes. -/
def z0B : Fin 58 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 1
  | ⟨7, _⟩ => 1
  | ⟨8, _⟩ => 1
  | ⟨9, _⟩ => 1
  | ⟨10, _⟩ => 1
  | ⟨11, _⟩ => 1
  | ⟨12, _⟩ => 1
  | ⟨13, _⟩ => 2
  | ⟨14, _⟩ => 2
  | ⟨15, _⟩ => 2
  | ⟨16, _⟩ => 2
  | ⟨17, _⟩ => 2
  | ⟨18, _⟩ => 2
  | ⟨19, _⟩ => 2
  | ⟨20, _⟩ => 2
  | ⟨21, _⟩ => 2
  | ⟨22, _⟩ => 2
  | ⟨23, _⟩ => 2
  | ⟨24, _⟩ => 2
  | ⟨25, _⟩ => 3
  | ⟨26, _⟩ => 3
  | ⟨27, _⟩ => 4
  | ⟨28, _⟩ => 4
  | ⟨29, _⟩ => 4
  | ⟨30, _⟩ => 4
  | ⟨31, _⟩ => 4
  | ⟨32, _⟩ => 4
  | ⟨33, _⟩ => 4
  | ⟨34, _⟩ => 4
  | ⟨35, _⟩ => 4
  | ⟨36, _⟩ => 4
  | ⟨37, _⟩ => 4
  | ⟨38, _⟩ => 4
  | ⟨39, _⟩ => 5
  | ⟨40, _⟩ => 5
  | ⟨41, _⟩ => 6
  | ⟨42, _⟩ => 8
  | ⟨43, _⟩ => 8
  | ⟨44, _⟩ => 8
  | ⟨45, _⟩ => 8
  | ⟨46, _⟩ => 8
  | ⟨47, _⟩ => 8
  | ⟨48, _⟩ => 8
  | ⟨49, _⟩ => 8
  | ⟨50, _⟩ => 8
  | ⟨51, _⟩ => 8
  | ⟨52, _⟩ => 8
  | ⟨53, _⟩ => 8
  | ⟨54, _⟩ => 8
  | ⟨55, _⟩ => 9
  | ⟨56, _⟩ => 9
  | ⟨57, _⟩ => 10

  | _ => 0
def z1B : Fin 58 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 4
  | ⟨7, _⟩ => 4
  | ⟨8, _⟩ => 6
  | ⟨9, _⟩ => 8
  | ⟨10, _⟩ => 8
  | ⟨11, _⟩ => 8
  | ⟨12, _⟩ => 9
  | ⟨13, _⟩ => 1
  | ⟨14, _⟩ => 1
  | ⟨15, _⟩ => 2
  | ⟨16, _⟩ => 2
  | ⟨17, _⟩ => 2
  | ⟨18, _⟩ => 4
  | ⟨19, _⟩ => 4
  | ⟨20, _⟩ => 6
  | ⟨21, _⟩ => 8
  | ⟨22, _⟩ => 8
  | ⟨23, _⟩ => 9
  | ⟨24, _⟩ => 9
  | ⟨25, _⟩ => 1
  | ⟨26, _⟩ => 3
  | ⟨27, _⟩ => 1
  | ⟨28, _⟩ => 1
  | ⟨29, _⟩ => 2
  | ⟨30, _⟩ => 2
  | ⟨31, _⟩ => 4
  | ⟨32, _⟩ => 4
  | ⟨33, _⟩ => 4
  | ⟨34, _⟩ => 6
  | ⟨35, _⟩ => 8
  | ⟨36, _⟩ => 8
  | ⟨37, _⟩ => 9
  | ⟨38, _⟩ => 9
  | ⟨39, _⟩ => 3
  | ⟨40, _⟩ => 5
  | ⟨41, _⟩ => 5
  | ⟨42, _⟩ => 1
  | ⟨43, _⟩ => 1
  | ⟨44, _⟩ => 1
  | ⟨45, _⟩ => 2
  | ⟨46, _⟩ => 2
  | ⟨47, _⟩ => 4
  | ⟨48, _⟩ => 4
  | ⟨49, _⟩ => 4
  | ⟨50, _⟩ => 6
  | ⟨51, _⟩ => 8
  | ⟨52, _⟩ => 8
  | ⟨53, _⟩ => 8
  | ⟨54, _⟩ => 9
  | ⟨55, _⟩ => 3
  | ⟨56, _⟩ => 5
  | ⟨57, _⟩ => 5

  | _ => 0
def z2B : Fin 58 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 8
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 8
  | ⟨6, _⟩ => 4
  | ⟨7, _⟩ => 9
  | ⟨8, _⟩ => 6
  | ⟨9, _⟩ => 1
  | ⟨10, _⟩ => 4
  | ⟨11, _⟩ => 8
  | ⟨12, _⟩ => 2
  | ⟨13, _⟩ => 2
  | ⟨14, _⟩ => 9
  | ⟨15, _⟩ => 1
  | ⟨16, _⟩ => 2
  | ⟨17, _⟩ => 8
  | ⟨18, _⟩ => 4
  | ⟨19, _⟩ => 9
  | ⟨20, _⟩ => 6
  | ⟨21, _⟩ => 2
  | ⟨22, _⟩ => 9
  | ⟨23, _⟩ => 1
  | ⟨24, _⟩ => 4
  | ⟨25, _⟩ => 3
  | ⟨26, _⟩ => 5
  | ⟨27, _⟩ => 4
  | ⟨28, _⟩ => 9
  | ⟨29, _⟩ => 2
  | ⟨30, _⟩ => 9
  | ⟨31, _⟩ => 1
  | ⟨32, _⟩ => 4
  | ⟨33, _⟩ => 8
  | ⟨34, _⟩ => 6
  | ⟨35, _⟩ => 4
  | ⟨36, _⟩ => 9
  | ⟨37, _⟩ => 1
  | ⟨38, _⟩ => 2
  | ⟨39, _⟩ => 5
  | ⟨40, _⟩ => 1
  | ⟨41, _⟩ => 3
  | ⟨42, _⟩ => 1
  | ⟨43, _⟩ => 2
  | ⟨44, _⟩ => 8
  | ⟨45, _⟩ => 2
  | ⟨46, _⟩ => 9
  | ⟨47, _⟩ => 1
  | ⟨48, _⟩ => 4
  | ⟨49, _⟩ => 8
  | ⟨50, _⟩ => 6
  | ⟨51, _⟩ => 1
  | ⟨52, _⟩ => 2
  | ⟨53, _⟩ => 8
  | ⟨54, _⟩ => 4
  | ⟨55, _⟩ => 3
  | ⟨56, _⟩ => 5
  | ⟨57, _⟩ => 3

  | _ => 0
/-- Columns of the inverse coordinate minor for representative B. -/
def DB : Fin 58 → Nat
  | ⟨0, _⟩ => 4521264844636177
  | ⟨1, _⟩ => 70884327424
  | ⟨2, _⟩ => 281474976710656
  | ⟨3, _⟩ => 576460821039679744
  | ⟨4, _⟩ => 576461920534530048
  | ⟨5, _⟩ => 72057594037927936
  | ⟨6, _⟩ => 70868533248
  | ⟨7, _⟩ => 4503599627370496
  | ⟨8, _⟩ => 68719476736
  | ⟨9, _⟩ => 4096
  | ⟨10, _⟩ => 268435456
  | ⟨11, _⟩ => 1152921504606846976
  | ⟨12, _⟩ => 17592186044416
  | ⟨13, _⟩ => 576478641983326208
  | ⟨14, _⟩ => 1125899906842624
  | ⟨15, _⟩ => 1074004992
  | ⟨16, _⟩ => 4399187623936
  | ⟨17, _⟩ => 288230376151711744
  | ⟨18, _⟩ => 1145307136
  | ⟨19, _⟩ => 276019019840
  | ⟨20, _⟩ => 1141112832
  | ⟨21, _⟩ => 70368744177664
  | ⟨22, _⟩ => 577604523636312068
  | ⟨23, _⟩ => 577604523636295684
  | ⟨24, _⟩ => 1073741824
  | ⟨25, _⟩ => 576478348784437248
  | ⟨26, _⟩ => 1074003968
  | ⟨27, _⟩ => 69810388992
  | ⟨28, _⟩ => 562949953421312
  | ⟨29, _⟩ => 2268867067904
  | ⟨30, _⟩ => 69810258432
  | ⟨31, _⟩ => 4503809058144304
  | ⟨32, _⟩ => 69845909504
  | ⟨33, _⟩ => 9007199254740992
  | ⟨34, _⟩ => 69843812352
  | ⟨35, _⟩ => 536870912
  | ⟨36, _⟩ => 5066689201315858
  | ⟨37, _⟩ => 5066689201307666
  | ⟨38, _⟩ => 215872700416
  | ⟨39, _⟩ => 69810257920
  | ⟨40, _⟩ => 4503601775378448
  | ⟨41, _⟩ => 207282765824
  | ⟨42, _⟩ => 576461235605211144
  | ⟨43, _⟩ => 576461267816941568
  | ⟨44, _⟩ => 2251799813685248
  | ⟨45, _⟩ => 576469548530665472
  | ⟨46, _⟩ => 576460752303423488
  | ⟨47, _⟩ => 483301785728
  | ⟨48, _⟩ => 2290614272
  | ⟨49, _⟩ => 36028797018963968
  | ⟨50, _⟩ => 134217728
  | ⟨51, _⟩ => 32768
  | ⟨52, _⟩ => 140737488355328
  | ⟨53, _⟩ => 9223372036854775808
  | ⟨54, _⟩ => 2147483648
  | ⟨55, _⟩ => 576460752303425536
  | ⟨56, _⟩ => 2148007936
  | ⟨57, _⟩ => 481153777664

  | _ => 0
/-- All certificates for representative B are checked by kernel reduction. -/
lemma zeroCheckB_true : zeroCheck58 coeffB z0B z1B z2B = true := by rfl
lemma pairCheckB_true : pairCheck58 DB z0B z1B z2B = true := by rfl
lemma annCheckB_true : annCheckB z0B z1B z2B = true := by rfl



/-! ## Rank, representative positivity, and the ledger wrapper -/

/-- Both representatives have image rank four. -/
lemma rf_repA [CharP F 2] : Zpd.FZPDM2.rf (Zpd.FZPDM2.toML3
    (Zpd.FzpdM2.coeffP3 (coeffOfBits (F := F) coeffA))) = 4 := by
  rw [coeffOfBits_coeffA]
  have hne : repA3 F ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp only [repA_0, Pi.zero_apply] at h0
    exact one_ne_zero h0
  have hnot : ¬ (Cplus (repA3 F) = 0 ∧ Cminus (repA3 F) = 0) := by
    intro h
    have hp : (1 : F) = 0 := by
      simpa only [Cplus, repA_0, repA_3, repA_4, add_zero, zero_add] using h.1
    exact one_ne_zero hp
  exact (Zpd.FZPDM2.PaperDeg3.paper_lem_image_rank F (repA3 F) hne).2 hnot

lemma rf_repB [CharP F 2] : Zpd.FZPDM2.rf (Zpd.FZPDM2.toML3
    (Zpd.FzpdM2.coeffP3 (coeffOfBits (F := F) coeffB))) = 4 := by
  rw [coeffOfBits_coeffB]
  have hne : repB3 F ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp only [repB_1, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hnot : ¬ (Cplus (repB3 F) = 0 ∧ Cminus (repB3 F) = 0) := by
    intro h
    have hp : (1 : F) = 0 := by
      simpa only [Cplus, repB_0, repB_3, repB_4, add_zero, zero_add] using h.1
    exact one_ne_zero hp
  exact (Zpd.FZPDM2.PaperDeg3.paper_lem_image_rank F (repB3 F) hne).2 hnot

/-- The diagonal of the two-by-two extension block is nonzero. -/
lemma t_add_sq_ne_zero [CharP F 2] {t : F} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    t + t ^ 2 ≠ 0 := by
  have ht1' : t + 1 ≠ 0 := Zpd.FZPDM2.one_add_ne_zero_of_ne_one ht1
  have heq : t + t ^ 2 = t * (t + 1) := by ring
  rw [heq]
  exact mul_ne_zero ht0 ht1'

/-- Representative A is positive after adjoining the two `t`-dependent zeros. -/
theorem repA_isFZPD3 [CharP F 2] (t : F) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    IsFZPD3 (repA3 F) := by
  have hcert : IsFZPD3 (coeffOfBits (F := F) coeffA) :=
    isFZPD3_of_twoExtensionCertificate (F := F)
      coeffA z0A z1A z2A (fun j => maskForm (DA j)) (XA t) (YA t) phiA psiA
      (evalBit3_eq_zero_of_zeroCheck58 zeroCheckA_true)
      (bitPair_eq_of_pairCheck58 pairCheckA_true)
      (by rw [coeffOfBits_coeffA]; exact eval3_repA_XA t)
      (by rw [coeffOfBits_coeffA]; exact eval3_repA_YA t)
      (phiA_old_of_annCheckA annCheckA_true)
      (psiA_old_of_annCheckA annCheckA_true)
      (by change phiA (F := F) (XA t) ≠ 0
          rw [phiA_XA]
          exact t_add_sq_ne_zero ht0 ht1)
      (by change phiA (F := F) (YA t) = 0
          exact phiA_YA t)
      (by change psiA (F := F) (XA t) = 0
          exact psiA_XA t)
      (by change psiA (F := F) (YA t) ≠ 0
          rw [psiA_YA]
          exact t_add_sq_ne_zero ht0 ht1)
      rf_repA
  rwa [coeffOfBits_coeffA] at hcert

/-- Representative B is positive after adjoining the two `t`-dependent zeros. -/
theorem repB_isFZPD3 [CharP F 2] (t : F) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    IsFZPD3 (repB3 F) := by
  have hcert : IsFZPD3 (coeffOfBits (F := F) coeffB) :=
    isFZPD3_of_twoExtensionCertificate (F := F)
      coeffB z0B z1B z2B (fun j => maskForm (DB j)) (XB t) (YB t) phiB psiB
      (evalBit3_eq_zero_of_zeroCheck58 zeroCheckB_true)
      (bitPair_eq_of_pairCheck58 pairCheckB_true)
      (by rw [coeffOfBits_coeffB]; exact eval3_repB_XB t)
      (by rw [coeffOfBits_coeffB]; exact eval3_repB_YB t)
      (phiB_old_of_annCheckB annCheckB_true)
      (psiB_old_of_annCheckB annCheckB_true)
      (by change phiB (F := F) (XB t) ≠ 0
          rw [phiB_XB]
          exact t_add_sq_ne_zero ht0 ht1)
      (by change phiB (F := F) (YB t) = 0
          exact phiB_YB t)
      (by change psiB (F := F) (XB t) = 0
          exact psiB_XB t)
      (by change psiB (F := F) (YB t) ≠ 0
          rw [psiB_YB]
          exact t_add_sq_ne_zero ht0 ht1)
      rf_repB
  rwa [coeffOfBits_coeffB] at hcert

/-- `prop:f2-extend` with the corrected left `G₃`-action. -/
theorem paper_prop_f2_extend : Statement_f2_extend_fixed := by
  intro F _ _ hmore α hα
  rcases hmore with ⟨t, ht0, ht1⟩
  rcases hα with hA | hB
  · exact (Zpd.FzpdM2.G3Invariance.isFZPD3_of_sameG3Orbit hA).mpr
      (repA_isFZPD3 t ht0 ht1)
  · exact (Zpd.FzpdM2.G3Invariance.isFZPD3_of_sameG3Orbit hB).mpr
      (repB_isFZPD3 t ht0 ht1)


end Zpd.FZPDM2.ExtensionCert
