import Research.Zpd.FzpdM2F2CensusTriCert0M10
import Research.Zpd.FzpdM2F2CensusTriCert1M10
import Research.Zpd.FzpdM2F2CensusTriCert2M10
import Research.Zpd.FzpdM2F2CensusTriCert3M10
import Research.Zpd.FzpdM2F2CensusTriCert4M10
import Research.Zpd.FzpdM2F2CensusTriCert5M10
import Research.Zpd.FzpdM2F2CensusTriCert6M10
import Research.Zpd.FzpdM2F2CensusTriCert7M10
import Research.Zpd.FzpdM2F2CensusTriCert8M10
import Research.Zpd.FzpdM2F2CensusTriCert9M10
import Research.Zpd.FzpdM2F2CensusTriNegativeM10
import Research.Zpd.FzpdM2Monotonicity
import Research.Zpd.FzpdM2SwarmBridge

/-!
# Assembly of the exact binary degree-three classification

This module decodes arbitrary binary matrices into the finite certificate
model, proves the two exceptional representatives negative, and transports the
classification across the unique ring equivalence `ZMod 2 ≃+* F` when `F` has
two elements.
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace Zpd.FZPDM2.F2CensusM10

open Zpd Zpd.FzpdM2 Zpd.FZPDM2 Zpd.FZPDM2.PaperBits
open Zpd.FZPDM2.OrbitDeg3

local notation "F2" => ZMod 2

/-! ## Arbitrary binary matrices in the coded model -/

/-- Row-major binary code of a matrix over `F₂`. -/
def codeNat (X : M2 F2) : Nat :=
  (X 0 0).val + 2 * (X 0 1).val + 4 * (X 1 0).val + 8 * (X 1 1).val

/-- Row-major binary code, with its bounds proof. -/
def codeMat (X : M2 F2) : Fin 16 :=
  ⟨codeNat X, by
    have h00 : (X 0 0).val < 2 := ZMod.val_lt _
    have h01 : (X 0 1).val < 2 := ZMod.val_lt _
    have h10 : (X 1 0).val < 2 := ZMod.val_lt _
    have h11 : (X 1 1).val < 2 := ZMod.val_lt _
    dsimp [codeNat]
    omega⟩

/-- Decode a four-bit code as a binary matrix. -/
def decodeMat (a : Fin 16) : M2 F2 :=
  matBits (Zpd.FZPDM2.LieBoundary.matOfCode a.val)

lemma decode_codeMat (X : M2 F2) : decodeMat (codeMat X) = X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    rcases zmod2_eq_zero_or_one_local (X 0 0) with h00 | h00 <;>
    rcases zmod2_eq_zero_or_one_local (X 0 1) with h01 | h01 <;>
    rcases zmod2_eq_zero_or_one_local (X 1 0) with h10 | h10 <;>
    rcases zmod2_eq_zero_or_one_local (X 1 1) with h11 | h11 <;>
    norm_num [decodeMat, codeMat, codeNat, Zpd.FZPDM2.LieBoundary.matOfCode,
      matBits, bitF, ZMod.val_one, h00, h01, h10, h11]

lemma codeMat_decodeMat (a : Fin 16) : codeMat (decodeMat a) = a := by
  apply Fin.ext
  fin_cases a <;>
    norm_num [codeMat, codeNat, decodeMat, Zpd.FZPDM2.LieBoundary.matOfCode,
      matBits, bitF, ZMod.val_one]

/-- A coded triple viewed as binary matrices. -/
def codedTuple (a b c : Fin 16) : Fin 3 → M2 F2 :=
  fun k => matBits (Zpd.FZPDM2.LieBoundary.ZOfCodes a.val b.val c.val k)

lemma codedTuple_codeMat (x : Fin 3 → M2 F2) :
    codedTuple (codeMat (x 0)) (codeMat (x 1)) (codeMat (x 2)) = x := by
  funext k
  fin_cases k
  · exact decode_codeMat (x 0)
  · exact decode_codeMat (x 1)
  · exact decode_codeMat (x 2)

lemma eval3_codedTuple (c : Fin 6 → Bool) (a b d : Fin 16) :
    eval3 (coeffOfBits (F := F2) c) (codedTuple a b d) =
      matBits (evalBit3 c (Zpd.FZPDM2.LieBoundary.ZOfCodes a.val b.val d.val)) :=
  eval3_coeffOfBits (F := F2) c
    (Zpd.FZPDM2.LieBoundary.ZOfCodes a.val b.val d.val)

lemma mkFormBits_codedTuple (D : Nat) (a b d : Fin 16) :
    mkFormBits (F := F2) (Zpd.FZPDM2.ExtensionCert.maskForm D) (codedTuple a b d) =
      bitF (F := F2) (Zpd.FZPDM2.ExtensionCert.pairMask D a.val b.val d.val) := by
  unfold codedTuple
  rw [mkFormBits_apply_bitPair]
  rfl

/-! ## Zero preservation and the negative-certificate argument -/

lemma bitF_injective_zmod2 {a b : Bool}
    (h : bitF (F := F2) a = bitF (F := F2) b) : a = b := by
  cases a <;> cases b <;> simp [bitF] at h ⊢

lemma matBits_injective_zmod2 {a b : BitMat}
    (h : matBits (F := F2) a = matBits (F := F2) b) : a = b := by
  funext i j
  apply bitF_injective_zmod2
  exact congrFun (congrFun h i) j

lemma witness_zero_coded (c : Fin 6 → Bool) (D : Nat)
    (hcheck : witnessCheck c D = true) (a b d : Fin 16)
    (hz : eval3 (coeffOfBits (F := F2) c) (codedTuple a b d) = 0) :
    mkFormBits (F := F2) (Zpd.FZPDM2.ExtensionCert.maskForm D)
      (codedTuple a b d) = 0 := by
  have hmat : matBits (F := F2)
      (evalBit3 c (Zpd.FZPDM2.LieBoundary.ZOfCodes a.val b.val d.val)) =
      matBits (F := F2) zeroBit := by
    rw [matBits_zeroBit]
    rw [← eval3_codedTuple]
    exact hz
  have hbit : evalBit3 c (Zpd.FZPDM2.LieBoundary.ZOfCodes a.val b.val d.val) =
      zeroBit := matBits_injective_zmod2 hmat
  have h := allCodes3_spec hcheck a b d
  have heq : Zpd.FZPDM2.LieBoundary.bitMatEq
      (evalBit3 c (Zpd.FZPDM2.LieBoundary.ZOfCodes a.val b.val d.val)) zeroBit = true := by
    rw [hbit]
    rfl
  rw [if_pos heq] at h
  have hp : Zpd.FZPDM2.ExtensionCert.pairMask D a.val b.val d.val = false :=
    Zpd.FZPDM2.LieBoundary.boolEq_true h
  rw [mkFormBits_codedTuple, hp]
  rfl

lemma witness_zero (c : Fin 6 → Bool) (D : Nat) (hcheck : witnessCheck c D = true)
    (x : Fin 3 → M2 F2) (hz : eval3 (coeffOfBits (F := F2) c) x = 0) :
    mkFormBits (F := F2) (Zpd.FZPDM2.ExtensionCert.maskForm D) x = 0 := by
  let a := codeMat (x 0)
  let b := codeMat (x 1)
  let d := codeMat (x 2)
  have hx : codedTuple a b d = x := codedTuple_codeMat x
  rw [← hx] at hz ⊢
  exact witness_zero_coded c D hcheck a b d hz

/-- A zero-preserving functional with two equal form values but different
functional values is a negative certificate. -/
theorem not_isFZPD3_of_separation (c : Fin 6 → Bool) (D : Nat)
    (hcheck : witnessCheck c D = true) (x y : Fin 3 → M2 F2) (v : M2 F2)
    (hfx : eval3 (coeffOfBits (F := F2) c) x = v)
    (hfy : eval3 (coeffOfBits (F := F2) c) y = v)
    (hpx : mkFormBits (F := F2) (Zpd.FZPDM2.ExtensionCert.maskForm D) x = 1)
    (hpy : mkFormBits (F := F2) (Zpd.FZPDM2.ExtensionCert.maskForm D) y = 0) :
    ¬ IsFZPD3 (coeffOfBits (F := F2) c) := by
  intro hf
  rw [Zpd.FZPDM2.M7.isFZPD3_iff_toML3] at hf
  obtain ⟨τ, hτ⟩ := hf (mkFormBits (F := F2)
    (Zpd.FZPDM2.ExtensionCert.maskForm D)) (by
      intro z hz
      apply witness_zero c D hcheck z
      simpa only [Zpd.FZPDM2.PaperDeg3.eval3_eq_toML3] using hz)
  have hx := hτ x
  have hy := hτ y
  simp only [Zpd.FZPDM2.PaperDeg3.eval3_eq_toML3] at hx hy
  rw [hpx, hfx] at hx
  rw [hpy, hfy] at hy
  exact one_ne_zero (hx.trans hy.symm)


/-! ## The two explicit separation pairs -/

def sepX : Fin 3 → M2 F2 := codedTuple 1 2 4
def sepY : Fin 3 → M2 F2 := codedTuple 2 1 4

lemma sepX_eq_trip : sepX = Zpd.FZPDM2.PaperDeg3.trip3
    (Zpd.E 0 0) (Zpd.E 0 1) (Zpd.E 1 0) := by
  unfold sepX codedTuple
  funext k
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

lemma sepY_eq_trip : sepY = Zpd.FZPDM2.PaperDeg3.trip3
    (Zpd.E 0 1) (Zpd.E 0 0) (Zpd.E 1 0) := by
  unfold sepY codedTuple
  funext k
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

lemma eval3_sepX_A :
    eval3 (coeffOfBits (F := F2) Zpd.FZPDM2.ExtensionCert.coeffA) sepX = decodeMat 1 := by
  rw [sepX_eq_trip, Zpd.FZPDM2.ExtensionCert.coeffOfBits_coeffA,
    Zpd.FZPDM2.ExtensionCert.eval3_repA_trip]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Zpd.E, Matrix.mul_apply, Fin.sum_univ_two, decodeMat,
      matBits, bitF, Zpd.FZPDM2.LieBoundary.matOfCode] <;> reduce_mod_char!

lemma eval3_sepY_A :
    eval3 (coeffOfBits (F := F2) Zpd.FZPDM2.ExtensionCert.coeffA) sepY = decodeMat 1 := by
  rw [sepY_eq_trip, Zpd.FZPDM2.ExtensionCert.coeffOfBits_coeffA,
    Zpd.FZPDM2.ExtensionCert.eval3_repA_trip]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Zpd.E, Matrix.mul_apply, Fin.sum_univ_two, decodeMat,
      matBits, bitF, Zpd.FZPDM2.LieBoundary.matOfCode] <;> reduce_mod_char!

lemma eval3_sepX_B :
    eval3 (coeffOfBits (F := F2) Zpd.FZPDM2.ExtensionCert.coeffB) sepX = decodeMat 8 := by
  rw [sepX_eq_trip, Zpd.FZPDM2.ExtensionCert.coeffOfBits_coeffB,
    Zpd.FZPDM2.ExtensionCert.eval3_repB_trip]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Zpd.E, Matrix.mul_apply, Fin.sum_univ_two, decodeMat,
      matBits, bitF, Zpd.FZPDM2.LieBoundary.matOfCode] <;> reduce_mod_char!

lemma eval3_sepY_B :
    eval3 (coeffOfBits (F := F2) Zpd.FZPDM2.ExtensionCert.coeffB) sepY = decodeMat 8 := by
  rw [sepY_eq_trip, Zpd.FZPDM2.ExtensionCert.coeffOfBits_coeffB,
    Zpd.FZPDM2.ExtensionCert.eval3_repB_trip]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Zpd.E, Matrix.mul_apply, Fin.sum_univ_two, decodeMat,
      matBits, bitF, Zpd.FZPDM2.LieBoundary.matOfCode] <;> reduce_mod_char!

lemma witness_sepX_A :
    mkFormBits (F := F2)
      (Zpd.FZPDM2.ExtensionCert.maskForm witnessMaskA) sepX = 1 := by
  unfold sepX
  rw [mkFormBits_codedTuple]
  rfl

lemma witness_sepY_A :
    mkFormBits (F := F2)
      (Zpd.FZPDM2.ExtensionCert.maskForm witnessMaskA) sepY = 0 := by
  unfold sepY
  rw [mkFormBits_codedTuple]
  rfl

lemma witness_sepX_B :
    mkFormBits (F := F2)
      (Zpd.FZPDM2.ExtensionCert.maskForm witnessMaskB) sepX = 0 := by
  unfold sepX
  rw [mkFormBits_codedTuple]
  rfl

lemma witness_sepY_B :
    mkFormBits (F := F2)
      (Zpd.FZPDM2.ExtensionCert.maskForm witnessMaskB) sepY = 1 := by
  unfold sepY
  rw [mkFormBits_codedTuple]
  rfl

/-- The first exceptional representative is negative over `F₂`. -/
theorem negative_A : ¬ IsFZPD3
    (coeffOfBits (F := F2) Zpd.FZPDM2.ExtensionCert.coeffA) :=
  not_isFZPD3_of_separation Zpd.FZPDM2.ExtensionCert.coeffA witnessMaskA
    witnessCheckA_true sepX sepY (decodeMat 1)
    eval3_sepX_A eval3_sepY_A witness_sepX_A witness_sepY_A

/-- The second exceptional representative is negative over `F₂`. -/
theorem negative_B : ¬ IsFZPD3
    (coeffOfBits (F := F2) Zpd.FZPDM2.ExtensionCert.coeffB) :=
  not_isFZPD3_of_separation Zpd.FZPDM2.ExtensionCert.coeffB witnessMaskB
    witnessCheckB_true sepY sepX (decodeMat 8)
    eval3_sepY_B eval3_sepX_B witness_sepY_B witness_sepX_B


/-! ## Classification over `ZMod 2` -/

lemma coeffOfBits_coeffZero {F : Type*} [Field F] :
    coeffOfBits (F := F) coeffZero = 0 := by
  funext i
  fin_cases i <;> rfl

/-- Membership in one of the two exceptional corrected orbits. -/
def Exceptional {F : Type*} [Field F] (α : P3c F) : Prop :=
  SameG3OrbitPaper α (repA3 F) ∨ SameG3OrbitPaper α (repB3 F)

lemma isFZPD3_of_orbit {F : Type*} [Field F] {α β : P3c F}
    (h : SameG3OrbitPaper α β) (hβ : IsFZPD3 β) : IsFZPD3 α :=
  (Zpd.FzpdM2.G3Invariance.isFZPD3_of_sameG3Orbit h).mpr hβ

lemma not_isFZPD3_of_orbit {F : Type*} [Field F] {α β : P3c F}
    (h : SameG3OrbitPaper α β) (hβ : ¬ IsFZPD3 β) : ¬ IsFZPD3 α := by
  intro hα
  exact hβ ((Zpd.FzpdM2.G3Invariance.isFZPD3_of_sameG3Orbit h).mp hα)

lemma not_exceptional_of_positive {α : P3c F2} (hp : IsFZPD3 α) :
    ¬ Exceptional α := by
  rintro (hA | hB)
  · apply negative_A
    rw [Zpd.FZPDM2.ExtensionCert.coeffOfBits_coeffA]
    exact (Zpd.FzpdM2.G3Invariance.isFZPD3_of_sameG3Orbit hA).mp hp
  · apply negative_B
    rw [Zpd.FZPDM2.ExtensionCert.coeffOfBits_coeffB]
    exact (Zpd.FzpdM2.G3Invariance.isFZPD3_of_sameG3Orbit hB).mp hp

lemma classification_iff_of_positive {α : P3c F2} (hp : IsFZPD3 α) :
    (¬ IsFZPD3 α ↔ Exceptional α) := by
  have hex := not_exceptional_of_positive hp
  constructor
  · intro hn
    exact (hn hp).elim
  · intro h
    exact (hex h).elim

lemma classification_iff_of_negative {α : P3c F2} (hn : ¬ IsFZPD3 α)
    (hex : Exceptional α) : (¬ IsFZPD3 α ↔ Exceptional α) :=
  ⟨fun _ => hex, fun _ => hn⟩

/-- The exact corrected binary census over `ZMod 2`. -/
theorem f2_deg3_zmod (α : P3c F2) (hα : α ≠ 0) :
    (¬ IsFZPD3 α ↔ Exceptional α) := by
  rcases classify_zmod α with ⟨k, hk⟩
  cases k with
  | crZero =>
      exfalso
      apply hα
      apply (Zpd.FZPDM2.OrbitDeg3.eqvGen_zero_iff hk).mpr
      change coeffOfBits (F := F2) coeffZero = 0
      exact coeffOfBits_coeffZero
  | cr0 =>
      change SameG3OrbitPaper α (coeffOfBits (F := F2) coeff0) at hk
      exact classification_iff_of_positive (isFZPD3_of_orbit hk (positive_0 (F := F2)))
  | cr1 =>
      change SameG3OrbitPaper α (coeffOfBits (F := F2) coeff1) at hk
      exact classification_iff_of_positive (isFZPD3_of_orbit hk (positive_1 (F := F2)))
  | cr2 =>
      change SameG3OrbitPaper α (coeffOfBits (F := F2) coeff2) at hk
      exact classification_iff_of_positive (isFZPD3_of_orbit hk (positive_2 (F := F2)))
  | cr3 =>
      change SameG3OrbitPaper α (coeffOfBits (F := F2) coeff3) at hk
      exact classification_iff_of_positive (isFZPD3_of_orbit hk (positive_3 (F := F2)))
  | cr4 =>
      change SameG3OrbitPaper α (coeffOfBits (F := F2) coeff4) at hk
      exact classification_iff_of_positive (isFZPD3_of_orbit hk (positive_4 (F := F2)))
  | cr5 =>
      change SameG3OrbitPaper α (coeffOfBits (F := F2) coeff5) at hk
      exact classification_iff_of_positive (isFZPD3_of_orbit hk (positive_5 (F := F2)))
  | cr6 =>
      change SameG3OrbitPaper α (coeffOfBits (F := F2) coeff6) at hk
      exact classification_iff_of_positive (isFZPD3_of_orbit hk (positive_6 (F := F2)))
  | cr7 =>
      change SameG3OrbitPaper α (coeffOfBits (F := F2) coeff7) at hk
      exact classification_iff_of_positive (isFZPD3_of_orbit hk (positive_7 (F := F2)))
  | cr8 =>
      change SameG3OrbitPaper α (coeffOfBits (F := F2) coeff8) at hk
      exact classification_iff_of_positive (isFZPD3_of_orbit hk (positive_8 (F := F2)))
  | cr9 =>
      change SameG3OrbitPaper α (coeffOfBits (F := F2) coeff9) at hk
      exact classification_iff_of_positive (isFZPD3_of_orbit hk (positive_9 (F := F2)))
  | crA =>
      change SameG3OrbitPaper α (coeffOfBits (F := F2)
        Zpd.FZPDM2.ExtensionCert.coeffA) at hk
      apply classification_iff_of_negative (not_isFZPD3_of_orbit hk negative_A)
      left
      rwa [Zpd.FZPDM2.ExtensionCert.coeffOfBits_coeffA] at hk
  | crB =>
      change SameG3OrbitPaper α (coeffOfBits (F := F2)
        Zpd.FZPDM2.ExtensionCert.coeffB) at hk
      apply classification_iff_of_negative (not_isFZPD3_of_orbit hk negative_B)
      right
      rwa [Zpd.FZPDM2.ExtensionCert.coeffOfBits_coeffB] at hk


/-! ## Transport across a ring equivalence -/

/-- Coefficient-wise transport of a ternary form. -/
def mapP3 {K L : Type*} [Field K] [Field L] (e : K ≃+* L) (α : P3c K) : P3c L :=
  fun i => e (α i)

lemma mapP3_coeffOfBits {K L : Type*} [Field K] [Field L] (e : K ≃+* L)
    (c : Fin 6 → Bool) :
    mapP3 e (coeffOfBits (F := K) c) = coeffOfBits (F := L) c := by
  funext i
  cases c i <;> simp [mapP3, coeffOfBits, bitF]

lemma mapP3_zero {K L : Type*} [Field K] [Field L] (e : K ≃+* L) :
    mapP3 e (0 : P3c K) = 0 := by
  funext i
  simp [mapP3]

lemma mapP3_mapP3_symm {K L : Type*} [Field K] [Field L] (e : K ≃+* L)
    (α : P3c L) : mapP3 e (mapP3 e.symm α) = α := by
  funext i
  simp [mapP3]

lemma mapP3_repA {K L : Type*} [Field K] [Field L] (e : K ≃+* L) :
    mapP3 e (repA3 K) = repA3 L := by
  funext i
  fin_cases i <;> simp [mapP3, repA3]

lemma mapP3_repB {K L : Type*} [Field K] [Field L] (e : K ≃+* L) :
    mapP3 e (repB3 K) = repB3 L := by
  funext i
  fin_cases i <;> simp [mapP3, repB3]

lemma sameG3Orbit_map {K L : Type*} [Field K] [Field L] (e : K ≃+* L)
    {α β : P3c K} (h : SameG3OrbitPaper α β) :
    SameG3OrbitPaper (mapP3 e α) (mapP3 e β) := by
  unfold SameG3OrbitPaper at h ⊢
  induction h with
  | rel x y hstep =>
      apply Relation.EqvGen.rel
      rcases hstep with ⟨c, hc, rfl⟩ | ⟨π, rfl⟩ | rfl
      · exact Or.inl ⟨e c, e.map_ne_zero_iff.mpr hc, by
          funext i
          simp [mapP3, smul_eq_mul]⟩
      · exact Or.inr (Or.inl ⟨π, by funext i; rfl⟩)
      · exact Or.inr (Or.inr (by funext i; rfl))
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Positivity base change along an arbitrary field ring homomorphism. -/
lemma isFZPDGen_map_ringHom {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (f : Equiv.Perm (Fin 3) → K) (hf : IsFZPDGen f) :
    IsFZPDGen (fun σ => φ (f σ)) := by
  let heq : Zpd.M2Paper.baseChangeMulti φ 3 (Zpd.FzpdM2.evalMap f) =
      Zpd.FzpdM2.evalMap (fun σ => φ (f σ)) :=
    Zpd.FZPDM2.Monotonicity.baseChangeMulti_eq_of_mapM2 φ
      (Zpd.FzpdM2.evalMap f) (Zpd.FzpdM2.evalMap (fun σ => φ (f σ)))
      (Zpd.FZPDM2.Monotonicity.evalMap_mapM2 φ f)
  change Zpd.IsFZPD (K := L) (A := M2 L) 3
    (Zpd.FzpdM2.evalMap (fun σ => φ (f σ)))
  rw [← heq]
  exact Zpd.M2Paper.isFZPD_baseChange φ 3 (Zpd.FzpdM2.evalMap f) hf

lemma isFZPD3_map_equiv {K L : Type*} [Field K] [Field L] (e : K ≃+* L)
    (α : P3c K) : IsFZPD3 (mapP3 e α) ↔ IsFZPD3 α := by
  constructor
  · intro h
    have hm := isFZPDGen_map_ringHom e.symm.toRingHom
      (coeffP3 (mapP3 e α)) h
    have heq : (fun σ => e.symm.toRingHom (coeffP3 (mapP3 e α) σ)) = coeffP3 α := by
      funext σ
      simp [coeffP3, mapP3]
    rw [heq] at hm
    exact hm
  · intro h
    have hm := isFZPDGen_map_ringHom e.toRingHom (coeffP3 α) h
    have heq : (fun σ => e.toRingHom (coeffP3 α σ)) = coeffP3 (mapP3 e α) := by
      funext σ
      rfl
    rw [heq] at hm
    exact hm

/-- `thm:f2-deg3` with the corrected `G₃` action, for every two-element field. -/
theorem paper_f2_deg3_fixed : Statement_f2_deg3_fixed := by
  intro F _field _char2 hcard α hα
  have hpos : 0 < Nat.card F := by rw [hcard]; norm_num
  haveI : Finite F := (Nat.card_pos_iff.mp hpos).2
  letI : Fintype F := Fintype.ofFinite F
  have hcard' : Fintype.card F = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact hcard
  let e : F2 ≃+* F := ZMod.ringEquiv F hcard'
  let β : P3c F2 := mapP3 e.symm α
  have hβ : β ≠ 0 := by
    intro h
    apply hα
    have hm := congrArg (mapP3 e) h
    change mapP3 e (mapP3 e.symm α) = mapP3 e 0 at hm
    rwa [mapP3_mapP3_symm, mapP3_zero] at hm
  have hclass := f2_deg3_zmod β hβ
  have hposIff : IsFZPD3 α ↔ IsFZPD3 β := by
    simpa only [β, mapP3_mapP3_symm] using (isFZPD3_map_equiv e β)
  have hexIff : Exceptional α ↔ Exceptional β := by
    constructor
    · intro h
      rcases h with hA | hB
      · left
        have hm := sameG3Orbit_map e.symm hA
        simpa only [β, mapP3_repA] using hm
      · right
        have hm := sameG3Orbit_map e.symm hB
        simpa only [β, mapP3_repB] using hm
    · intro h
      rcases h with hA | hB
      · left
        have hm := sameG3Orbit_map e hA
        simpa only [β, mapP3_mapP3_symm, mapP3_repA] using hm
      · right
        have hm := sameG3Orbit_map e hB
        simpa only [β, mapP3_mapP3_symm, mapP3_repB] using hm
  exact (not_congr hposIff).trans (hclass.trans hexIff.symm)

end Zpd.FZPDM2.F2CensusM10
