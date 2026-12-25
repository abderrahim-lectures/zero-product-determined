import Research.Zpd.Dim7GenNonnilR6Dims
import Research.Zpd.Dim7GenNonnilTools

/-!
# The corrected `r = 6` corner: `C³ = 0` implies `R6`

We work with an `Alg7` algebra `A` in the decomposition class and a nonzero
idempotent `e` whose Peirce corner `C = C(e)` has dimension six.  The corner
dimensons force `A = K e ⊕ C`, `dim C² = 4`, and `dim L_C = dim R_C = 4`.
Under the nilpotency hypothesis `C³ = 0` (all triple products in `C` vanish)
the quotient multiplication shows that the four products of a basis of a
complement of `C²` in `C` form a basis of `C²`, giving the `R6` table.
-/

open LinearMap
open Zpd.Dim7
open ZpdGenNonnil

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace ZpdGenNonnilR6

variable {K : Type*} [Field K]

/-- `C³ = 0` for the corner `C(e)`: every triple product of elements of `C(e)`
vanishes. -/
def C3Zero (A : Alg7Gen K) (e : AlgCarrier A) : Prop :=
  ∀ a ∈ ZpdPeirce.C (K := K) e, ∀ b ∈ ZpdPeirce.C (K := K) e,
    ∀ c ∈ ZpdPeirce.C (K := K) e, (a * b) * c = 0

section BasicAlgebra

variable (A : Alg7Gen K) (e : AlgCarrier A)

lemma pX_eq_zero_of_finrank_zero (hX : Module.finrank K (ZpdPeirce.X (K := K) e) = 0) :
    ZpdPeirce.pX (K := K) e = 0 := by
  have hbot : ZpdPeirce.X (K := K) e = ⊥ := (Submodule.finrank_eq_zero).mp hX
  exact LinearMap.range_eq_bot.mp (by simpa [ZpdPeirce.X] using hbot)

lemma pY_eq_zero_of_finrank_zero (hY : Module.finrank K (ZpdPeirce.Y (K := K) e) = 0) :
    ZpdPeirce.pY (K := K) e = 0 := by
  have hbot : ZpdPeirce.Y (K := K) e = ⊥ := (Submodule.finrank_eq_zero).mp hY
  exact LinearMap.range_eq_bot.mp (by simpa [ZpdPeirce.Y] using hbot)

lemma eq_pS_add_pC_of_dimC_six
    (hX : Module.finrank K (ZpdPeirce.X (K := K) e) = 0)
    (hY : Module.finrank K (ZpdPeirce.Y (K := K) e) = 0) (a : AlgCarrier A) :
    a = ZpdPeirce.pS (K := K) e a + ZpdPeirce.pC (K := K) e a := by
  have hpx := pX_eq_zero_of_finrank_zero A e hX
  have hpy := pY_eq_zero_of_finrank_zero A e hY
  have h := ZpdPeirce.pS_add_pX_pY_pC (K := K) e a
  rw [hpx, hpy] at h
  simpa only [LinearMap.zero_apply, zero_add, add_zero] using h.symm

lemma S_eq_span_e (he : e * e = e) (hne : e ≠ 0)
    (hS : Module.finrank K (ZpdPeirce.S (K := K) e) = 1) :
    ZpdPeirce.S (K := K) e = Submodule.span K ({e} : Set (AlgCarrier A)) := by
  have heS : e ∈ ZpdPeirce.S (K := K) e :=
    (ZpdPeirce.mem_S_iff (K := K) he e).mpr ⟨he, he⟩
  exact eq_span_singleton_of_mem_of_finrank_eq_one (K := K) hS heS hne

lemma finrank_span_e (hne : e ≠ 0) :
    Module.finrank K (Submodule.span K ({e} : Set (AlgCarrier A))) = 1 := by
  simpa using finrank_span_singleton (K := K) (v := e) hne

/-- The square of the corner is contained in its left annihilator when all
triple products vanish. -/
lemma C2_le_LC_of_C3 (he : e * e = e) (hC3 : C3Zero A e) :
    ZpdPeirce.C2 (K := K) e ≤ ZpdPeirce.LC (K := K) e := by
  rw [ZpdPeirce.C2, ZpdPeirce.mulSpan]
  apply Submodule.span_le.mpr
  rintro z ⟨a, ha, b, hb, rfl⟩
  rw [ZpdPeirce.LC]
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · exact ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C (K := K) he ha hb
  · intro u hu
    exact hC3 a ha b hb u hu

/-- The square of the corner is contained in its right annihilator when all
triple products vanish. -/
lemma C2_le_RC_of_C3 (he : e * e = e) (hC3 : C3Zero A e) :
    ZpdPeirce.C2 (K := K) e ≤ ZpdPeirce.RC (K := K) e := by
  rw [ZpdPeirce.C2, ZpdPeirce.mulSpan]
  apply Submodule.span_le.mpr
  rintro z ⟨a, ha, b, hb, rfl⟩
  rw [ZpdPeirce.RC]
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · exact ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C (K := K) he ha hb
  · intro u hu
    rw [← mul_assoc]
    exact hC3 u hu a ha b hb

lemma C2_eq_LC_of_C3 (he : e * e = e) (hC3 : C3Zero A e)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hLC : Module.finrank K (ZpdPeirce.LC (K := K) e) = 4) :
    ZpdPeirce.C2 (K := K) e = ZpdPeirce.LC (K := K) e :=
  Submodule.eq_of_le_of_finrank_eq (C2_le_LC_of_C3 A e he hC3)
    (by rw [hC2, hLC])

lemma C2_eq_RC_of_C3 (he : e * e = e) (hC3 : C3Zero A e)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4)
    (hRC : Module.finrank K (ZpdPeirce.RC (K := K) e) = 4) :
    ZpdPeirce.C2 (K := K) e = ZpdPeirce.RC (K := K) e :=
  Submodule.eq_of_le_of_finrank_eq (C2_le_RC_of_C3 A e he hC3)
    (by rw [hC2, hRC])

lemma C2_mul_C_eq_zero_of_C3 (he : e * e = e) (hC3 : C3Zero A e)
    {z c : AlgCarrier A} (hz : z ∈ ZpdPeirce.C2 (K := K) e)
    (hc : c ∈ ZpdPeirce.C (K := K) e) : z * c = 0 := by
  have hzLC : z ∈ ZpdPeirce.LC (K := K) e := C2_le_LC_of_C3 A e he hC3 hz
  rw [ZpdPeirce.LC] at hzLC
  exact (Submodule.mem_inf.mp hzLC).2 c hc

lemma C_mul_C2_eq_zero_of_C3 (he : e * e = e) (hC3 : C3Zero A e)
    {c z : AlgCarrier A} (hc : c ∈ ZpdPeirce.C (K := K) e)
    (hz : z ∈ ZpdPeirce.C2 (K := K) e) : c * z = 0 := by
  have hzRC : z ∈ ZpdPeirce.RC (K := K) e := C2_le_RC_of_C3 A e he hC3 hz
  rw [ZpdPeirce.RC] at hzRC
  exact (Submodule.mem_inf.mp hzRC).2 c hc

end BasicAlgebra

section Complement

variable (A : Alg7Gen K) (e : AlgCarrier A)

/-- `C²` regarded as a submodule of the corner `C`. -/
noncomputable def C2subC : Submodule K (ZpdPeirce.C (K := K) e) :=
  Submodule.comap (ZpdPeirce.C (K := K) e).subtype (ZpdPeirce.C2 (K := K) e)

lemma mem_C2subC {c : ZpdPeirce.C (K := K) e} :
    c ∈ C2subC A e ↔ (c : AlgCarrier A) ∈ ZpdPeirce.C2 (K := K) e := Iff.rfl

lemma finrank_C2subC (he : e * e = e) :
    Module.finrank K (C2subC A e) =
      Module.finrank K (ZpdPeirce.C2 (K := K) e) := by
  apply LinearEquiv.finrank_eq
  refine
    { toFun := fun x : C2subC A e =>
        ⟨(x.1 : AlgCarrier A), x.2⟩
      invFun := fun y : ZpdPeirce.C2 (K := K) e =>
        ⟨⟨(y.1 : AlgCarrier A), ZpdPeirce.C2_le_C (K := K) e he y.2⟩, y.2⟩
      map_add' := by intro x y; ext; rfl
      map_smul' := by intro c x; ext; rfl
      left_inv := by intro x; ext; rfl
      right_inv := by intro y; ext; rfl }

/-- A basis `x, y` of a complement of `C²` in `C`. -/
lemma exists_complement_basis (he : e * e = e)
    (hC6 : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hC2 : Module.finrank K (ZpdPeirce.C2 (K := K) e) = 4) :
    ∃ x y : AlgCarrier A,
      x ∈ ZpdPeirce.C (K := K) e ∧ y ∈ ZpdPeirce.C (K := K) e ∧
      ∀ c ∈ ZpdPeirce.C (K := K) e,
        ∃ a b : K, ∃ z : AlgCarrier A,
          z ∈ ZpdPeirce.C2 (K := K) e ∧ c = a • x + b • y + z := by
  classical
  let C := ZpdPeirce.C (K := K) e
  let C2sub := C2subC A e
  have hC2sub_fin : Module.finrank K C2sub = 4 := by
    rw [finrank_C2subC A e he]; exact hC2
  obtain ⟨D, hcompl⟩ := Submodule.exists_isCompl C2sub
  have hDfin : Module.finrank K D = 2 := by
    have h := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hC2sub_fin, hC6] at h
    exact Nat.add_left_cancel (h.trans (by norm_num : 4 + 2 = 6))
  let bD : Module.Basis (Fin 2) K D := Module.finBasisOfFinrankEq K D hDfin
  let x : AlgCarrier A := (((bD 0 : D) : C) : AlgCarrier A)
  let y : AlgCarrier A := (((bD 1 : D) : C) : AlgCarrier A)
  have hxC : x ∈ C := ((bD 0 : D) : C).2
  have hyC : y ∈ C := ((bD 1 : D) : C).2
  refine ⟨x, y, hxC, hyC, ?_⟩
  intro c hc
  let cC : C := ⟨c, hc⟩
  let zC : C2sub := C2sub.projectionOnto D hcompl cC
  let dC : D := D.projectionOnto C2sub hcompl.symm cC
  let a : K := bD.repr dC 0
  let b : K := bD.repr dC 1
  have hsumD : a • (bD 0) + b • (bD 1) = dC := by
    have h := bD.sum_repr dC
    rw [Fin.sum_univ_two] at h
    simpa [a, b] using h
  have hdx : C.subtype (D.subtype dC) = a • x + b • y := by
    calc C.subtype (D.subtype dC)
        = C.subtype (D.subtype (a • (bD 0) + b • (bD 1))) := by rw [hsumD]
      _ = a • (C.subtype (D.subtype (bD 0))) +
            b • (C.subtype (D.subtype (bD 1))) := by
          simp only [map_add, map_smul, Submodule.coe_subtype]
      _ = a • x + b • y := rfl
  have hcd : C.subtype (C2sub.subtype zC) + C.subtype (D.subtype dC) =
      C.subtype cC := by
    have hz : C2sub.subtype zC = C2sub.projection D hcompl cC :=
      Submodule.coe_projectionOnto_apply hcompl cC
    have hd : D.subtype dC = D.projection C2sub hcompl.symm cC :=
      Submodule.coe_projectionOnto_apply hcompl.symm cC
    have h := Submodule.projection_add_projection_eq_self hcompl cC
    change C.subtype (C2sub.subtype zC + D.subtype dC) = C.subtype cC
    rw [hz, hd]
    exact congrArg C.subtype h
  have hzC2 : C.subtype (C2sub.subtype zC) ∈ ZpdPeirce.C2 (K := K) e := zC.2
  refine ⟨a, b, C.subtype (C2sub.subtype zC), hzC2, ?_⟩
  calc c = C.subtype (C2sub.subtype zC) + C.subtype (D.subtype dC) := by
        simpa [cC] using hcd.symm
    _ = C.subtype (C2sub.subtype zC) + (a • x + b • y) := by rw [hdx]
    _ = a • x + b • y + C.subtype (C2sub.subtype zC) := by abel

end Complement

end ZpdGenNonnilR6
