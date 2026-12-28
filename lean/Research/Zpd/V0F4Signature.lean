import Research.Zpd.V0F4FastData

/-!
# Sorted numeric signatures for concrete `V₀/F₄` orbits

An eight-coordinate vector is coded by its eight base-four digits.  The orbit
signature is the sorted list of all 144 image codes.  Sorting makes the
signature independent of enumeration order; base-four decoding makes it
injective.  Consequently signature `Nodup` is a sound concrete replacement
for finite-set `Nodup` when checking distinct corrected orbits.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FZPDM2.V0F4

/-- Numeric code of a field element. -/
def gf4Digit : GF4c → Nat
  | .zero => 0
  | .one => 1
  | .omega => 2
  | .omegaOne => 3

/-- The field-element code is injective. -/
lemma gf4Digit_injective : Function.Injective gf4Digit := by
  exact of_decide_eq_true rfl

/-- Eight base-four digits of an eight-coordinate vector. -/
def vecDigits (v : Fin 8 → GF4c) : List Nat := List.ofFn (fun i => gf4Digit (v i))

/-- Every vector digit is below four. -/
lemma vecDigits_lt_four (v : Fin 8 → GF4c) :
    ∀ d ∈ vecDigits v, d < 4 := by
  intro d hd
  obtain ⟨i, _hi, rfl⟩ := List.mem_ofFn.mp hd
  cases v i <;> exact of_decide_eq_true rfl

/-- The digit list has exactly eight entries. -/
lemma vecDigits_length (v : Fin 8 → GF4c) : (vecDigits v).length = 8 := by
  rw [vecDigits, List.length_ofFn]

/-- Base-four code of an eight-coordinate vector. -/
def vecCode (v : Fin 8 → GF4c) : Nat := Nat.ofDigits 4 (vecDigits v)

/-- Base-four coding is injective on eight-coordinate vectors. -/
theorem vecCode_injective : Function.Injective vecCode := by
  intro v w h
  have hlen : (vecDigits v).length = (vecDigits w).length := by
    rw [vecDigits_length, vecDigits_length]
  have hd : vecDigits v = vecDigits w := by
    apply Nat.ofDigits_inj_of_len_eq (by exact of_decide_eq_true rfl)
      hlen (vecDigits_lt_four v) (vecDigits_lt_four w)
    exact h
  have hv : (fun i => gf4Digit (v i)) = (fun i => gf4Digit (w i)) := by
    exact List.ofFn_injective hd
  funext i
  exact gf4Digit_injective (congrFun hv i)

/-- Sorted numeric signature of an orbit key. -/
def dataOrbitSignature (z : Fin 8 → GF4c) : List Nat :=
  ((dataOrbitKey z).image vecCode).sort (fun a b : Nat => a ≤ b)

/-- Equal numeric signatures imply equal coded image sets. -/
lemma codedImages_eq_of_signature_eq {z w : Fin 8 → GF4c}
    (h : dataOrbitSignature z = dataOrbitSignature w) :
    (dataOrbitKey z).image vecCode = (dataOrbitKey w).image vecCode := by
  apply Finset.val_injective
  rw [← Finset.sort_eq (r := fun a b : Nat => a ≤ b),
    ← Finset.sort_eq (r := fun a b : Nat => a ≤ b)]
  exact congrArg (fun l : List Nat => (l : Multiset Nat)) h

/-- The sorted numeric signature determines the finite orbit key. -/
theorem dataOrbitKey_eq_of_signature_eq {z w : Fin 8 → GF4c}
    (h : dataOrbitSignature z = dataOrbitSignature w) :
    dataOrbitKey z = dataOrbitKey w := by
  have himg := codedImages_eq_of_signature_eq h
  apply Finset.ext
  intro v
  constructor
  · intro hv
    have hc : vecCode v ∈ (dataOrbitKey w).image vecCode := by
      rw [← himg]
      exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
    obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hc
    have hEq : u = v := vecCode_injective huv
    rw [← hEq]
    exact hu
  · intro hv
    have hc : vecCode v ∈ (dataOrbitKey z).image vecCode := by
      rw [himg]
      exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
    obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hc
    have hEq : u = v := vecCode_injective huv
    rw [← hEq]
    exact hu

/-- Equality of sorted numeric signatures is exactly equality of orbit keys. -/
theorem dataOrbitSignature_eq_iff_key_eq (z w : Fin 8 → GF4c) :
    dataOrbitSignature z = dataOrbitSignature w ↔ dataOrbitKey z = dataOrbitKey w := by
  constructor
  · exact dataOrbitKey_eq_of_signature_eq
  · intro h
    unfold dataOrbitSignature
    rw [h]

/-- Once the literal matrices are checked, the linear-enumeration key is the
canonical coordinate key. -/
lemma dataOrbitKey_eq_coordOrbitKey_of_check
    (hcheck : ∀ i : Fin 144,
      v0f4ActionData i = coordActionMatrix (hOf144 i)) (z : Fin 8 → GF4c) :
    dataOrbitKey z = coordOrbitKey z := by
  apply Finset.ext
  intro v
  simp only [dataOrbitKey, coordOrbitKey, List.mem_toFinset, List.mem_map,
    List.mem_finRange, Finset.mem_image, Finset.mem_univ, true_and, hcheck]

/-- Corrected quotient equality from the concrete numeric signature, again
parametrized by the matrix-correctness theorem proved in block modules. -/
theorem paperQuotient_eq_iff_dataOrbitSignature_eq_of_check
    (hcheck : ∀ i : Fin 144,
      v0f4ActionData i = coordActionMatrix (hOf144 i)) (x y : XV0) :
    Quotient.mk (g4OrbitSetoidV0Paper GF4c) (v0OfX x) =
      Quotient.mk (g4OrbitSetoidV0Paper GF4c) (v0OfX y) ↔
    dataOrbitSignature (v0CoordEquiv x.1) = dataOrbitSignature (v0CoordEquiv y.1) := by
  calc
    Quotient.mk (g4OrbitSetoidV0Paper GF4c) (v0OfX x) =
        Quotient.mk (g4OrbitSetoidV0Paper GF4c) (v0OfX y) ↔
      coordOrbitKey (v0CoordEquiv x.1) = coordOrbitKey (v0CoordEquiv y.1) :=
        paperQuotient_eq_iff_coordOrbitKey_eq x y
    _ ↔ dataOrbitKey (v0CoordEquiv x.1) = dataOrbitKey (v0CoordEquiv y.1) := by
      rw [dataOrbitKey_eq_coordOrbitKey_of_check hcheck,
        dataOrbitKey_eq_coordOrbitKey_of_check hcheck]
    _ ↔ dataOrbitSignature (v0CoordEquiv x.1) =
        dataOrbitSignature (v0CoordEquiv y.1) :=
      (dataOrbitSignature_eq_iff_key_eq _ _).symm

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.gf4Digit
#print axioms Zpd.FZPDM2.V0F4.gf4Digit_injective
#print axioms Zpd.FZPDM2.V0F4.vecDigits
#print axioms Zpd.FZPDM2.V0F4.vecDigits_lt_four
#print axioms Zpd.FZPDM2.V0F4.vecDigits_length
#print axioms Zpd.FZPDM2.V0F4.vecCode
#print axioms Zpd.FZPDM2.V0F4.vecCode_injective
#print axioms Zpd.FZPDM2.V0F4.dataOrbitSignature
#print axioms Zpd.FZPDM2.V0F4.codedImages_eq_of_signature_eq
#print axioms Zpd.FZPDM2.V0F4.dataOrbitKey_eq_of_signature_eq
#print axioms Zpd.FZPDM2.V0F4.dataOrbitSignature_eq_iff_key_eq
#print axioms Zpd.FZPDM2.V0F4.dataOrbitKey_eq_coordOrbitKey_of_check
#print axioms Zpd.FZPDM2.V0F4.paperQuotient_eq_iff_dataOrbitSignature_eq_of_check
