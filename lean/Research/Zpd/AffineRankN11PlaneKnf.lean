import Research.Zpd.AffineRankN11FinKnf

/-!
# Dual coordinates and natural codes for functionals on `K_nf`
-/

open Matrix ZpdAffineRank
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000000

namespace ZpdAffineRank
namespace N11
namespace Finite

/-! ## Functionals on `K_nf` as 31-bit vectors -/

/-- The functional `A ↦ dot v (freeCoord A)`. -/
noncomputable def phiOfVecLinear : Vec31 →ₗ[F2] Module.Dual F2 (KNf F2) where
  toFun v :=
    { toFun := fun A => dotVec v (freeCoord A)
      map_add' := by
        intro A B
        have hfc : freeCoord (A + B) = freeCoord A + freeCoord B := rfl
        change dotVec v (freeCoord (A + B)) = dotVec v (freeCoord A) + dotVec v (freeCoord B)
        rw [hfc, dotVec_add_right]
      map_smul' := by
        intro a A
        have hfc : freeCoord (a • A) = a • freeCoord A := rfl
        change dotVec v (freeCoord (a • A)) = a • dotVec v (freeCoord A)
        rw [hfc, dotVec_smul_right, smul_eq_mul] }
  map_add' := by
    intro u w
    apply LinearMap.ext
    intro A
    change dotVec (u + w) (freeCoord A) = dotVec u (freeCoord A) + dotVec w (freeCoord A)
    rw [dotVec_add_left]
  map_smul' := by
    intro a u
    apply LinearMap.ext
    intro A
    change dotVec (a • u) (freeCoord A) = a • dotVec u (freeCoord A)
    rw [dotVec_smul_left, smul_eq_mul]

noncomputable def codeOfLinear : Module.Dual F2 (KNf F2) →ₗ[F2] Vec31 where
  toFun φ k := φ (freeCoordLinear.symm (Pi.single k (1 : F2)))
  map_add' := by
    intro φ ψ
    funext k
    rfl
  map_smul' := by
    intro a φ
    funext k
    rfl

lemma codeOf_phiOfVec (v : Vec31) :
    codeOfLinear (phiOfVecLinear v) = v := by
  funext k
  change dotVec v (freeCoord (freeCoordLinear.symm (Pi.single k (1 : F2)))) =
    v k
  have hsymm : freeCoord (freeCoordLinear.symm (Pi.single k (1 : F2))) =
      Pi.single k (1 : F2) := by
    rw [show (freeCoordLinear.symm (Pi.single k (1 : F2)) : KNf F2) =
      (⟨matOfFree (Pi.single k (1 : F2)), matOfFree_mem_KNf _⟩ : KNf F2) from rfl]
    exact freeCoord_matOfFree _
  rw [hsymm, dotVec_single_right]

lemma phiOfVec_codeOf (φ : Module.Dual F2 (KNf F2)) :
    phiOfVecLinear (codeOfLinear φ) = φ := by
  have hinj : Function.Injective phiOfVecLinear := by
    intro u v h
    have hc := congrArg codeOfLinear h
    rwa [codeOf_phiOfVec, codeOf_phiOfVec] at hc
  have hfin : Module.finrank F2 Vec31 =
      Module.finrank F2 (Module.Dual F2 (KNf F2)) := by
    rw [Subspace.dual_finrank_eq]
    exact freeCoordLinear.finrank_eq.symm
  have hsurj : Function.Surjective phiOfVecLinear :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  obtain ⟨v, hv⟩ := hsurj φ
  calc
    phiOfVecLinear (codeOfLinear φ) =
        phiOfVecLinear (codeOfLinear (phiOfVecLinear v)) := by
      rw [← hv]
    _ = phiOfVecLinear v := by rw [codeOf_phiOfVec]
    _ = φ := hv

/-- Linear equivalence `Vec31 ≃ Dual F2 (KNf F2)`. -/
noncomputable def phiOfVecEquiv : Vec31 ≃ₗ[F2] Module.Dual F2 (KNf F2) where
  toFun := phiOfVecLinear
  invFun := codeOfLinear
  left_inv := codeOf_phiOfVec
  right_inv := phiOfVec_codeOf
  map_add' := phiOfVecLinear.map_add
  map_smul' := phiOfVecLinear.map_smul

lemma phiOfVecEquiv_apply (v : Vec31) :
    phiOfVecEquiv v = phiOfVecLinear v := rfl

lemma phiOfVecEquiv_symm_apply (φ : Module.Dual F2 (KNf F2)) :
    phiOfVecEquiv.symm φ = codeOfLinear φ := rfl

lemma phiOfVec_apply (v : Vec31) (A : KNf F2) :
    phiOfVecEquiv v A = dotVec v (freeCoord A) := rfl

/-! ## Natural-number codes of functionals -/

lemma vecOfNat_inj {x y : Nat} (hx : x < 2^31) (hy : y < 2^31)
    (h : vecOfNat x = vecOfNat y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 31
  · let i : Fin 31 := ⟨k, hk⟩
    have hi := congrFun h i
    unfold vecOfNat bitZ at hi
    exact zmod2_bool_inj (x.testBit k) (y.testBit k) hi
  · have hk31 : 31 ≤ k := Nat.le_of_not_gt hk
    have hle : 2^31 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk31
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hle)]

lemma vecOfNat_zero_iff {x : Nat} (hx : x < 2^31) :
    vecOfNat x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : vecOfNat 0 = vecOfNat x := by rw [vecOfNat_zero, h]
    have hx0 : (0 : Nat) = x := vecOfNat_inj (by norm_num : (0 : Nat) < 2^31) hx h0
    exact hx0.symm
  · intro h
    rw [h]
    exact vecOfNat_zero

lemma card_vec31 : Fintype.card Vec31 = 2^31 := by
  unfold Vec31
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

lemma vecOfNat_surj (v : Vec31) : ∃ x : Nat, x < 2^31 ∧ vecOfNat x = v := by
  let f : Fin (2^31) → Vec31 := fun x => vecOfNat x.val
  have hf : Function.Injective f := by
    intro x y hxy
    exact Fin.ext (vecOfNat_inj x.isLt y.isLt hxy)
  have hcard : Fintype.card (Fin (2^31)) = Fintype.card Vec31 := by
    rw [Fintype.card_fin, card_vec31]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩
  obtain ⟨x, hx⟩ := hbij.2 v
  exact ⟨x.val, x.isLt, hx⟩

/-- Natural-number code of a functional, chosen as a preimage under `vecOfNat`. -/
noncomputable def codeNat (φ : Module.Dual F2 (KNf F2)) : Nat :=
  Classical.choose (vecOfNat_surj (phiOfVecEquiv.symm φ))

lemma codeNat_lt (φ : Module.Dual F2 (KNf F2)) : codeNat φ < 2^31 :=
  (Classical.choose_spec (vecOfNat_surj (phiOfVecEquiv.symm φ))).1

lemma vecOfNat_codeNat (φ : Module.Dual F2 (KNf F2)) :
    vecOfNat (codeNat φ) = phiOfVecEquiv.symm φ :=
  (Classical.choose_spec (vecOfNat_surj (phiOfVecEquiv.symm φ))).2

lemma phiOfVec_codeNat (φ : Module.Dual F2 (KNf F2)) :
    phiOfVecEquiv (vecOfNat (codeNat φ)) = φ := by
  rw [vecOfNat_codeNat, LinearEquiv.apply_symm_apply]

lemma codeNat_zero : codeNat (0 : Module.Dual F2 (KNf F2)) = 0 := by
  apply vecOfNat_inj (codeNat_lt 0) (by norm_num : (0 : Nat) < 2^31)
  rw [vecOfNat_codeNat]
  rw [map_zero, vecOfNat_zero]

lemma codeNat_add (φ ψ : Module.Dual F2 (KNf F2)) :
    codeNat (φ + ψ) = codeNat φ ^^^ codeNat ψ := by
  have hlt : codeNat φ ^^^ codeNat ψ < 2^31 :=
    Nat.xor_lt_two_pow (codeNat_lt φ) (codeNat_lt ψ)
  apply vecOfNat_inj (codeNat_lt (φ + ψ)) hlt
  rw [vecOfNat_codeNat, map_add, vecOfNat_xor]
  rw [vecOfNat_codeNat, vecOfNat_codeNat]

lemma codeNat_ne_zero {φ : Module.Dual F2 (KNf F2)} (hφ : φ ≠ 0) : codeNat φ ≠ 0 := by
  intro h0
  apply hφ
  have h := phiOfVec_codeNat φ
  rw [h0] at h
  rw [← h]
  change phiOfVecEquiv (vecOfNat 0) = 0
  rw [vecOfNat_zero, map_zero]


end Finite
end N11
end ZpdAffineRank
