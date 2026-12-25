import Research.Zpd.Dim7GenNonnilR2
import Research.Zpd.Dim7GenNonnilR3Assembly
import Research.Zpd.Dim7GenR4Iso
import Research.Zpd.Dim7OfBasis

/-!
# Public low-rank classification over arbitrary field-valued tables

The proofs are in the preceding `Dim7GenNonnil*`/`Dim7GenR4*` modules.  This
module restates their conclusions using the canonical `Zpd.Dim7Gen.mR*`
models, packages the low-corner-dimensional disjunction, and transports it to
an arbitrary based nonunital algebra through `Dim7OfBasis`.
-/

open Zpd.Dim7

namespace ZpdGenNonnil

variable {K : Type*} [Field K]

/-- The generic `r = 2` branch, with the canonical generic model name. -/
theorem isIso_mR2_of_finrank_C_two (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hne : e ≠ 0) (hA : InDecompClass A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 2) :
    Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR2 (K := K)) := by
  exact isIso_R2_of_finrank_C_two A e he hne hA hr

/-- The generic `r = 3` classification, with canonical generic model names. -/
theorem r3_classification_gen (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hne : e ≠ 0) (hA : InDecompClass A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 3) :
    Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3a (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3b (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3c (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3d (K := K)) := by
  exact r3_classification A e he hne hA hr

/-- The generic `r = 4` trichotomy, including the genuine `R3a` degeneracy. -/
theorem r4_isIso_trichotomy_gen (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hne : e ≠ 0) (hA : InDecompClass A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 4) :
    Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR4i (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR4p (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3a (K := K)) := by
  exact r4_isIso_trichotomy A e he hne hA hr

/-- If some nonzero idempotent has corner dimension two, three, or four, the
algebra is one of the seven corresponding nonnilpotent models.  No `r = 6`
assertion is hidden in this theorem. -/
theorem nonnilpotent_disjunction_of_exists_dimC_le_four (A : Alg7Gen K)
    (hA : InDecompClass A)
    (hex : ∃ e : AlgCarrier A, e ≠ 0 ∧ e * e = e ∧
      (Module.finrank K (ZpdPeirce.C (K := K) e) = 2 ∨
       Module.finrank K (ZpdPeirce.C (K := K) e) = 3 ∨
       Module.finrank K (ZpdPeirce.C (K := K) e) = 4)) :
    Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR2 (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3a (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3b (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3c (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3d (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR4i (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR4p (K := K)) := by
  obtain ⟨e, hne, he, h234⟩ := hex
  rcases h234 with h2 | h3 | h4
  · exact Or.inl (isIso_mR2_of_finrank_C_two A e he hne hA h2)
  · rcases r3_classification_gen A e he hne hA h3 with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · rcases r4_isIso_trichotomy_gen A e he hne hA h4 with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact Or.inr (Or.inl h)

/-- The low-rank branches also give the two possible main values, using the
already proved generic model computations. -/
theorem mAlgGen_eq_41_or_40_of_exists_dimC_le_four (A : Alg7Gen K)
    (hA : InDecompClass A)
    (hex : ∃ e : AlgCarrier A, e ≠ 0 ∧ e * e = e ∧
      (Module.finrank K (ZpdPeirce.C (K := K) e) = 2 ∨
       Module.finrank K (ZpdPeirce.C (K := K) e) = 3 ∨
       Module.finrank K (ZpdPeirce.C (K := K) e) = 4)) :
    Zpd.Dim7Gen.mAlgGen A = 41 ∨ Zpd.Dim7Gen.mAlgGen A = 40 := by
  rcases nonnilpotent_disjunction_of_exists_dimC_le_four A hA hex with
    h | h | h | h | h | h | h
  · exact Or.inl (Zpd.Dim7Gen.mAlgGen_eq_41_of_iso_R2 h)
  · exact Or.inr (Zpd.Dim7Gen.mAlgGen_eq_40_of_iso_R3a h)
  · exact Or.inl (Zpd.Dim7Gen.mAlgGen_eq_41_of_iso_R3b h)
  · exact Or.inl (Zpd.Dim7Gen.mAlgGen_eq_41_of_iso_R3c h)
  · exact Or.inl (Zpd.Dim7Gen.mAlgGen_eq_41_of_iso_R3d h)
  · exact Or.inr (Zpd.Dim7Gen.mAlgGen_eq_40_of_iso_R4i h)
  · exact Or.inr (Zpd.Dim7Gen.mAlgGen_eq_40_of_iso_R4p h)

section Based

variable {A : Type*} [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Compose the coordinate presentation of an arbitrary based algebra with an
isomorphism of its `Alg7Gen` coordinate table to another generic table. -/
lemma isIsoToCoord_trans {G M : Alg7Gen K}
    (hAG : Zpd.Dim7Gen.IsIsoToCoord A G)
    (hGM : Zpd.Dim7Gen.IsIso G M) :
    Zpd.Dim7Gen.IsIsoToCoord A M := by
  rcases hAG with ⟨e, he⟩
  rcases hGM with ⟨f, hf⟩
  refine ⟨e.trans f, ?_⟩
  intro x y
  change f (e (x * y)) = M.mul (f (e x)) (f (e y))
  rw [he x y, hf (e x) (e y)]

/-- Arbitrary based algebra form of the generic `r = 2` branch. -/
theorem isIsoToCoord_mR2_of_basis
    (b : Module.Basis (Fin 7) K A)
    (e : AlgCarrier (Zpd.Dim7Gen.ofBasis (K := K) b))
    (he : e * e = e) (hne : e ≠ 0)
    (hA : InDecompClass (Zpd.Dim7Gen.ofBasis (K := K) b))
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 2) :
    Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mR2 (K := K)) :=
  isIsoToCoord_trans (Zpd.Dim7Gen.isIsoToCoord_ofBasis b)
    (isIso_mR2_of_finrank_C_two (Zpd.Dim7Gen.ofBasis (K := K) b) e he hne hA hr)

/-- Arbitrary based algebra form of the generic `r = 3` classification. -/
theorem isIsoToCoord_r3_of_basis
    (b : Module.Basis (Fin 7) K A)
    (e : AlgCarrier (Zpd.Dim7Gen.ofBasis (K := K) b))
    (he : e * e = e) (hne : e ≠ 0)
    (hA : InDecompClass (Zpd.Dim7Gen.ofBasis (K := K) b))
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 3) :
    Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mR3a (K := K)) ∨
      Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mR3b (K := K)) ∨
      Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mR3c (K := K)) ∨
      Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mR3d (K := K)) := by
  rcases r3_classification_gen (Zpd.Dim7Gen.ofBasis (K := K) b) e he hne hA hr with
    h | h | h | h
  · exact Or.inl (isIsoToCoord_trans (Zpd.Dim7Gen.isIsoToCoord_ofBasis b) h)
  · exact Or.inr (Or.inl (isIsoToCoord_trans (Zpd.Dim7Gen.isIsoToCoord_ofBasis b) h))
  · exact Or.inr (Or.inr (Or.inl (isIsoToCoord_trans (Zpd.Dim7Gen.isIsoToCoord_ofBasis b) h)))
  · exact Or.inr (Or.inr (Or.inr (isIsoToCoord_trans (Zpd.Dim7Gen.isIsoToCoord_ofBasis b) h)))

/-- Arbitrary based algebra form of the generic `r = 4` trichotomy. -/
theorem isIsoToCoord_r4_of_basis
    (b : Module.Basis (Fin 7) K A)
    (e : AlgCarrier (Zpd.Dim7Gen.ofBasis (K := K) b))
    (he : e * e = e) (hne : e ≠ 0)
    (hA : InDecompClass (Zpd.Dim7Gen.ofBasis (K := K) b))
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 4) :
    Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mR4i (K := K)) ∨
      Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mR4p (K := K)) ∨
      Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mR3a (K := K)) := by
  rcases r4_isIso_trichotomy_gen (Zpd.Dim7Gen.ofBasis (K := K) b) e he hne hA hr with
    h | h | h
  · exact Or.inl (isIsoToCoord_trans (Zpd.Dim7Gen.isIsoToCoord_ofBasis b) h)
  · exact Or.inr (Or.inl (isIsoToCoord_trans (Zpd.Dim7Gen.isIsoToCoord_ofBasis b) h))
  · exact Or.inr (Or.inr (isIsoToCoord_trans (Zpd.Dim7Gen.isIsoToCoord_ofBasis b) h))

/-- The image of an ambient element in the coordinate carrier. -/
noncomputable def coordElem (b : Module.Basis (Fin 7) K A) (x : A) :
    AlgCarrier (Zpd.Dim7Gen.ofBasis (K := K) b) := b.equivFun x

lemma coordElem_mul (b : Module.Basis (Fin 7) K A) (x y : A) :
    (coordElem b x) * (coordElem b y) = coordElem b (x * y) := by
  change (Zpd.Dim7Gen.ofBasis (K := K) b).mul (b.equivFun x) (b.equivFun y) =
    b.equivFun (x * y)
  exact (Zpd.Dim7Gen.equivFun_mul b x y).symm

lemma coordElem_mul_self_of_idem (b : Module.Basis (Fin 7) K A)
    {x : A} (hx : x * x = x) :
    (coordElem b x) * (coordElem b x) = coordElem b x := by
  rw [coordElem_mul, hx]

lemma coordElem_ne_zero (b : Module.Basis (Fin 7) K A)
    {x : A} (hx : x ≠ 0) : coordElem b x ≠ 0 := by
  intro h
  apply hx
  apply b.equivFun.injective
  change b.equivFun x = b.equivFun 0
  change b.equivFun x = 0 at h
  rw [h, map_zero]

/-- Ambient-idempotent form of the based `r = 2` branch. -/
theorem isIsoToCoord_mR2_of_basis_idem
    (b : Module.Basis (Fin 7) K A) (x : A)
    (hx : x * x = x) (hx0 : x ≠ 0)
    (hA : InDecompClass (Zpd.Dim7Gen.ofBasis (K := K) b))
    (hr : Module.finrank K (ZpdPeirce.C (K := K) (coordElem b x)) = 2) :
    Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mR2 (K := K)) :=
  isIsoToCoord_mR2_of_basis b (coordElem b x)
    (coordElem_mul_self_of_idem b hx) (coordElem_ne_zero b hx0) hA hr

/-- Ambient-idempotent form of the based `r = 3` classification. -/
theorem isIsoToCoord_r3_of_basis_idem
    (b : Module.Basis (Fin 7) K A) (x : A)
    (hx : x * x = x) (hx0 : x ≠ 0)
    (hA : InDecompClass (Zpd.Dim7Gen.ofBasis (K := K) b))
    (hr : Module.finrank K (ZpdPeirce.C (K := K) (coordElem b x)) = 3) :
    Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mR3a (K := K)) ∨
      Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mR3b (K := K)) ∨
      Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mR3c (K := K)) ∨
      Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mR3d (K := K)) :=
  isIsoToCoord_r3_of_basis b (coordElem b x)
    (coordElem_mul_self_of_idem b hx) (coordElem_ne_zero b hx0) hA hr

/-- Ambient-idempotent form of the based `r = 4` trichotomy. -/
theorem isIsoToCoord_r4_of_basis_idem
    (b : Module.Basis (Fin 7) K A) (x : A)
    (hx : x * x = x) (hx0 : x ≠ 0)
    (hA : InDecompClass (Zpd.Dim7Gen.ofBasis (K := K) b))
    (hr : Module.finrank K (ZpdPeirce.C (K := K) (coordElem b x)) = 4) :
    Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mR4i (K := K)) ∨
      Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mR4p (K := K)) ∨
      Zpd.Dim7Gen.IsIsoToCoord A (Zpd.Dim7Gen.mR3a (K := K)) :=
  isIsoToCoord_r4_of_basis b (coordElem b x)
    (coordElem_mul_self_of_idem b hx) (coordElem_ne_zero b hx0) hA hr

/-- Main-value consequence for the coordinate table of an arbitrary based
algebra with a low-dimensional idempotent corner. -/
theorem mAlgGen_ofBasis_eq_41_or_40_of_exists_dimC_le_four
    (b : Module.Basis (Fin 7) K A)
    (hA : InDecompClass (Zpd.Dim7Gen.ofBasis (K := K) b))
    (hex : ∃ e : AlgCarrier (Zpd.Dim7Gen.ofBasis (K := K) b), e ≠ 0 ∧ e * e = e ∧
      (Module.finrank K (ZpdPeirce.C (K := K) e) = 2 ∨
       Module.finrank K (ZpdPeirce.C (K := K) e) = 3 ∨
       Module.finrank K (ZpdPeirce.C (K := K) e) = 4)) :
    Zpd.Dim7Gen.mAlgGen (Zpd.Dim7Gen.ofBasis (K := K) b) = 41 ∨
      Zpd.Dim7Gen.mAlgGen (Zpd.Dim7Gen.ofBasis (K := K) b) = 40 :=
  mAlgGen_eq_41_or_40_of_exists_dimC_le_four
    (Zpd.Dim7Gen.ofBasis (K := K) b) hA hex

end Based

end ZpdGenNonnil
