import Research.Zpd.Dim8BlocksMain

/-!
# Split square-zero extensions and bimodule equivalences

This module extracts the construction used in `Dim8BlocksMain.t0_d8_of_section`.
A split projection gives every element a semisimple part and a radical part.
If the radical has square zero, multiplication of the radical parts is just the
two mixed actions.  Consequently, a linear equivalence of radicals which
intertwines those actions gives an algebra equivalence with any other split
model.  No finite-dimensionality assumption is needed: surjectivity is proved
by an explicit preimage.
-/

open LinearMap

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u v w x

namespace Zpd
namespace Dim8SplitExtension

noncomputable section

open Dim8BlocksFwd

variable {F : Type u} [Field F]
variable {S : Type v} [Ring S] [Algebra F S]
variable {A : Type w} [Ring A] [Algebra F A]
variable {B : Type x} [Ring B] [Algebra F B]

/-! ## Ideal-valued left and right multiplication -/

/-- Multiply an element of a two-sided ideal on the left, retaining the ideal
proof in the subtype. -/
def idealLeftMul {A : Type w} [Ring A] [Algebra F A]
    (I : Ideal A) [I.IsTwoSided] (a : A)
    (z : idealSubmoduleF (F := F) I) : idealSubmoduleF (F := F) I :=
  ⟨a * (z : A), I.mul_mem_left a z.2⟩

/-- Multiply an element of a two-sided ideal on the right, retaining the ideal
proof in the subtype. -/
def idealRightMul {A : Type w} [Ring A] [Algebra F A]
    (I : Ideal A) [I.IsTwoSided] (a : A)
    (z : idealSubmoduleF (F := F) I) : idealSubmoduleF (F := F) I :=
  ⟨(z : A) * a, I.mul_mem_right a z.2⟩

/-- The underlying value of ideal-valued left multiplication. -/
lemma idealLeftMul_val {A : Type w} [Ring A] [Algebra F A]
    (I : Ideal A) [I.IsTwoSided] (a : A) (z : idealSubmoduleF (F := F) I) :
    (idealLeftMul (F := F) I a z : A) = a * (z : A) := rfl

/-- The underlying value of ideal-valued right multiplication. -/
lemma idealRightMul_val {A : Type w} [Ring A] [Algebra F A]
    (I : Ideal A) [I.IsTwoSided] (a : A) (z : idealSubmoduleF (F := F) I) :
    (idealRightMul (F := F) I a z : A) = (z : A) * a := rfl

/-- If a two-sided ideal has square zero, every product of two of its elements
vanishes. -/
lemma mul_eq_zero_of_ideal_mul_eq_bot {A : Type w} [Ring A]
    {I : Ideal A} [I.IsTwoSided] (hI : I * I = ⊥) {x y : A}
    (hx : x ∈ I) (hy : y ∈ I) : x * y = 0 := by
  have hmem : x * y ∈ I * I := Ideal.mul_mem_mul hx hy
  rw [hI] at hmem
  exact Ideal.mem_bot.mp hmem

/-! ## The radical complement determined by a section -/

section SourceSection

variable (π : A →ₐ[F] S) (σ : S →ₐ[F] A)
variable (hπσ : ∀ s, π (σ s) = s)
variable {I : Ideal A} [I.IsTwoSided]
variable (hI : RingHom.ker (π : A →+* S) = I)

/-- The radical component `a - σ(π a)` of an element, with its membership proof
transported from the kernel of `π` to the chosen ideal `I`. -/
def sectionRadicalPart (a : A) : idealSubmoduleF (F := F) I :=
  ⟨a - σ (π a), by
    change a - σ (π a) ∈ I
    have hπ0 : π (a - σ (π a)) = 0 := by
      rw [map_sub, hπσ, sub_self]
    have hmem : a - σ (π a) ∈ RingHom.ker (π : A →+* S) := by
      rw [RingHom.mem_ker]
      exact hπ0
    rwa [hI] at hmem⟩

/-- The value of the radical component is definitionally `a - σ(π a)`. -/
lemma sectionRadicalPart_val (a : A) :
    (sectionRadicalPart π σ hπσ hI a : A) = a - σ (π a) := rfl

/-- The radical component lies in the kernel of the split projection. -/
lemma map_sectionRadicalPart (a : A) :
    π (sectionRadicalPart π σ hπσ hI a : A) = 0 := by
  rw [sectionRadicalPart_val, map_sub, hπσ, sub_self]

/-- The radical component is additive. -/
lemma sectionRadicalPart_add (a b : A) :
    sectionRadicalPart π σ hπσ hI (a + b) =
      sectionRadicalPart π σ hπσ hI a + sectionRadicalPart π σ hπσ hI b := by
  apply Subtype.ext
  change a + b - σ (π (a + b)) =
    (a - σ (π a)) + (b - σ (π b))
  rw [map_add, map_add]
  abel

/-- The radical component is linear over the base field. -/
lemma sectionRadicalPart_smul (c : F) (a : A) :
    sectionRadicalPart π σ hπσ hI (c • a) =
      c • sectionRadicalPart π σ hπσ hI a := by
  apply Subtype.ext
  change c • a - σ (π (c • a)) = c • (a - σ (π a))
  rw [map_smul, map_smul, smul_sub]

/-- The radical component of the identity is zero. -/
lemma sectionRadicalPart_one :
    sectionRadicalPart π σ hπσ hI 1 = 0 := by
  apply Subtype.ext
  change (1 : A) - σ (π 1) = 0
  rw [map_one, map_one, sub_self]

/-- The radical component of a section element is zero. -/
lemma sectionRadicalPart_section (s : S) :
    sectionRadicalPart π σ hπσ hI (σ s) = 0 := by
  apply Subtype.ext
  change σ s - σ (π (σ s)) = 0
  rw [hπσ, sub_self]

/-- Every element is its section part plus its radical part. -/
lemma eq_section_add_sectionRadicalPart (a : A) :
    a = σ (π a) + (sectionRadicalPart π σ hπσ hI a : A) := by
  change a = σ (π a) + (a - σ (π a))
  abel

/-- On the radical itself, the radical-component construction is the identity. -/
lemma sectionRadicalPart_eq_self_of_mem {a : A} (ha : a ∈ I) :
    sectionRadicalPart π σ hπσ hI a = ⟨a, ha⟩ := by
  apply Subtype.ext
  have hmem : a ∈ RingHom.ker (π : A →+* S) := by
    rwa [hI]
  have hπa : π a = 0 := RingHom.mem_ker.mp hmem
  change a - σ (π a) = a
  rw [hπa, map_zero, sub_zero]

/-- Multiplication of radical components when `I² = 0`.  The semisimple/radical
and radical/semisimple terms are the only survivors. -/
lemma sectionRadicalPart_mul (hI2 : I * I = ⊥) (a b : A) :
    sectionRadicalPart π σ hπσ hI (a * b) =
      idealLeftMul (F := F) I (σ (π a)) (sectionRadicalPart π σ hπσ hI b) +
        idealRightMul (F := F) I (σ (π b)) (sectionRadicalPart π σ hπσ hI a) := by
  apply Subtype.ext
  change a * b - σ (π (a * b)) =
    σ (π a) * (b - σ (π b)) + (a - σ (π a)) * σ (π b)
  have hπab : π (a * b) = π a * π b := map_mul π a b
  rw [hπab, map_mul]
  have ha : a = σ (π a) + (a - σ (π a)) := by abel
  have hb : b = σ (π b) + (b - σ (π b)) := by abel
  have hja : a - σ (π a) ∈ I := (sectionRadicalPart π σ hπσ hI a).2
  have hjb : b - σ (π b) ∈ I := (sectionRadicalPart π σ hπσ hI b).2
  have hzero : (a - σ (π a)) * (b - σ (π b)) = 0 :=
    mul_eq_zero_of_ideal_mul_eq_bot hI2 hja hjb
  have hab : a * b = (σ (π a) + (a - σ (π a))) *
      (σ (π b) + (b - σ (π b))) := congrArg₂ (fun x y => x * y) ha hb
  calc
    a * b - σ (π a) * σ (π b) =
        (σ (π a) + (a - σ (π a))) * (σ (π b) + (b - σ (π b))) -
          σ (π a) * σ (π b) := by rw [hab]
    _ = σ (π a) * (b - σ (π b)) + (a - σ (π a)) * σ (π b) +
          (a - σ (π a)) * (b - σ (π b)) := by noncomm_ring
    _ = σ (π a) * (b - σ (π b)) + (a - σ (π a)) * σ (π b) := by
      rw [hzero, add_zero]

end SourceSection

/-! ## The algebra map induced by a radical bimodule equivalence -/

section InducedMap

variable (π : A →ₐ[F] S) (σ : S →ₐ[F] A)
variable (hπσ : ∀ s, π (σ s) = s)
variable {I : Ideal A} [I.IsTwoSided]
variable (hI : RingHom.ker (π : A →+* S) = I)
variable {K : Ideal B} [K.IsTwoSided]
variable (τ : S →ₐ[F] B)
variable (φ : idealSubmoduleF (F := F) I ≃ₗ[F] idealSubmoduleF (F := F) K)

/-- Map a split extension to a target by keeping the quotient coordinate and
transporting the radical coordinate through `φ`. -/
def splitExtensionMap (a : A) : B :=
  τ (π a) + (φ (sectionRadicalPart π σ hπσ hI a) : B)

/-- Additivity of the induced split-extension map. -/
lemma splitExtensionMap_add (a b : A) :
    splitExtensionMap π σ hπσ hI τ φ (a + b) =
      splitExtensionMap π σ hπσ hI τ φ a +
        splitExtensionMap π σ hπσ hI τ φ b := by
  simp only [splitExtensionMap, map_add, sectionRadicalPart_add]
  abel
  rfl

/-- Scalar compatibility of the induced split-extension map. -/
lemma splitExtensionMap_smul (c : F) (a : A) :
    splitExtensionMap π σ hπσ hI τ φ (c • a) =
      c • splitExtensionMap π σ hπσ hI τ φ a := by
  simp only [splitExtensionMap, map_smul, sectionRadicalPart_smul, smul_add]
  rfl

/-- The linear map underlying the induced split-extension construction. -/
def splitExtensionLinearMap : A →ₗ[F] B where
  toFun := splitExtensionMap π σ hπσ hI τ φ
  map_add' := splitExtensionMap_add π σ hπσ hI τ φ
  map_smul' := splitExtensionMap_smul π σ hπσ hI τ φ

end InducedMap

/-! ## Equivalence with an arbitrary split target -/

/-- Construct an algebra equivalence from split projections on the source and
target, square-zero radicals, and a linear radical equivalence intertwining the
two section actions.  The target need not be a `TrivSqZeroExt`; this is the
general form of the construction used for `D₈` in `t0_d8_of_section`. -/
noncomputable def splitExtensionAlgEquiv
    (π : A →ₐ[F] S) (σ : S →ₐ[F] A) (hπσ : ∀ s, π (σ s) = s)
    {I : Ideal A} [I.IsTwoSided] (hI : RingHom.ker (π : A →+* S) = I)
    (q : B →ₐ[F] S) (τ : S →ₐ[F] B) (hqτ : ∀ s, q (τ s) = s)
    {K : Ideal B} [K.IsTwoSided] (hK : RingHom.ker (q : B →+* S) = K)
    (φ : idealSubmoduleF (F := F) I ≃ₗ[F] idealSubmoduleF (F := F) K)
    (hI2 : I * I = ⊥) (hK2 : K * K = ⊥)
    (hφ_left : ∀ (s : S) (z : idealSubmoduleF (F := F) I),
      φ (idealLeftMul (F := F) I (σ s) z) =
        idealLeftMul (F := F) K (τ s) (φ z))
    (hφ_right : ∀ (s : S) (z : idealSubmoduleF (F := F) I),
      φ (idealRightMul (F := F) I (σ s) z) =
        idealRightMul (F := F) K (τ s) (φ z)) :
    A ≃ₐ[F] B := by
  let toLin : A →ₗ[F] B := splitExtensionLinearMap π σ hπσ hI τ φ
  have htoFun_one : toLin 1 = 1 := by
    change τ (π 1) + (φ (sectionRadicalPart π σ hπσ hI 1) : B) = 1
    rw [map_one, map_one, sectionRadicalPart_one, map_zero]
    change (1 : B) + 0 = 1
    exact add_zero 1
  have htoFun_mul : ∀ a b : A, toLin (a * b) = toLin a * toLin b := by
    intro a b
    let ja : idealSubmoduleF (F := F) I := sectionRadicalPart π σ hπσ hI a
    let jb : idealSubmoduleF (F := F) I := sectionRadicalPart π σ hπσ hI b
    have hcoord : φ (sectionRadicalPart π σ hπσ hI (a * b)) =
        idealLeftMul (F := F) K (τ (π a)) (φ jb) +
          idealRightMul (F := F) K (τ (π b)) (φ ja) := by
      rw [sectionRadicalPart_mul π σ hπσ hI hI2]
      change φ (idealLeftMul (F := F) I (σ (π a)) jb +
        idealRightMul (F := F) I (σ (π b)) ja) = _
      rw [map_add, hφ_left, hφ_right]
    have hcoord_val : (φ (sectionRadicalPart π σ hπσ hI (a * b)) : B) =
        τ (π a) * (φ jb : B) + (φ ja : B) * τ (π b) :=
      congrArg (fun z : idealSubmoduleF (F := F) K => (z : B)) hcoord
    have hzz : (φ ja : B) * (φ jb : B) = 0 :=
      mul_eq_zero_of_ideal_mul_eq_bot hK2 (φ ja).2 (φ jb).2
    have hexpand : (τ (π a) + (φ ja : B)) * (τ (π b) + (φ jb : B)) =
        τ (π a) * τ (π b) +
          (τ (π a) * (φ jb : B) + (φ ja : B) * τ (π b)) := by
      calc
        (τ (π a) + (φ ja : B)) * (τ (π b) + (φ jb : B)) =
            τ (π a) * τ (π b) +
              (τ (π a) * (φ jb : B) + (φ ja : B) * τ (π b)) +
                (φ ja : B) * (φ jb : B) := by noncomm_ring
        _ = τ (π a) * τ (π b) +
              (τ (π a) * (φ jb : B) + (φ ja : B) * τ (π b)) := by
          rw [hzz, add_zero]
    change τ (π (a * b)) + (φ (sectionRadicalPart π σ hπσ hI (a * b)) : B) =
      (τ (π a) + (φ ja : B)) * (τ (π b) + (φ jb : B))
    calc
      τ (π (a * b)) + (φ (sectionRadicalPart π σ hπσ hI (a * b)) : B) =
          τ (π a) * τ (π b) +
            (τ (π a) * (φ jb : B) + (φ ja : B) * τ (π b)) := by
        rw [map_mul, map_mul, hcoord_val]
      _ = (τ (π a) + (φ ja : B)) * (τ (π b) + (φ jb : B)) := hexpand.symm
  let toAlg : A →ₐ[F] B := AlgHom.ofLinearMap toLin htoFun_one htoFun_mul
  have hproj : ∀ a : A, q (toAlg a) = π a := by
    intro a
    change q (τ (π a) + (φ (sectionRadicalPart π σ hπσ hI a) : B)) = π a
    have hmem : (φ (sectionRadicalPart π σ hπσ hI a) : B) ∈
        RingHom.ker (q : B →+* S) := by
      rw [hK]
      exact (φ (sectionRadicalPart π σ hπσ hI a)).2
    have hq0 : q (φ (sectionRadicalPart π σ hπσ hI a) : B) = 0 :=
      RingHom.mem_ker.mp hmem
    rw [map_add, hqτ, hq0, add_zero]
  have hzero : ∀ a : A, toAlg a = 0 → a = 0 := by
    intro a ha
    have hπa : π a = 0 := by
      have h := hproj a
      rw [ha, map_zero] at h
      exact h.symm
    have hrad : (φ (sectionRadicalPart π σ hπσ hI a) : B) = 0 := by
      change τ (π a) + (φ (sectionRadicalPart π σ hπσ hI a) : B) = 0 at ha
      rw [hπa, map_zero, zero_add] at ha
      exact ha
    have hφzero : φ (sectionRadicalPart π σ hπσ hI a) = 0 := by
      apply Subtype.ext
      exact hrad
    have hjzero : sectionRadicalPart π σ hπσ hI a = 0 := by
      apply φ.injective
      rw [hφzero, map_zero]
    have hval : (sectionRadicalPart π σ hπσ hI a : A) = 0 :=
      congrArg (fun z : idealSubmoduleF (F := F) I => (z : A)) hjzero
    rw [sectionRadicalPart_val, hπa, map_zero, sub_zero] at hval
    exact hval
  have hinj : Function.Injective toAlg := by
    intro a b hab
    apply sub_eq_zero.mp
    apply hzero (a - b)
    rw [map_sub, hab, sub_self]
  have hsurj : Function.Surjective toAlg := by
    intro b
    let kb : idealSubmoduleF (F := F) K := sectionRadicalPart q τ hqτ hK b
    let z : idealSubmoduleF (F := F) I := φ.symm kb
    let a : A := σ (q b) + (z : A)
    have hzker : (z : A) ∈ RingHom.ker (π : A →+* S) := by
      rw [hI]
      exact z.2
    have hπz : π (z : A) = 0 := RingHom.mem_ker.mp hzker
    have hπa : π a = q b := by
      change π (σ (q b) + (z : A)) = q b
      rw [map_add, hπσ, hπz, add_zero]
    have hja : sectionRadicalPart π σ hπσ hI a = z := by
      apply Subtype.ext
      change a - σ (π a) = (z : A)
      rw [hπa]
      change σ (q b) + (z : A) - σ (q b) = (z : A)
      abel
    have hφz : φ z = kb := φ.apply_symm_apply kb
    refine ⟨a, ?_⟩
    change τ (π a) + (φ (sectionRadicalPart π σ hπσ hI a) : B) = b
    rw [hπa, hja, hφz]
    have hb := eq_section_add_sectionRadicalPart q τ hqτ hK b
    change b = τ (q b) + (kb : B) at hb
    exact hb.symm
  exact AlgEquiv.ofBijective toAlg ⟨hinj, hsurj⟩

/-- A section whose projection has zero kernel is already an algebra
 equivalence.  This handles the semisimple `J = 0` rows without any radical
 bimodule construction. -/
noncomputable def algEquivOfSectionOfKerEqBot
    (π : A →ₐ[F] S) (σ : S →ₐ[F] A) (hπσ : ∀ s, π (σ s) = s)
    (hI : RingHom.ker (π : A →+* S) = ⊥) : A ≃ₐ[F] S := by
  apply AlgEquiv.ofBijective π
  constructor
  · exact (RingHom.injective_iff_ker_eq_bot (π : A →+* S)).mpr hI
  · intro s
    exact ⟨σ s, hπσ s⟩

end
end Dim8SplitExtension
end Zpd
