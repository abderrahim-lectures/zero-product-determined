import Research.Zpd.Dim7GenKernelNF
import Research.Zpd.Dim7NilGen

/-!
# Unconditional nilpotent branch of `thm:kernels` and `thm:main` for `Alg7Gen`

This module combines the `Alg7Gen` kernel/main assembly of `Dim7GenKernelNF`
with the unconditional five-form nilpotent classification
`ZpdDim7ClassificationGen.thm_nilpotent` of `Dim7NilGen` (imported unchanged
from the nilpotent-port artifact by member m8).  It yields the nilpotent
branch of `thm:kernels` (every kernel slice is left-right equivalent to `K_C`)
and of `thm:main` (`mAlgGen A = 41`) over every field, both for `Alg7Gen`
tables and in the intrinsic arbitrary-based-algebra formulation.
-/

open Zpd.Dim7

namespace ZpdDim7GenKernelNF

variable {K : Type*} [Field K]

/-- Unconditional nilpotent branch of `thm:kernels` for `Alg7Gen`. -/
theorem thm_kernelsGen_nilpotent_unconditional
    {A : Zpd.Dim7.Alg7Gen K} (hA : Zpd.Dim7Gen.InDecompClass A)
    (hnil : Zpd.Dim7Gen.IsNilpotentAlg A)
    (D : Decomp A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
      (kernelSub A D bX bY) :=
  thm_kernelsGen_nilpotent
    (fun A hA hnil => ZpdDim7ClassificationGen.thm_nilpotent A hnil hA)
    hA hnil D bX bY

/-- Unconditional nilpotent branch of `thm:main` for `Alg7Gen`. -/
theorem thm_mainGen_nilpotent_unconditional
    {A : Zpd.Dim7.Alg7Gen K} (hA : Zpd.Dim7Gen.InDecompClass A)
    (hnil : Zpd.Dim7Gen.IsNilpotentAlg A) :
    Zpd.Dim7Gen.mAlgGen A = 41 :=
  thm_mainGen_nilpotent
    (fun A hA hnil => ZpdDim7ClassificationGen.thm_nilpotent A hnil hA)
    hA hnil

/-- Combined unconditional nilpotent branch for `Alg7Gen`. -/
theorem thm_main_kernelsGen_nilpotent_unconditional
    {A : Zpd.Dim7.Alg7Gen K} (hA : Zpd.Dim7Gen.InDecompClass A)
    (hnil : Zpd.Dim7Gen.IsNilpotentAlg A)
    (D : Decomp A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    Zpd.Dim7Gen.mAlgGen A = 41 ∧
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (kernelSub A D bX bY) :=
  ⟨thm_mainGen_nilpotent_unconditional hA hnil,
    thm_kernelsGen_nilpotent_unconditional hA hnil D bX bY⟩

/-- Unconditional nilpotent branch of `thm:kernels` for an arbitrary based
seven-dimensional nonunital `K`-algebra. -/
theorem thm_kernels_intrinsic_nilpotent_unconditional
    {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 7) K A)
    (hA : InDecompClassOf (K := K) (A := A))
    (hnil : IsNilpotentAlgOf (K := K) (A := A))
    (D : DecompOf K A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
      (kernelSubOf K A D bX bY) :=
  thm_kernels_intrinsic_nilpotent
    (fun A hA hnil => ZpdDim7ClassificationGen.thm_nilpotent A hnil hA)
    b hA hnil D bX bY

/-- Unconditional nilpotent branch of `thm:main` for an arbitrary based
seven-dimensional nonunital `K`-algebra. -/
theorem thm_main_intrinsic_nilpotent_unconditional
    {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 7) K A)
    (hA : InDecompClassOf (K := K) (A := A))
    (hnil : IsNilpotentAlgOf (K := K) (A := A)) :
    Zpd.Dim7Gen.mAlgGen (Zpd.Dim7Gen.ofBasis (K := K) b) = 41 :=
  thm_main_intrinsic_nilpotent
    (fun A hA hnil => ZpdDim7ClassificationGen.thm_nilpotent A hnil hA)
    b hA hnil

/-- Combined unconditional nilpotent branch for arbitrary based algebras. -/
theorem thm_main_kernels_intrinsic_nilpotent_unconditional
    {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 7) K A)
    (hA : InDecompClassOf (K := K) (A := A))
    (hnil : IsNilpotentAlgOf (K := K) (A := A))
    (D : DecompOf K A) (bX : Module.Basis (Fin 3) K D.X1)
    (bY : Module.Basis (Fin 3) K D.Y1) :
    Zpd.Dim7Gen.mAlgGen (Zpd.Dim7Gen.ofBasis (K := K) b) = 41 ∧
      ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
        (kernelSubOf K A D bX bY) :=
  ⟨thm_main_intrinsic_nilpotent_unconditional b hA hnil,
    thm_kernels_intrinsic_nilpotent_unconditional b hA hnil D bX bY⟩

end ZpdDim7GenKernelNF
