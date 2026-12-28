import Research.Zpd.FzpdM2GF4ComputationalM9
import Research.Zpd.FzpdM2LinearAlgebraCerts
open Matrix
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Boolean matrix equality over the explicit four-element field. -/
def matEqBoolGF4 {m n : ℕ} (A B : Matrix (Fin m) (Fin n) GF4c) : Bool :=
  (List.finRange m).all (fun i =>
    (List.finRange n).all (fun j => if A i j = B i j then true else false))

/-- Soundness of `matEqBoolGF4`. -/
lemma matEqBoolGF4_spec {m n : ℕ} {A B : Matrix (Fin m) (Fin n) GF4c}
    (h : matEqBoolGF4 A B = true) : A = B := by
  ext i j
  have hi := (List.all_eq_true.mp h) i (List.mem_finRange i)
  have hj := (List.all_eq_true.mp hi) j (List.mem_finRange j)
  by_cases hij : A i j = B i j
  · exact hij
  · simp [hij] at hj

/-- Boolean conjunction of the three kernel-certificate equations over `GF4c`. -/
def checkKernelCertBoolGF4 {m n d : ℕ} (A : Matrix (Fin m) (Fin n) GF4c)
    (cert : Zpd.FzpdM2Certs.KernelCert (F := GF4c) m n d) : Bool :=
  matEqBoolGF4 (cert.C * cert.B) (1 : Matrix (Fin d) (Fin d) GF4c) &&
  matEqBoolGF4 (A * cert.B) (0 : Matrix (Fin m) (Fin d) GF4c) &&
  matEqBoolGF4 (1 - cert.B * cert.C) (cert.Y * A)

/-- Soundness of the `GF4c` kernel-certificate checker. -/
lemma checkKernelCertBoolGF4_spec {m n d : ℕ} {A : Matrix (Fin m) (Fin n) GF4c}
    {cert : Zpd.FzpdM2Certs.KernelCert (F := GF4c) m n d}
    (h : checkKernelCertBoolGF4 A cert = true) : cert.Check m n d A := by
  unfold checkKernelCertBoolGF4 at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨matEqBoolGF4_spec h.1.1, matEqBoolGF4_spec h.1.2, matEqBoolGF4_spec h.2⟩

end Zpd.FZPDM2.V0F4
