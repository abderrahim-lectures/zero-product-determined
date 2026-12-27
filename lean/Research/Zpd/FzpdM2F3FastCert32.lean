import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 37. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 37. -/
def extraData_32 : Fin 18 → Trip3 := ![![![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![1, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![2, 1, 0, 0], ![1, 0, 0, 0], ![1, 1, 0, 0]], ![![1, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![1, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 1, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 1]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![2, 0, 0, 1]], ![![1, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]], ![![1, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![0, 1, 1, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![1, 2, 1, 0], ![1, 1, 0, 0], ![0, 1, 1, 0]], ![![0, 1, 1, 0], ![2, 1, 0, 0], ![1, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0]], ![![1, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0]], ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 0]], ![![2, 2, 1, 0], ![1, 0, 1, 0], ![0, 1, 1, 0]], ![![2, 1, 0, 0], ![0, 0, 0, 1], ![1, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_32 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩, ⟨21, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_32 : Fin 18 → Fin 18 → Nat := ![![0, 1, 2, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], ![0, 1, 2, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 0, 0, 0, 1, 1], ![1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1, 2, 2, 0, 1, 0, 1, 0], ![1, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 2, 1, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 1, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 2, 0, 1], ![1, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 2, 0, 0, 2, 2, 0], ![0, 2, 1, 1, 1, 0, 0, 1, 2, 0, 1, 1, 1, 0, 0, 1, 2, 2], ![0, 0, 2, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 2, 2, 0, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1], ![1, 0, 2, 0, 1, 0, 0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 0], ![0, 1, 2, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 2, 0], ![0, 2, 1, 0, 1, 0, 2, 1, 2, 0, 0, 0, 0, 2, 0, 0, 1, 2], ![0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0], ![1, 0, 2, 0, 1, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 2, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_32 : Fin 18 → Fin 18 → Nat := ![![2, 2, 0, 0, 2, 1, 1, 1, 1, 1, 2, 1, 0, 1, 1, 2, 1, 2], ![0, 1, 0, 1, 0, 0, 0, 2, 0, 1, 2, 1, 0, 0, 1, 0, 2, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 2, 1, 0, 0, 1, 0, 2, 0], ![2, 1, 0, 2, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 2, 0], ![1, 1, 0, 0, 0, 2, 2, 1, 2, 0, 0, 0, 0, 2, 0, 1, 1, 0], ![0, 1, 0, 2, 2, 1, 0, 0, 0, 2, 0, 2, 0, 1, 1, 0, 1, 0], ![0, 1, 0, 2, 0, 1, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 2, 0], ![0, 1, 0, 2, 1, 2, 2, 2, 1, 1, 2, 1, 2, 2, 0, 0, 2, 0], ![0, 1, 0, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 0, 2, 0], ![0, 0, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], ![0, 2, 2, 0, 0, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], ![0, 2, 1, 0, 0, 2, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 2, 0, 1, 1, 1, 0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 2, 1, 1, 1, 1, 0, 1, 0, 2, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0, 1, 0, 2, 1, 2, 1, 2, 0, 0, 0, 2, 0]]

/-- Compact certificate bundle for representative 37. -/
def cert_32 : CompactCert where
  αcode := ![0, 1, 2, 1, 1, 1]
  extraData := extraData_32
  rowSel := rowSel_32
  qTable := qTable_32
  leftTable := leftTable_32
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 1
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 37 are zeros of its form. -/
lemma extraZeroCheck_32 : extraZeroCheck cert_32.αcode cert_32.extraData = true := by rfl

/-- The selected quotient pairing of representative 37 matches `qTable`. -/
lemma quotCheck_32 : quotCheck cert_32.extraData cert_32.rowSel cert_32.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 37. -/
lemma leftCheck_32 : matrixLeftCheck3 cert_32.leftTable cert_32.qTable = true := by rfl

/-- Positivity of representative 37. -/
lemma positive_cert_32 : IsFZPD3 (αof cert_32.αcode) :=
  cert_32.isFZPD3 extraZeroCheck_32 quotCheck_32 leftCheck_32

#print axioms Zpd.FzpdM2.Char3Cert.cert_32
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_32
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_32
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_32
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_32

end Zpd.FzpdM2.Char3Cert
