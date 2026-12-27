import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 28. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 28. -/
def extraData_24 : Fin 18 → Trip3 := ![![![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![2, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 2, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![2, 0, 0, 1]], ![![2, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 1]], ![![2, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![1, 1, 0, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![2, 0, 2, 1], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![0, 0, 1, 1], ![1, 1, 0, 0], ![0, 1, 1, 0]], ![![2, 1, 0, 0], ![2, 1, 0, 0], ![1, 0, 1, 0]], ![![2, 0, 1, 1], ![2, 1, 0, 0], ![1, 0, 1, 0]], ![![1, 0, 0, 1], ![0, 0, 1, 0], ![1, 0, 0, 1]], ![![2, 2, 1, 0], ![1, 0, 1, 0], ![2, 1, 0, 0]], ![![2, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 1, 0]], ![![1, 2, 1, 0], ![2, 0, 1, 0], ![1, 1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_24 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩, ⟨19, by norm_num⟩, ⟨21, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_24 : Fin 18 → Fin 18 → Nat := ![![0, 0, 2, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 2, 1, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 2, 1, 0, 1, 2, 0, 2, 0, 2, 2, 2, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 2, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 2, 0, 0, 1, 2, 1, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 1, 0, 0, 0, 2, 0, 0], ![0, 0, 1, 1, 0, 0, 1, 2, 1, 0, 2, 1, 0, 1, 1, 0, 1, 0], ![0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 0], ![0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 0], ![0, 1, 1, 0, 0, 0, 1, 1, 0, 2, 2, 0, 1, 0, 2, 1, 2, 0], ![0, 0, 1, 0, 2, 2, 1, 2, 0, 2, 2, 0, 1, 0, 2, 1, 2, 0], ![0, 0, 0, 1, 0, 1, 0, 0, 1, 2, 0, 1, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 2, 2, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 0, 2, 1, 1, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_24 : Fin 18 → Fin 18 → Nat := ![![0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 1, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![1, 1, 0, 2, 2, 0, 1, 1, 0, 0, 2, 2, 2, 1, 0, 1, 0, 0], ![2, 2, 1, 0, 0, 2, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2], ![1, 1, 1, 0, 0, 2, 0, 1, 0, 2, 0, 0, 2, 0, 2, 0, 0, 2], ![1, 2, 1, 0, 0, 2, 1, 1, 0, 2, 1, 0, 2, 0, 0, 2, 0, 2], ![1, 1, 1, 0, 0, 2, 1, 1, 0, 2, 2, 1, 2, 2, 0, 1, 0, 2], ![2, 1, 2, 2, 2, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 2, 0, 1], ![1, 0, 0, 2, 0, 1, 1, 2, 1, 0, 2, 0, 2, 0, 0, 1, 0, 2], ![1, 2, 2, 2, 0, 2, 2, 0, 0, 1, 2, 0, 2, 0, 0, 1, 0, 1], ![0, 0, 1, 1, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2], ![1, 0, 1, 2, 0, 1, 1, 1, 1, 2, 2, 0, 2, 0, 0, 1, 0, 0], ![2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 0], ![0, 0, 2, 1, 0, 1, 2, 1, 1, 1, 2, 0, 1, 0, 0, 2, 0, 1], ![1, 0, 0, 1, 0, 1, 1, 1, 0, 2, 2, 0, 2, 0, 0, 1, 0, 2], ![0, 0, 1, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2], ![1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 2, 0, 2, 0, 0, 1, 0, 0], ![2, 0, 0, 0, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 2, 1, 0]]

/-- Compact certificate bundle for representative 28. -/
def cert_24 : CompactCert where
  αcode := ![0, 1, 1, 1, 1, 2]
  extraData := extraData_24
  rowSel := rowSel_24
  qTable := qTable_24
  leftTable := leftTable_24
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 1
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 28 are zeros of its form. -/
lemma extraZeroCheck_24 : extraZeroCheck cert_24.αcode cert_24.extraData = true := by rfl

/-- The selected quotient pairing of representative 28 matches `qTable`. -/
lemma quotCheck_24 : quotCheck cert_24.extraData cert_24.rowSel cert_24.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 28. -/
lemma leftCheck_24 : matrixLeftCheck3 cert_24.leftTable cert_24.qTable = true := by rfl

/-- Positivity of representative 28. -/
lemma positive_cert_24 : IsFZPD3 (αof cert_24.αcode) :=
  cert_24.isFZPD3 extraZeroCheck_24 quotCheck_24 leftCheck_24

#print axioms Zpd.FzpdM2.Char3Cert.cert_24
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_24
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_24
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_24
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_24

end Zpd.FzpdM2.Char3Cert
