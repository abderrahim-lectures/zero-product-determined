import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 44. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 44. -/
def extraData_36 : Fin 18 → Trip3 := ![![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![1, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 1, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]], ![![1, 2, 1, 1], ![1, 0, 0, 0], ![1, 2, 1, 0]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 1]], ![![1, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 1]], ![![2, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![1, 1, 2, 1], ![0, 1, 0, 0], ![1, 0, 1, 0]], ![![1, 2, 1, 1], ![0, 1, 0, 0], ![2, 0, 1, 0]], ![![1, 1, 0, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![2, 0, 2, 1], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![1, 0, 0, 1], ![0, 0, 1, 0], ![1, 0, 0, 0]], ![![0, 1, 1, 1], ![0, 0, 1, 0], ![1, 1, 0, 0]], ![![0, 2, 2, 1], ![0, 0, 1, 0], ![2, 1, 0, 0]], ![![1, 0, 0, 1], ![1, 0, 1, 0], ![2, 1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_36 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩, ⟨19, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_36 : Fin 18 → Fin 18 → Nat := ![![0, 1, 2, 0, 1, 0, 1, 1, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 2, 0, 1, 1, 0, 1, 2, 0, 2, 0, 1, 2, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 0, 2, 2, 1, 0], ![0, 1, 0, 0, 2, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 0, 0, 1, 2, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 2, 0, 0, 1, 1, 2, 0], ![0, 2, 1, 0, 2, 0, 2, 2, 0, 2, 1, 1, 0, 0, 0, 0, 2, 0], ![1, 0, 0, 0, 2, 0, 1, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 2, 1, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0], ![1, 2, 0, 0, 0, 0, 2, 1, 0, 2, 1, 0, 2, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 1, 0, 1, 1, 1, 0], ![0, 2, 0, 1, 2, 1, 2, 2, 0, 2, 1, 0, 2, 0, 1, 2, 2, 0], ![0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 2, 2, 1, 0, 0, 0, 0, 1]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_36 : Fin 18 → Fin 18 → Nat := ![![0, 1, 1, 2, 2, 0, 0, 1, 0, 2, 1, 0, 2, 1, 2, 2, 1, 0], ![0, 2, 1, 1, 0, 1, 0, 1, 2, 0, 1, 2, 2, 1, 0, 2, 1, 0], ![0, 1, 0, 1, 0, 0, 0, 2, 1, 1, 0, 0, 1, 0, 1, 1, 2, 0], ![0, 2, 1, 2, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 1, 1, 2, 0], ![0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 2, 2, 0], ![0, 2, 0, 0, 1, 0, 0, 0, 2, 0, 1, 1, 2, 2, 0, 2, 1, 0], ![0, 0, 1, 1, 2, 0, 0, 0, 2, 2, 2, 0, 1, 0, 0, 1, 2, 0], ![0, 2, 1, 2, 0, 0, 1, 0, 0, 1, 2, 0, 1, 0, 0, 1, 2, 0], ![0, 0, 0, 1, 0, 1, 0, 2, 2, 2, 2, 0, 1, 0, 1, 1, 2, 0], ![0, 0, 0, 2, 0, 1, 0, 2, 1, 1, 1, 0, 2, 0, 1, 2, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 1, 0, 2, 1, 2, 0], ![0, 0, 1, 0, 0, 0, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0], ![0, 0, 1, 0, 0, 0, 0, 2, 2, 0, 1, 0, 2, 0, 2, 2, 1, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 1, 0, 2, 0, 0, 2, 1, 1]]

/-- Compact certificate bundle for representative 44. -/
def cert_36 : CompactCert where
  αcode := ![1, 1, 1, 1, 1, 2]
  extraData := extraData_36
  rowSel := rowSel_36
  qTable := qTable_36
  leftTable := leftTable_36
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 0
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 44 are zeros of its form. -/
lemma extraZeroCheck_36 : extraZeroCheck cert_36.αcode cert_36.extraData = true := by rfl

/-- The selected quotient pairing of representative 44 matches `qTable`. -/
lemma quotCheck_36 : quotCheck cert_36.extraData cert_36.rowSel cert_36.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 44. -/
lemma leftCheck_36 : matrixLeftCheck3 cert_36.leftTable cert_36.qTable = true := by rfl

/-- Positivity of representative 44. -/
lemma positive_cert_36 : IsFZPD3 (αof cert_36.αcode) :=
  cert_36.isFZPD3 extraZeroCheck_36 quotCheck_36 leftCheck_36

#print axioms Zpd.FzpdM2.Char3Cert.cert_36
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_36
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_36
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_36
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_36

end Zpd.FzpdM2.Char3Cert
