import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 24. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 24. -/
def extraData_20 : Fin 18 → Trip3 := ![![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 2, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 1]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 1]], ![![2, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 1]], ![![2, 2, 1, 0], ![1, 0, 0, 0], ![1, 1, 0, 1]], ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]], ![![1, 1, 0, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![2, 0, 1, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![1, 2, 2, 1], ![1, 1, 0, 0], ![0, 1, 1, 0]], ![![2, 1, 0, 0], ![2, 1, 0, 0], ![1, 0, 1, 0]], ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 1, 0], ![2, 0, 0, 1]], ![![0, 1, 1, 0], ![1, 0, 1, 0], ![2, 1, 0, 0]], ![![2, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 1, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_20 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩, ⟨19, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_20 : Fin 18 → Fin 18 → Nat := ![![0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 2, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 2, 2, 2, 1, 0, 0, 0, 0, 2, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 2, 2, 0, 1, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 1, 0, 0, 0, 2, 0], ![0, 1, 0, 0, 0, 1, 1, 1, 2, 1, 0, 0, 1, 1, 1, 0, 1, 0], ![1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 2, 1, 0], ![0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 1, 0], ![0, 0, 0, 0, 2, 1, 0, 0, 2, 0, 0, 2, 0, 0, 0, 2, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0], ![0, 0, 2, 1, 0, 1, 2, 1, 2, 0, 0, 2, 0, 0, 1, 2, 1, 0], ![0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 2, 1, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 2, 2, 0, 0, 0, 0, 1]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_20 : Fin 18 → Fin 18 → Nat := ![![1, 2, 1, 2, 1, 0, 0, 1, 2, 0, 2, 1, 1, 1, 0, 0, 0, 0], ![1, 1, 1, 2, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 2, 0, 0, 0, 1, 2, 0, 1, 0, 2, 0, 0, 2, 1, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0], ![1, 0, 1, 1, 2, 2, 0, 2, 2, 0, 2, 0, 1, 2, 0, 0, 0, 0], ![0, 2, 0, 1, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 2, 1, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 2, 2, 2, 0, 2, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 2, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 2, 0, 0, 2, 0, 1, 2, 0, 0, 0, 0, 1, 0, 0, 0], ![2, 0, 0, 2, 0, 1, 2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 1, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 1]]

/-- Compact certificate bundle for representative 24. -/
def cert_20 : CompactCert where
  αcode := ![0, 1, 1, 0, 2, 1]
  extraData := extraData_20
  rowSel := rowSel_20
  qTable := qTable_20
  leftTable := leftTable_20
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 1
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 24 are zeros of its form. -/
lemma extraZeroCheck_20 : extraZeroCheck cert_20.αcode cert_20.extraData = true := by rfl

/-- The selected quotient pairing of representative 24 matches `qTable`. -/
lemma quotCheck_20 : quotCheck cert_20.extraData cert_20.rowSel cert_20.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 24. -/
lemma leftCheck_20 : matrixLeftCheck3 cert_20.leftTable cert_20.qTable = true := by rfl

/-- Positivity of representative 24. -/
lemma positive_cert_20 : IsFZPD3 (αof cert_20.αcode) :=
  cert_20.isFZPD3 extraZeroCheck_20 quotCheck_20 leftCheck_20

#print axioms Zpd.FzpdM2.Char3Cert.cert_20
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_20
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_20
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_20
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_20

end Zpd.FzpdM2.Char3Cert
