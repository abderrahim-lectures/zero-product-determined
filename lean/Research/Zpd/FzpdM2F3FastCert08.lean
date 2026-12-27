import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 9. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 9. -/
def extraData_8 : Fin 18 → Trip3 := ![![![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![2, 1, 0, 0], ![1, 0, 0, 0], ![1, 1, 0, 0]], ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 1]], ![![1, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 1, 1]], ![![2, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![2, 0, 1, 0], ![1, 1, 0, 0], ![1, 1, 0, 0]], ![![0, 2, 0, 1], ![1, 1, 0, 0], ![0, 0, 1, 0]], ![![1, 2, 1, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![1, 0, 1, 0], ![2, 1, 0, 0], ![2, 1, 0, 0]], ![![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 1, 0, 0]], ![![1, 0, 0, 1], ![0, 0, 1, 0], ![1, 0, 0, 1]], ![![0, 0, 2, 1], ![1, 0, 1, 0], ![0, 1, 0, 0]], ![![2, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_8 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩, ⟨21, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_8 : Fin 18 → Fin 18 → Nat := ![![0, 0, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 2, 0, 0, 0, 1, 2, 0, 1, 2, 0, 0, 0, 0, 0, 2], ![1, 0, 0, 2, 0, 0, 0, 0, 0, 2, 2, 1, 1, 0, 0, 0, 0, 0], ![1, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 2, 1, 2, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 2, 0, 0, 0, 1, 2, 1, 1, 0, 1, 0, 0, 0, 1, 2], ![1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 1, 1, 0, 2, 2, 0], ![1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 2, 2, 0], ![0, 0, 0, 1, 0, 0, 1, 2, 1, 2, 2, 2, 2, 0, 1, 0, 1, 1], ![0, 0, 1, 2, 0, 1, 0, 0, 1, 0, 2, 0, 0, 0, 0, 1, 1, 0], ![0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 2, 0, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 1, 0, 1, 0, 0, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_8 : Fin 18 → Fin 18 → Nat := ![![0, 0, 1, 0, 2, 1, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2], ![2, 1, 2, 1, 0, 2, 1, 2, 0, 1, 1, 1, 0, 0, 2, 0, 2, 0], ![0, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 2, 2, 0, 0, 2, 0, 0, 1, 2, 0, 1, 0, 0, 2, 1, 1], ![0, 0, 1, 1, 2, 0, 2, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 2], ![0, 0, 1, 1, 0, 0, 2, 1, 0, 1, 2, 0, 0, 0, 0, 0, 1, 2], ![0, 2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2], ![1, 2, 0, 2, 0, 0, 2, 1, 0, 1, 2, 0, 0, 0, 0, 0, 1, 2], ![0, 1, 0, 0, 0, 2, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 2, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 1, 1, 2, 0, 1, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1], ![1, 0, 1, 2, 0, 1, 1, 1, 1, 2, 2, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 2, 0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 1], ![0, 0, 2, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2], ![2, 2, 0, 0, 1, 0, 2, 0, 0, 0, 1, 0, 0, 2, 2, 0, 2, 0]]

/-- Compact certificate bundle for representative 9. -/
def cert_8 : CompactCert where
  αcode := ![0, 0, 1, 0, 1, 1]
  extraData := extraData_8
  rowSel := rowSel_8
  qTable := qTable_8
  leftTable := leftTable_8
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 2
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 9 are zeros of its form. -/
lemma extraZeroCheck_8 : extraZeroCheck cert_8.αcode cert_8.extraData = true := by rfl

/-- The selected quotient pairing of representative 9 matches `qTable`. -/
lemma quotCheck_8 : quotCheck cert_8.extraData cert_8.rowSel cert_8.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 9. -/
lemma leftCheck_8 : matrixLeftCheck3 cert_8.leftTable cert_8.qTable = true := by rfl

/-- Positivity of representative 9. -/
lemma positive_cert_8 : IsFZPD3 (αof cert_8.αcode) :=
  cert_8.isFZPD3 extraZeroCheck_8 quotCheck_8 leftCheck_8

#print axioms Zpd.FzpdM2.Char3Cert.cert_8
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_8
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_8
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_8
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_8

end Zpd.FzpdM2.Char3Cert
