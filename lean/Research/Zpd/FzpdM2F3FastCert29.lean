import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 34. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 34. -/
def extraData_29 : Fin 18 → Trip3 := ![![![1, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 1, 0, 1], ![1, 0, 0, 0], ![1, 1, 0, 0]], ![![2, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 2, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]], ![![1, 0, 1, 1], ![1, 0, 0, 0], ![1, 1, 1, 0]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 1]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 1]], ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]], ![![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![1, 2, 1, 0], ![1, 1, 0, 0], ![0, 0, 1, 0]], ![![2, 0, 1, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![2, 1, 0, 1], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 1, 0, 0]], ![![1, 0, 1, 1], ![1, 0, 1, 0], ![0, 1, 0, 0]], ![![2, 1, 2, 1], ![1, 0, 1, 0], ![0, 1, 1, 0]], ![![2, 0, 0, 1], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_29 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_29 : Fin 18 → Fin 18 → Nat := ![![1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 1, 0, 1, 0, 1], ![1, 0, 0, 0, 1, 0, 0, 2, 0, 2, 1, 2, 1, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 2, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 1, 2, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 1, 0, 0, 2, 1, 2, 2, 0, 1, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 2, 0, 1, 1, 1, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 1, 1, 0], ![2, 0, 2, 0, 0, 0, 0, 1, 2, 1, 0, 0, 1, 0, 0, 2, 1, 2], ![0, 2, 0, 0, 0, 0, 1, 0, 2, 1, 2, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 2, 0, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0, 2, 0], ![2, 1, 0, 0, 2, 0, 2, 0, 2, 1, 2, 0, 2, 0, 0, 2, 1, 2], ![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0], ![2, 0, 0, 2, 0, 1, 0, 1, 2, 1, 2, 0, 2, 2, 0, 2, 1, 2], ![0, 0, 2, 0, 1, 1, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_29 : Fin 18 → Fin 18 → Nat := ![![0, 1, 0, 2, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 1, 1, 2, 2, 1, 0, 0, 2, 2, 2, 1, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 0, 0, 2, 2, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 2, 1], ![0, 0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 1, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 0, 1, 1, 0, 2, 2, 2, 1, 2, 1, 0, 0, 0], ![0, 2, 2, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 0, 1, 2, 0, 1, 2, 0, 2, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 2, 2, 1, 1, 1, 2, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 2, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 2, 0, 0, 2, 0, 1, 0, 0, 0, 1, 2, 2, 2, 0, 0, 0, 0]]

/-- Compact certificate bundle for representative 34. -/
def cert_29 : CompactCert where
  αcode := ![0, 1, 1, 2, 2, 2]
  extraData := extraData_29
  rowSel := rowSel_29
  qTable := qTable_29
  leftTable := leftTable_29
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 1
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 34 are zeros of its form. -/
lemma extraZeroCheck_29 : extraZeroCheck cert_29.αcode cert_29.extraData = true := by rfl

/-- The selected quotient pairing of representative 34 matches `qTable`. -/
lemma quotCheck_29 : quotCheck cert_29.extraData cert_29.rowSel cert_29.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 34. -/
lemma leftCheck_29 : matrixLeftCheck3 cert_29.leftTable cert_29.qTable = true := by rfl

/-- Positivity of representative 34. -/
lemma positive_cert_29 : IsFZPD3 (αof cert_29.αcode) :=
  cert_29.isFZPD3 extraZeroCheck_29 quotCheck_29 leftCheck_29

#print axioms Zpd.FzpdM2.Char3Cert.cert_29
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_29
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_29
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_29
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_29

end Zpd.FzpdM2.Char3Cert
