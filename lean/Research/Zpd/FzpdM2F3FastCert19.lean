import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 23. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 23. -/
def extraData_19 : Fin 18 → Trip3 := ![![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 2, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 1]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![2, 0, 0, 1]], ![![2, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 1]], ![![2, 2, 1, 0], ![1, 0, 0, 0], ![2, 1, 0, 1]], ![![2, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![2, 0, 0, 1]], ![![1, 0, 1, 0], ![0, 1, 0, 0], ![2, 1, 0, 1]], ![![1, 1, 0, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![2, 0, 2, 1], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![2, 1, 0, 0], ![2, 1, 0, 0], ![1, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 1]], ![![0, 1, 0, 0], ![0, 0, 1, 0], ![2, 0, 0, 1]], ![![1, 1, 0, 0], ![0, 0, 1, 0], ![2, 0, 1, 1]], ![![0, 1, 1, 0], ![1, 0, 1, 0], ![2, 1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_19 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩, ⟨19, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_19 : Fin 18 → Fin 18 → Nat := ![![0, 2, 0, 0, 0, 2, 2, 1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 2, 2, 1, 0, 2, 0, 2, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 2, 0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 0, 2, 2, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 2, 0, 0, 2, 1, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 1, 0, 2, 2, 0, 0], ![0, 1, 0, 0, 0, 1, 1, 2, 0, 0, 1, 0, 1, 1, 0, 2, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 1, 0, 1, 2, 1, 0, 1, 0, 2, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 2, 2, 0, 0], ![0, 0, 2, 0, 2, 1, 0, 2, 0, 0, 0, 2, 0, 2, 0, 1, 2, 0], ![0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 2, 1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 1, 2, 0, 0, 0, 0, 1]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_19 : Fin 18 → Fin 18 → Nat := ![![2, 2, 2, 0, 0, 0, 2, 0, 1, 0, 0, 1, 2, 0, 2, 0, 1, 0], ![1, 1, 2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 2, 0, 1, 0], ![0, 0, 2, 0, 0, 2, 1, 2, 2, 0, 2, 0, 2, 0, 1, 2, 0, 0], ![1, 2, 0, 1, 2, 2, 1, 2, 2, 0, 0, 0, 1, 1, 1, 0, 2, 0], ![0, 0, 0, 1, 0, 1, 0, 1, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0], ![2, 1, 1, 1, 2, 1, 2, 1, 1, 0, 0, 0, 2, 0, 1, 0, 1, 0], ![0, 0, 1, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![1, 1, 0, 0, 2, 1, 1, 1, 2, 0, 0, 0, 1, 0, 1, 0, 2, 0], ![1, 1, 2, 2, 0, 2, 1, 0, 2, 0, 0, 0, 1, 0, 2, 0, 2, 0], ![2, 2, 2, 0, 0, 2, 2, 2, 1, 0, 0, 0, 2, 0, 1, 0, 1, 0], ![0, 1, 0, 0, 0, 1, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 1, 2, 0, 0, 1, 2, 1, 1, 2, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 0, 1, 0], ![1, 0, 1, 1, 0, 0, 2, 0, 2, 0, 0, 0, 1, 0, 2, 0, 2, 0], ![2, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 2, 0, 1, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 1]]

/-- Compact certificate bundle for representative 23. -/
def cert_19 : CompactCert where
  αcode := ![0, 1, 1, 0, 1, 2]
  extraData := extraData_19
  rowSel := rowSel_19
  qTable := qTable_19
  leftTable := leftTable_19
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 1
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 23 are zeros of its form. -/
lemma extraZeroCheck_19 : extraZeroCheck cert_19.αcode cert_19.extraData = true := by rfl

/-- The selected quotient pairing of representative 23 matches `qTable`. -/
lemma quotCheck_19 : quotCheck cert_19.extraData cert_19.rowSel cert_19.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 23. -/
lemma leftCheck_19 : matrixLeftCheck3 cert_19.leftTable cert_19.qTable = true := by rfl

/-- Positivity of representative 23. -/
lemma positive_cert_19 : IsFZPD3 (αof cert_19.αcode) :=
  cert_19.isFZPD3 extraZeroCheck_19 quotCheck_19 leftCheck_19

#print axioms Zpd.FzpdM2.Char3Cert.cert_19
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_19
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_19
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_19
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_19

end Zpd.FzpdM2.Char3Cert
