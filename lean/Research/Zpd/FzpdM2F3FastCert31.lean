import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 36. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 36. -/
def extraData_31 : Fin 18 → Trip3 := ![![![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![1, 1, 0, 0], ![1, 0, 0, 0], ![1, 1, 0, 0]], ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 2, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 1]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 1]], ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 1]], ![![1, 1, 0, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![2, 0, 1, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![2, 1, 0, 0], ![2, 1, 0, 0], ![1, 0, 1, 0]], ![![1, 0, 1, 0], ![2, 1, 0, 0], ![1, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 1]], ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 1]], ![![0, 1, 1, 0], ![1, 0, 1, 0], ![2, 1, 0, 0]], ![![0, 1, 1, 0], ![2, 0, 1, 0], ![1, 1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_31 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩, ⟨19, by norm_num⟩, ⟨21, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_31 : Fin 18 → Fin 18 → Nat := ![![0, 0, 1, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 0, 1, 1, 0], ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 1, 1, 0], ![1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0], ![0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0], ![0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0], ![0, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0], ![0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 2, 1, 2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 2, 1, 0, 0, 0, 0, 1], ![1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 0, 2, 0, 0, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_31 : Fin 18 → Fin 18 → Nat := ![![1, 2, 2, 2, 2, 1, 2, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2], ![1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0], ![2, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 1, 0, 0], ![1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0], ![1, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![2, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], ![2, 0, 0, 1, 0, 2, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0], ![2, 1, 2, 2, 0, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![2, 0, 0, 2, 0, 1, 1, 2, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0], ![2, 1, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], ![2, 0, 0, 2, 0, 2, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![2, 0, 0, 1, 0, 1, 1, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 1, 0]]

/-- Compact certificate bundle for representative 36. -/
def cert_31 : CompactCert where
  αcode := ![0, 1, 2, 0, 2, 1]
  extraData := extraData_31
  rowSel := rowSel_31
  qTable := qTable_31
  leftTable := leftTable_31
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 1
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 36 are zeros of its form. -/
lemma extraZeroCheck_31 : extraZeroCheck cert_31.αcode cert_31.extraData = true := by rfl

/-- The selected quotient pairing of representative 36 matches `qTable`. -/
lemma quotCheck_31 : quotCheck cert_31.extraData cert_31.rowSel cert_31.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 36. -/
lemma leftCheck_31 : matrixLeftCheck3 cert_31.leftTable cert_31.qTable = true := by rfl

/-- Positivity of representative 36. -/
lemma positive_cert_31 : IsFZPD3 (αof cert_31.αcode) :=
  cert_31.isFZPD3 extraZeroCheck_31 quotCheck_31 leftCheck_31

#print axioms Zpd.FzpdM2.Char3Cert.cert_31
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_31
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_31
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_31
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_31

end Zpd.FzpdM2.Char3Cert
