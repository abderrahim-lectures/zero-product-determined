import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 31. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 31. -/
def extraData_26 : Fin 18 → Trip3 := ![![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![2, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![2, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 2, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 1]], ![![2, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 1]], ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]], ![![2, 2, 1, 1], ![1, 1, 0, 0], ![1, 0, 1, 0]], ![![2, 0, 1, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![2, 1, 0, 1], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![1, 0, 1, 0], ![2, 1, 0, 0], ![1, 0, 1, 0]], ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 1, 0], ![2, 0, 0, 1]], ![![2, 2, 1, 0], ![1, 0, 1, 0], ![2, 1, 0, 0]], ![![2, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 1, 0]], ![![2, 0, 0, 1], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_26 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_26 : Fin 18 → Fin 18 → Nat := ![![0, 0, 2, 1, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1], ![0, 0, 2, 0, 0, 0, 2, 2, 0, 2, 2, 1, 2, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 2, 1, 0, 0, 0, 0, 2], ![0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 2, 2, 1, 0, 0, 1, 0, 2, 0, 2, 2, 1], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 1, 2, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0], ![0, 0, 1, 2, 0, 0, 1, 1, 2, 0, 0, 1, 0, 1, 1, 1, 0, 2], ![1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 1, 0], ![0, 0, 0, 2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 1, 0], ![1, 0, 1, 0, 0, 0, 1, 0, 2, 2, 0, 2, 0, 0, 0, 2, 1, 2], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 1, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0], ![0, 0, 1, 0, 2, 1, 1, 1, 2, 2, 0, 2, 0, 0, 1, 2, 1, 2], ![0, 0, 0, 2, 0, 1, 0, 0, 0, 2, 2, 2, 2, 1, 0, 0, 0, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_26 : Fin 18 → Fin 18 → Nat := ![![2, 0, 0, 1, 0, 0, 2, 1, 2, 0, 1, 1, 1, 0, 2, 2, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 0, 2, 0, 0, 2, 0, 0], ![2, 0, 0, 0, 0, 1, 2, 0, 2, 2, 1, 0, 0, 0, 2, 0, 0, 0], ![2, 2, 0, 1, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 2, 0, 2, 1], ![1, 2, 0, 2, 0, 2, 2, 1, 1, 0, 2, 0, 1, 0, 1, 0, 0, 1], ![2, 2, 0, 0, 2, 1, 2, 2, 2, 1, 1, 0, 1, 0, 1, 1, 0, 0], ![1, 0, 0, 1, 0, 0, 0, 2, 2, 1, 2, 1, 2, 2, 0, 2, 0, 0], ![1, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 0, 2, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 1, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 2, 0, 0, 1, 2, 0, 2, 2, 0, 2, 0, 2, 0, 0, 0], ![2, 0, 0, 2, 0, 1, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0], ![1, 2, 0, 0, 2, 0, 1, 0, 1, 0, 2, 1, 2, 2, 0, 2, 0, 0]]

/-- Compact certificate bundle for representative 31. -/
def cert_26 : CompactCert where
  αcode := ![0, 1, 1, 1, 2, 2]
  extraData := extraData_26
  rowSel := rowSel_26
  qTable := qTable_26
  leftTable := leftTable_26
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 1
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 31 are zeros of its form. -/
lemma extraZeroCheck_26 : extraZeroCheck cert_26.αcode cert_26.extraData = true := by rfl

/-- The selected quotient pairing of representative 31 matches `qTable`. -/
lemma quotCheck_26 : quotCheck cert_26.extraData cert_26.rowSel cert_26.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 31. -/
lemma leftCheck_26 : matrixLeftCheck3 cert_26.leftTable cert_26.qTable = true := by rfl

/-- Positivity of representative 31. -/
lemma positive_cert_26 : IsFZPD3 (αof cert_26.αcode) :=
  cert_26.isFZPD3 extraZeroCheck_26 quotCheck_26 leftCheck_26

#print axioms Zpd.FzpdM2.Char3Cert.cert_26
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_26
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_26
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_26
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_26

end Zpd.FzpdM2.Char3Cert
