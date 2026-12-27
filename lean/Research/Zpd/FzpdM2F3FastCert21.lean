import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 25. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 25. -/
def extraData_21 : Fin 18 → Trip3 := ![![![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![1, 1, 0, 0], ![1, 0, 0, 0], ![1, 1, 0, 0]], ![![2, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![2, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 1, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 1]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 1]], ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 1]], ![![2, 0, 1, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![2, 1, 0, 1], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![1, 0, 1, 0], ![2, 1, 0, 0], ![1, 0, 1, 0]], ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 1]], ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 1]], ![![0, 1, 1, 0], ![1, 0, 1, 0], ![2, 1, 0, 0]], ![![2, 0, 0, 1], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_21 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩, ⟨21, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_21 : Fin 18 → Fin 18 → Nat := ![![0, 0, 1, 1, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 2, 1, 2, 0, 0, 0, 1, 1], ![1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 2, 1, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 2, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 2, 0, 0, 0, 1], ![1, 0, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 1, 0], ![0, 0, 2, 2, 2, 0, 0, 1, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2], ![0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 2], ![1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 1, 0, 1, 1, 2, 0, 0, 2, 0, 0, 2, 0, 2, 2], ![0, 0, 0, 2, 2, 0, 1, 0, 0, 0, 2, 2, 2, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 2, 1, 0, 0, 2, 0, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_21 : Fin 18 → Fin 18 → Nat := ![![1, 0, 2, 1, 2, 0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 2, 2], ![2, 0, 0, 2, 0, 0, 1, 0, 2, 0, 1, 2, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 2, 0, 2, 0, 0, 2, 0, 1, 2, 0, 2, 0, 1, 0, 2, 1, 0], ![1, 1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 2, 0], ![1, 2, 0, 1, 2, 1, 2, 2, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0], ![2, 2, 0, 1, 0, 2, 2, 1, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0], ![2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 2, 2, 0, 1, 0, 0, 0], ![2, 0, 0, 2, 0, 1, 1, 2, 2, 0, 0, 2, 0, 2, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1], ![0, 1, 2, 1, 0, 1, 2, 2, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 2, 1, 1, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], ![2, 2, 0, 0, 2, 0, 1, 0, 2, 0, 0, 2, 2, 0, 1, 0, 0, 0]]

/-- Compact certificate bundle for representative 25. -/
def cert_21 : CompactCert where
  αcode := ![0, 1, 1, 0, 2, 2]
  extraData := extraData_21
  rowSel := rowSel_21
  qTable := qTable_21
  leftTable := leftTable_21
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 1
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 25 are zeros of its form. -/
lemma extraZeroCheck_21 : extraZeroCheck cert_21.αcode cert_21.extraData = true := by rfl

/-- The selected quotient pairing of representative 25 matches `qTable`. -/
lemma quotCheck_21 : quotCheck cert_21.extraData cert_21.rowSel cert_21.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 25. -/
lemma leftCheck_21 : matrixLeftCheck3 cert_21.leftTable cert_21.qTable = true := by rfl

/-- Positivity of representative 25. -/
lemma positive_cert_21 : IsFZPD3 (αof cert_21.αcode) :=
  cert_21.isFZPD3 extraZeroCheck_21 quotCheck_21 leftCheck_21

#print axioms Zpd.FzpdM2.Char3Cert.cert_21
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_21
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_21
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_21
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_21

end Zpd.FzpdM2.Char3Cert
