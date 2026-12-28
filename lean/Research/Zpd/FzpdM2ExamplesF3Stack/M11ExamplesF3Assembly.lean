import Research.Zpd.FzpdM2ExamplesF3FCFinal
import M11FS3Upper
import M11FS3FactorWitness
import M11FS3Lower
import M11FS6Upper
import M11FS6FactorWitness
import M11FS6Lower
import M3FDenseFinal

open Zpd Zpd.FzpdM2
namespace Zpd.FzpdM2.ExamplesF3

/-- Complete proof of the four explicit negative quartic examples over `F_3`. -/
theorem paper_prop_examples_f3 : Statement_examples_f3 := by
  refine ⟨FC.example_fC, ?_, ?_, ?_⟩
  · exact FS3.example_fs3_of_witness_zero_and_lower
      FS3.witness0_zero FS3.Lower.lower_finrank_Ef
  · exact FS6.example_fs6_of_witness_zero_and_lower
      FS6.witness0_zero FS6.witness1_zero FS6.Lower.lower_finrank_Ef
  · exact FDense.example_fdense

end Zpd.FzpdM2.ExamplesF3
