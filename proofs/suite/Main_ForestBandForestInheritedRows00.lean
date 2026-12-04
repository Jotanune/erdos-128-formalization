import Main_ForestBandIndex
import Main_ForestInheritedRows00
namespace SparseHalfSuite.BandForestInheritedRows00
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

abbrev leaf48 := SparseHalfSuite.ForestInheritedRows00.leaf48
theorem leaf48_accepted : BandTerminal leaf48.box := by
  apply band_pure_index 5 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

abbrev leaf51 := SparseHalfSuite.ForestInheritedRows00.leaf51
theorem leaf51_accepted : BandTerminal leaf51.box := by
  apply band_pure_index 6 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

abbrev leaf83 := SparseHalfSuite.ForestInheritedRows00.leaf83
theorem leaf83_accepted : BandTerminal leaf83.box := by
  apply band_pure_index 11 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

abbrev leaf100 := SparseHalfSuite.ForestInheritedRows00.leaf100
theorem leaf100_accepted : BandTerminal leaf100.box := by
  apply band_pure_index 13 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

end SparseHalfSuite.BandForestInheritedRows00
#print axioms SparseHalfSuite.BandForestInheritedRows00.leaf48_accepted
#print axioms SparseHalfSuite.BandForestInheritedRows00.leaf51_accepted
#print axioms SparseHalfSuite.BandForestInheritedRows00.leaf83_accepted
#print axioms SparseHalfSuite.BandForestInheritedRows00.leaf100_accepted
