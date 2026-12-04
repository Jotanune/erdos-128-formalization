import Main_ForestBandIndex
import Main_ForestInheritedRows02
namespace SparseHalfSuite.BandForestInheritedRows02
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

abbrev leaf179 := SparseHalfSuite.ForestInheritedRows02.leaf179
theorem leaf179_accepted : BandTerminal leaf179.box := by
  apply band_pure_index 24 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

abbrev leaf185 := SparseHalfSuite.ForestInheritedRows02.leaf185
theorem leaf185_accepted : BandTerminal leaf185.box := by
  apply band_pure_index 26 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

abbrev leaf188 := SparseHalfSuite.ForestInheritedRows02.leaf188
theorem leaf188_accepted : BandTerminal leaf188.box := by
  apply band_pure_index 27 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

abbrev leaf197 := SparseHalfSuite.ForestInheritedRows02.leaf197
theorem leaf197_accepted : BandTerminal leaf197.box := by
  apply band_pure_index 29 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

end SparseHalfSuite.BandForestInheritedRows02
#print axioms SparseHalfSuite.BandForestInheritedRows02.leaf179_accepted
#print axioms SparseHalfSuite.BandForestInheritedRows02.leaf185_accepted
#print axioms SparseHalfSuite.BandForestInheritedRows02.leaf188_accepted
#print axioms SparseHalfSuite.BandForestInheritedRows02.leaf197_accepted
