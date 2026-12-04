import Main_ForestBandIndex
import Main_ForestInheritedRows03
namespace SparseHalfSuite.BandForestInheritedRows03
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

abbrev leaf29187 := SparseHalfSuite.ForestInheritedRows03.leaf29187
theorem leaf29187_accepted : BandTerminal leaf29187.box := by
  apply band_neighbour_index 162 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

abbrev leaf29240 := SparseHalfSuite.ForestInheritedRows03.leaf29240
theorem leaf29240_accepted : BandTerminal leaf29240.box := by
  apply band_neighbour_index 164 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

abbrev leaf29328 := SparseHalfSuite.ForestInheritedRows03.leaf29328
theorem leaf29328_accepted : BandTerminal leaf29328.box := by
  apply band_neighbour_index 166 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

abbrev leaf58842 := SparseHalfSuite.ForestInheritedRows03.leaf58842
theorem leaf58842_accepted : BandTerminal leaf58842.box := by
  apply band_neighbour_index 311 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

end SparseHalfSuite.BandForestInheritedRows03
#print axioms SparseHalfSuite.BandForestInheritedRows03.leaf29187_accepted
#print axioms SparseHalfSuite.BandForestInheritedRows03.leaf29240_accepted
#print axioms SparseHalfSuite.BandForestInheritedRows03.leaf29328_accepted
#print axioms SparseHalfSuite.BandForestInheritedRows03.leaf58842_accepted
