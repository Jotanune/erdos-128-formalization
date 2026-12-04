import Main_ForestBandIndex
import Main_ForestInheritedRows05
namespace SparseHalfSuite.BandForestInheritedRows05
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

abbrev leaf83086 := SparseHalfSuite.ForestInheritedRows05.leaf83086
theorem leaf83086_accepted : BandTerminal leaf83086.box := by
  apply band_neighbour_index 415 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

abbrev leaf109155 := SparseHalfSuite.ForestInheritedRows05.leaf109155
theorem leaf109155_accepted : BandTerminal leaf109155.box := by
  apply band_neighbour_index 547 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

abbrev leaf117211 := SparseHalfSuite.ForestInheritedRows05.leaf117211
theorem leaf117211_accepted : BandTerminal leaf117211.box := by
  apply band_neighbour_index 578 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

abbrev leaf118117 := SparseHalfSuite.ForestInheritedRows05.leaf118117
theorem leaf118117_accepted : BandTerminal leaf118117.box := by
  apply band_neighbour_index 582 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

end SparseHalfSuite.BandForestInheritedRows05
#print axioms SparseHalfSuite.BandForestInheritedRows05.leaf83086_accepted
#print axioms SparseHalfSuite.BandForestInheritedRows05.leaf109155_accepted
#print axioms SparseHalfSuite.BandForestInheritedRows05.leaf117211_accepted
#print axioms SparseHalfSuite.BandForestInheritedRows05.leaf118117_accepted
