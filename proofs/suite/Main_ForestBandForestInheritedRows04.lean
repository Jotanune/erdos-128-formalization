import Main_ForestBandIndex
import Main_ForestInheritedRows04
namespace SparseHalfSuite.BandForestInheritedRows04
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

abbrev leaf59034 := SparseHalfSuite.ForestInheritedRows04.leaf59034
theorem leaf59034_accepted : BandTerminal leaf59034.box := by
  apply band_neighbour_index 312 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

abbrev leaf59085 := SparseHalfSuite.ForestInheritedRows04.leaf59085
theorem leaf59085_accepted : BandTerminal leaf59085.box := by
  apply band_neighbour_index 313 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

abbrev leaf79991 := SparseHalfSuite.ForestInheritedRows04.leaf79991
theorem leaf79991_accepted : BandTerminal leaf79991.box := by
  apply band_neighbour_index 400 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

abbrev leaf80331 := SparseHalfSuite.ForestInheritedRows04.leaf80331
theorem leaf80331_accepted : BandTerminal leaf80331.box := by
  apply band_neighbour_index 403 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

end SparseHalfSuite.BandForestInheritedRows04
#print axioms SparseHalfSuite.BandForestInheritedRows04.leaf59034_accepted
#print axioms SparseHalfSuite.BandForestInheritedRows04.leaf59085_accepted
#print axioms SparseHalfSuite.BandForestInheritedRows04.leaf79991_accepted
#print axioms SparseHalfSuite.BandForestInheritedRows04.leaf80331_accepted
