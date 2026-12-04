import Main_ForestBandIndex
import Main_ForestInheritedRows01
namespace SparseHalfSuite.BandForestInheritedRows01
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

abbrev leaf103 := SparseHalfSuite.ForestInheritedRows01.leaf103
theorem leaf103_accepted : BandTerminal leaf103.box := by
  apply band_pure_index 14 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

abbrev leaf109 := SparseHalfSuite.ForestInheritedRows01.leaf109
theorem leaf109_accepted : BandTerminal leaf109.box := by
  apply band_pure_index 16 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

abbrev leaf112 := SparseHalfSuite.ForestInheritedRows01.leaf112
theorem leaf112_accepted : BandTerminal leaf112.box := by
  apply band_pure_index 17 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

abbrev leaf133 := SparseHalfSuite.ForestInheritedRows01.leaf133
theorem leaf133_accepted : BandTerminal leaf133.box := by
  apply band_pure_index 18 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

end SparseHalfSuite.BandForestInheritedRows01
#print axioms SparseHalfSuite.BandForestInheritedRows01.leaf103_accepted
#print axioms SparseHalfSuite.BandForestInheritedRows01.leaf109_accepted
#print axioms SparseHalfSuite.BandForestInheritedRows01.leaf112_accepted
#print axioms SparseHalfSuite.BandForestInheritedRows01.leaf133_accepted
