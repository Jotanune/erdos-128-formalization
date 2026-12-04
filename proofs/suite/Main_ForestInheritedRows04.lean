import Main_ForestInheritedIndex
namespace SparseHalfSuite.ForestInheritedRows04
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

def leaf59034 : OuterRecord := ⟨(136769/327680), (341931/819200), (65/128), (131/256), (1/25), (2/47), (7/16), (15/32)⟩
theorem leaf59034_accepted : recordedTerminal leaf59034.box := by
  apply neighbour_index 312 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

def leaf59085 : OuterRecord := ⟨(170957/409600), (136769/327680), (65/128), (131/256), (1/25), (2/47), (7/16), (15/32)⟩
theorem leaf59085_accepted : recordedTerminal leaf59085.box := by
  apply neighbour_index 313 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

def leaf79991 : OuterRecord := ⟨(10637/25600), (85113/204800), (17/32), (9/16), (1/25), (2/47), (59/128), (15/32)⟩
theorem leaf79991_accepted : recordedTerminal leaf79991.box := by
  apply neighbour_index 400 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

def leaf80331 : OuterRecord := ⟨(85079/204800), (10637/25600), (17/32), (9/16), (1/25), (2/47), (59/128), (15/32)⟩
theorem leaf80331_accepted : recordedTerminal leaf80331.box := by
  apply neighbour_index 403 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

end SparseHalfSuite.ForestInheritedRows04
#print axioms SparseHalfSuite.ForestInheritedRows04.leaf59034_accepted
#print axioms SparseHalfSuite.ForestInheritedRows04.leaf59085_accepted
#print axioms SparseHalfSuite.ForestInheritedRows04.leaf79991_accepted
#print axioms SparseHalfSuite.ForestInheritedRows04.leaf80331_accepted
