import Main_ForestInheritedIndex
namespace SparseHalfSuite.ForestInheritedRows03
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

def leaf29187 : OuterRecord := ⟨(685273/1638400), (68529/163840), (1/2), (129/256), (1/25), (2/47), (7/16), (15/32)⟩
theorem leaf29187_accepted : recordedTerminal leaf29187.box := by
  apply neighbour_index 162 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

def leaf29240 : OuterRecord := ⟨(85657/204800), (685273/1638400), (1/2), (129/256), (1/25), (2/47), (7/16), (15/32)⟩
theorem leaf29240_accepted : recordedTerminal leaf29240.box := by
  apply neighbour_index 164 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

def leaf29328 : OuterRecord := ⟨(685239/1638400), (85657/204800), (1/2), (129/256), (1/25), (2/47), (7/16), (15/32)⟩
theorem leaf29328_accepted : recordedTerminal leaf29328.box := by
  apply neighbour_index 166 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

def leaf58842 : OuterRecord := ⟨(341931/819200), (683879/1638400), (65/128), (131/256), (1/25), (2/47), (7/16), (15/32)⟩
theorem leaf58842_accepted : recordedTerminal leaf58842.box := by
  apply neighbour_index 311 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

end SparseHalfSuite.ForestInheritedRows03
#print axioms SparseHalfSuite.ForestInheritedRows03.leaf29187_accepted
#print axioms SparseHalfSuite.ForestInheritedRows03.leaf29240_accepted
#print axioms SparseHalfSuite.ForestInheritedRows03.leaf29328_accepted
#print axioms SparseHalfSuite.ForestInheritedRows03.leaf58842_accepted
