import Main_ForestInheritedIndex
namespace SparseHalfSuite.ForestInheritedRows05
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

def leaf83086 : OuterRecord := ⟨(8513/20480), (85147/204800), (15/32), (31/64), (1/25), (2/47), (59/128), (119/256)⟩
theorem leaf83086_accepted : recordedTerminal leaf83086.box := by
  apply neighbour_index 415 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

def leaf109155 : OuterRecord := ⟨(84229/204800), (42123/102400), (1/2), (33/64), (1/25), (2/47), (59/128), (119/256)⟩
theorem leaf109155_accepted : recordedTerminal leaf109155.box := by
  apply neighbour_index 547 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

def leaf117211 : OuterRecord := ⟨(42021/102400), (84059/204800), (9/16), (19/32), (1/25), (2/47), (59/128), (15/32)⟩
theorem leaf117211_accepted : recordedTerminal leaf117211.box := by
  apply neighbour_index 578 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

def leaf118117 : OuterRecord := ⟨(3361/8192), (42021/102400), (9/16), (19/32), (1/25), (2/47), (59/128), (15/32)⟩
theorem leaf118117_accepted : recordedTerminal leaf118117.box := by
  apply neighbour_index 582 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

end SparseHalfSuite.ForestInheritedRows05
#print axioms SparseHalfSuite.ForestInheritedRows05.leaf83086_accepted
#print axioms SparseHalfSuite.ForestInheritedRows05.leaf109155_accepted
#print axioms SparseHalfSuite.ForestInheritedRows05.leaf117211_accepted
#print axioms SparseHalfSuite.ForestInheritedRows05.leaf118117_accepted
