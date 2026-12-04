import Main_ForestInheritedIndex
namespace SparseHalfSuite.ForestInheritedRows01
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

def leaf103 : OuterRecord := ⟨(11113/25600), (22243/51200), (3/8), (1/2), (1/25), (2/47), (0), (1)⟩
theorem leaf103_accepted : recordedTerminal leaf103.box := by
  apply pure_index 14 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

def leaf109 : OuterRecord := ⟨(22209/51200), (11113/25600), (3/8), (1/2), (1/25), (2/47), (0), (1)⟩
theorem leaf109_accepted : recordedTerminal leaf109.box := by
  apply pure_index 16 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

def leaf112 : OuterRecord := ⟨(1387/3200), (22209/51200), (3/8), (1/2), (1/25), (2/47), (0), (1)⟩
theorem leaf112_accepted : recordedTerminal leaf112.box := by
  apply pure_index 17 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

def leaf133 : OuterRecord := ⟨(887/2048), (1387/3200), (3/8), (1/2), (1/25), (2/47), (0), (1)⟩
theorem leaf133_accepted : recordedTerminal leaf133.box := by
  apply pure_index 18 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

end SparseHalfSuite.ForestInheritedRows01
#print axioms SparseHalfSuite.ForestInheritedRows01.leaf103_accepted
#print axioms SparseHalfSuite.ForestInheritedRows01.leaf109_accepted
#print axioms SparseHalfSuite.ForestInheritedRows01.leaf112_accepted
#print axioms SparseHalfSuite.ForestInheritedRows01.leaf133_accepted
