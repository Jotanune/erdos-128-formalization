import Main_ForestInheritedIndex
namespace SparseHalfSuite.ForestInheritedRows00
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

def leaf48 : OuterRecord := ⟨(2243/5120), (351/800), (1/4), (1/2), (1/25), (2/47), (0), (1)⟩
theorem leaf48_accepted : recordedTerminal leaf48.box := by
  apply pure_index 5 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

def leaf51 : OuterRecord := ⟨(5599/12800), (2243/5120), (1/4), (1/2), (1/25), (2/47), (0), (1)⟩
theorem leaf51_accepted : recordedTerminal leaf51.box := by
  apply pure_index 6 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

def leaf83 : OuterRecord := ⟨(1113/2560), (22277/51200), (3/8), (1/2), (1/25), (2/47), (0), (1)⟩
theorem leaf83_accepted : recordedTerminal leaf83.box := by
  apply pure_index 11 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

def leaf100 : OuterRecord := ⟨(22243/51200), (1113/2560), (3/8), (1/2), (1/25), (2/47), (0), (1)⟩
theorem leaf100_accepted : recordedTerminal leaf100.box := by
  apply pure_index 13 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

end SparseHalfSuite.ForestInheritedRows00
#print axioms SparseHalfSuite.ForestInheritedRows00.leaf48_accepted
#print axioms SparseHalfSuite.ForestInheritedRows00.leaf51_accepted
#print axioms SparseHalfSuite.ForestInheritedRows00.leaf83_accepted
#print axioms SparseHalfSuite.ForestInheritedRows00.leaf100_accepted
