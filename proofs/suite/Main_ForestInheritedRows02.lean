import Main_ForestInheritedIndex
namespace SparseHalfSuite.ForestInheritedRows02
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

def leaf179 : OuterRecord := ⟨(22107/51200), (44231/102400), (7/16), (1/2), (1/25), (2/47), (0), (1)⟩
theorem leaf179_accepted : recordedTerminal leaf179.box := by
  apply pure_index 24 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

def leaf185 : OuterRecord := ⟨(44197/102400), (22107/51200), (7/16), (1/2), (1/25), (2/47), (0), (1)⟩
theorem leaf185_accepted : recordedTerminal leaf185.box := by
  apply pure_index 26 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

def leaf188 : OuterRecord := ⟨(2209/5120), (44197/102400), (7/16), (1/2), (1/25), (2/47), (0), (1)⟩
theorem leaf188_accepted : recordedTerminal leaf188.box := by
  apply pure_index 27 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

def leaf197 : OuterRecord := ⟨(44163/102400), (2209/5120), (7/16), (1/2), (1/25), (2/47), (0), (1)⟩
theorem leaf197_accepted : recordedTerminal leaf197.box := by
  apply pure_index 29 (by decide +kernel)
  intro j;fin_cases j <;> decide +kernel

end SparseHalfSuite.ForestInheritedRows02
#print axioms SparseHalfSuite.ForestInheritedRows02.leaf179_accepted
#print axioms SparseHalfSuite.ForestInheritedRows02.leaf185_accepted
#print axioms SparseHalfSuite.ForestInheritedRows02.leaf188_accepted
#print axioms SparseHalfSuite.ForestInheritedRows02.leaf197_accepted
