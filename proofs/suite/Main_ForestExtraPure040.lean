import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure040
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(9787/25600), (7833/20480), (5/8), (11/16), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf))) (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf))))),
  (⟨(39131/102400), (9787/25600), (5/8), (11/16), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf))) (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf))))),
  (⟨(19557/51200), (39131/102400), (5/8), (11/16), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf))) (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)))))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure040
#print axioms SparseHalfSuite.ExtraPure040.rows000_checked
#print axioms SparseHalfSuite.ExtraPure040.all_checked
