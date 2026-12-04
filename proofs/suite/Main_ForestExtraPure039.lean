import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure039
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(19761/51200), (9889/25600), (1/2), (5/8), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf))) (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf))))),
  (⟨(617/1600), (19761/51200), (1/2), (5/8), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf))) (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf))))),
  (⟨(7833/20480), (19591/51200), (5/8), (11/16), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf))) (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)))))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure039
#print axioms SparseHalfSuite.ExtraPure039.rows000_checked
#print axioms SparseHalfSuite.ExtraPure039.all_checked
