import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure006
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(5327/12800), (85249/204800), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(17043/40960), (5327/12800), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf (.shore .leaf .leaf))))),
  (⟨(17043/40960), (5327/12800), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(42599/102400), (17043/40960), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(42599/102400), (17043/40960), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(85181/204800), (42599/102400), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(85181/204800), (42599/102400), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(21291/51200), (85181/204800), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(21291/51200), (85181/204800), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(85147/204800), (21291/51200), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(85147/204800), (21291/51200), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(8513/20480), (85147/204800), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf (.shore .leaf .leaf))))]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(8513/20480), (85147/204800), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure006
#print axioms SparseHalfSuite.ExtraPure006.rows000_checked
#print axioms SparseHalfSuite.ExtraPure006.rows004_checked
#print axioms SparseHalfSuite.ExtraPure006.rows008_checked
#print axioms SparseHalfSuite.ExtraPure006.rows012_checked
#print axioms SparseHalfSuite.ExtraPure006.all_checked
