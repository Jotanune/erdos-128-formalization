import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure027
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(2073/5120), (82937/204800), (7/16), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(41443/102400), (2073/5120), (7/16), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(20713/51200), (41443/102400), (3/8), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf (.shore .leaf .leaf)))),
  (⟨(2587/6400), (20713/51200), (3/8), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(82767/204800), (2587/6400), (1/2), (129/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(1655/4096), (82767/204800), (1/2), (129/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(82733/204800), (1655/4096), (1/2), (129/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(20679/51200), (82733/204800), (1/2), (129/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf (.shore .leaf .leaf)))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(82699/204800), (20679/51200), (1/2), (129/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure027
#print axioms SparseHalfSuite.ExtraPure027.rows000_checked
#print axioms SparseHalfSuite.ExtraPure027.rows004_checked
#print axioms SparseHalfSuite.ExtraPure027.rows008_checked
#print axioms SparseHalfSuite.ExtraPure027.all_checked
