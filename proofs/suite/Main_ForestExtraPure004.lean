import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure004
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(42769/102400), (17111/40960), (117/256), (235/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(42769/102400), (17111/40960), (29/64), (117/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(42769/102400), (17111/40960), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(85521/204800), (42769/102400), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(85521/204800), (42769/102400), (29/64), (117/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf (.shore .leaf .leaf))),
  (⟨(167/400), (85521/204800), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(167/400), (85521/204800), (29/64), (117/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(85487/204800), (167/400), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(85487/204800), (167/400), (117/256), (235/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(85487/204800), (167/400), (29/64), (117/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(8547/20480), (85487/204800), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(8547/20480), (85487/204800), (117/256), (235/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(8547/20480), (85487/204800), (29/64), (117/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(85453/204800), (8547/20480), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(85453/204800), (8547/20480), (29/64), (117/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(21359/51200), (85453/204800), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows016: List (OuterRecord × PureTree) := [
  (⟨(21359/51200), (85453/204800), (29/64), (117/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(85419/204800), (21359/51200), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(85419/204800), (21359/51200), (117/256), (235/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))]
theorem rows016_checked : rows016.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012 ++ rows016
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,rows016_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure004
#print axioms SparseHalfSuite.ExtraPure004.rows000_checked
#print axioms SparseHalfSuite.ExtraPure004.rows004_checked
#print axioms SparseHalfSuite.ExtraPure004.rows008_checked
#print axioms SparseHalfSuite.ExtraPure004.rows012_checked
#print axioms SparseHalfSuite.ExtraPure004.rows016_checked
#print axioms SparseHalfSuite.ExtraPure004.all_checked
