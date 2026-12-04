import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure003
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(85589/204800), (42803/102400), (117/256), (235/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))),
  (⟨(85589/204800), (42803/102400), (29/64), (117/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(85589/204800), (42803/102400), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(21393/51200), (85589/204800), (117/256), (235/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf (.shore .leaf .leaf))) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(21393/51200), (85589/204800), (29/64), (117/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(21393/51200), (85589/204800), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(17111/40960), (21393/51200), (117/256), (235/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(17111/40960), (21393/51200), (29/64), (117/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(17111/40960), (21393/51200), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure003
#print axioms SparseHalfSuite.ExtraPure003.rows000_checked
#print axioms SparseHalfSuite.ExtraPure003.rows004_checked
#print axioms SparseHalfSuite.ExtraPure003.rows008_checked
#print axioms SparseHalfSuite.ExtraPure003.all_checked
