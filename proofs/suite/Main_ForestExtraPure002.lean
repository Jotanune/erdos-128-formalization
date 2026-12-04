import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure002
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(8581/20480), (21461/51200), (3/8), (7/16), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(5361/12800), (8581/20480), (3/8), (7/16), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(2141/5120), (171297/409600), (29/64), (117/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(85623/204800), (2141/5120), (117/256), (235/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(85623/204800), (2141/5120), (29/64), (117/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(85623/204800), (2141/5120), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(42803/102400), (85623/204800), (117/256), (235/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))),
  (⟨(42803/102400), (85623/204800), (29/64), (117/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(42803/102400), (85623/204800), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure002
#print axioms SparseHalfSuite.ExtraPure002.rows000_checked
#print axioms SparseHalfSuite.ExtraPure002.rows004_checked
#print axioms SparseHalfSuite.ExtraPure002.rows008_checked
#print axioms SparseHalfSuite.ExtraPure002.all_checked
