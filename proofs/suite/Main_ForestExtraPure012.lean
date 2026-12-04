import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure012
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(84603/204800), (169223/409600), (239/512), (479/1024), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))),
  (⟨(42293/102400), (84603/204800), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(42293/102400), (84603/204800), (119/256), (239/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(42293/102400), (84603/204800), (59/128), (119/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(84569/204800), (42293/102400), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(84569/204800), (42293/102400), (119/256), (239/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(84569/204800), (42293/102400), (59/128), (119/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(10569/25600), (84569/204800), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(10569/25600), (84569/204800), (119/256), (239/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(10569/25600), (84569/204800), (59/128), (119/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(16907/40960), (10569/25600), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(16907/40960), (10569/25600), (59/128), (119/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(84501/204800), (42259/102400), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf (.shore .leaf .leaf))) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))))]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure012
#print axioms SparseHalfSuite.ExtraPure012.rows000_checked
#print axioms SparseHalfSuite.ExtraPure012.rows004_checked
#print axioms SparseHalfSuite.ExtraPure012.rows008_checked
#print axioms SparseHalfSuite.ExtraPure012.rows012_checked
#print axioms SparseHalfSuite.ExtraPure012.all_checked
