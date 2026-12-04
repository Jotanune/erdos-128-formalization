import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure008
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(42497/102400), (85011/204800), (59/128), (237/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))),
  (⟨(84977/204800), (42497/102400), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(84977/204800), (42497/102400), (59/128), (237/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(531/1280), (84977/204800), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(531/1280), (84977/204800), (59/128), (237/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(84943/204800), (531/1280), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(84943/204800), (531/1280), (59/128), (237/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(42463/102400), (84943/204800), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(42463/102400), (84943/204800), (59/128), (237/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(84909/204800), (42463/102400), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(84909/204800), (42463/102400), (59/128), (237/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure008
#print axioms SparseHalfSuite.ExtraPure008.rows000_checked
#print axioms SparseHalfSuite.ExtraPure008.rows004_checked
#print axioms SparseHalfSuite.ExtraPure008.rows008_checked
#print axioms SparseHalfSuite.ExtraPure008.all_checked
