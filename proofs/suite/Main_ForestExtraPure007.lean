import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure007
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(85113/204800), (8513/20480), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(85113/204800), (8513/20480), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(10637/25600), (85113/204800), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(10637/25600), (85113/204800), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(85079/204800), (10637/25600), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(85079/204800), (10637/25600), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(42531/102400), (85079/204800), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(42531/102400), (85079/204800), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(17009/40960), (42531/102400), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(17009/40960), (42531/102400), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(21257/51200), (17009/40960), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(85011/204800), (21257/51200), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(85011/204800), (21257/51200), (59/128), (237/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))),
  (⟨(42497/102400), (85011/204800), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure007
#print axioms SparseHalfSuite.ExtraPure007.rows000_checked
#print axioms SparseHalfSuite.ExtraPure007.rows004_checked
#print axioms SparseHalfSuite.ExtraPure007.rows008_checked
#print axioms SparseHalfSuite.ExtraPure007.rows012_checked
#print axioms SparseHalfSuite.ExtraPure007.all_checked
