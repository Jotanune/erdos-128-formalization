import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure010
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(8479/20480), (84807/204800), (59/128), (119/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(8479/20480), (84807/204800), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(84773/204800), (8479/20480), (59/128), (119/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(84773/204800), (8479/20480), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(21189/51200), (84773/204800), (59/128), (119/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(21189/51200), (84773/204800), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(84739/204800), (21189/51200), (59/128), (119/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(84739/204800), (21189/51200), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(42361/102400), (84739/204800), (59/128), (119/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(42361/102400), (84739/204800), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(16941/40960), (42361/102400), (59/128), (119/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(16941/40960), (42361/102400), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(5293/12800), (16941/40960), (59/128), (119/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(5293/12800), (16941/40960), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(84671/204800), (5293/12800), (59/128), (119/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(84671/204800), (5293/12800), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure010
#print axioms SparseHalfSuite.ExtraPure010.rows000_checked
#print axioms SparseHalfSuite.ExtraPure010.rows004_checked
#print axioms SparseHalfSuite.ExtraPure010.rows008_checked
#print axioms SparseHalfSuite.ExtraPure010.rows012_checked
#print axioms SparseHalfSuite.ExtraPure010.all_checked
