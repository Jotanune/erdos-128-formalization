import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure017
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(8411/20480), (84127/204800), (121/256), (243/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(8411/20480), (84127/204800), (15/32), (121/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(8411/20480), (84127/204800), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(84093/204800), (8411/20480), (121/256), (243/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(84093/204800), (8411/20480), (15/32), (121/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(84093/204800), (8411/20480), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(21019/51200), (84093/204800), (121/256), (243/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(21019/51200), (84093/204800), (15/32), (121/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(168169/409600), (84093/204800), (243/512), (487/1024), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))),
  (⟨(21019/51200), (84093/204800), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(84059/204800), (21019/51200), (121/256), (243/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(84059/204800), (21019/51200), (15/32), (121/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(84059/204800), (21019/51200), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(42021/102400), (84059/204800), (121/256), (243/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(42021/102400), (84059/204800), (15/32), (121/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(42021/102400), (84059/204800), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows016: List (OuterRecord × PureTree) := [
  (⟨(3361/8192), (42021/102400), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows016_checked : rows016.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012 ++ rows016
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,rows016_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure017
#print axioms SparseHalfSuite.ExtraPure017.rows000_checked
#print axioms SparseHalfSuite.ExtraPure017.rows004_checked
#print axioms SparseHalfSuite.ExtraPure017.rows008_checked
#print axioms SparseHalfSuite.ExtraPure017.rows012_checked
#print axioms SparseHalfSuite.ExtraPure017.rows016_checked
#print axioms SparseHalfSuite.ExtraPure017.all_checked
