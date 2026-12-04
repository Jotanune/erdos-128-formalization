import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure016
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(21053/51200), (84229/204800), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(16839/40960), (21053/51200), (15/32), (121/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf (.shore .leaf .leaf)))),
  (⟨(16839/40960), (168407/409600), (121/256), (485/1024), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(16839/40960), (21053/51200), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(42089/102400), (16839/40960), (15/32), (121/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(42089/102400), (16839/40960), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(84161/204800), (42089/102400), (15/32), (121/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(84161/204800), (42089/102400), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(5259/12800), (84161/204800), (15/32), (121/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(5259/12800), (84161/204800), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(84127/204800), (5259/12800), (121/256), (243/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))),
  (⟨(84127/204800), (5259/12800), (15/32), (121/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf (.shore .leaf .leaf)))]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(84127/204800), (5259/12800), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure016
#print axioms SparseHalfSuite.ExtraPure016.rows000_checked
#print axioms SparseHalfSuite.ExtraPure016.rows004_checked
#print axioms SparseHalfSuite.ExtraPure016.rows008_checked
#print axioms SparseHalfSuite.ExtraPure016.rows012_checked
#print axioms SparseHalfSuite.ExtraPure016.all_checked
