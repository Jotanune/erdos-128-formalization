import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure015
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(42157/102400), (84331/204800), (15/32), (241/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(42157/102400), (84331/204800), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(84297/204800), (42157/102400), (15/32), (241/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(84297/204800), (42157/102400), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(2107/5120), (84297/204800), (15/32), (241/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(2107/5120), (84297/204800), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(84263/204800), (2107/5120), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(42123/102400), (84263/204800), (15/32), (121/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(42123/102400), (84263/204800), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(84229/204800), (42123/102400), (15/32), (121/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(84229/204800), (42123/102400), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(21053/51200), (84229/204800), (15/32), (121/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure015
#print axioms SparseHalfSuite.ExtraPure015.rows000_checked
#print axioms SparseHalfSuite.ExtraPure015.rows004_checked
#print axioms SparseHalfSuite.ExtraPure015.rows008_checked
#print axioms SparseHalfSuite.ExtraPure015.all_checked
