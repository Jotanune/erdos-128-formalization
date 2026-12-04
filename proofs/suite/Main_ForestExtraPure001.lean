import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure001
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(21801/51200), (87221/204800), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(87187/204800), (21801/51200), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) .leaf)),
  (⟨(8717/20480), (87187/204800), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(87153/204800), (8717/20480), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(2723/6400), (87153/204800), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(87119/204800), (2723/6400), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(43551/102400), (87119/204800), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) .leaf) (.shore .leaf .leaf))),
  (⟨(17417/40960), (43551/102400), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(21767/51200), (17417/40960), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(87051/204800), (21767/51200), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))) (.shore (.shore (.shore .leaf .leaf) .leaf) (.shore .leaf .leaf)))),
  (⟨(21461/51200), (42939/102400), (3/8), (7/16), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure001
#print axioms SparseHalfSuite.ExtraPure001.rows000_checked
#print axioms SparseHalfSuite.ExtraPure001.rows004_checked
#print axioms SparseHalfSuite.ExtraPure001.rows008_checked
#print axioms SparseHalfSuite.ExtraPure001.all_checked
