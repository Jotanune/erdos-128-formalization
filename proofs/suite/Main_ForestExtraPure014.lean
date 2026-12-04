import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure014
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(42191/102400), (84399/204800), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(16873/40960), (42191/102400), (15/32), (241/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))),
  (⟨(16873/40960), (42191/102400), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf (.shore .leaf .leaf))),
  (⟨(21087/51200), (16873/40960), (15/32), (241/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(21087/51200), (16873/40960), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(84331/204800), (21087/51200), (15/32), (241/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(84331/204800), (168679/409600), (241/512), (483/1024), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))),
  (⟨(84331/204800), (21087/51200), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure014
#print axioms SparseHalfSuite.ExtraPure014.rows000_checked
#print axioms SparseHalfSuite.ExtraPure014.rows004_checked
#print axioms SparseHalfSuite.ExtraPure014.all_checked
