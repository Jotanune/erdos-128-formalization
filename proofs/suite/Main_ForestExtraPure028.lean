import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure028
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(82631/204800), (10331/25600), (1/2), (65/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf (.shore .leaf .leaf))))),
  (⟨(41307/102400), (82631/204800), (1/2), (65/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf (.shore .leaf .leaf)))),
  (⟨(82597/204800), (41307/102400), (1/2), (65/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(4129/10240), (82597/204800), (1/2), (65/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf (.shore .leaf .leaf)))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(82563/204800), (4129/10240), (1/2), (65/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(41273/102400), (82563/204800), (1/2), (65/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(82529/204800), (41273/102400), (1/2), (65/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(5157/12800), (82529/204800), (1/2), (65/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(20679/51200), (2587/6400), (3/8), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(10331/25600), (20679/51200), (1/4), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf))) (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)))))]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure028
#print axioms SparseHalfSuite.ExtraPure028.rows000_checked
#print axioms SparseHalfSuite.ExtraPure028.rows004_checked
#print axioms SparseHalfSuite.ExtraPure028.rows008_checked
#print axioms SparseHalfSuite.ExtraPure028.all_checked
