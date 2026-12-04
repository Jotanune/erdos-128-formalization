import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure031
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(10297/25600), (5157/12800), (1/4), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf))) (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf))))),
  (⟨(257/640), (10297/25600), (1/4), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf))) (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf))))),
  (⟨(82223/204800), (257/640), (1/2), (33/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(41103/102400), (82223/204800), (1/2), (33/64), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(82189/204800), (41103/102400), (1/2), (33/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(20543/51200), (82189/204800), (1/2), (33/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(16431/40960), (20543/51200), (1/2), (33/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(41069/102400), (16431/40960), (1/2), (33/64), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(82121/204800), (41069/102400), (1/2), (33/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(10263/25600), (82121/204800), (33/64), (67/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))))]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure031
#print axioms SparseHalfSuite.ExtraPure031.rows000_checked
#print axioms SparseHalfSuite.ExtraPure031.rows004_checked
#print axioms SparseHalfSuite.ExtraPure031.rows008_checked
#print axioms SparseHalfSuite.ExtraPure031.all_checked
