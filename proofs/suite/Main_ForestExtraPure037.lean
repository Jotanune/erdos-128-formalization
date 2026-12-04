import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure037
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(39743/102400), (79503/204800), (9/16), (5/8), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(79469/204800), (39743/102400), (9/16), (5/8), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(19863/51200), (79469/204800), (9/16), (5/8), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(15887/40960), (19863/51200), (9/16), (5/8), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(39709/102400), (15887/40960), (9/16), (5/8), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(9923/25600), (39709/102400), (1/2), (5/8), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf))) (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf))))),
  (⟨(1587/4096), (9923/25600), (1/2), (5/8), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf))) (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf))))),
  (⟨(19829/51200), (1587/4096), (1/2), (5/8), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf))) (.shore (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)) (.shore (.energy .leaf .leaf) (.energy .leaf .leaf)))))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure037
#print axioms SparseHalfSuite.ExtraPure037.rows000_checked
#print axioms SparseHalfSuite.ExtraPure037.rows004_checked
#print axioms SparseHalfSuite.ExtraPure037.all_checked
