import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure018
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(10501/25600), (3361/8192), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))),
  (⟨(10501/25600), (3361/8192), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(83991/204800), (10501/25600), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(83991/204800), (10501/25600), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(41987/102400), (83991/204800), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(41987/102400), (83991/204800), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(83957/204800), (41987/102400), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(4197/10240), (83957/204800), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(83923/204800), (4197/10240), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(41953/102400), (83923/204800), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf (.shore .leaf .leaf)))]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure018
#print axioms SparseHalfSuite.ExtraPure018.rows000_checked
#print axioms SparseHalfSuite.ExtraPure018.rows004_checked
#print axioms SparseHalfSuite.ExtraPure018.rows008_checked
#print axioms SparseHalfSuite.ExtraPure018.all_checked
