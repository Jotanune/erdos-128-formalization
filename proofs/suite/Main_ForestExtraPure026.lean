import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure026
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(5191/12800), (83073/204800), (31/64), (63/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(2587/6400), (82801/204800), (1/2), (129/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf (.shore .leaf .leaf))) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))),
  (⟨(83039/204800), (5191/12800), (63/128), (127/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(83039/204800), (5191/12800), (31/64), (63/128), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(41511/102400), (83039/204800), (63/128), (127/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf (.shore .leaf .leaf))),
  (⟨(41511/102400), (83039/204800), (31/64), (63/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(16601/40960), (41511/102400), (31/64), (63/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(16601/40960), (41511/102400), (127/256), (255/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(16601/40960), (41511/102400), (63/128), (127/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(20747/51200), (16601/40960), (31/64), (63/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(20747/51200), (16601/40960), (127/256), (255/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(20747/51200), (16601/40960), (63/128), (127/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(82971/204800), (20747/51200), (31/64), (63/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(82971/204800), (20747/51200), (63/128), (127/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(41477/102400), (82971/204800), (31/64), (63/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(41477/102400), (82971/204800), (63/128), (127/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure026
#print axioms SparseHalfSuite.ExtraPure026.rows000_checked
#print axioms SparseHalfSuite.ExtraPure026.rows004_checked
#print axioms SparseHalfSuite.ExtraPure026.rows008_checked
#print axioms SparseHalfSuite.ExtraPure026.rows012_checked
#print axioms SparseHalfSuite.ExtraPure026.all_checked
