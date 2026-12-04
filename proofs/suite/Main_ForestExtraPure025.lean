import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure025
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(3327/8192), (10399/25600), (31/64), (63/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf (.shore .leaf .leaf))),
  (⟨(41579/102400), (3327/8192), (31/64), (63/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(41579/102400), (3327/8192), (63/128), (253/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(83141/204800), (41579/102400), (31/64), (63/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(83141/204800), (41579/102400), (63/128), (253/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf (.shore .leaf .leaf)))),
  (⟨(20781/51200), (83141/204800), (31/64), (63/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(20781/51200), (83141/204800), (63/128), (253/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(83107/204800), (20781/51200), (31/64), (63/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(8309/20480), (83107/204800), (63/128), (127/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf (.shore .leaf .leaf))) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))),
  (⟨(8309/20480), (83107/204800), (31/64), (63/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(83073/204800), (8309/20480), (63/128), (127/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(83073/204800), (8309/20480), (31/64), (63/128), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(5191/12800), (83073/204800), (63/128), (127/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure025
#print axioms SparseHalfSuite.ExtraPure025.rows000_checked
#print axioms SparseHalfSuite.ExtraPure025.rows004_checked
#print axioms SparseHalfSuite.ExtraPure025.rows008_checked
#print axioms SparseHalfSuite.ExtraPure025.rows012_checked
#print axioms SparseHalfSuite.ExtraPure025.all_checked
