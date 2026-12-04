import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure024
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(651/1600), (16669/40960), (125/256), (251/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(651/1600), (16669/40960), (31/64), (125/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(83311/204800), (651/1600), (15/32), (31/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(83311/204800), (651/1600), (125/256), (251/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(83311/204800), (651/1600), (31/64), (125/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(41647/102400), (83311/204800), (15/32), (31/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(41647/102400), (83311/204800), (125/256), (251/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(41647/102400), (83311/204800), (31/64), (125/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(83277/204800), (41647/102400), (15/32), (31/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(83277/204800), (41647/102400), (125/256), (251/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(83277/204800), (41647/102400), (31/64), (125/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(4163/10240), (83277/204800), (15/32), (31/64), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(83243/204800), (4163/10240), (31/64), (63/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(41613/102400), (83243/204800), (31/64), (63/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(83209/204800), (41613/102400), (31/64), (63/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(10399/25600), (83209/204800), (31/64), (63/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure024
#print axioms SparseHalfSuite.ExtraPure024.rows000_checked
#print axioms SparseHalfSuite.ExtraPure024.rows004_checked
#print axioms SparseHalfSuite.ExtraPure024.rows008_checked
#print axioms SparseHalfSuite.ExtraPure024.rows012_checked
#print axioms SparseHalfSuite.ExtraPure024.all_checked
