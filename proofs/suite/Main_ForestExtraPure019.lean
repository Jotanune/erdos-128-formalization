import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure019
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(41953/102400), (83923/204800), (61/128), (245/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))),
  (⟨(83889/204800), (41953/102400), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(83889/204800), (41953/102400), (61/128), (245/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(2621/6400), (83889/204800), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(2621/6400), (83889/204800), (61/128), (245/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(2621/6400), (167761/409600), (245/512), (491/1024), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf (.shore .leaf .leaf))) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))),
  (⟨(16771/40960), (2621/6400), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(16771/40960), (2621/6400), (61/128), (245/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(41919/102400), (16771/40960), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure019
#print axioms SparseHalfSuite.ExtraPure019.rows000_checked
#print axioms SparseHalfSuite.ExtraPure019.rows004_checked
#print axioms SparseHalfSuite.ExtraPure019.rows008_checked
#print axioms SparseHalfSuite.ExtraPure019.all_checked
