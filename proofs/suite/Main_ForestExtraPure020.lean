import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure020
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(41919/102400), (16771/40960), (61/128), (245/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(83821/204800), (41919/102400), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(20951/51200), (83821/204800), (61/128), (123/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))),
  (⟨(20951/51200), (83821/204800), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(83787/204800), (20951/51200), (61/128), (123/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(83787/204800), (20951/51200), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(8377/20480), (83787/204800), (61/128), (123/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(8377/20480), (83787/204800), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(83753/204800), (8377/20480), (61/128), (123/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(83753/204800), (8377/20480), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(10467/25600), (83753/204800), (61/128), (123/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(10467/25600), (83753/204800), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(83719/204800), (10467/25600), (61/128), (123/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(83719/204800), (10467/25600), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(41851/102400), (83719/204800), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure020
#print axioms SparseHalfSuite.ExtraPure020.rows000_checked
#print axioms SparseHalfSuite.ExtraPure020.rows004_checked
#print axioms SparseHalfSuite.ExtraPure020.rows008_checked
#print axioms SparseHalfSuite.ExtraPure020.rows012_checked
#print axioms SparseHalfSuite.ExtraPure020.all_checked
