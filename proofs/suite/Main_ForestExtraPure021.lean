import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure021
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(41851/102400), (83719/204800), (123/256), (247/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf (.shore .leaf .leaf))) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))),
  (⟨(41851/102400), (83719/204800), (61/128), (123/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(16737/40960), (41851/102400), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(16737/40960), (41851/102400), (123/256), (247/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(16737/40960), (41851/102400), (61/128), (123/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(20917/51200), (16737/40960), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(20917/51200), (16737/40960), (123/256), (247/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf (.shore .leaf .leaf)))),
  (⟨(20917/51200), (16737/40960), (61/128), (123/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(83651/204800), (20917/51200), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(83651/204800), (20917/51200), (123/256), (247/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(83651/204800), (20917/51200), (61/128), (123/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(41817/102400), (83651/204800), (15/32), (61/128), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(41817/102400), (83651/204800), (123/256), (247/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(41817/102400), (83651/204800), (61/128), (123/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure021
#print axioms SparseHalfSuite.ExtraPure021.rows000_checked
#print axioms SparseHalfSuite.ExtraPure021.rows004_checked
#print axioms SparseHalfSuite.ExtraPure021.rows008_checked
#print axioms SparseHalfSuite.ExtraPure021.rows012_checked
#print axioms SparseHalfSuite.ExtraPure021.all_checked
