import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure023
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(83481/204800), (41749/102400), (31/64), (249/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf (.shore .leaf .leaf)))),
  (⟨(10433/25600), (83481/204800), (15/32), (31/64), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(10433/25600), (83481/204800), (31/64), (249/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(83447/204800), (10433/25600), (15/32), (31/64), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(83447/204800), (10433/25600), (31/64), (249/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(8343/20480), (83447/204800), (15/32), (31/64), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(83413/204800), (8343/20480), (15/32), (31/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(83413/204800), (8343/20480), (31/64), (125/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(20849/51200), (83413/204800), (15/32), (31/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(20849/51200), (83413/204800), (31/64), (125/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(83379/204800), (20849/51200), (15/32), (31/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(83379/204800), (20849/51200), (31/64), (125/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(41681/102400), (83379/204800), (31/64), (125/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(41681/102400), (83379/204800), (15/32), (31/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(16669/40960), (41681/102400), (15/32), (31/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(16669/40960), (41681/102400), (31/64), (125/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf (.shore .leaf .leaf)))]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows016: List (OuterRecord × PureTree) := [
  (⟨(651/1600), (16669/40960), (15/32), (31/64), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows016_checked : rows016.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012 ++ rows016
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,rows016_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure023
#print axioms SparseHalfSuite.ExtraPure023.rows000_checked
#print axioms SparseHalfSuite.ExtraPure023.rows004_checked
#print axioms SparseHalfSuite.ExtraPure023.rows008_checked
#print axioms SparseHalfSuite.ExtraPure023.rows012_checked
#print axioms SparseHalfSuite.ExtraPure023.rows016_checked
#print axioms SparseHalfSuite.ExtraPure023.all_checked
