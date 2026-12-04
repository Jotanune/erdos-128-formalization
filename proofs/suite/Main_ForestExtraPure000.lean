import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure000
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(8853/20480), (22141/51200), (3/8), (1/2), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(5531/12800), (8853/20480), (3/8), (1/2), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(44231/102400), (5531/12800), (3/8), (1/2), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(22073/51200), (44163/102400), (7/16), (1/2), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(44129/102400), (22073/51200), (7/16), (1/2), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(2757/6400), (44129/102400), (7/16), (1/2), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(8819/20480), (2757/6400), (7/16), (1/2), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(22039/51200), (8819/20480), (7/16), (1/2), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(44061/102400), (22039/51200), (7/16), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(11011/25600), (44061/102400), (7/16), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(44027/102400), (11011/25600), (7/16), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore .leaf .leaf))),
  (⟨(4401/10240), (44027/102400), (7/16), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(87357/204800), (43687/102400), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(4367/10240), (87357/204800), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(87323/204800), (4367/10240), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(43653/102400), (87323/204800), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows016: List (OuterRecord × PureTree) := [
  (⟨(87289/204800), (43653/102400), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(10909/25600), (87289/204800), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(17451/40960), (10909/25600), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(43619/102400), (17451/40960), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows016_checked : rows016.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows020: List (OuterRecord × PureTree) := [
  (⟨(87221/204800), (43619/102400), (7/16), (15/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows020_checked : rows020.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012 ++ rows016 ++ rows020
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,rows016_checked,rows020_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure000
#print axioms SparseHalfSuite.ExtraPure000.rows000_checked
#print axioms SparseHalfSuite.ExtraPure000.rows004_checked
#print axioms SparseHalfSuite.ExtraPure000.rows008_checked
#print axioms SparseHalfSuite.ExtraPure000.rows012_checked
#print axioms SparseHalfSuite.ExtraPure000.rows016_checked
#print axioms SparseHalfSuite.ExtraPure000.rows020_checked
#print axioms SparseHalfSuite.ExtraPure000.all_checked
