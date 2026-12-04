import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure032
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(82087/204800), (10263/25600), (33/64), (67/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(8207/20480), (82087/204800), (33/64), (67/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(82053/204800), (8207/20480), (33/64), (67/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf (.shore .leaf .leaf))),
  (⟨(20509/51200), (82053/204800), (33/64), (67/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(82019/204800), (20509/51200), (33/64), (67/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(41001/102400), (82019/204800), (33/64), (67/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(16397/40960), (41001/102400), (33/64), (67/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(5123/12800), (16397/40960), (33/64), (67/128), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(10263/25600), (257/640), (0), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf))) (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf))))),
  (⟨(5123/12800), (10263/25600), (0), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf))) (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf))))),
  (⟨(81951/204800), (5123/12800), (33/64), (67/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(40967/102400), (81951/204800), (33/64), (67/128), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(81917/204800), (40967/102400), (33/64), (67/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(819/2048), (81917/204800), (33/64), (67/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(81883/204800), (819/2048), (33/64), (67/128), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure032
#print axioms SparseHalfSuite.ExtraPure032.rows000_checked
#print axioms SparseHalfSuite.ExtraPure032.rows004_checked
#print axioms SparseHalfSuite.ExtraPure032.rows008_checked
#print axioms SparseHalfSuite.ExtraPure032.rows012_checked
#print axioms SparseHalfSuite.ExtraPure032.all_checked
