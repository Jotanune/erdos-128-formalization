import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure033
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(81849/204800), (40933/102400), (1/2), (17/32), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(10229/25600), (81849/204800), (1/2), (17/32), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(16363/40960), (10229/25600), (1/2), (17/32), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(40899/102400), (16363/40960), (1/2), (17/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(81781/204800), (40899/102400), (1/2), (17/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(20441/51200), (81781/204800), (1/2), (17/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(81747/204800), (20441/51200), (1/2), (17/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(8173/20480), (81747/204800), (1/2), (17/32), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(81713/204800), (8173/20480), (1/2), (17/32), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(2553/6400), (81713/204800), (1/2), (17/32), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(10229/25600), (5123/12800), (0), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf))) (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf))))),
  (⟨(2553/6400), (10229/25600), (0), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf))) (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf)))))]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(81679/204800), (2553/6400), (1/2), (17/32), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(40831/102400), (81679/204800), (1/2), (17/32), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(16329/40960), (40831/102400), (1/2), (17/32), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure033
#print axioms SparseHalfSuite.ExtraPure033.rows000_checked
#print axioms SparseHalfSuite.ExtraPure033.rows004_checked
#print axioms SparseHalfSuite.ExtraPure033.rows008_checked
#print axioms SparseHalfSuite.ExtraPure033.rows012_checked
#print axioms SparseHalfSuite.ExtraPure033.all_checked
