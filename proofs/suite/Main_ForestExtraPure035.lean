import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure035
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(20237/51200), (16193/40960), (17/32), (9/16), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(80931/204800), (20237/51200), (17/32), (9/16), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(40457/102400), (80931/204800), (17/32), (9/16), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(80897/204800), (40457/102400), (17/32), (9/16), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(1011/2560), (80897/204800), (1/2), (9/16), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(10127/25600), (317/800), (0), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf))) (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf))))),
  (⟨(80863/204800), (1011/2560), (1/2), (9/16), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(40423/102400), (80863/204800), (1/2), (9/16), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(80829/204800), (40423/102400), (1/2), (9/16), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(20203/51200), (80829/204800), (1/2), (9/16), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(10093/25600), (40389/102400), (1/2), (9/16), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(8071/20480), (10093/25600), (1/2), (9/16), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(20169/51200), (8071/20480), (1/2), (9/16), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(40321/102400), (20169/51200), (1/2), (9/16), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(2519/6400), (40321/102400), (1/2), (9/16), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(2519/6400), (1011/2560), (0), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf))) (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf)))))]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows016: List (OuterRecord × PureTree) := [
  (⟨(5021/12800), (2519/6400), (0), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf))) (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf)))))]
theorem rows016_checked : rows016.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012 ++ rows016
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,rows016_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure035
#print axioms SparseHalfSuite.ExtraPure035.rows000_checked
#print axioms SparseHalfSuite.ExtraPure035.rows004_checked
#print axioms SparseHalfSuite.ExtraPure035.rows008_checked
#print axioms SparseHalfSuite.ExtraPure035.rows012_checked
#print axioms SparseHalfSuite.ExtraPure035.rows016_checked
#print axioms SparseHalfSuite.ExtraPure035.all_checked
