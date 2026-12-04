import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure034
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(5089/12800), (2553/6400), (0), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf))) (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf))))),
  (⟨(8139/20480), (81407/204800), (17/32), (35/64), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(81373/204800), (8139/20480), (17/32), (35/64), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(20339/51200), (81373/204800), (17/32), (35/64), 1/25, 2/47, 0, 1⟩, (.shore .leaf (.shore .leaf .leaf)))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(81339/204800), (20339/51200), (17/32), (35/64), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(40661/102400), (81339/204800), (17/32), (35/64), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(16261/40960), (40661/102400), (17/32), (35/64), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(10161/25600), (16261/40960), (17/32), (35/64), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(81271/204800), (10161/25600), (17/32), (35/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(40627/102400), (81271/204800), (17/32), (35/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(81237/204800), (40627/102400), (17/32), (35/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(4061/10240), (81237/204800), (17/32), (35/64), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(317/800), (5089/12800), (0), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf))) (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf))))),
  (⟨(16193/40960), (40491/102400), (17/32), (9/16), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf (.shore .leaf .leaf))))]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure034
#print axioms SparseHalfSuite.ExtraPure034.rows000_checked
#print axioms SparseHalfSuite.ExtraPure034.rows004_checked
#print axioms SparseHalfSuite.ExtraPure034.rows008_checked
#print axioms SparseHalfSuite.ExtraPure034.rows012_checked
#print axioms SparseHalfSuite.ExtraPure034.all_checked
