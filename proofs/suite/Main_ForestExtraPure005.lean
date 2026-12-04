import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure005
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(85419/204800), (21359/51200), (29/64), (117/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(42701/102400), (85419/204800), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(42701/102400), (85419/204800), (29/64), (117/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(17077/40960), (42701/102400), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(17077/40960), (42701/102400), (29/64), (117/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(10671/25600), (17077/40960), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(10671/25600), (17077/40960), (29/64), (117/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(85351/204800), (10671/25600), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(85351/204800), (10671/25600), (29/64), (117/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(42667/102400), (85351/204800), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(42667/102400), (85351/204800), (29/64), (117/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(85317/204800), (42667/102400), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(85317/204800), (42667/102400), (29/64), (117/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(853/2048), (85317/204800), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(85283/204800), (853/2048), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(42633/102400), (85283/204800), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows016: List (OuterRecord × PureTree) := [
  (⟨(85249/204800), (42633/102400), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))),
  (⟨(85249/204800), (42633/102400), (7/16), (29/64), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(5327/12800), (85249/204800), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))))]
theorem rows016_checked : rows016.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012 ++ rows016
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,rows016_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure005
#print axioms SparseHalfSuite.ExtraPure005.rows000_checked
#print axioms SparseHalfSuite.ExtraPure005.rows004_checked
#print axioms SparseHalfSuite.ExtraPure005.rows008_checked
#print axioms SparseHalfSuite.ExtraPure005.rows012_checked
#print axioms SparseHalfSuite.ExtraPure005.rows016_checked
#print axioms SparseHalfSuite.ExtraPure005.all_checked
