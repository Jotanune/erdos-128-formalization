import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure009
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(21223/51200), (84909/204800), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(21223/51200), (84909/204800), (59/128), (237/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(3395/8192), (21223/51200), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(3395/8192), (21223/51200), (59/128), (237/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(42429/102400), (3395/8192), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(42429/102400), (3395/8192), (59/128), (237/512), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(84841/204800), (42429/102400), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(10603/25600), (84841/204800), (59/128), (119/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(10603/25600), (84841/204800), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(84807/204800), (10603/25600), (59/128), (119/256), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))))),
  (⟨(84807/204800), (10603/25600), (29/64), (59/128), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure009
#print axioms SparseHalfSuite.ExtraPure009.rows000_checked
#print axioms SparseHalfSuite.ExtraPure009.rows004_checked
#print axioms SparseHalfSuite.ExtraPure009.rows008_checked
#print axioms SparseHalfSuite.ExtraPure009.all_checked
