import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure036
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(80217/204800), (40117/102400), (9/16), (19/32), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(401/1024), (80217/204800), (9/16), (19/32), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(80183/204800), (401/1024), (9/16), (19/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(40083/102400), (80183/204800), (9/16), (19/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(80149/204800), (40083/102400), (9/16), (19/32), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(20033/51200), (80149/204800), (9/16), (19/32), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(16023/40960), (20033/51200), (9/16), (19/32), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(40049/102400), (16023/40960), (9/16), (19/32), 1/25, 2/47, 0, 1⟩, .leaf)]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(80081/204800), (40049/102400), (9/16), (19/32), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(1251/3200), (5021/12800), (0), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf))) (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf))))),
  (⟨(4987/12800), (1251/3200), (0), (1/2), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf))) (.shore (.energy .leaf (.energy .leaf .leaf)) (.energy .leaf (.energy .leaf .leaf))))),
  (⟨(79537/204800), (39777/102400), (9/16), (5/8), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf (.shore .leaf .leaf))))]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(497/1280), (79537/204800), (9/16), (5/8), 1/25, 2/47, 0, 1⟩, (.shore .leaf (.shore .leaf .leaf))),
  (⟨(79503/204800), (497/1280), (9/16), (5/8), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure036
#print axioms SparseHalfSuite.ExtraPure036.rows000_checked
#print axioms SparseHalfSuite.ExtraPure036.rows004_checked
#print axioms SparseHalfSuite.ExtraPure036.rows008_checked
#print axioms SparseHalfSuite.ExtraPure036.rows012_checked
#print axioms SparseHalfSuite.ExtraPure036.all_checked
