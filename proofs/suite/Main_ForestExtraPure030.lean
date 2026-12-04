import Main_ForestPureSubdivision
namespace SparseHalfSuite.ExtraPure030
open SparseHalfSuite.Cuts
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rows000: List (OuterRecord × PureTree) := [
  (⟨(20611/51200), (82461/204800), (1/2), (65/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(20611/51200), (82461/204800), (65/128), (131/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf (.shore .leaf .leaf))),
  (⟨(82427/204800), (20611/51200), (1/2), (65/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(82427/204800), (20611/51200), (65/128), (131/256), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows000_checked : rows000.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows004: List (OuterRecord × PureTree) := [
  (⟨(8241/20480), (82427/204800), (1/2), (65/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(82393/204800), (8241/20480), (1/2), (65/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(10297/25600), (82393/204800), (1/2), (65/128), 1/25, 2/47, 0, 1⟩, .leaf),
  (⟨(82359/204800), (10297/25600), (1/2), (33/64), 1/25, 2/47, 0, 1⟩, (.shore (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)) (.shore (.shore .leaf .leaf) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))))]
theorem rows004_checked : rows004.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows008: List (OuterRecord × PureTree) := [
  (⟨(41171/102400), (82359/204800), (1/2), (33/64), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore (.shore .leaf .leaf) (.shore .leaf .leaf)))),
  (⟨(3293/8192), (41171/102400), (1/2), (33/64), 1/25, 2/47, 0, 1⟩, (.shore (.shore .leaf .leaf) (.shore .leaf .leaf))),
  (⟨(20577/51200), (3293/8192), (1/2), (33/64), 1/25, 2/47, 0, 1⟩, (.shore .leaf (.shore .leaf .leaf))),
  (⟨(82291/204800), (20577/51200), (1/2), (33/64), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows008_checked : rows008.all (fun p=>p.2.check p.1)=true := by decide +kernel
def rows012: List (OuterRecord × PureTree) := [
  (⟨(41137/102400), (82291/204800), (1/2), (33/64), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(82257/204800), (41137/102400), (1/2), (33/64), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf)),
  (⟨(257/640), (82257/204800), (1/2), (33/64), 1/25, 2/47, 0, 1⟩, (.shore .leaf .leaf))]
theorem rows012_checked : rows012.all (fun p=>p.2.check p.1)=true := by decide +kernel
def records : List (OuterRecord × PureTree):=rows000 ++ rows004 ++ rows008 ++ rows012
theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by
  simp only [records,List.all_append,rows000_checked,rows004_checked,rows008_checked,rows012_checked,Bool.and_self]
end SparseHalfSuite.ExtraPure030
#print axioms SparseHalfSuite.ExtraPure030.rows000_checked
#print axioms SparseHalfSuite.ExtraPure030.rows004_checked
#print axioms SparseHalfSuite.ExtraPure030.rows008_checked
#print axioms SparseHalfSuite.ExtraPure030.rows012_checked
#print axioms SparseHalfSuite.ExtraPure030.all_checked
