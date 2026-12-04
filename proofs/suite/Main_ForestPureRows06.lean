import Main_ForestPureTable
namespace SparseHalfSuite.ForestPureRows06
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rows192 : List OuterRecord := [
  ⟨(342849/819200), (171433/409600), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(21427/51200), (342849/819200), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(21427/51200), (42871/102400), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(2141/5120), (5361/12800), (1/4), (3/8), (1/25), (2/47), 0, 1⟩]
theorem rows192_exclude : rows192.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows196 : List OuterRecord := [
  ⟨(68563/163840), (21427/51200), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(171399/409600), (68563/163840), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(85691/204800), (21427/51200), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(342781/819200), (171399/409600), (29/64), (117/256), (1/25), (2/47), 0, 1⟩]
theorem rows196_exclude : rows196.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows200 : List OuterRecord := [
  ⟨(85691/204800), (342781/819200), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(342747/819200), (85691/204800), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(34273/81920), (342747/819200), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(42837/102400), (85691/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩]
theorem rows200_exclude : rows200.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows204 : List OuterRecord := [
  ⟨(342713/819200), (34273/81920), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(42837/102400), (342713/819200), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(42837/102400), (21427/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(342679/819200), (42837/102400), (29/64), (117/256), (1/25), (2/47), 0, 1⟩]
theorem rows204_exclude : rows204.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows208 : List OuterRecord := [
  ⟨(171331/409600), (342679/819200), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(85657/204800), (42837/102400), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(68529/163840), (171331/409600), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(85657/204800), (68529/163840), (29/64), (117/256), (1/25), (2/47), 0, 1⟩]
theorem rows208_exclude : rows208.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows212 : List OuterRecord := [
  ⟨(342611/819200), (85657/204800), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(2141/5120), (85657/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(2141/5120), (42837/102400), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(42803/102400), (2141/5120), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows212_exclude : rows212.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows216 : List OuterRecord := [
  ⟨(21393/51200), (42803/102400), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(167/400), (2141/5120), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(42769/102400), (21393/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(167/400), (42769/102400), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows216_exclude : rows216.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows220 : List OuterRecord := [
  ⟨(8547/20480), (167/400), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(21359/51200), (8547/20480), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(10671/25600), (167/400), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(10671/25600), (21359/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows220_exclude : rows220.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

end SparseHalfSuite.ForestPureRows06
#print axioms SparseHalfSuite.ForestPureRows06.rows192_exclude
#print axioms SparseHalfSuite.ForestPureRows06.rows196_exclude
#print axioms SparseHalfSuite.ForestPureRows06.rows200_exclude
#print axioms SparseHalfSuite.ForestPureRows06.rows204_exclude
#print axioms SparseHalfSuite.ForestPureRows06.rows208_exclude
#print axioms SparseHalfSuite.ForestPureRows06.rows212_exclude
#print axioms SparseHalfSuite.ForestPureRows06.rows216_exclude
#print axioms SparseHalfSuite.ForestPureRows06.rows220_exclude
