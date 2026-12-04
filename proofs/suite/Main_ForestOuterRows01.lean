import Main_ForestOuterTable
namespace SparseHalfSuite.ForestOuterRows01
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rows032 : List OuterRecord := [
  ⟨(171059/409600), (42769/102400), (33/64), (17/32), (1/25), (2/47), (249/512), 1⟩,
  ⟨(684287/1638400), (42769/102400), (131/256), (33/64), (1/25), (2/47), (249/512), 1⟩,
  ⟨(68427/163840), (684287/1638400), (131/256), (33/64), (1/25), (2/47), (249/512), 1⟩,
  ⟨(684253/1638400), (68427/163840), (131/256), (33/64), (1/25), (2/47), (249/512), 1⟩]
theorem rows032_exclude : rows032.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows036 : List OuterRecord := [
  ⟨(342101/819200), (171059/409600), (33/64), (17/32), (1/25), (2/47), (249/512), 1⟩,
  ⟨(85521/204800), (342101/819200), (33/64), (17/32), (1/25), (2/47), (249/512), 1⟩,
  ⟨(684151/1638400), (85521/204800), (33/64), (17/32), (1/25), (2/47), (249/512), 1⟩,
  ⟨(342067/819200), (684151/1638400), (33/64), (17/32), (1/25), (2/47), (249/512), 1⟩]
theorem rows036_exclude : rows036.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows040 : List OuterRecord := [
  ⟨(167/400), (342033/819200), (133/256), (67/128), (1/25), (2/47), (249/512), 1⟩,
  ⟨(21427/51200), (5361/12800), (1/4), (1/2), (1/25), (2/47), (125/256), 1⟩,
  ⟨(42871/102400), (5361/12800), (15/32), (1/2), (1/25), (2/47), (249/512), 1⟩,
  ⟨(3429/8192), (42871/102400), (15/32), (1/2), (1/25), (2/47), (249/512), 1⟩]
theorem rows040_exclude : rows040.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows044 : List OuterRecord := [
  ⟨(171433/409600), (3429/8192), (15/32), (1/2), (1/25), (2/47), (249/512), 1⟩,
  ⟨(21427/51200), (171433/409600), (15/32), (1/2), (1/25), (2/47), (249/512), 1⟩,
  ⟨(42837/102400), (21427/51200), (1/4), (1/2), (1/25), (2/47), (125/256), 1⟩,
  ⟨(68563/163840), (21427/51200), (15/32), (1/2), (1/25), (2/47), (249/512), 1⟩]
theorem rows044_exclude : rows044.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows048 : List OuterRecord := [
  ⟨(171399/409600), (68563/163840), (15/32), (1/2), (1/25), (2/47), (249/512), 1⟩,
  ⟨(685579/1638400), (171399/409600), (15/32), (1/2), (1/25), (2/47), (249/512), 1⟩,
  ⟨(342781/819200), (685579/1638400), (15/32), (1/2), (1/25), (2/47), (249/512), 1⟩,
  ⟨(85691/204800), (21427/51200), (31/64), (1/2), (1/25), (2/47), (249/512), 1⟩]
theorem rows048_exclude : rows048.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows052 : List OuterRecord := [
  ⟨(42837/102400), (85691/204800), (31/64), (1/2), (1/25), (2/47), (249/512), 1⟩,
  ⟨(85657/204800), (42837/102400), (1/4), (1/2), (1/25), (2/47), (125/256), 1⟩,
  ⟨(85657/204800), (42837/102400), (31/64), (1/2), (1/25), (2/47), (249/512), 1⟩,
  ⟨(2141/5120), (85657/204800), (1/4), (1/2), (1/25), (2/47), (125/256), 1⟩]
theorem rows052_exclude : rows052.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows056 : List OuterRecord := [
  ⟨(171297/409600), (85657/204800), (31/64), (1/2), (1/25), (2/47), (249/512), 1⟩,
  ⟨(342577/819200), (171297/409600), (31/64), (1/2), (1/25), (2/47), (249/512), 1⟩,
  ⟨(2141/5120), (342577/819200), (31/64), (1/2), (1/25), (2/47), (249/512), 1⟩,
  ⟨(651/1600), (167/400), 0, 1, (1/25), (2/47), (1/2), 1⟩]
theorem rows056_exclude : rows056.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows060 : List OuterRecord := [
  ⟨(5327/12800), (167/400), 0, 1, (1/25), (2/47), (63/128), 1⟩,
  ⟨(5327/12800), (167/400), (1/2), 1, (1/25), (2/47), (125/256), 1⟩,
  ⟨(136803/327680), (167/400), (133/256), (67/128), (1/25), (2/47), (249/512), 1⟩,
  ⟨(10637/25600), (5327/12800), 0, 1, (1/25), (2/47), (63/128), 1⟩]
theorem rows060_exclude : rows060.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

end SparseHalfSuite.ForestOuterRows01
#print axioms SparseHalfSuite.ForestOuterRows01.rows032_exclude
#print axioms SparseHalfSuite.ForestOuterRows01.rows036_exclude
#print axioms SparseHalfSuite.ForestOuterRows01.rows040_exclude
#print axioms SparseHalfSuite.ForestOuterRows01.rows044_exclude
#print axioms SparseHalfSuite.ForestOuterRows01.rows048_exclude
#print axioms SparseHalfSuite.ForestOuterRows01.rows052_exclude
#print axioms SparseHalfSuite.ForestOuterRows01.rows056_exclude
#print axioms SparseHalfSuite.ForestOuterRows01.rows060_exclude
