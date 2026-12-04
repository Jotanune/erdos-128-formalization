import Main_ForestPureTable
namespace SparseHalfSuite.ForestPureRows05
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rows160 : List OuterRecord := [
  ⟨(8581/20480), (85827/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(343257/819200), (171637/409600), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(8581/20480), (343257/819200), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(343223/819200), (8581/20480), (29/64), (117/256), (1/25), (2/47), 0, 1⟩]
theorem rows160_exclude : rows160.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows164 : List OuterRecord := [
  ⟨(171603/409600), (343223/819200), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(85793/204800), (8581/20480), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(343189/819200), (171603/409600), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(85793/204800), (343189/819200), (29/64), (117/256), (1/25), (2/47), 0, 1⟩]
theorem rows164_exclude : rows164.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows168 : List OuterRecord := [
  ⟨(68631/163840), (85793/204800), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(171569/409600), (68631/163840), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(5361/12800), (85793/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(343121/819200), (171569/409600), (29/64), (117/256), (1/25), (2/47), 0, 1⟩]
theorem rows168_exclude : rows168.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows172 : List OuterRecord := [
  ⟨(5361/12800), (343121/819200), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(343087/819200), (5361/12800), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(34307/81920), (343087/819200), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(85759/204800), (5361/12800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩]
theorem rows172_exclude : rows172.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows176 : List OuterRecord := [
  ⟨(343053/819200), (34307/81920), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(85759/204800), (343053/819200), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(343019/819200), (85759/204800), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(171501/409600), (343019/819200), (29/64), (117/256), (1/25), (2/47), 0, 1⟩]
theorem rows176_exclude : rows176.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows180 : List OuterRecord := [
  ⟨(42871/102400), (85759/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(68597/163840), (171501/409600), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(42871/102400), (68597/163840), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(42871/102400), (5361/12800), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows180_exclude : rows180.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows184 : List OuterRecord := [
  ⟨(342951/819200), (42871/102400), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(171467/409600), (342951/819200), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(3429/8192), (42871/102400), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(342917/819200), (171467/409600), (29/64), (117/256), (1/25), (2/47), 0, 1⟩]
theorem rows184_exclude : rows184.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows188 : List OuterRecord := [
  ⟨(3429/8192), (342917/819200), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(342883/819200), (3429/8192), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(171433/409600), (342883/819200), (29/64), (117/256), (1/25), (2/47), 0, 1⟩,
  ⟨(21427/51200), (3429/8192), (7/16), (29/64), (1/25), (2/47), 0, 1⟩]
theorem rows188_exclude : rows188.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

end SparseHalfSuite.ForestPureRows05
#print axioms SparseHalfSuite.ForestPureRows05.rows160_exclude
#print axioms SparseHalfSuite.ForestPureRows05.rows164_exclude
#print axioms SparseHalfSuite.ForestPureRows05.rows168_exclude
#print axioms SparseHalfSuite.ForestPureRows05.rows172_exclude
#print axioms SparseHalfSuite.ForestPureRows05.rows176_exclude
#print axioms SparseHalfSuite.ForestPureRows05.rows180_exclude
#print axioms SparseHalfSuite.ForestPureRows05.rows184_exclude
#print axioms SparseHalfSuite.ForestPureRows05.rows188_exclude
