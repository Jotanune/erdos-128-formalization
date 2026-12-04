import Main_ForestOuterTable
namespace SparseHalfSuite.ForestOuterRows02
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rows064 : List OuterRecord := [
  ⟨(10637/25600), (5327/12800), (1/2), 1, (1/25), (2/47), (125/256), 1⟩,
  ⟨(21257/51200), (10637/25600), 0, 1, (1/25), (2/47), (63/128), 1⟩,
  ⟨(531/1280), (10637/25600), (1/2), 1, (1/25), (2/47), (125/256), 1⟩,
  ⟨(42497/102400), (21257/51200), 0, 1, (1/25), (2/47), (63/128), 1⟩]
theorem rows064_exclude : rows064.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows068 : List OuterRecord := [
  ⟨(531/1280), (42497/102400), 0, 1, (1/25), (2/47), (63/128), 1⟩,
  ⟨(1319/3200), (167/400), (1/2), 1, (1/25), (2/47), (63/128), 1⟩,
  ⟨(21223/51200), (531/1280), (1/2), 1, (1/25), (2/47), (125/256), 1⟩,
  ⟨(10603/25600), (21223/51200), (1/2), 1, (1/25), (2/47), (125/256), 1⟩]
theorem rows068_exclude : rows068.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows072 : List OuterRecord := [
  ⟨(8479/20480), (10603/25600), (1/2), 1, (1/25), (2/47), (125/256), 1⟩,
  ⟨(21189/51200), (8479/20480), (1/2), 1, (1/25), (2/47), (125/256), 1⟩,
  ⟨(42361/102400), (21189/51200), (1/2), 1, (1/25), (2/47), (125/256), 1⟩,
  ⟨(16941/40960), (42361/102400), (1/2), 1, (1/25), (2/47), (125/256), 1⟩]
theorem rows072_exclude : rows072.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows076 : List OuterRecord := [
  ⟨(5293/12800), (10603/25600), (9/16), (5/8), (1/25), (2/47), (125/256), 1⟩,
  ⟨(5293/12800), (21189/51200), (17/32), (9/16), (1/25), (2/47), (125/256), 1⟩,
  ⟨(5293/12800), (42361/102400), (33/64), (17/32), (1/25), (2/47), (125/256), 1⟩,
  ⟨(4231/10240), (5293/12800), (9/16), (5/8), (1/25), (2/47), (125/256), 1⟩]
theorem rows076_exclude : rows076.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows080 : List OuterRecord := [
  ⟨(42327/102400), (5293/12800), (17/32), (9/16), (1/25), (2/47), (125/256), 1⟩,
  ⟨(42327/102400), (5293/12800), (33/64), (17/32), (1/25), (2/47), (125/256), 1⟩,
  ⟨(4231/10240), (42327/102400), (17/32), (9/16), (1/25), (2/47), (125/256), 1⟩,
  ⟨(84637/204800), (42327/102400), (33/64), (17/32), (1/25), (2/47), (125/256), 1⟩]
theorem rows080_exclude : rows080.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows084 : List OuterRecord := [
  ⟨(10569/25600), (4231/10240), (9/16), (5/8), (1/25), (2/47), (125/256), 1⟩,
  ⟨(42293/102400), (4231/10240), (17/32), (9/16), (1/25), (2/47), (125/256), 1⟩,
  ⟨(84569/204800), (42293/102400), (17/32), (9/16), (1/25), (2/47), (125/256), 1⟩,
  ⟨(10569/25600), (42293/102400), (35/64), (9/16), (1/25), (2/47), (125/256), 1⟩]
theorem rows084_exclude : rows084.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows088 : List OuterRecord := [
  ⟨(42259/102400), (10569/25600), (9/16), (5/8), (1/25), (2/47), (125/256), 1⟩,
  ⟨(42259/102400), (10569/25600), (35/64), (9/16), (1/25), (2/47), (125/256), 1⟩,
  ⟨(21121/51200), (42259/102400), (9/16), (5/8), (1/25), (2/47), (125/256), 1⟩,
  ⟨(84501/204800), (42259/102400), (35/64), (9/16), (1/25), (2/47), (125/256), 1⟩]
theorem rows088_exclude : rows088.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows092 : List OuterRecord := [
  ⟨(21121/51200), (42259/102400), (71/128), (9/16), (1/25), (2/47), (125/256), 1⟩,
  ⟨(1319/3200), (5293/12800), (1/2), 1, (1/25), (2/47), (251/512), 1⟩,
  ⟨(1689/4096), (21121/51200), (9/16), (5/8), (1/25), (2/47), (125/256), 1⟩,
  ⟨(84467/204800), (21121/51200), (71/128), (9/16), (1/25), (2/47), (125/256), 1⟩]
theorem rows092_exclude : rows092.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

end SparseHalfSuite.ForestOuterRows02
#print axioms SparseHalfSuite.ForestOuterRows02.rows064_exclude
#print axioms SparseHalfSuite.ForestOuterRows02.rows068_exclude
#print axioms SparseHalfSuite.ForestOuterRows02.rows072_exclude
#print axioms SparseHalfSuite.ForestOuterRows02.rows076_exclude
#print axioms SparseHalfSuite.ForestOuterRows02.rows080_exclude
#print axioms SparseHalfSuite.ForestOuterRows02.rows084_exclude
#print axioms SparseHalfSuite.ForestOuterRows02.rows088_exclude
#print axioms SparseHalfSuite.ForestOuterRows02.rows092_exclude
