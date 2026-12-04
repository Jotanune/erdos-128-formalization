import Main_ForestOuterTable
namespace SparseHalfSuite.ForestOuterRows03
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rows096 : List OuterRecord := [
  ⟨(84433/204800), (1689/4096), (9/16), (5/8), (1/25), (2/47), (125/256), 1⟩,
  ⟨(1319/3200), (21121/51200), (19/32), (5/8), (1/25), (2/47), (125/256), 1⟩,
  ⟨(1319/3200), (1689/4096), (37/64), (19/32), (1/25), (2/47), (125/256), 1⟩,
  ⟨(1319/3200), (1689/4096), (73/128), (37/64), (1/25), (2/47), (125/256), 1⟩]
theorem rows096_exclude : rows096.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows100 : List OuterRecord := [
  ⟨(2621/6400), (1319/3200), (1/2), 1, (1/25), (2/47), (63/128), 1⟩,
  ⟨(42191/102400), (1319/3200), (19/32), (5/8), (1/25), (2/47), (125/256), 1⟩,
  ⟨(42191/102400), (1319/3200), (37/64), (19/32), (1/25), (2/47), (125/256), 1⟩,
  ⟨(84399/204800), (1319/3200), (73/128), (37/64), (1/25), (2/47), (125/256), 1⟩]
theorem rows100_exclude : rows100.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows104 : List OuterRecord := [
  ⟨(5259/12800), (1319/3200), (1/2), 1, (1/25), (2/47), (251/512), 1⟩,
  ⟨(21087/51200), (42191/102400), (19/32), (5/8), (1/25), (2/47), (125/256), 1⟩,
  ⟨(16873/40960), (42191/102400), (37/64), (19/32), (1/25), (2/47), (125/256), 1⟩,
  ⟨(21087/51200), (42191/102400), (75/128), (19/32), (1/25), (2/47), (125/256), 1⟩]
theorem rows104_exclude : rows104.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows108 : List OuterRecord := [
  ⟨(42157/102400), (21087/51200), (19/32), (5/8), (1/25), (2/47), (125/256), 1⟩,
  ⟨(84331/204800), (21087/51200), (75/128), (19/32), (1/25), (2/47), (125/256), 1⟩,
  ⟨(84297/204800), (42157/102400), (19/32), (5/8), (1/25), (2/47), (125/256), 1⟩,
  ⟨(2107/5120), (42157/102400), (39/64), (5/8), (1/25), (2/47), (125/256), 1⟩]
theorem rows108_exclude : rows108.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows112 : List OuterRecord := [
  ⟨(42123/102400), (2107/5120), (39/64), (5/8), (1/25), (2/47), (125/256), 1⟩,
  ⟨(84229/204800), (42123/102400), (39/64), (5/8), (1/25), (2/47), (125/256), 1⟩,
  ⟨(10501/25600), (5259/12800), (1/2), 1, (1/25), (2/47), (251/512), 1⟩,
  ⟨(4197/10240), (10501/25600), (1/2), 1, (1/25), (2/47), (251/512), 1⟩]
theorem rows112_exclude : rows112.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows116 : List OuterRecord := [
  ⟨(41953/102400), (4197/10240), (1/2), 1, (1/25), (2/47), (251/512), 1⟩,
  ⟨(2621/6400), (41953/102400), (1/2), 1, (1/25), (2/47), (251/512), 1⟩,
  ⟨(209/512), (2621/6400), (1/2), 1, (1/25), (2/47), (63/128), 1⟩,
  ⟨(41919/102400), (2621/6400), (1/2), 1, (1/25), (2/47), (251/512), 1⟩]
theorem rows116_exclude : rows116.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows120 : List OuterRecord := [
  ⟨(83821/204800), (41919/102400), (1/2), 1, (1/25), (2/47), (251/512), 1⟩,
  ⟨(10467/25600), (2621/6400), (9/16), (5/8), (1/25), (2/47), (251/512), 1⟩,
  ⟨(20917/51200), (10467/25600), (9/16), (5/8), (1/25), (2/47), (251/512), 1⟩,
  ⟨(209/512), (20917/51200), (9/16), (5/8), (1/25), (2/47), (251/512), 1⟩]
theorem rows120_exclude : rows120.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows124 : List OuterRecord := [
  ⟨(20917/51200), (10467/25600), (3/8), (1/2), (1/25), (2/47), (63/128), 1⟩,
  ⟨(209/512), (20917/51200), (3/8), (1/2), (1/25), (2/47), (63/128), 1⟩,
  ⟨(651/1600), (209/512), (1/2), 1, (1/25), (2/47), (63/128), 1⟩,
  ⟨(41783/102400), (209/512), (9/16), (5/8), (1/25), (2/47), (251/512), 1⟩]
theorem rows124_exclude : rows124.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

end SparseHalfSuite.ForestOuterRows03
#print axioms SparseHalfSuite.ForestOuterRows03.rows096_exclude
#print axioms SparseHalfSuite.ForestOuterRows03.rows100_exclude
#print axioms SparseHalfSuite.ForestOuterRows03.rows104_exclude
#print axioms SparseHalfSuite.ForestOuterRows03.rows108_exclude
#print axioms SparseHalfSuite.ForestOuterRows03.rows112_exclude
#print axioms SparseHalfSuite.ForestOuterRows03.rows116_exclude
#print axioms SparseHalfSuite.ForestOuterRows03.rows120_exclude
#print axioms SparseHalfSuite.ForestOuterRows03.rows124_exclude
