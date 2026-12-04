import Main_ForestPureTable
namespace SparseHalfSuite.ForestPureRows08
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rows256 : List OuterRecord := [
  ⟨(42293/102400), (4231/10240), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(10569/25600), (4231/10240), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(10569/25600), (42293/102400), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(1319/3200), (5293/12800), 0, (1/4), (1/25), (2/47), 0, 1⟩]
theorem rows256_exclude : rows256.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows260 : List OuterRecord := [
  ⟨(42259/102400), (10569/25600), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(21121/51200), (10569/25600), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(1319/3200), (21121/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(21087/51200), (1319/3200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows260_exclude : rows260.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows264 : List OuterRecord := [
  ⟨(5259/12800), (1319/3200), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(2107/5120), (21087/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(5259/12800), (1319/3200), 0, (1/4), (1/25), (2/47), 0, 1⟩,
  ⟨(21053/51200), (2107/5120), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows264_exclude : rows264.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows268 : List OuterRecord := [
  ⟨(5259/12800), (21053/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(21019/51200), (5259/12800), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(2621/6400), (5259/12800), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(10501/25600), (21019/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows268_exclude : rows268.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows272 : List OuterRecord := [
  ⟨(2621/6400), (5259/12800), 0, (1/4), (1/25), (2/47), 0, 1⟩,
  ⟨(2621/6400), (10501/25600), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(83957/204800), (41987/102400), (7/16), (15/32), (1/25), (2/47), 0, 1⟩,
  ⟨(4197/10240), (83957/204800), (7/16), (15/32), (1/25), (2/47), 0, 1⟩]
theorem rows272_exclude : rows272.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows276 : List OuterRecord := [
  ⟨(41953/102400), (4197/10240), (7/16), (15/32), (1/25), (2/47), 0, 1⟩,
  ⟨(2621/6400), (41953/102400), (7/16), (15/32), (1/25), (2/47), 0, 1⟩,
  ⟨(41919/102400), (2621/6400), (7/16), (15/32), (1/25), (2/47), 0, 1⟩,
  ⟨(10467/25600), (2621/6400), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows276_exclude : rows276.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows280 : List OuterRecord := [
  ⟨(20951/51200), (41919/102400), (7/16), (15/32), (1/25), (2/47), 0, 1⟩,
  ⟨(209/512), (2621/6400), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(8377/20480), (20951/51200), (7/16), (15/32), (1/25), (2/47), 0, 1⟩,
  ⟨(10467/25600), (8377/20480), (7/16), (15/32), (1/25), (2/47), 0, 1⟩]
theorem rows280_exclude : rows280.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows284 : List OuterRecord := [
  ⟨(209/512), (2621/6400), 0, (1/4), (1/25), (2/47), 0, 1⟩,
  ⟨(41851/102400), (10467/25600), (7/16), (15/32), (1/25), (2/47), 0, 1⟩,
  ⟨(209/512), (10467/25600), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(20917/51200), (41851/102400), (7/16), (15/32), (1/25), (2/47), 0, 1⟩]
theorem rows284_exclude : rows284.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

end SparseHalfSuite.ForestPureRows08
#print axioms SparseHalfSuite.ForestPureRows08.rows256_exclude
#print axioms SparseHalfSuite.ForestPureRows08.rows260_exclude
#print axioms SparseHalfSuite.ForestPureRows08.rows264_exclude
#print axioms SparseHalfSuite.ForestPureRows08.rows268_exclude
#print axioms SparseHalfSuite.ForestPureRows08.rows272_exclude
#print axioms SparseHalfSuite.ForestPureRows08.rows276_exclude
#print axioms SparseHalfSuite.ForestPureRows08.rows280_exclude
#print axioms SparseHalfSuite.ForestPureRows08.rows284_exclude
