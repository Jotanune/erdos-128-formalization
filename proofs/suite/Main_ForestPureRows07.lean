import Main_ForestPureTable
namespace SparseHalfSuite.ForestPureRows07
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rows224 : List OuterRecord := [
  ⟨(531/1280), (167/400), 0, (1/4), (1/25), (2/47), 0, 1⟩,
  ⟨(853/2048), (10671/25600), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(5327/12800), (10671/25600), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(5327/12800), (853/2048), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows224_exclude : rows224.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows228 : List OuterRecord := [
  ⟨(21291/51200), (5327/12800), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(531/1280), (5327/12800), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(10637/25600), (21291/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(21257/51200), (10637/25600), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows228_exclude : rows228.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows232 : List OuterRecord := [
  ⟨(21257/51200), (17009/40960), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(85011/204800), (21257/51200), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(42497/102400), (85011/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(531/1280), (21257/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows232_exclude : rows232.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows236 : List OuterRecord := [
  ⟨(84977/204800), (42497/102400), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(531/1280), (84977/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(42463/102400), (531/1280), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(21223/51200), (531/1280), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows236_exclude : rows236.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows240 : List OuterRecord := [
  ⟨(21223/51200), (42463/102400), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(5293/12800), (531/1280), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(42429/102400), (21223/51200), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(10603/25600), (21223/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows240_exclude : rows240.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows244 : List OuterRecord := [
  ⟨(10603/25600), (42429/102400), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(5293/12800), (531/1280), 0, (1/4), (1/25), (2/47), 0, 1⟩,
  ⟨(8479/20480), (10603/25600), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(21189/51200), (10603/25600), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows244_exclude : rows244.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows248 : List OuterRecord := [
  ⟨(21189/51200), (8479/20480), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(42361/102400), (21189/51200), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(5293/12800), (21189/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(5293/12800), (42361/102400), (7/16), (29/64), (1/25), (2/47), 0, 1⟩]
theorem rows248_exclude : rows248.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows252 : List OuterRecord := [
  ⟨(42327/102400), (5293/12800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(4231/10240), (5293/12800), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(4231/10240), (42327/102400), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(1319/3200), (5293/12800), (1/4), (3/8), (1/25), (2/47), 0, 1⟩]
theorem rows252_exclude : rows252.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

end SparseHalfSuite.ForestPureRows07
#print axioms SparseHalfSuite.ForestPureRows07.rows224_exclude
#print axioms SparseHalfSuite.ForestPureRows07.rows228_exclude
#print axioms SparseHalfSuite.ForestPureRows07.rows232_exclude
#print axioms SparseHalfSuite.ForestPureRows07.rows236_exclude
#print axioms SparseHalfSuite.ForestPureRows07.rows240_exclude
#print axioms SparseHalfSuite.ForestPureRows07.rows244_exclude
#print axioms SparseHalfSuite.ForestPureRows07.rows248_exclude
#print axioms SparseHalfSuite.ForestPureRows07.rows252_exclude
