import Main_ForestPureTable
namespace SparseHalfSuite.ForestPureRows10
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rows320 : List OuterRecord := [
  ⟨(41477/102400), (20747/51200), (15/32), (31/64), (1/25), (2/47), 0, 1⟩,
  ⟨(2073/5120), (20747/51200), (7/16), (15/32), (1/25), (2/47), 0, 1⟩,
  ⟨(2587/6400), (5191/12800), 0, (1/4), (1/25), (2/47), 0, 1⟩,
  ⟨(2587/6400), (2073/5120), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows320_exclude : rows320.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows324 : List OuterRecord := [
  ⟨(5157/12800), (2587/6400), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(5157/12800), (2587/6400), 0, (1/4), (1/25), (2/47), 0, 1⟩,
  ⟨(257/640), (5157/12800), 0, (1/4), (1/25), (2/47), 0, 1⟩,
  ⟨(10263/25600), (82121/204800), (1/2), (33/64), (1/25), (2/47), 0, 1⟩]
theorem rows324_exclude : rows324.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows328 : List OuterRecord := [
  ⟨(8207/20480), (10263/25600), (1/2), (33/64), (1/25), (2/47), 0, 1⟩,
  ⟨(20509/51200), (8207/20480), (1/2), (33/64), (1/25), (2/47), 0, 1⟩,
  ⟨(41001/102400), (20509/51200), (1/2), (33/64), (1/25), (2/47), 0, 1⟩,
  ⟨(5123/12800), (41001/102400), (1/2), (33/64), (1/25), (2/47), 0, 1⟩]
theorem rows328_exclude : rows328.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows332 : List OuterRecord := [
  ⟨(40967/102400), (5123/12800), (1/2), (33/64), (1/25), (2/47), 0, 1⟩,
  ⟨(819/2048), (40967/102400), (1/2), (33/64), (1/25), (2/47), 0, 1⟩,
  ⟨(40933/102400), (819/2048), (1/2), (33/64), (1/25), (2/47), 0, 1⟩,
  ⟨(40933/102400), (81883/204800), (33/64), (67/128), (1/25), (2/47), 0, 1⟩]
theorem rows332_exclude : rows332.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows336 : List OuterRecord := [
  ⟨(20407/51200), (16329/40960), (1/2), (17/32), (1/25), (2/47), 0, 1⟩,
  ⟨(40797/102400), (20407/51200), (1/2), (17/32), (1/25), (2/47), 0, 1⟩,
  ⟨(2039/5120), (40797/102400), (1/2), (17/32), (1/25), (2/47), 0, 1⟩,
  ⟨(40763/102400), (2039/5120), (1/2), (17/32), (1/25), (2/47), 0, 1⟩]
theorem rows336_exclude : rows336.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows340 : List OuterRecord := [
  ⟨(20373/51200), (40763/102400), (1/2), (17/32), (1/25), (2/47), 0, 1⟩,
  ⟨(40729/102400), (20373/51200), (1/2), (17/32), (1/25), (2/47), 0, 1⟩,
  ⟨(5089/12800), (40729/102400), (1/2), (17/32), (1/25), (2/47), 0, 1⟩,
  ⟨(20339/51200), (5089/12800), (1/2), (17/32), (1/25), (2/47), 0, 1⟩]
theorem rows340_exclude : rows340.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows344 : List OuterRecord := [
  ⟨(10161/25600), (20339/51200), (1/2), (17/32), (1/25), (2/47), 0, 1⟩,
  ⟨(4061/10240), (10161/25600), (1/2), (17/32), (1/25), (2/47), 0, 1⟩,
  ⟨(81203/204800), (4061/10240), (17/32), (35/64), (1/25), (2/47), 0, 1⟩,
  ⟨(317/800), (4061/10240), (1/2), (17/32), (1/25), (2/47), 0, 1⟩]
theorem rows344_exclude : rows344.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows348 : List OuterRecord := [
  ⟨(40593/102400), (81203/204800), (17/32), (35/64), (1/25), (2/47), 0, 1⟩,
  ⟨(317/800), (40593/102400), (17/32), (35/64), (1/25), (2/47), 0, 1⟩,
  ⟨(20271/51200), (317/800), (1/2), (17/32), (1/25), (2/47), 0, 1⟩,
  ⟨(10127/25600), (20271/51200), (1/2), (17/32), (1/25), (2/47), 0, 1⟩]
theorem rows348_exclude : rows348.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

end SparseHalfSuite.ForestPureRows10
#print axioms SparseHalfSuite.ForestPureRows10.rows320_exclude
#print axioms SparseHalfSuite.ForestPureRows10.rows324_exclude
#print axioms SparseHalfSuite.ForestPureRows10.rows328_exclude
#print axioms SparseHalfSuite.ForestPureRows10.rows332_exclude
#print axioms SparseHalfSuite.ForestPureRows10.rows336_exclude
#print axioms SparseHalfSuite.ForestPureRows10.rows340_exclude
#print axioms SparseHalfSuite.ForestPureRows10.rows344_exclude
#print axioms SparseHalfSuite.ForestPureRows10.rows348_exclude
