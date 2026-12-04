import Main_ForestPureTable
namespace SparseHalfSuite.ForestPureRows11
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rows352 : List OuterRecord := [
  ⟨(1011/2560), (10127/25600), (1/2), (17/32), (1/25), (2/47), 0, 1⟩,
  ⟨(16159/40960), (20203/51200), (1/2), (9/16), (1/25), (2/47), 0, 1⟩,
  ⟨(40389/102400), (16159/40960), (1/2), (9/16), (1/25), (2/47), 0, 1⟩,
  ⟨(4027/10240), (2519/6400), (1/2), (9/16), (1/25), (2/47), 0, 1⟩]
theorem rows352_exclude : rows352.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows356 : List OuterRecord := [
  ⟨(10059/25600), (4027/10240), (1/2), (9/16), (1/25), (2/47), 0, 1⟩,
  ⟨(20101/51200), (10059/25600), (1/2), (9/16), (1/25), (2/47), 0, 1⟩,
  ⟨(5021/12800), (20101/51200), (1/2), (9/16), (1/25), (2/47), 0, 1⟩,
  ⟨(20067/51200), (5021/12800), (1/2), (9/16), (1/25), (2/47), 0, 1⟩]
theorem rows356_exclude : rows356.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows360 : List OuterRecord := [
  ⟨(401/1024), (20067/51200), (1/2), (9/16), (1/25), (2/47), 0, 1⟩,
  ⟨(20033/51200), (401/1024), (1/2), (9/16), (1/25), (2/47), 0, 1⟩,
  ⟨(1251/3200), (20033/51200), (1/2), (9/16), (1/25), (2/47), 0, 1⟩,
  ⟨(1251/3200), (80081/204800), (9/16), (19/32), (1/25), (2/47), 0, 1⟩]
theorem rows360_exclude : rows360.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows364 : List OuterRecord := [
  ⟨(8003/20480), (1251/3200), (9/16), (19/32), (1/25), (2/47), 0, 1⟩,
  ⟨(19999/51200), (1251/3200), (1/2), (9/16), (1/25), (2/47), 0, 1⟩,
  ⟨(19999/51200), (8003/20480), (9/16), (19/32), (1/25), (2/47), 0, 1⟩,
  ⟨(39981/102400), (19999/51200), (9/16), (19/32), (1/25), (2/47), 0, 1⟩]
theorem rows364_exclude : rows364.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows368 : List OuterRecord := [
  ⟨(9991/25600), (19999/51200), (1/2), (9/16), (1/25), (2/47), 0, 1⟩,
  ⟨(9991/25600), (39981/102400), (9/16), (19/32), (1/25), (2/47), 0, 1⟩,
  ⟨(39947/102400), (9991/25600), (9/16), (19/32), (1/25), (2/47), 0, 1⟩,
  ⟨(3993/10240), (9991/25600), (1/2), (9/16), (1/25), (2/47), 0, 1⟩]
theorem rows368_exclude : rows368.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows372 : List OuterRecord := [
  ⟨(3993/10240), (39947/102400), (9/16), (19/32), (1/25), (2/47), 0, 1⟩,
  ⟨(4987/12800), (3993/10240), (9/16), (19/32), (1/25), (2/47), 0, 1⟩,
  ⟨(4987/12800), (3993/10240), (1/2), (9/16), (1/25), (2/47), 0, 1⟩,
  ⟨(19931/51200), (4987/12800), (9/16), (19/32), (1/25), (2/47), 0, 1⟩]
theorem rows372_exclude : rows372.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows376 : List OuterRecord := [
  ⟨(19931/51200), (4987/12800), (1/2), (9/16), (1/25), (2/47), 0, 1⟩,
  ⟨(9957/25600), (19931/51200), (9/16), (19/32), (1/25), (2/47), 0, 1⟩,
  ⟨(9957/25600), (19931/51200), (1/2), (9/16), (1/25), (2/47), 0, 1⟩,
  ⟨(19897/51200), (9957/25600), (1/2), (9/16), (1/25), (2/47), 0, 1⟩]
theorem rows376_exclude : rows376.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows380 : List OuterRecord := [
  ⟨(497/1280), (19897/51200), (1/2), (9/16), (1/25), (2/47), 0, 1⟩,
  ⟨(19863/51200), (497/1280), (1/2), (9/16), (1/25), (2/47), 0, 1⟩,
  ⟨(9923/25600), (19863/51200), (1/2), (9/16), (1/25), (2/47), 0, 1⟩,
  ⟨(11/32), (67/192), 0, 1, (1/25), (2/47), 0, 1⟩]
theorem rows380_exclude : rows380.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

end SparseHalfSuite.ForestPureRows11
#print axioms SparseHalfSuite.ForestPureRows11.rows352_exclude
#print axioms SparseHalfSuite.ForestPureRows11.rows356_exclude
#print axioms SparseHalfSuite.ForestPureRows11.rows360_exclude
#print axioms SparseHalfSuite.ForestPureRows11.rows364_exclude
#print axioms SparseHalfSuite.ForestPureRows11.rows368_exclude
#print axioms SparseHalfSuite.ForestPureRows11.rows372_exclude
#print axioms SparseHalfSuite.ForestPureRows11.rows376_exclude
#print axioms SparseHalfSuite.ForestPureRows11.rows380_exclude
