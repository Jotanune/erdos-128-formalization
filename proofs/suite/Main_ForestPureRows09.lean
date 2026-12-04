import Main_ForestPureTable
namespace SparseHalfSuite.ForestPureRows09
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rows288 : List OuterRecord := [
  ⟨(41817/102400), (20917/51200), (7/16), (15/32), (1/25), (2/47), 0, 1⟩,
  ⟨(209/512), (41817/102400), (7/16), (15/32), (1/25), (2/47), 0, 1⟩,
  ⟨(41783/102400), (209/512), (7/16), (15/32), (1/25), (2/47), 0, 1⟩,
  ⟨(10433/25600), (209/512), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows288_exclude : rows288.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows292 : List OuterRecord := [
  ⟨(20883/51200), (41783/102400), (7/16), (15/32), (1/25), (2/47), 0, 1⟩,
  ⟨(651/1600), (209/512), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(41749/102400), (20883/51200), (7/16), (15/32), (1/25), (2/47), 0, 1⟩,
  ⟨(10433/25600), (41749/102400), (7/16), (15/32), (1/25), (2/47), 0, 1⟩]
theorem rows292_exclude : rows292.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows296 : List OuterRecord := [
  ⟨(651/1600), (209/512), 0, (1/4), (1/25), (2/47), 0, 1⟩,
  ⟨(20849/51200), (10433/25600), (7/16), (15/32), (1/25), (2/47), 0, 1⟩,
  ⟨(651/1600), (10433/25600), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(651/1600), (20849/51200), (7/16), (15/32), (1/25), (2/47), 0, 1⟩]
theorem rows296_exclude : rows296.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows300 : List OuterRecord := [
  ⟨(4163/10240), (651/1600), (7/16), (15/32), (1/25), (2/47), 0, 1⟩,
  ⟨(10399/25600), (651/1600), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(5191/12800), (651/1600), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(83243/204800), (4163/10240), (15/32), (31/64), (1/25), (2/47), 0, 1⟩]
theorem rows300_exclude : rows300.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows304 : List OuterRecord := [
  ⟨(10399/25600), (4163/10240), (7/16), (15/32), (1/25), (2/47), 0, 1⟩,
  ⟨(41613/102400), (83243/204800), (15/32), (31/64), (1/25), (2/47), 0, 1⟩,
  ⟨(10399/25600), (41613/102400), (15/32), (31/64), (1/25), (2/47), 0, 1⟩,
  ⟨(5191/12800), (651/1600), 0, (1/4), (1/25), (2/47), 0, 1⟩]
theorem rows304_exclude : rows304.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows308 : List OuterRecord := [
  ⟨(41579/102400), (10399/25600), (15/32), (31/64), (1/25), (2/47), 0, 1⟩,
  ⟨(20781/51200), (10399/25600), (7/16), (15/32), (1/25), (2/47), 0, 1⟩,
  ⟨(5191/12800), (10399/25600), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(20781/51200), (41579/102400), (15/32), (31/64), (1/25), (2/47), 0, 1⟩]
theorem rows308_exclude : rows308.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows312 : List OuterRecord := [
  ⟨(8309/20480), (20781/51200), (15/32), (31/64), (1/25), (2/47), 0, 1⟩,
  ⟨(5191/12800), (20781/51200), (7/16), (15/32), (1/25), (2/47), 0, 1⟩,
  ⟨(5191/12800), (8309/20480), (15/32), (31/64), (1/25), (2/47), 0, 1⟩,
  ⟨(41511/102400), (5191/12800), (15/32), (31/64), (1/25), (2/47), 0, 1⟩]
theorem rows312_exclude : rows312.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows316 : List OuterRecord := [
  ⟨(20747/51200), (5191/12800), (7/16), (15/32), (1/25), (2/47), 0, 1⟩,
  ⟨(2073/5120), (5191/12800), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(20747/51200), (41511/102400), (15/32), (31/64), (1/25), (2/47), 0, 1⟩,
  ⟨(2587/6400), (5191/12800), (1/4), (3/8), (1/25), (2/47), 0, 1⟩]
theorem rows316_exclude : rows316.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

end SparseHalfSuite.ForestPureRows09
#print axioms SparseHalfSuite.ForestPureRows09.rows288_exclude
#print axioms SparseHalfSuite.ForestPureRows09.rows292_exclude
#print axioms SparseHalfSuite.ForestPureRows09.rows296_exclude
#print axioms SparseHalfSuite.ForestPureRows09.rows300_exclude
#print axioms SparseHalfSuite.ForestPureRows09.rows304_exclude
#print axioms SparseHalfSuite.ForestPureRows09.rows308_exclude
#print axioms SparseHalfSuite.ForestPureRows09.rows312_exclude
#print axioms SparseHalfSuite.ForestPureRows09.rows316_exclude
