import Main_ForestOuterTable
namespace SparseHalfSuite.ForestOuterRows04
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rows128 : List OuterRecord := [
  ⟨(83549/204800), (41783/102400), (9/16), (5/8), (1/25), (2/47), (251/512), 1⟩,
  ⟨(20883/51200), (83549/204800), (9/16), (5/8), (1/25), (2/47), (251/512), 1⟩,
  ⟨(10433/25600), (20883/51200), (19/32), (5/8), (1/25), (2/47), (251/512), 1⟩,
  ⟨(41749/102400), (20883/51200), (37/64), (19/32), (1/25), (2/47), (251/512), 1⟩]
theorem rows128_exclude : rows128.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows132 : List OuterRecord := [
  ⟨(16703/40960), (20883/51200), (73/128), (37/64), (1/25), (2/47), (251/512), 1⟩,
  ⟨(41749/102400), (16703/40960), (73/128), (37/64), (1/25), (2/47), (251/512), 1⟩,
  ⟨(83481/204800), (41749/102400), (37/64), (19/32), (1/25), (2/47), (251/512), 1⟩,
  ⟨(8343/20480), (10433/25600), (19/32), (5/8), (1/25), (2/47), (251/512), 1⟩]
theorem rows132_exclude : rows132.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows136 : List OuterRecord := [
  ⟨(83447/204800), (10433/25600), (75/128), (19/32), (1/25), (2/47), (251/512), 1⟩,
  ⟨(8343/20480), (83447/204800), (75/128), (19/32), (1/25), (2/47), (251/512), 1⟩,
  ⟨(83413/204800), (8343/20480), (19/32), (5/8), (1/25), (2/47), (251/512), 1⟩,
  ⟨(20849/51200), (83413/204800), (19/32), (5/8), (1/25), (2/47), (251/512), 1⟩]
theorem rows136_exclude : rows136.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows140 : List OuterRecord := [
  ⟨(83379/204800), (20849/51200), (19/32), (5/8), (1/25), (2/47), (251/512), 1⟩,
  ⟨(41681/102400), (83379/204800), (77/128), (39/64), (1/25), (2/47), (251/512), 1⟩,
  ⟨(16669/40960), (41681/102400), (77/128), (39/64), (1/25), (2/47), (251/512), 1⟩,
  ⟨(651/1600), (41681/102400), (39/64), (5/8), (1/25), (2/47), (251/512), 1⟩]
theorem rows140_exclude : rows140.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows144 : List OuterRecord := [
  ⟨(41783/102400), (209/512), (3/8), (1/2), (1/25), (2/47), (63/128), 1⟩,
  ⟨(83549/204800), (41783/102400), (3/8), (1/2), (1/25), (2/47), (63/128), 1⟩,
  ⟨(20883/51200), (83549/204800), (3/8), (1/2), (1/25), (2/47), (63/128), 1⟩,
  ⟨(16703/40960), (20883/51200), (3/8), (1/2), (1/25), (2/47), (63/128), 1⟩]
theorem rows144_exclude : rows144.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows148 : List OuterRecord := [
  ⟨(257/640), (651/1600), 0, 1, (1/25), (2/47), (1/2), 1⟩,
  ⟨(10399/25600), (651/1600), (1/2), 1, (1/25), (2/47), (63/128), 1⟩,
  ⟨(20781/51200), (10399/25600), (1/2), 1, (1/25), (2/47), (63/128), 1⟩,
  ⟨(5191/12800), (20781/51200), (1/2), 1, (1/25), (2/47), (63/128), 1⟩]
theorem rows148_exclude : rows148.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows152 : List OuterRecord := [
  ⟨(41511/102400), (5191/12800), (1/2), 1, (1/25), (2/47), (63/128), 1⟩,
  ⟨(20747/51200), (41511/102400), (1/2), 1, (1/25), (2/47), (63/128), 1⟩,
  ⟨(82971/204800), (20747/51200), (1/2), 1, (1/25), (2/47), (63/128), 1⟩,
  ⟨(41477/102400), (82971/204800), (1/2), 1, (1/25), (2/47), (63/128), 1⟩]
theorem rows152_exclude : rows152.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows156 : List OuterRecord := [
  ⟨(2587/6400), (5191/12800), (5/8), (3/4), (1/25), (2/47), (63/128), 1⟩,
  ⟨(2073/5120), (5191/12800), (9/16), (5/8), (1/25), (2/47), (63/128), 1⟩,
  ⟨(2073/5120), (20747/51200), (17/32), (9/16), (1/25), (2/47), (63/128), 1⟩,
  ⟨(20713/51200), (2073/5120), (9/16), (5/8), (1/25), (2/47), (63/128), 1⟩]
theorem rows156_exclude : rows156.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

end SparseHalfSuite.ForestOuterRows04
#print axioms SparseHalfSuite.ForestOuterRows04.rows128_exclude
#print axioms SparseHalfSuite.ForestOuterRows04.rows132_exclude
#print axioms SparseHalfSuite.ForestOuterRows04.rows136_exclude
#print axioms SparseHalfSuite.ForestOuterRows04.rows140_exclude
#print axioms SparseHalfSuite.ForestOuterRows04.rows144_exclude
#print axioms SparseHalfSuite.ForestOuterRows04.rows148_exclude
#print axioms SparseHalfSuite.ForestOuterRows04.rows152_exclude
#print axioms SparseHalfSuite.ForestOuterRows04.rows156_exclude
