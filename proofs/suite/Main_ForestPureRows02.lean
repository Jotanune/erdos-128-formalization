import Main_ForestPureTable
namespace SparseHalfSuite.ForestPureRows02
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rows064 : List OuterRecord := [
  ⟨(21733/51200), (435/1024), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(5429/12800), (435/1024), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(5429/12800), (21733/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(21699/51200), (5429/12800), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows064_exclude : rows064.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows068 : List OuterRecord := [
  ⟨(10841/25600), (5429/12800), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(43381/102400), (21699/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(10841/25600), (43381/102400), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(43347/102400), (10841/25600), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows068_exclude : rows068.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows072 : List OuterRecord := [
  ⟨(4333/10240), (43347/102400), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(1353/3200), (10841/25600), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(43313/102400), (4333/10240), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(86609/204800), (43313/102400), (7/16), (29/64), (1/25), (2/47), 0, 1⟩]
theorem rows072_exclude : rows072.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows076 : List OuterRecord := [
  ⟨(1353/3200), (86609/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(1353/3200), (43313/102400), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(3463/8192), (1353/3200), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(43279/102400), (3463/8192), (7/16), (29/64), (1/25), (2/47), 0, 1⟩]
theorem rows076_exclude : rows076.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows080 : List OuterRecord := [
  ⟨(43279/102400), (1353/3200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(86541/204800), (43279/102400), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(21631/51200), (86541/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(21631/51200), (43279/102400), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows080_exclude : rows080.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows084 : List OuterRecord := [
  ⟨(10807/25600), (1353/3200), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(86507/204800), (21631/51200), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(8649/20480), (86507/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(8649/20480), (21631/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows084_exclude : rows084.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows088 : List OuterRecord := [
  ⟨(86473/204800), (8649/20480), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(10807/25600), (86473/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(10807/25600), (8649/20480), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(2689/6400), (1353/3200), 0, (1/4), (1/25), (2/47), 0, 1⟩]
theorem rows088_exclude : rows088.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows092 : List OuterRecord := [
  ⟨(86439/204800), (10807/25600), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(43211/102400), (86439/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(43211/102400), (10807/25600), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(17281/40960), (43211/102400), (7/16), (29/64), (1/25), (2/47), 0, 1⟩]
theorem rows092_exclude : rows092.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

end SparseHalfSuite.ForestPureRows02
#print axioms SparseHalfSuite.ForestPureRows02.rows064_exclude
#print axioms SparseHalfSuite.ForestPureRows02.rows068_exclude
#print axioms SparseHalfSuite.ForestPureRows02.rows072_exclude
#print axioms SparseHalfSuite.ForestPureRows02.rows076_exclude
#print axioms SparseHalfSuite.ForestPureRows02.rows080_exclude
#print axioms SparseHalfSuite.ForestPureRows02.rows084_exclude
#print axioms SparseHalfSuite.ForestPureRows02.rows088_exclude
#print axioms SparseHalfSuite.ForestPureRows02.rows092_exclude
