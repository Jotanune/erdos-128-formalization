import Main_ForestPureTable
namespace SparseHalfSuite.ForestPureRows03
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rows096 : List OuterRecord := [
  ⟨(21597/51200), (17281/40960), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(21597/51200), (43211/102400), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(1079/2560), (10807/25600), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(86371/204800), (21597/51200), (7/16), (29/64), (1/25), (2/47), 0, 1⟩]
theorem rows096_exclude : rows096.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows100 : List OuterRecord := [
  ⟨(43177/102400), (86371/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(43177/102400), (21597/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(86337/204800), (43177/102400), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(1079/2560), (86337/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩]
theorem rows100_exclude : rows100.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows104 : List OuterRecord := [
  ⟨(1079/2560), (43177/102400), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(86303/204800), (1079/2560), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(43143/102400), (86303/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(43143/102400), (1079/2560), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows104_exclude : rows104.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows108 : List OuterRecord := [
  ⟨(86269/204800), (43143/102400), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(21563/51200), (86269/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(21563/51200), (43143/102400), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(10773/25600), (1079/2560), (1/4), (3/8), (1/25), (2/47), 0, 1⟩]
theorem rows108_exclude : rows108.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows112 : List OuterRecord := [
  ⟨(17247/40960), (21563/51200), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(43109/102400), (17247/40960), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(43109/102400), (21563/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(86201/204800), (43109/102400), (7/16), (29/64), (1/25), (2/47), 0, 1⟩]
theorem rows112_exclude : rows112.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows116 : List OuterRecord := [
  ⟨(10773/25600), (86201/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(10773/25600), (43109/102400), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(86167/204800), (10773/25600), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(1723/4096), (86167/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩]
theorem rows116_exclude : rows116.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows120 : List OuterRecord := [
  ⟨(1723/4096), (10773/25600), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(86133/204800), (1723/4096), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(21529/51200), (86133/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(21529/51200), (1723/4096), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows120_exclude : rows120.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows124 : List OuterRecord := [
  ⟨(2689/6400), (10773/25600), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(86099/204800), (21529/51200), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(43041/102400), (86099/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(43041/102400), (21529/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows124_exclude : rows124.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

end SparseHalfSuite.ForestPureRows03
#print axioms SparseHalfSuite.ForestPureRows03.rows096_exclude
#print axioms SparseHalfSuite.ForestPureRows03.rows100_exclude
#print axioms SparseHalfSuite.ForestPureRows03.rows104_exclude
#print axioms SparseHalfSuite.ForestPureRows03.rows108_exclude
#print axioms SparseHalfSuite.ForestPureRows03.rows112_exclude
#print axioms SparseHalfSuite.ForestPureRows03.rows116_exclude
#print axioms SparseHalfSuite.ForestPureRows03.rows120_exclude
#print axioms SparseHalfSuite.ForestPureRows03.rows124_exclude
