import Main_ForestPureTable
namespace SparseHalfSuite.ForestPureRows00
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rows000 : List OuterRecord := [
  ⟨(2859/6400), (719/1600), 0, 1, (1/25), (2/47), 0, 1⟩,
  ⟨(113/256), (5667/12800), 0, (1/2), (1/25), (2/47), 0, 1⟩,
  ⟨(5633/12800), (113/256), 0, (1/2), (1/25), (2/47), 0, 1⟩,
  ⟨(11249/25600), (5633/12800), 0, (1/2), (1/25), (2/47), 0, 1⟩]
theorem rows000_exclude : rows000.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows004 : List OuterRecord := [
  ⟨(351/800), (11249/25600), 0, (1/2), (1/25), (2/47), 0, 1⟩,
  ⟨(2243/5120), (351/800), 0, (1/2), (1/25), (2/47), 0, 1⟩,
  ⟨(5599/12800), (2243/5120), 0, (1/2), (1/25), (2/47), 0, 1⟩,
  ⟨(11181/25600), (5599/12800), 0, (1/2), (1/25), (2/47), 0, 1⟩]
theorem rows004_exclude : rows004.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows008 : List OuterRecord := [
  ⟨(2791/6400), (11181/25600), 0, (1/2), (1/25), (2/47), 0, 1⟩,
  ⟨(11147/25600), (2791/6400), 0, (1/2), (1/25), (2/47), 0, 1⟩,
  ⟨(22277/51200), (11147/25600), 0, (1/2), (1/25), (2/47), 0, 1⟩,
  ⟨(1113/2560), (22277/51200), 0, (1/2), (1/25), (2/47), 0, 1⟩]
theorem rows008_exclude : rows008.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows012 : List OuterRecord := [
  ⟨(1113/2560), (2791/6400), 0, (1/4), (1/25), (2/47), 0, 1⟩,
  ⟨(22243/51200), (1113/2560), 0, (1/2), (1/25), (2/47), 0, 1⟩,
  ⟨(11113/25600), (22243/51200), 0, (1/2), (1/25), (2/47), 0, 1⟩,
  ⟨(1387/3200), (1113/2560), 0, (1/4), (1/25), (2/47), 0, 1⟩]
theorem rows012_exclude : rows012.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows016 : List OuterRecord := [
  ⟨(22209/51200), (11113/25600), 0, (1/2), (1/25), (2/47), 0, 1⟩,
  ⟨(1387/3200), (22209/51200), 0, (1/2), (1/25), (2/47), 0, 1⟩,
  ⟨(887/2048), (1387/3200), 0, (1/2), (1/25), (2/47), 0, 1⟩,
  ⟨(11079/25600), (887/2048), 0, (1/2), (1/25), (2/47), 0, 1⟩]
theorem rows016_exclude : rows016.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows020 : List OuterRecord := [
  ⟨(5531/12800), (1387/3200), 0, (1/4), (1/25), (2/47), 0, 1⟩,
  ⟨(44299/102400), (11079/25600), 0, (1/2), (1/25), (2/47), 0, 1⟩,
  ⟨(22141/51200), (44299/102400), 0, (1/2), (1/25), (2/47), 0, 1⟩,
  ⟨(5531/12800), (1387/3200), (1/4), (3/8), (1/25), (2/47), 0, 1⟩]
theorem rows020_exclude : rows020.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows024 : List OuterRecord := [
  ⟨(22107/51200), (44231/102400), 0, (1/2), (1/25), (2/47), 0, 1⟩,
  ⟨(2209/5120), (5531/12800), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(44197/102400), (22107/51200), 0, (1/2), (1/25), (2/47), 0, 1⟩,
  ⟨(2209/5120), (44197/102400), 0, (1/2), (1/25), (2/47), 0, 1⟩]
theorem rows024_exclude : rows024.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows028 : List OuterRecord := [
  ⟨(2757/6400), (5531/12800), 0, (1/4), (1/25), (2/47), 0, 1⟩,
  ⟨(44163/102400), (2209/5120), 0, (1/2), (1/25), (2/47), 0, 1⟩,
  ⟨(2757/6400), (2209/5120), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(2757/6400), (2209/5120), (1/4), (3/8), (1/25), (2/47), 0, 1⟩]
theorem rows028_exclude : rows028.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

end SparseHalfSuite.ForestPureRows00
#print axioms SparseHalfSuite.ForestPureRows00.rows000_exclude
#print axioms SparseHalfSuite.ForestPureRows00.rows004_exclude
#print axioms SparseHalfSuite.ForestPureRows00.rows008_exclude
#print axioms SparseHalfSuite.ForestPureRows00.rows012_exclude
#print axioms SparseHalfSuite.ForestPureRows00.rows016_exclude
#print axioms SparseHalfSuite.ForestPureRows00.rows020_exclude
#print axioms SparseHalfSuite.ForestPureRows00.rows024_exclude
#print axioms SparseHalfSuite.ForestPureRows00.rows028_exclude
