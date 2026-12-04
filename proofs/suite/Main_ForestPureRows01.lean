import Main_ForestPureTable
namespace SparseHalfSuite.ForestPureRows01
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rows032 : List OuterRecord := [
  ⟨(22039/51200), (2757/6400), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(11011/25600), (2757/6400), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(11011/25600), (22039/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(5497/12800), (2757/6400), 0, (1/4), (1/25), (2/47), 0, 1⟩]
theorem rows032_exclude : rows032.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows036 : List OuterRecord := [
  ⟨(4401/10240), (11011/25600), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(5497/12800), (11011/25600), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(5497/12800), (4401/10240), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(21971/51200), (5497/12800), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows036_exclude : rows036.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows040 : List OuterRecord := [
  ⟨(10977/25600), (5497/12800), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(10977/25600), (21971/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(137/320), (5497/12800), 0, (1/4), (1/25), (2/47), 0, 1⟩,
  ⟨(21937/51200), (10977/25600), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows040_exclude : rows040.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows044 : List OuterRecord := [
  ⟨(137/320), (10977/25600), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(137/320), (21937/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(21903/51200), (137/320), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(10943/25600), (137/320), (1/4), (3/8), (1/25), (2/47), 0, 1⟩]
theorem rows044_exclude : rows044.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows048 : List OuterRecord := [
  ⟨(10943/25600), (21903/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(5463/12800), (137/320), 0, (1/4), (1/25), (2/47), 0, 1⟩,
  ⟨(21869/51200), (10943/25600), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(5463/12800), (10943/25600), (1/4), (3/8), (1/25), (2/47), 0, 1⟩]
theorem rows048_exclude : rows048.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows052 : List OuterRecord := [
  ⟨(5463/12800), (21869/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(4367/10240), (5463/12800), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(10909/25600), (5463/12800), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(10909/25600), (4367/10240), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows052_exclude : rows052.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows056 : List OuterRecord := [
  ⟨(2723/6400), (5463/12800), 0, (1/4), (1/25), (2/47), 0, 1⟩,
  ⟨(21801/51200), (10909/25600), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(2723/6400), (10909/25600), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(2723/6400), (21801/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows056_exclude : rows056.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows060 : List OuterRecord := [
  ⟨(21767/51200), (2723/6400), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(435/1024), (2723/6400), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(435/1024), (21767/51200), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(1353/3200), (2723/6400), 0, (1/4), (1/25), (2/47), 0, 1⟩]
theorem rows060_exclude : rows060.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

end SparseHalfSuite.ForestPureRows01
#print axioms SparseHalfSuite.ForestPureRows01.rows032_exclude
#print axioms SparseHalfSuite.ForestPureRows01.rows036_exclude
#print axioms SparseHalfSuite.ForestPureRows01.rows040_exclude
#print axioms SparseHalfSuite.ForestPureRows01.rows044_exclude
#print axioms SparseHalfSuite.ForestPureRows01.rows048_exclude
#print axioms SparseHalfSuite.ForestPureRows01.rows052_exclude
#print axioms SparseHalfSuite.ForestPureRows01.rows056_exclude
#print axioms SparseHalfSuite.ForestPureRows01.rows060_exclude
