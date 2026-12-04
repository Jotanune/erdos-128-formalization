import Main_ForestOuterTable
namespace SparseHalfSuite.ForestOuterRows00
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rows000 : List OuterRecord := [
  ⟨(291/640), (23/50), 0, 1, (1/25), (2/47), 0, 1⟩,
  ⟨(2893/6400), (291/640), 0, 1, (1/25), (2/47), 0, 1⟩,
  ⟨(5769/12800), (2893/6400), 0, 1, (1/25), (2/47), 0, 1⟩,
  ⟨(719/1600), (5769/12800), 0, 1, (1/25), (2/47), 0, 1⟩]
theorem rows000_exclude : rows000.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows004 : List OuterRecord := [
  ⟨(1147/2560), (719/1600), 0, 1, (1/25), (2/47), 0, 1⟩,
  ⟨(167/400), (23/50), 0, 1, (1/25), (2/47), (1/2), 1⟩,
  ⟨(5361/12800), (2689/6400), 0, 1, (797/18800), (2/47), (247/512), 1⟩,
  ⟨(10739/25600), (4299/10240), (3/8), (1/2), (1/25), (97/2350), 0, 1⟩]
theorem rows004_exclude : rows004.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows008 : List OuterRecord := [
  ⟨(21461/51200), (10739/25600), 0, 1, (1597/37600), (2/47), (987/2048), 1⟩,
  ⟨(21461/51200), (10739/25600), (3/8), (1/2), (1/25), (97/2350), 0, 1⟩,
  ⟨(5361/12800), (21461/51200), (3/8), (1/2), (1/25), (97/2350), 0, 1⟩,
  ⟨(167/400), (5361/12800), (1/2), 1, (1/25), (97/2350), 0, 1⟩]
theorem rows008_exclude : rows008.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows012 : List OuterRecord := [
  ⟨(167/400), (2689/6400), 0, 1, (1/25), (2/47), (63/128), 1⟩,
  ⟨(167/400), (2689/6400), (1/2), 1, (1/25), (2/47), (125/256), 1⟩,
  ⟨(85589/204800), (34239/81920), (1/2), 1, (1/25), (2/47), (249/512), 1⟩,
  ⟨(342339/819200), (85589/204800), (1/2), 1, (1/25), (2/47), (249/512), 1⟩]
theorem rows012_exclude : rows012.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows016 : List OuterRecord := [
  ⟨(171161/409600), (342339/819200), (1/2), 1, (1/25), (2/47), (249/512), 1⟩,
  ⟨(684627/1638400), (171161/409600), (1/2), 1, (1/25), (2/47), (249/512), 1⟩,
  ⟨(21393/51200), (85589/204800), (65/128), (33/64), (1/25), (2/47), (249/512), 1⟩,
  ⟨(21393/51200), (171161/409600), (129/256), (65/128), (1/25), (2/47), (249/512), 1⟩]
theorem rows016_exclude : rows016.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows020 : List OuterRecord := [
  ⟨(171127/409600), (21393/51200), (65/128), (33/64), (1/25), (2/47), (249/512), 1⟩,
  ⟨(342271/819200), (21393/51200), (129/256), (65/128), (1/25), (2/47), (249/512), 1⟩,
  ⟨(27381/65536), (342271/819200), (129/256), (65/128), (1/25), (2/47), (249/512), 1⟩,
  ⟨(171127/409600), (27381/65536), (129/256), (65/128), (1/25), (2/47), (249/512), 1⟩]
theorem rows020_exclude : rows020.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows024 : List OuterRecord := [
  ⟨(17111/40960), (21393/51200), (33/64), (17/32), (1/25), (2/47), (249/512), 1⟩,
  ⟨(17111/40960), (171127/409600), (65/128), (33/64), (1/25), (2/47), (249/512), 1⟩,
  ⟨(42769/102400), (17111/40960), (33/64), (17/32), (1/25), (2/47), (249/512), 1⟩,
  ⟨(342203/819200), (17111/40960), (65/128), (33/64), (1/25), (2/47), (249/512), 1⟩]
theorem rows024_exclude : rows024.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows028 : List OuterRecord := [
  ⟨(684389/1638400), (342203/819200), (65/128), (33/64), (1/25), (2/47), (249/512), 1⟩,
  ⟨(171093/409600), (684389/1638400), (65/128), (33/64), (1/25), (2/47), (249/512), 1⟩,
  ⟨(342169/819200), (171093/409600), (131/256), (33/64), (1/25), (2/47), (249/512), 1⟩,
  ⟨(42769/102400), (342169/819200), (131/256), (33/64), (1/25), (2/47), (249/512), 1⟩]
theorem rows028_exclude : rows028.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

end SparseHalfSuite.ForestOuterRows00
#print axioms SparseHalfSuite.ForestOuterRows00.rows000_exclude
#print axioms SparseHalfSuite.ForestOuterRows00.rows004_exclude
#print axioms SparseHalfSuite.ForestOuterRows00.rows008_exclude
#print axioms SparseHalfSuite.ForestOuterRows00.rows012_exclude
#print axioms SparseHalfSuite.ForestOuterRows00.rows016_exclude
#print axioms SparseHalfSuite.ForestOuterRows00.rows020_exclude
#print axioms SparseHalfSuite.ForestOuterRows00.rows024_exclude
#print axioms SparseHalfSuite.ForestOuterRows00.rows028_exclude
