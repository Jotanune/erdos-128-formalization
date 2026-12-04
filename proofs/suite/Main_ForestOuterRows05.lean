import Main_ForestOuterTable
namespace SparseHalfSuite.ForestOuterRows05
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rows160 : List OuterRecord := [
  ⟨(41443/102400), (2073/5120), (17/32), (9/16), (1/25), (2/47), (63/128), 1⟩,
  ⟨(20713/51200), (41443/102400), (17/32), (9/16), (1/25), (2/47), (63/128), 1⟩,
  ⟨(2587/6400), (20713/51200), (9/16), (5/8), (1/25), (2/47), (63/128), 1⟩,
  ⟨(16567/40960), (20713/51200), (17/32), (9/16), (1/25), (2/47), (63/128), 1⟩]
theorem rows160_exclude : rows160.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows164 : List OuterRecord := [
  ⟨(41409/102400), (16567/40960), (17/32), (9/16), (1/25), (2/47), (63/128), 1⟩,
  ⟨(82801/204800), (41409/102400), (17/32), (9/16), (1/25), (2/47), (63/128), 1⟩,
  ⟨(10331/25600), (2587/6400), (5/8), (3/4), (1/25), (2/47), (63/128), 1⟩,
  ⟨(20679/51200), (2587/6400), (9/16), (5/8), (1/25), (2/47), (63/128), 1⟩]
theorem rows164_exclude : rows164.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows168 : List OuterRecord := [
  ⟨(41341/102400), (20679/51200), (9/16), (5/8), (1/25), (2/47), (63/128), 1⟩,
  ⟨(16533/40960), (41341/102400), (9/16), (5/8), (1/25), (2/47), (63/128), 1⟩,
  ⟨(10331/25600), (16533/40960), (9/16), (5/8), (1/25), (2/47), (63/128), 1⟩,
  ⟨(5157/12800), (10331/25600), (5/8), (3/4), (1/25), (2/47), (63/128), 1⟩]
theorem rows168_exclude : rows168.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows172 : List OuterRecord := [
  ⟨(4129/10240), (10331/25600), (19/32), (5/8), (1/25), (2/47), (63/128), 1⟩,
  ⟨(41273/102400), (4129/10240), (19/32), (5/8), (1/25), (2/47), (63/128), 1⟩,
  ⟨(82529/204800), (41273/102400), (19/32), (5/8), (1/25), (2/47), (63/128), 1⟩,
  ⟨(5157/12800), (82529/204800), (19/32), (5/8), (1/25), (2/47), (63/128), 1⟩]
theorem rows172_exclude : rows172.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows176 : List OuterRecord := [
  ⟨(20611/51200), (5157/12800), (5/8), (3/4), (1/25), (2/47), (63/128), 1⟩,
  ⟨(16499/40960), (5157/12800), (19/32), (5/8), (1/25), (2/47), (63/128), 1⟩,
  ⟨(41239/102400), (5157/12800), (39/64), (5/8), (1/25), (2/47), (63/128), 1⟩,
  ⟨(20611/51200), (41239/102400), (39/64), (5/8), (1/25), (2/47), (63/128), 1⟩]
theorem rows176_exclude : rows176.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows180 : List OuterRecord := [
  ⟨(8241/20480), (20611/51200), (5/8), (3/4), (1/25), (2/47), (63/128), 1⟩,
  ⟨(10297/25600), (8241/20480), (5/8), (3/4), (1/25), (2/47), (63/128), 1⟩,
  ⟨(82427/204800), (20611/51200), (39/64), (5/8), (1/25), (2/47), (63/128), 1⟩,
  ⟨(82359/204800), (10297/25600), (5/8), (3/4), (1/25), (2/47), (63/128), 1⟩]
theorem rows180_exclude : rows180.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows184 : List OuterRecord := [
  ⟨(41171/102400), (82359/204800), (5/8), (3/4), (1/25), (2/47), (63/128), 1⟩,
  ⟨(20577/51200), (10297/25600), (21/32), (11/16), (1/25), (2/47), (63/128), 1⟩,
  ⟨(20577/51200), (41171/102400), (41/64), (21/32), (1/25), (2/47), (63/128), 1⟩,
  ⟨(41137/102400), (20577/51200), (21/32), (11/16), (1/25), (2/47), (63/128), 1⟩]
theorem rows184_exclude : rows184.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows188 : List OuterRecord := [
  ⟨(82291/204800), (20577/51200), (41/64), (21/32), (1/25), (2/47), (63/128), 1⟩,
  ⟨(41137/102400), (82291/204800), (41/64), (21/32), (1/25), (2/47), (63/128), 1⟩,
  ⟨(257/640), (41137/102400), (21/32), (11/16), (1/25), (2/47), (63/128), 1⟩,
  ⟨(82257/204800), (41137/102400), (41/64), (21/32), (1/25), (2/47), (63/128), 1⟩]
theorem rows188_exclude : rows188.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

end SparseHalfSuite.ForestOuterRows05
#print axioms SparseHalfSuite.ForestOuterRows05.rows160_exclude
#print axioms SparseHalfSuite.ForestOuterRows05.rows164_exclude
#print axioms SparseHalfSuite.ForestOuterRows05.rows168_exclude
#print axioms SparseHalfSuite.ForestOuterRows05.rows172_exclude
#print axioms SparseHalfSuite.ForestOuterRows05.rows176_exclude
#print axioms SparseHalfSuite.ForestOuterRows05.rows180_exclude
#print axioms SparseHalfSuite.ForestOuterRows05.rows184_exclude
#print axioms SparseHalfSuite.ForestOuterRows05.rows188_exclude
