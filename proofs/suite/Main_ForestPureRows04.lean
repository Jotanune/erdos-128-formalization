import Main_ForestPureTable
namespace SparseHalfSuite.ForestPureRows04
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rows128 : List OuterRecord := [
  ⟨(17213/40960), (43041/102400), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(2689/6400), (17213/40960), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(2689/6400), (43041/102400), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(86031/204800), (2689/6400), (7/16), (29/64), (1/25), (2/47), 0, 1⟩]
theorem rows128_exclude : rows128.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows132 : List OuterRecord := [
  ⟨(43007/102400), (86031/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(43007/102400), (2689/6400), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(172011/409600), (43007/102400), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(85997/204800), (172011/409600), (7/16), (29/64), (1/25), (2/47), 0, 1⟩]
theorem rows132_exclude : rows132.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows136 : List OuterRecord := [
  ⟨(171977/409600), (85997/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(4299/10240), (171977/409600), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(4299/10240), (43007/102400), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(10739/25600), (2689/6400), (1/4), (3/8), (1/25), (2/47), 0, 1⟩]
theorem rows136_exclude : rows136.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows140 : List OuterRecord := [
  ⟨(171943/409600), (4299/10240), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(85963/204800), (171943/409600), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(171909/409600), (85963/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(42973/102400), (171909/409600), (7/16), (29/64), (1/25), (2/47), 0, 1⟩]
theorem rows140_exclude : rows140.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows144 : List OuterRecord := [
  ⟨(42973/102400), (4299/10240), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(6875/16384), (42973/102400), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(85929/204800), (6875/16384), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(171841/409600), (85929/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩]
theorem rows144_exclude : rows144.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows148 : List OuterRecord := [
  ⟨(10739/25600), (171841/409600), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(10739/25600), (42973/102400), (3/8), (7/16), (1/25), (2/47), 0, 1⟩,
  ⟨(167/400), (2689/6400), 0, (1/4), (1/25), (2/47), 0, 1⟩,
  ⟨(171807/409600), (10739/25600), (7/16), (29/64), (1/25), (2/47), 0, 1⟩]
theorem rows148_exclude : rows148.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows152 : List OuterRecord := [
  ⟨(17179/40960), (171807/409600), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(171773/409600), (17179/40960), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(42939/102400), (171773/409600), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(42939/102400), (10739/25600), (3/8), (7/16), (1/25), (2/47), 0, 1⟩]
theorem rows152_exclude : rows152.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

def rows156 : List OuterRecord := [
  ⟨(85861/204800), (42939/102400), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(21461/51200), (85861/204800), (7/16), (29/64), (1/25), (2/47), 0, 1⟩,
  ⟨(5361/12800), (10739/25600), (1/4), (3/8), (1/25), (2/47), 0, 1⟩,
  ⟨(85827/204800), (21461/51200), (7/16), (29/64), (1/25), (2/47), 0, 1⟩]
theorem rows156_exclude : rows156.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

end SparseHalfSuite.ForestPureRows04
#print axioms SparseHalfSuite.ForestPureRows04.rows128_exclude
#print axioms SparseHalfSuite.ForestPureRows04.rows132_exclude
#print axioms SparseHalfSuite.ForestPureRows04.rows136_exclude
#print axioms SparseHalfSuite.ForestPureRows04.rows140_exclude
#print axioms SparseHalfSuite.ForestPureRows04.rows144_exclude
#print axioms SparseHalfSuite.ForestPureRows04.rows148_exclude
#print axioms SparseHalfSuite.ForestPureRows04.rows152_exclude
#print axioms SparseHalfSuite.ForestPureRows04.rows156_exclude
