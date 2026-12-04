import Main_ForestOuterBand00
import Main_ForestOuterBand01
import Main_ForestOuterBand02
import Main_ForestOuterBand03
import Main_ForestOuterBand04
import Main_ForestOuterBand05
import Main_ForestOuterBand06
import Main_ForestOuterAccepted
open SparseHalfSuite.Cuts SparseHalfSuite.Forest
namespace SparseHalfSuite.OuterBand
theorem all_rows : ForestOuterAccepted.records.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by
  simp only [ForestOuterAccepted.records,List.all_append,SparseHalfSuite.OuterBand00.rows000,
    SparseHalfSuite.OuterBand00.rows004,
    SparseHalfSuite.OuterBand00.rows008,
    SparseHalfSuite.OuterBand00.rows012,
    SparseHalfSuite.OuterBand00.rows016,
    SparseHalfSuite.OuterBand00.rows020,
    SparseHalfSuite.OuterBand00.rows024,
    SparseHalfSuite.OuterBand00.rows028,
    SparseHalfSuite.OuterBand01.rows032,
    SparseHalfSuite.OuterBand01.rows036,
    SparseHalfSuite.OuterBand01.rows040,
    SparseHalfSuite.OuterBand01.rows044,
    SparseHalfSuite.OuterBand01.rows048,
    SparseHalfSuite.OuterBand01.rows052,
    SparseHalfSuite.OuterBand01.rows056,
    SparseHalfSuite.OuterBand01.rows060,
    SparseHalfSuite.OuterBand02.rows064,
    SparseHalfSuite.OuterBand02.rows068,
    SparseHalfSuite.OuterBand02.rows072,
    SparseHalfSuite.OuterBand02.rows076,
    SparseHalfSuite.OuterBand02.rows080,
    SparseHalfSuite.OuterBand02.rows084,
    SparseHalfSuite.OuterBand02.rows088,
    SparseHalfSuite.OuterBand02.rows092,
    SparseHalfSuite.OuterBand03.rows096,
    SparseHalfSuite.OuterBand03.rows100,
    SparseHalfSuite.OuterBand03.rows104,
    SparseHalfSuite.OuterBand03.rows108,
    SparseHalfSuite.OuterBand03.rows112,
    SparseHalfSuite.OuterBand03.rows116,
    SparseHalfSuite.OuterBand03.rows120,
    SparseHalfSuite.OuterBand03.rows124,
    SparseHalfSuite.OuterBand04.rows128,
    SparseHalfSuite.OuterBand04.rows132,
    SparseHalfSuite.OuterBand04.rows136,
    SparseHalfSuite.OuterBand04.rows140,
    SparseHalfSuite.OuterBand04.rows144,
    SparseHalfSuite.OuterBand04.rows148,
    SparseHalfSuite.OuterBand04.rows152,
    SparseHalfSuite.OuterBand04.rows156,
    SparseHalfSuite.OuterBand05.rows160,
    SparseHalfSuite.OuterBand05.rows164,
    SparseHalfSuite.OuterBand05.rows168,
    SparseHalfSuite.OuterBand05.rows172,
    SparseHalfSuite.OuterBand05.rows176,
    SparseHalfSuite.OuterBand05.rows180,
    SparseHalfSuite.OuterBand05.rows184,
    SparseHalfSuite.OuterBand05.rows188,
    SparseHalfSuite.OuterBand06.rows192,
    SparseHalfSuite.OuterBand06.rows196,Bool.and_self]
theorem all_thresholds (b : OuterRecord) (member : b∈ForestOuterAccepted.records) {T : ℚ} (low : bandBottom≤T) (_high : T≤bandTop)
    {x z i L : ℝ} (point : InBox (coord4 x z i L) b.box) : ¬ForestOuter T x z i L := by
  have row:=(List.all_eq_true.mp all_rows) b member
  change (b.excludes bandBottom && decide (b.zl≤b.zh))=true at row
  simp only [Bool.and_eq_true] at row
  obtain ⟨check,order⟩:=row
  exact record_excludes b T (outer_test_mono b low (of_decide_eq_true order) check) point
end SparseHalfSuite.OuterBand
#print axioms SparseHalfSuite.OuterBand.all_rows
#print axioms SparseHalfSuite.OuterBand.all_thresholds
