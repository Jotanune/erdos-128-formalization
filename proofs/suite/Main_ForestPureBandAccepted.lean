import Main_ForestPureBand00
import Main_ForestPureBand01
import Main_ForestPureBand02
import Main_ForestPureBand03
import Main_ForestPureBand04
import Main_ForestPureBand05
import Main_ForestPureBand06
import Main_ForestPureBand07
import Main_ForestPureBand08
import Main_ForestPureBand09
import Main_ForestPureBand10
import Main_ForestPureBand11
import Main_ForestPureBand12
import Main_ForestPureAccepted
open SparseHalfSuite.Cuts SparseHalfSuite.Forest
namespace SparseHalfSuite.PureBand
theorem all_rows : ForestPureAccepted.records.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by
  simp only [ForestPureAccepted.records,List.all_append,SparseHalfSuite.PureBand00.rows000,
    SparseHalfSuite.PureBand00.rows004,
    SparseHalfSuite.PureBand00.rows008,
    SparseHalfSuite.PureBand00.rows012,
    SparseHalfSuite.PureBand00.rows016,
    SparseHalfSuite.PureBand00.rows020,
    SparseHalfSuite.PureBand00.rows024,
    SparseHalfSuite.PureBand00.rows028,
    SparseHalfSuite.PureBand01.rows032,
    SparseHalfSuite.PureBand01.rows036,
    SparseHalfSuite.PureBand01.rows040,
    SparseHalfSuite.PureBand01.rows044,
    SparseHalfSuite.PureBand01.rows048,
    SparseHalfSuite.PureBand01.rows052,
    SparseHalfSuite.PureBand01.rows056,
    SparseHalfSuite.PureBand01.rows060,
    SparseHalfSuite.PureBand02.rows064,
    SparseHalfSuite.PureBand02.rows068,
    SparseHalfSuite.PureBand02.rows072,
    SparseHalfSuite.PureBand02.rows076,
    SparseHalfSuite.PureBand02.rows080,
    SparseHalfSuite.PureBand02.rows084,
    SparseHalfSuite.PureBand02.rows088,
    SparseHalfSuite.PureBand02.rows092,
    SparseHalfSuite.PureBand03.rows096,
    SparseHalfSuite.PureBand03.rows100,
    SparseHalfSuite.PureBand03.rows104,
    SparseHalfSuite.PureBand03.rows108,
    SparseHalfSuite.PureBand03.rows112,
    SparseHalfSuite.PureBand03.rows116,
    SparseHalfSuite.PureBand03.rows120,
    SparseHalfSuite.PureBand03.rows124,
    SparseHalfSuite.PureBand04.rows128,
    SparseHalfSuite.PureBand04.rows132,
    SparseHalfSuite.PureBand04.rows136,
    SparseHalfSuite.PureBand04.rows140,
    SparseHalfSuite.PureBand04.rows144,
    SparseHalfSuite.PureBand04.rows148,
    SparseHalfSuite.PureBand04.rows152,
    SparseHalfSuite.PureBand04.rows156,
    SparseHalfSuite.PureBand05.rows160,
    SparseHalfSuite.PureBand05.rows164,
    SparseHalfSuite.PureBand05.rows168,
    SparseHalfSuite.PureBand05.rows172,
    SparseHalfSuite.PureBand05.rows176,
    SparseHalfSuite.PureBand05.rows180,
    SparseHalfSuite.PureBand05.rows184,
    SparseHalfSuite.PureBand05.rows188,
    SparseHalfSuite.PureBand06.rows192,
    SparseHalfSuite.PureBand06.rows196,
    SparseHalfSuite.PureBand06.rows200,
    SparseHalfSuite.PureBand06.rows204,
    SparseHalfSuite.PureBand06.rows208,
    SparseHalfSuite.PureBand06.rows212,
    SparseHalfSuite.PureBand06.rows216,
    SparseHalfSuite.PureBand06.rows220,
    SparseHalfSuite.PureBand07.rows224,
    SparseHalfSuite.PureBand07.rows228,
    SparseHalfSuite.PureBand07.rows232,
    SparseHalfSuite.PureBand07.rows236,
    SparseHalfSuite.PureBand07.rows240,
    SparseHalfSuite.PureBand07.rows244,
    SparseHalfSuite.PureBand07.rows248,
    SparseHalfSuite.PureBand07.rows252,
    SparseHalfSuite.PureBand08.rows256,
    SparseHalfSuite.PureBand08.rows260,
    SparseHalfSuite.PureBand08.rows264,
    SparseHalfSuite.PureBand08.rows268,
    SparseHalfSuite.PureBand08.rows272,
    SparseHalfSuite.PureBand08.rows276,
    SparseHalfSuite.PureBand08.rows280,
    SparseHalfSuite.PureBand08.rows284,
    SparseHalfSuite.PureBand09.rows288,
    SparseHalfSuite.PureBand09.rows292,
    SparseHalfSuite.PureBand09.rows296,
    SparseHalfSuite.PureBand09.rows300,
    SparseHalfSuite.PureBand09.rows304,
    SparseHalfSuite.PureBand09.rows308,
    SparseHalfSuite.PureBand09.rows312,
    SparseHalfSuite.PureBand09.rows316,
    SparseHalfSuite.PureBand10.rows320,
    SparseHalfSuite.PureBand10.rows324,
    SparseHalfSuite.PureBand10.rows328,
    SparseHalfSuite.PureBand10.rows332,
    SparseHalfSuite.PureBand10.rows336,
    SparseHalfSuite.PureBand10.rows340,
    SparseHalfSuite.PureBand10.rows344,
    SparseHalfSuite.PureBand10.rows348,
    SparseHalfSuite.PureBand11.rows352,
    SparseHalfSuite.PureBand11.rows356,
    SparseHalfSuite.PureBand11.rows360,
    SparseHalfSuite.PureBand11.rows364,
    SparseHalfSuite.PureBand11.rows368,
    SparseHalfSuite.PureBand11.rows372,
    SparseHalfSuite.PureBand11.rows376,
    SparseHalfSuite.PureBand11.rows380,
    SparseHalfSuite.PureBand12.rows384,Bool.and_self]
theorem all_thresholds (b : OuterRecord) (member : b∈ForestPureAccepted.records) {T : ℚ} (low : bandBottom≤T) (high : T≤bandTop)
    {x z i L : ℝ} (point : InBox (coord4 x z i L) b.box) : ForestOuter T x z i L → ¬PureOuter T x z := by
  have row:=(List.all_eq_true.mp all_rows) b member
  exact pure_record_excludes b T (pure_band_sound b low high row) point
end SparseHalfSuite.PureBand
#print axioms SparseHalfSuite.PureBand.all_rows
#print axioms SparseHalfSuite.PureBand.all_thresholds
