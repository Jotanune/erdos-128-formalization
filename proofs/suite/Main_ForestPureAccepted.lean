import Main_ForestPureRows00
import Main_ForestPureRows01
import Main_ForestPureRows02
import Main_ForestPureRows03
import Main_ForestPureRows04
import Main_ForestPureRows05
import Main_ForestPureRows06
import Main_ForestPureRows07
import Main_ForestPureRows08
import Main_ForestPureRows09
import Main_ForestPureRows10
import Main_ForestPureRows11
import Main_ForestPureRows12
import Main_ForestGlobalReader
open SparseHalfSuite.Cuts SparseHalfSuite.Forest
namespace SparseHalfSuite.ForestPureAccepted

def records : List OuterRecord :=
  ForestPureRows00.rows000 ++
  ForestPureRows00.rows004 ++
  ForestPureRows00.rows008 ++
  ForestPureRows00.rows012 ++
  ForestPureRows00.rows016 ++
  ForestPureRows00.rows020 ++
  ForestPureRows00.rows024 ++
  ForestPureRows00.rows028 ++
  ForestPureRows01.rows032 ++
  ForestPureRows01.rows036 ++
  ForestPureRows01.rows040 ++
  ForestPureRows01.rows044 ++
  ForestPureRows01.rows048 ++
  ForestPureRows01.rows052 ++
  ForestPureRows01.rows056 ++
  ForestPureRows01.rows060 ++
  ForestPureRows02.rows064 ++
  ForestPureRows02.rows068 ++
  ForestPureRows02.rows072 ++
  ForestPureRows02.rows076 ++
  ForestPureRows02.rows080 ++
  ForestPureRows02.rows084 ++
  ForestPureRows02.rows088 ++
  ForestPureRows02.rows092 ++
  ForestPureRows03.rows096 ++
  ForestPureRows03.rows100 ++
  ForestPureRows03.rows104 ++
  ForestPureRows03.rows108 ++
  ForestPureRows03.rows112 ++
  ForestPureRows03.rows116 ++
  ForestPureRows03.rows120 ++
  ForestPureRows03.rows124 ++
  ForestPureRows04.rows128 ++
  ForestPureRows04.rows132 ++
  ForestPureRows04.rows136 ++
  ForestPureRows04.rows140 ++
  ForestPureRows04.rows144 ++
  ForestPureRows04.rows148 ++
  ForestPureRows04.rows152 ++
  ForestPureRows04.rows156 ++
  ForestPureRows05.rows160 ++
  ForestPureRows05.rows164 ++
  ForestPureRows05.rows168 ++
  ForestPureRows05.rows172 ++
  ForestPureRows05.rows176 ++
  ForestPureRows05.rows180 ++
  ForestPureRows05.rows184 ++
  ForestPureRows05.rows188 ++
  ForestPureRows06.rows192 ++
  ForestPureRows06.rows196 ++
  ForestPureRows06.rows200 ++
  ForestPureRows06.rows204 ++
  ForestPureRows06.rows208 ++
  ForestPureRows06.rows212 ++
  ForestPureRows06.rows216 ++
  ForestPureRows06.rows220 ++
  ForestPureRows07.rows224 ++
  ForestPureRows07.rows228 ++
  ForestPureRows07.rows232 ++
  ForestPureRows07.rows236 ++
  ForestPureRows07.rows240 ++
  ForestPureRows07.rows244 ++
  ForestPureRows07.rows248 ++
  ForestPureRows07.rows252 ++
  ForestPureRows08.rows256 ++
  ForestPureRows08.rows260 ++
  ForestPureRows08.rows264 ++
  ForestPureRows08.rows268 ++
  ForestPureRows08.rows272 ++
  ForestPureRows08.rows276 ++
  ForestPureRows08.rows280 ++
  ForestPureRows08.rows284 ++
  ForestPureRows09.rows288 ++
  ForestPureRows09.rows292 ++
  ForestPureRows09.rows296 ++
  ForestPureRows09.rows300 ++
  ForestPureRows09.rows304 ++
  ForestPureRows09.rows308 ++
  ForestPureRows09.rows312 ++
  ForestPureRows09.rows316 ++
  ForestPureRows10.rows320 ++
  ForestPureRows10.rows324 ++
  ForestPureRows10.rows328 ++
  ForestPureRows10.rows332 ++
  ForestPureRows10.rows336 ++
  ForestPureRows10.rows340 ++
  ForestPureRows10.rows344 ++
  ForestPureRows10.rows348 ++
  ForestPureRows11.rows352 ++
  ForestPureRows11.rows356 ++
  ForestPureRows11.rows360 ++
  ForestPureRows11.rows364 ++
  ForestPureRows11.rows368 ++
  ForestPureRows11.rows372 ++
  ForestPureRows11.rows376 ++
  ForestPureRows11.rows380 ++
  ForestPureRows12.rows384

theorem all_excluded : records.all (fun b=>b.pureTest (49/2000))=true := by
  simp only [records,List.all_append,ForestPureRows00.rows000_exclude,
    ForestPureRows00.rows004_exclude,
    ForestPureRows00.rows008_exclude,
    ForestPureRows00.rows012_exclude,
    ForestPureRows00.rows016_exclude,
    ForestPureRows00.rows020_exclude,
    ForestPureRows00.rows024_exclude,
    ForestPureRows00.rows028_exclude,
    ForestPureRows01.rows032_exclude,
    ForestPureRows01.rows036_exclude,
    ForestPureRows01.rows040_exclude,
    ForestPureRows01.rows044_exclude,
    ForestPureRows01.rows048_exclude,
    ForestPureRows01.rows052_exclude,
    ForestPureRows01.rows056_exclude,
    ForestPureRows01.rows060_exclude,
    ForestPureRows02.rows064_exclude,
    ForestPureRows02.rows068_exclude,
    ForestPureRows02.rows072_exclude,
    ForestPureRows02.rows076_exclude,
    ForestPureRows02.rows080_exclude,
    ForestPureRows02.rows084_exclude,
    ForestPureRows02.rows088_exclude,
    ForestPureRows02.rows092_exclude,
    ForestPureRows03.rows096_exclude,
    ForestPureRows03.rows100_exclude,
    ForestPureRows03.rows104_exclude,
    ForestPureRows03.rows108_exclude,
    ForestPureRows03.rows112_exclude,
    ForestPureRows03.rows116_exclude,
    ForestPureRows03.rows120_exclude,
    ForestPureRows03.rows124_exclude,
    ForestPureRows04.rows128_exclude,
    ForestPureRows04.rows132_exclude,
    ForestPureRows04.rows136_exclude,
    ForestPureRows04.rows140_exclude,
    ForestPureRows04.rows144_exclude,
    ForestPureRows04.rows148_exclude,
    ForestPureRows04.rows152_exclude,
    ForestPureRows04.rows156_exclude,
    ForestPureRows05.rows160_exclude,
    ForestPureRows05.rows164_exclude,
    ForestPureRows05.rows168_exclude,
    ForestPureRows05.rows172_exclude,
    ForestPureRows05.rows176_exclude,
    ForestPureRows05.rows180_exclude,
    ForestPureRows05.rows184_exclude,
    ForestPureRows05.rows188_exclude,
    ForestPureRows06.rows192_exclude,
    ForestPureRows06.rows196_exclude,
    ForestPureRows06.rows200_exclude,
    ForestPureRows06.rows204_exclude,
    ForestPureRows06.rows208_exclude,
    ForestPureRows06.rows212_exclude,
    ForestPureRows06.rows216_exclude,
    ForestPureRows06.rows220_exclude,
    ForestPureRows07.rows224_exclude,
    ForestPureRows07.rows228_exclude,
    ForestPureRows07.rows232_exclude,
    ForestPureRows07.rows236_exclude,
    ForestPureRows07.rows240_exclude,
    ForestPureRows07.rows244_exclude,
    ForestPureRows07.rows248_exclude,
    ForestPureRows07.rows252_exclude,
    ForestPureRows08.rows256_exclude,
    ForestPureRows08.rows260_exclude,
    ForestPureRows08.rows264_exclude,
    ForestPureRows08.rows268_exclude,
    ForestPureRows08.rows272_exclude,
    ForestPureRows08.rows276_exclude,
    ForestPureRows08.rows280_exclude,
    ForestPureRows08.rows284_exclude,
    ForestPureRows09.rows288_exclude,
    ForestPureRows09.rows292_exclude,
    ForestPureRows09.rows296_exclude,
    ForestPureRows09.rows300_exclude,
    ForestPureRows09.rows304_exclude,
    ForestPureRows09.rows308_exclude,
    ForestPureRows09.rows312_exclude,
    ForestPureRows09.rows316_exclude,
    ForestPureRows10.rows320_exclude,
    ForestPureRows10.rows324_exclude,
    ForestPureRows10.rows328_exclude,
    ForestPureRows10.rows332_exclude,
    ForestPureRows10.rows336_exclude,
    ForestPureRows10.rows340_exclude,
    ForestPureRows10.rows344_exclude,
    ForestPureRows10.rows348_exclude,
    ForestPureRows11.rows352_exclude,
    ForestPureRows11.rows356_exclude,
    ForestPureRows11.rows360_exclude,
    ForestPureRows11.rows364_exclude,
    ForestPureRows11.rows368_exclude,
    ForestPureRows11.rows372_exclude,
    ForestPureRows11.rows376_exclude,
    ForestPureRows11.rows380_exclude,
    ForestPureRows12.rows384_exclude,Bool.and_self]

theorem physical_exclusion (b : OuterRecord) (member : b∈records) {x z i L : ℝ}
    (inside : InBox (coord4 x z i L) b.box) : ForestOuter (49/2000) x z i L → ¬PureOuter (49/2000) x z := by
  simpa only [Rat.cast_div,Rat.cast_ofNat] using pure_record_excludes b (49/2000) ((List.all_eq_true.mp all_excluded) b member) inside

end SparseHalfSuite.ForestPureAccepted
#print axioms SparseHalfSuite.ForestPureAccepted.all_excluded
#print axioms SparseHalfSuite.ForestPureAccepted.physical_exclusion
