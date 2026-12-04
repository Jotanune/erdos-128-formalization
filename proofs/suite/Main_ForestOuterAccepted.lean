import Main_ForestOuterRows00
import Main_ForestOuterRows01
import Main_ForestOuterRows02
import Main_ForestOuterRows03
import Main_ForestOuterRows04
import Main_ForestOuterRows05
import Main_ForestOuterRows06
import Main_ForestGlobalReader
open SparseHalfSuite.Cuts SparseHalfSuite.Forest
namespace SparseHalfSuite.ForestOuterAccepted

def records : List OuterRecord :=
  ForestOuterRows00.rows000 ++
  ForestOuterRows00.rows004 ++
  ForestOuterRows00.rows008 ++
  ForestOuterRows00.rows012 ++
  ForestOuterRows00.rows016 ++
  ForestOuterRows00.rows020 ++
  ForestOuterRows00.rows024 ++
  ForestOuterRows00.rows028 ++
  ForestOuterRows01.rows032 ++
  ForestOuterRows01.rows036 ++
  ForestOuterRows01.rows040 ++
  ForestOuterRows01.rows044 ++
  ForestOuterRows01.rows048 ++
  ForestOuterRows01.rows052 ++
  ForestOuterRows01.rows056 ++
  ForestOuterRows01.rows060 ++
  ForestOuterRows02.rows064 ++
  ForestOuterRows02.rows068 ++
  ForestOuterRows02.rows072 ++
  ForestOuterRows02.rows076 ++
  ForestOuterRows02.rows080 ++
  ForestOuterRows02.rows084 ++
  ForestOuterRows02.rows088 ++
  ForestOuterRows02.rows092 ++
  ForestOuterRows03.rows096 ++
  ForestOuterRows03.rows100 ++
  ForestOuterRows03.rows104 ++
  ForestOuterRows03.rows108 ++
  ForestOuterRows03.rows112 ++
  ForestOuterRows03.rows116 ++
  ForestOuterRows03.rows120 ++
  ForestOuterRows03.rows124 ++
  ForestOuterRows04.rows128 ++
  ForestOuterRows04.rows132 ++
  ForestOuterRows04.rows136 ++
  ForestOuterRows04.rows140 ++
  ForestOuterRows04.rows144 ++
  ForestOuterRows04.rows148 ++
  ForestOuterRows04.rows152 ++
  ForestOuterRows04.rows156 ++
  ForestOuterRows05.rows160 ++
  ForestOuterRows05.rows164 ++
  ForestOuterRows05.rows168 ++
  ForestOuterRows05.rows172 ++
  ForestOuterRows05.rows176 ++
  ForestOuterRows05.rows180 ++
  ForestOuterRows05.rows184 ++
  ForestOuterRows05.rows188 ++
  ForestOuterRows06.rows192 ++
  ForestOuterRows06.rows196

theorem all_excluded : records.all (fun b=>b.excludes (49/2000))=true := by
  simp only [records,List.all_append,ForestOuterRows00.rows000_exclude,
    ForestOuterRows00.rows004_exclude,
    ForestOuterRows00.rows008_exclude,
    ForestOuterRows00.rows012_exclude,
    ForestOuterRows00.rows016_exclude,
    ForestOuterRows00.rows020_exclude,
    ForestOuterRows00.rows024_exclude,
    ForestOuterRows00.rows028_exclude,
    ForestOuterRows01.rows032_exclude,
    ForestOuterRows01.rows036_exclude,
    ForestOuterRows01.rows040_exclude,
    ForestOuterRows01.rows044_exclude,
    ForestOuterRows01.rows048_exclude,
    ForestOuterRows01.rows052_exclude,
    ForestOuterRows01.rows056_exclude,
    ForestOuterRows01.rows060_exclude,
    ForestOuterRows02.rows064_exclude,
    ForestOuterRows02.rows068_exclude,
    ForestOuterRows02.rows072_exclude,
    ForestOuterRows02.rows076_exclude,
    ForestOuterRows02.rows080_exclude,
    ForestOuterRows02.rows084_exclude,
    ForestOuterRows02.rows088_exclude,
    ForestOuterRows02.rows092_exclude,
    ForestOuterRows03.rows096_exclude,
    ForestOuterRows03.rows100_exclude,
    ForestOuterRows03.rows104_exclude,
    ForestOuterRows03.rows108_exclude,
    ForestOuterRows03.rows112_exclude,
    ForestOuterRows03.rows116_exclude,
    ForestOuterRows03.rows120_exclude,
    ForestOuterRows03.rows124_exclude,
    ForestOuterRows04.rows128_exclude,
    ForestOuterRows04.rows132_exclude,
    ForestOuterRows04.rows136_exclude,
    ForestOuterRows04.rows140_exclude,
    ForestOuterRows04.rows144_exclude,
    ForestOuterRows04.rows148_exclude,
    ForestOuterRows04.rows152_exclude,
    ForestOuterRows04.rows156_exclude,
    ForestOuterRows05.rows160_exclude,
    ForestOuterRows05.rows164_exclude,
    ForestOuterRows05.rows168_exclude,
    ForestOuterRows05.rows172_exclude,
    ForestOuterRows05.rows176_exclude,
    ForestOuterRows05.rows180_exclude,
    ForestOuterRows05.rows184_exclude,
    ForestOuterRows05.rows188_exclude,
    ForestOuterRows06.rows192_exclude,
    ForestOuterRows06.rows196_exclude,Bool.and_self]

theorem physical_exclusion (b : OuterRecord) (member : b∈records) {x z i L : ℝ}
    (inside : InBox (coord4 x z i L) b.box) : ¬ForestOuter (49/2000) x z i L := by
  simpa only [Rat.cast_div,Rat.cast_ofNat] using record_excludes b (49/2000) ((List.all_eq_true.mp all_excluded) b member) inside

end SparseHalfSuite.ForestOuterAccepted
#print axioms SparseHalfSuite.ForestOuterAccepted.all_excluded
#print axioms SparseHalfSuite.ForestOuterAccepted.physical_exclusion
