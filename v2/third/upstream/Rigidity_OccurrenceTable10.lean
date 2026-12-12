import Rigidity_OccurrenceColour
open Finset
namespace SparseHalfSuite.Graphon.Table10

def neighbours : Fin 12→Pattern12 := ![{1,2,3,4},{0,5,6,7},{0,5,6,8},{0,5,9,10},{0,7,8,9},{1,2,3,11},{1,2,9,10},{1,4,10,11},{2,4,10,11},{3,4,6,11},{3,6,7,8},{5,7,8,9}]
def families : Fin 3→Finset Pattern12 := ![{{0,5,6,7},{0,5,6,8},{0,5,7,8},{0,5,7,9},{0,5,8,9},{0,5,9,10},{0,6,7,8},{0,7,8,9},{5,6,7,8},{5,7,8,9}},
  {{1,2,3,4},{1,2,3,11},{1,2,4,10},{1,2,4,11},{1,2,9,10},{1,2,10,11},{1,3,4,11},{1,4,10,11},{2,3,4,11},{2,4,10,11}},
  {{3,4,6,11},{3,6,7,8}}]
theorem verified : ColourTableValid neighbours families := by native_decide

end SparseHalfSuite.Graphon.Table10
#print axioms SparseHalfSuite.Graphon.Table10.verified
