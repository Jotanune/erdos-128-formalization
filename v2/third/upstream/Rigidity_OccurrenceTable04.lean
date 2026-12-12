import Rigidity_OccurrenceColour
open Finset
namespace SparseHalfSuite.Graphon.Table04

def neighbours : Fin 12→Pattern12 := ![{1,2,3,4},{0,5,6,7},{0,5,6,7},{0,5,8,9},{0,8,9,10},{1,2,3,11},{1,2,8,10},{1,2,9,10},{3,4,6,11},{3,4,7,11},{4,6,7,11},{5,8,9,10}]
def families : Fin 3→Finset Pattern12 := ![{{0,5,6,7},{0,5,6,9},{0,5,7,8},{0,5,8,9},{0,5,8,10},{0,5,9,10},{0,8,9,10},{5,8,9,10}},
  {{1,2,3,4},{1,2,3,10},{1,2,3,11},{1,2,4,11},{1,2,8,9},{1,2,8,10},{1,2,9,10},{1,8,9,10},{2,8,9,10}},
  {{0,6,7,11},{1,3,4,11},{2,3,4,11},{3,4,6,7},{3,4,6,11},{3,4,7,11},{3,6,7,11},{4,5,6,7},{4,6,7,11}}]
theorem verified : ColourTableValid neighbours families := by native_decide

end SparseHalfSuite.Graphon.Table04
#print axioms SparseHalfSuite.Graphon.Table04.verified
