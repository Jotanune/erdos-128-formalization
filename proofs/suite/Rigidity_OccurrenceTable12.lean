import Rigidity_OccurrenceColour
open Finset
namespace SparseHalfSuite.Graphon.Table12

def neighbours : Fin 12→Pattern12 := ![{1,2,3,4},{0,5,6,7},{0,5,8,9},{0,6,8,10},{0,7,9,11},{1,2,10,11},{1,3,9,11},{1,4,8,10},{2,3,7,11},{2,4,6,10},{3,5,7,9},{4,5,6,8}]
def families : Fin 3→Finset Pattern12 := ![{{0,5,6,7},{0,5,6,8},{0,5,7,9},{0,5,8,9},{0,6,8,10},{4,5,6,8}},
  {{0,7,9,11},{1,2,3,11},{1,3,9,11},{2,3,7,11},{3,5,7,9},{3,7,9,11}},
  {{1,2,3,4},{1,2,4,10},{1,2,10,11},{1,4,8,10},{2,4,6,10},{4,6,8,10}}]
theorem verified : ColourTableValid neighbours families := by native_decide

end SparseHalfSuite.Graphon.Table12
#print axioms SparseHalfSuite.Graphon.Table12.verified
