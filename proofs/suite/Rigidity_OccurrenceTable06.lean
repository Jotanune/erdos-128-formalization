import Rigidity_OccurrenceColour
open Finset
namespace SparseHalfSuite.Graphon.Table06

def neighbours : Fin 12→Pattern12 := ![{1,2,3,4},{0,5,6,7},{0,5,6,8},{0,5,6,9},{0,7,8,10},{1,2,3,10},{1,2,3,11},{1,4,9,11},{2,4,9,11},{3,7,8,10},{4,5,9,11},{6,7,8,10}]
def families : Fin 3→Finset Pattern12 := ![{{0,5,6,7},{0,5,6,8},{0,5,7,8},{0,6,7,8},{0,6,7,10},{0,6,8,10},{0,7,8,10},{3,7,8,10},{5,6,7,8},{6,7,8,10}},
  {{1,2,3,4},{1,2,3,10},{1,2,3,11},{1,2,4,9},{1,2,4,11},{1,2,9,11},{1,3,4,11},{1,3,8,10},{2,3,4,11},{2,3,7,10}},
  {{0,5,6,9},{0,5,9,11},{1,4,9,11},{2,4,9,11},{4,5,6,9},{4,5,9,11}}]
theorem verified : ColourTableValid neighbours families := by native_decide

end SparseHalfSuite.Graphon.Table06
#print axioms SparseHalfSuite.Graphon.Table06.verified
