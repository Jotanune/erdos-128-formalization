import Rigidity_OccurrenceColour
open Finset
namespace SparseHalfSuite.Graphon.Table08

def neighbours : Fin 12→Pattern12 := ![{1,2,3,4},{0,5,6,7},{0,5,6,8},{0,5,7,9},{0,6,9,10},{1,2,3,10},{1,2,4,11},{1,3,8,11},{2,7,9,10},{3,4,8,11},{4,5,8,11},{6,7,9,10}]
def families : Fin 3→Finset Pattern12 := ![{{0,5,6,7},{0,5,6,8},{0,5,6,9},{0,5,7,9},{0,5,8,11},{0,6,7,9},{0,6,7,10},{0,6,9,10},{0,7,9,10},{5,6,7,9}},
  {{1,2,3,4},{1,2,3,11},{1,2,4,11},{1,3,4,8},{1,3,4,11},{1,3,8,11},{1,4,8,11},{2,3,4,11},{3,4,8,11},{4,5,8,11}},
  {{1,2,3,10},{1,2,9,10},{2,7,9,10},{6,7,9,10}}]
theorem verified : ColourTableValid neighbours families := by native_decide

end SparseHalfSuite.Graphon.Table08
#print axioms SparseHalfSuite.Graphon.Table08.verified
