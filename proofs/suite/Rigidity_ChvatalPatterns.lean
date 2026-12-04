import Rigidity_ChvatalCoreBound
import Rigidity_OccurrenceColour
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports

theorem pattern_labels : (∀ i j,pattern i=pattern j → i=j) ∧ ∀ j,pattern (baseLabel j)=near j := by decide +kernel

theorem full_catalogue : Graphon.patternCandidates near ⊆ univ.image pattern := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.pattern_labels
#print axioms SparseHalfSuite.ChvatalModel.Supports.full_catalogue
