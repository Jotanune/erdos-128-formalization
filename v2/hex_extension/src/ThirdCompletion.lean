import HexCompletion
import ArcMain
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third
open Minimum PathStructure DegreeReduction Hexagon Vega
noncomputable section
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} [DecidableEq I]

theorem weighted_vega {n : ℕ} {u : V (Crown.Site n)} (h : Crown.Weighted u) :
    beta (Crown.graph n) u < 1/50 := Crown.weighted_vega h Arc.ordinary

theorem small_hexagon (obstruction : Six.LastCase E w) :
    beta (matrixOf E) w < 1/50 := Six.last_strict Arc.ordinary obstruction

theorem finite_reduction (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (maxi : MaximalTF E) (law : capacities w) (positive : ∀ i,0<w i)
    (low : ∀ i,1/3≤row (matrixOf E) w i) (costly : 1/50≤beta (matrixOf E) w) :
    FourOccurrenceProperty E ∨ ThreeColours E :=
  Six.finite_split Arc.ordinary sy ir tf maxi law positive low costly

end
end SparseHalfSuite.Graphon.Third
#print axioms SparseHalfSuite.Graphon.Third.weighted_vega
#print axioms SparseHalfSuite.Graphon.Third.small_hexagon
#print axioms SparseHalfSuite.Graphon.Third.finite_reduction
#check SparseHalfSuite.Graphon.Third.Arc.ordinary
#check SparseHalfSuite.Graphon.Third.weighted_vega
#check SparseHalfSuite.Graphon.Third.small_hexagon
#check SparseHalfSuite.Graphon.Third.finite_reduction
