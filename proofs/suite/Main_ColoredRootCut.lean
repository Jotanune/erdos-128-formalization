import Main_ColoredPairPrices
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def edgeColour (E : I→I→Prop) [DecidableRel E] (a b k : I) : ℝ :=
  if E a k then 1 else if E b k then 0 else 1/2

omit [Fintype I] [DecidableEq I] in
theorem edge_colour_cost (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (tf : PathStructure.TriangleFree E) (a b v z : I) (anchor : E a b) :
    fracPrice (matrixOf E) (edgeColour E a b) (v,z)=
      if E v z ∧ ¬((E a v ∧ E b z) ∨ (E b v ∧ E a z)) then 1/4 else 0 := by
  by_cases e:E v z
  · have a0 : ¬(E a v ∧ E a z):=fun h=>tf a v z h.1 e (sy h.2)
    have b0 : ¬(E b v ∧ E b z):=fun h=>tf b v z h.1 e (sy h.2)
    have v0 : ¬(E a v ∧ E b v):=fun h=>tf a b v anchor h.2 (sy h.1)
    have z0 : ¬(E a z ∧ E b z):=fun h=>tf a b z anchor h.2 (sy h.1)
    by_cases av:E a v <;> by_cases az:E a z <;> by_cases bv:E b v <;> by_cases bz:E b z <;>
      first | exact False.elim (a0 ⟨av,az⟩) | exact False.elim (b0 ⟨bv,bz⟩) |
              exact False.elim (v0 ⟨av,bv⟩) | exact False.elim (z0 ⟨az,bz⟩) |
              norm_num [fracPrice,edgePrice,matrixOf,edgeColour,e,av,az,bv,bz]
  · simp [fracPrice,edgePrice,matrixOf,e]

omit [Fintype I] in
theorem ordinary_colour_cost (E : I→I→Prop) [DecidableRel E] (U : Finset I) (i j : I) :
    fracPrice (matrixOf E) (memberPay U) (i,j)=
      if E i j ∧ (i∈U ↔ j∈U) then 1/2 else 0 := by
  by_cases e:E i j <;> by_cases a:i∈U <;> by_cases b:j∈U <;>
    norm_num [fracPrice,edgePrice,memberPay,matrixOf,e,a,b]

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.edge_colour_cost
#print axioms SparseHalfSuite.ColoredCuts.ordinary_colour_cost
