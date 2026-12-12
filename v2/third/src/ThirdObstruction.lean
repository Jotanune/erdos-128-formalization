import ThirdCensus
import ThirdReduction
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third
open Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} {E : I → I → Prop}

/-- Exact structural trichotomy for any saturated list, independently
of finiteness of the ambient graph. The catalogue itself is proved by
structural recursion and kernel reduction in ThirdCensus. -/
theorem structural_split [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (maxi : MaximalTF E)
    {m : ℕ} (lo : 1≤m) (hi : m≤4) (t : Fin (3*m)→I)
    (exactly : ∀ x,(univ.filter (fun j=>E (t j) x)).card=m) : Split E :=
  saturated_reduction Census.classification sy ir tf maxi lo hi t exactly

/-- Finite minimum-degree version. If the common-neighbour test fails,
the alternatives are a three-colouring, an active exactly covered
hexagon with uniform hub rows, or an explicit strict cost bound. -/
theorem endpoint_alternatives [Fintype I] [DecidableEq I] [DecidableRel E]
    (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (maxi : MaximalTF E) (w : V I) (law : capacities w) (positive : ∀ i,0<w i)
    (low : ∀ i,1/3≤row (matrixOf E) w i) :
    FourOccurrenceProperty E ∨ ThreeColours E ∨ HexagonalCase E ∨ beta (matrixOf E) w≤23/1152 := by
  by_cases d : FourOccurrenceProperty E
  · exact Or.inl d
  right
  unfold FourOccurrenceProperty at d
  push_neg at d
  obtain ⟨m,lo,hi,t,miss⟩:=d
  have saturated:=saturated_list (E:=E) w law positive low (Fintype.card_fin _) t miss
  rcases structural_split sy ir tf maxi lo hi t saturated.1 with coloured|⟨roots,lab⟩|hex
  · exact Or.inl coloured
  · exact Or.inr (Or.inr (chvatal_min_degree sy tf roots lab w law positive low))
  · exact Or.inr (Or.inl hex)
end
end SparseHalfSuite.Graphon.Third
#print axioms SparseHalfSuite.Graphon.Third.structural_split
#print axioms SparseHalfSuite.Graphon.Third.endpoint_alternatives
