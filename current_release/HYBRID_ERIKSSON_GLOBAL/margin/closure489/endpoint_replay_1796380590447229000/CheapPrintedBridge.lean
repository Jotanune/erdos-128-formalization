import CheapEndpoint
import PrintedBCL
open Finset R3Spectral
namespace SparseHalfSuite.Cuts.GlobalDensityBridge
open Minimum PathStructure DegreeReduction FiniteRows
variable {I : Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E] {w:V I}

theorem printed_cheap_necessary (sy:Symmetric E) (ir:Irreflexive E) (tf:TriangleFree E)
    (hw:capacities w) (pub:PrintedBCL) (bad:23999999/1000000000≤beta (matrixOf E) w) :
    (2486/10000 < 2*energy (matrixOf E) w ∧ 2*energy (matrixOf E) w < 3197/10000) ∧
    ∀ S,1/25 < insideCost (matrixOf E) w S := by
  let A:=matrixOf E
  have tr:=Deletion.matrix_triangle E sy ir tf
  have floor (S:Finset I) : 1/25 < insideCost A w S := by
    by_contra! h
    exact bad.not_gt (cheap_cut_below E sy ir tf hw S h)
  have high:=upper_from_printed pub
  refine ⟨⟨?_,?_⟩,floor⟩
  · by_contra! h
    obtain ⟨S,c⟩:=low_closed_from_printed pub A tr w hw h
    exact (floor S).not_ge c
  · by_contra! h
    rcases h.lt_or_eq with larger|equal
    · have split:=real_density_cut A tr _ isOpen_Ioi high w hw larger
      obtain ⟨S,_,c,_⟩:=minimum_from_split A tr hw split
      exact (floor S).not_ge c
    · obtain ⟨S,c⟩:=endpoint_high A tr _ high w hw (by norm_num) (by norm_num) equal.symm
      exact (floor S).not_ge c
end SparseHalfSuite.Cuts.GlobalDensityBridge
#print axioms SparseHalfSuite.Cuts.GlobalDensityBridge.printed_cheap_necessary
