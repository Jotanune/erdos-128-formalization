import CheapMeshClosed
open Finset R3Spectral
namespace CheapDiscount
open SparseHalfSuite SparseHalfSuite.Cuts SparseHalfSuite.Minimum SparseHalfSuite.PathStructure SparseHalfSuite.DegreeReduction SparseHalfSuite.Deletion
variable {I : Type} [Fintype I] [DecidableEq I]

theorem inexpensive_cut_bound (E:I→I→Prop) [DecidableRel E] (sy:Symmetric E)
    (ir:Irreflexive E) (tf:TriangleFree E) {w:V I} (hw:capacities w)
    (Z:Finset I) (cheap:insideCost (matrixOf E) w Z≤1/25) :
    beta (matrixOf E) w < (2397/100000:ℝ) := by
  by_contra! h
  obtain ⟨m⟩:=model_of_counterexample E sy ir tf hw Z cheap h
  exact Mesh.Computed.impossible m

end CheapDiscount
#print axioms CheapDiscount.inexpensive_cut_bound
