import Rigidity_Tetra9Capacity
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Tet9
open SparseHalfSuite.ChvatalModel.Tetra
noncomputable section

theorem tree_bound (t : ProfileTree (Fin 14)) (checked : t.Valid E root) : OrbitBound 9 (23/1152) := by
  apply labelled_bound label E adjacency.1 adjacency.2.1 adjacency.2.2.1
  intro w law low;obtain ⟨prob,eq⟩:=parameterize w law low
  obtain ⟨h,feasible,price⟩:=t.covers E root checked (coord w) prob
  rw [eq] at feasible;exact (beta_le law feasible).trans price

end
end SparseHalfSuite.ChvatalModel.Supports.Tet9
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet9.tree_bound
