import Rigidity_PairedPurchases
import Rigidity_Tetra45Capacity
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Tet45
open SparseHalfSuite.ChvatalModel.Tetra
noncomputable section

theorem paired_tetrahedron (q : V (Fin 4)) (prob : capacities q) : beta (massMatrix E) (weights q)≤17/864 := by
  obtain ⟨k,first,second,order⟩:=sorted q
  have newLaw : capacities (q∘reorderMass k) := ⟨fun i=>prob.1 _,((massPerm k).sum_comp q).trans prob.2⟩
  exact (reorder_cost k prob).symm.trans_le (ordered_bound _ newLaw first second order)

theorem paired_orbit : OrbitBound 45 (17/864) := by
  apply labelled_bound label E adjacency.1 adjacency.2.1 adjacency.2.2.1;intro w law low
  obtain ⟨p,eq⟩:=parameterize w law low;exact eq ▸ paired_tetrahedron (coord w) p

end
end SparseHalfSuite.ChvatalModel.Supports.Tet45
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.paired_tetrahedron
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.paired_orbit
