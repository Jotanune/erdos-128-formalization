import Rigidity_PairedSymmetry
import Rigidity_TetraMixture
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Tet45
open SparseHalfSuite.ChvatalModel.Tetra
noncomputable section

def weights (q : V (Fin 4)) := mix q (realCorners root)

theorem weights_law {q : V (Fin 4)} (law : capacities q) : capacities (weights q) := by
  apply physical_mix q law;intro k;constructor
  · intro j;exact Rat.cast_nonneg.mpr (invariants.2.2.1 k j)
  · have eq:=congrArg (fun z : ℚ=>(z:ℝ)) (invariants.2.2.2 k);push_cast at eq;exact eq

theorem reindexed (k : Fin 8) (q : V (Fin 4)) : weights (q∘reorderMass k)=weights q∘reorderSite k := by
  funext j
  have bill:=(massPerm k).sum_comp (fun i=>q i*(root i (reorderSite k j):ℝ))
  change (∑ i,q (reorderMass k i)*(root (reorderMass k i) (reorderSite k j):ℝ))=_ at bill
  simp only [invariants.2.1] at bill;exact bill

theorem reorder_cost (k : Fin 8) {q : V (Fin 4)} (law : capacities q) :
    beta (massMatrix E) (weights (q∘reorderMass k))=beta (massMatrix E) (weights q) := by
  rw [reindexed];have bill:=Cuts.relabel_beta (sitePerm k) (massMatrix E) (weights_law law)
  have eq : (fun i j=>massMatrix E (sitePerm k i) (sitePerm k j))=massMatrix E := by
    funext i j;unfold massMatrix;change (if E (reorderSite k i) (reorderSite k j) then (1:ℝ) else 0)=_;rw [invariants.1]
  rw [eq] at bill;exact bill

end
end SparseHalfSuite.ChvatalModel.Supports.Tet45
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.weights_law
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.reindexed
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.reorder_cost
