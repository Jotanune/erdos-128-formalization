import Rigidity_ChvatalLine27Degrees
import Rigidity_ChvatalLine27Price
import Rigidity_ChvatalLine27Half
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Line27
noncomputable section

theorem physical_cost (w : V (Fin 16)) (hw : capacities w) (low : ∀ i,1/3≤row Mx w i) :
    beta Mx w≤1/64 := by
  let t:=w 2
  have eq : w=law t:=capacity_line w hw low
  have cap (i : Fin 16) : 0≤law t i := (congrFun eq i) ▸ hw.1 i
  have box:=offered_half t cap
  have wh : hand t∈halves w := (congrArg halves eq).symm ▸ box
  exact (beta_le hw wh).trans ((offered_cost t).trans_le (sub_le_self _ (sq_nonneg _)))

theorem orbit_cost : OrbitBound 27 (1/64) := by
  apply labelled_bound label E adjacency.1 adjacency.2.1 adjacency.2.2.1
  rw [matrix_ident];exact physical_cost

end
end SparseHalfSuite.ChvatalModel.Supports.Line27
#print axioms SparseHalfSuite.ChvatalModel.Supports.Line27.physical_cost
#print axioms SparseHalfSuite.ChvatalModel.Supports.Line27.orbit_cost
