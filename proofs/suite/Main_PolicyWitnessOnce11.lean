import Main_PolicyHybridWalk
import R4_Hub
open SpectralReplay R4Hub
namespace SparseHalfSuite.ReplayBounds.Once11
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000

def openings : List SpectralStart := [⟨initialMode,true,15⟩]

theorem bill : hybridBill hub openings false ps11 1799061348869 87318075000000=true := by native_decide

theorem physical_cost : HybridCost hub openings false ps11 (1799061348869/87318075000000) ∧ (1/50:ℝ)<1799061348869/87318075000000 := by
  refine ⟨hybrid_cost hub openings false ps11 (by decide : 0<87318075000000) (by decide +kernel) ?_ bill,by norm_num⟩
  exact Or.inr (by decide +kernel)
end SparseHalfSuite.ReplayBounds.Once11
#print axioms SparseHalfSuite.ReplayBounds.Once11.bill
#print axioms SparseHalfSuite.ReplayBounds.Once11.physical_cost
