import Main_PolicyHybridWalk
import R4_Hub
open SpectralReplay R4Hub
namespace SparseHalfSuite.ReplayBounds.Once10
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000

def openings : List SpectralStart := [⟨initialMode,false,15⟩]

theorem bill : hybridBill hub openings false ps10 1801934450309 87318075000000=true := by native_decide

theorem physical_cost : HybridCost hub openings false ps10 (1801934450309/87318075000000) ∧ (1/50:ℝ)<1801934450309/87318075000000 := by
  refine ⟨hybrid_cost hub openings false ps10 (by decide : 0<87318075000000) (by decide +kernel) ?_ bill,by norm_num⟩
  exact Or.inr (by decide +kernel)
end SparseHalfSuite.ReplayBounds.Once10
#print axioms SparseHalfSuite.ReplayBounds.Once10.bill
#print axioms SparseHalfSuite.ReplayBounds.Once10.physical_cost
