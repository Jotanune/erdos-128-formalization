import Main_PolicyHybridWalk
import R4_Hub
open SpectralReplay R4Hub
namespace SparseHalfSuite.ReplayBounds.Once00
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000

def openings : List SpectralStart := [⟨initialMode,false,15⟩]

theorem bill : hybridBill hub openings true ps00 8983691891 436590375000=true := by native_decide

theorem physical_cost : HybridCost hub openings true ps00 (8983691891/436590375000) ∧ (1/50:ℝ)<8983691891/436590375000 := by
  refine ⟨hybrid_cost hub openings true ps00 (by decide : 0<436590375000) (by decide +kernel) ?_ bill,by norm_num⟩
  exact Or.inr (by decide +kernel)
end SparseHalfSuite.ReplayBounds.Once00
#print axioms SparseHalfSuite.ReplayBounds.Once00.bill
#print axioms SparseHalfSuite.ReplayBounds.Once00.physical_cost
