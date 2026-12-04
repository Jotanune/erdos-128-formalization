import Main_PolicyCorrectedWalk
import R2_Greedy
open SpectralReplay R2Data
namespace SparseHalfSuite.ReplayBounds
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

theorem groetzsch_price_check : certificatePrice gdata gs 25381 1240020=true := by decide +kernel
theorem groetzsch_corrected_cost : OrientedPolicyCost gdata gs (25381/1240020) ∧ (1/50:ℝ)<25381/1240020 := by
  refine ⟨certificate_oriented_cost gdata gs (by decide : 0<1240020) (by decide +kernel) ?_ groetzsch_price_check,by norm_num⟩
  exact Or.inr (by decide +kernel)
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.groetzsch_price_check
#print axioms SparseHalfSuite.ReplayBounds.groetzsch_corrected_cost
