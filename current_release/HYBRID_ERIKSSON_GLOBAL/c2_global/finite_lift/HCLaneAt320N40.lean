import HCBitLogic
namespace HybridFiniteLift.HC
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem okHCLaneAt320N40 : ∀ j : Fin 40, laneCorrect (320+j.val) := by decide
end HybridFiniteLift.HC
