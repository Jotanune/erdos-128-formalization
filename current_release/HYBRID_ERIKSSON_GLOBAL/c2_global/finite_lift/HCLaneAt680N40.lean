import HCBitLogic
namespace HybridFiniteLift.HC
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem okHCLaneAt680N40 : ∀ j : Fin 40, laneCorrect (680+j.val) := by decide
end HybridFiniteLift.HC
