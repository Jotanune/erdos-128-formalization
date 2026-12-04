import HCReceiver
namespace HybridFiniteLift.HC
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
theorem okHCReceiversAt32N4 : ∀ j : Fin 4, checkedEdges (32+j.val) ∧ receive (32+j.val) = true := by decide
end HybridFiniteLift.HC
