import HCReceiver
namespace HybridFiniteLift.HC
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
theorem okHCReceiversAt8N4 : ∀ j : Fin 4, checkedEdges (8+j.val) ∧ receive (8+j.val) = true := by decide
end HybridFiniteLift.HC
