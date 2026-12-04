import HCReceiver
namespace HybridFiniteLift.HC
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
theorem okHCReceiversAt28N4 : ∀ j : Fin 4, checkedEdges (28+j.val) ∧ receive (28+j.val) = true := by decide
end HybridFiniteLift.HC
