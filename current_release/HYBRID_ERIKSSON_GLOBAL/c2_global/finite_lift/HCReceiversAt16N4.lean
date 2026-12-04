import HCReceiver
namespace HybridFiniteLift.HC
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
theorem okHCReceiversAt16N4 : ∀ j : Fin 4, checkedEdges (16+j.val) ∧ receive (16+j.val) = true := by decide
end HybridFiniteLift.HC
