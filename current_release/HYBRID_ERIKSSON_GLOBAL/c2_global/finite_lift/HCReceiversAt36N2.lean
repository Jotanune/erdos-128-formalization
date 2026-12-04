import HCReceiver
namespace HybridFiniteLift.HC
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
theorem okHCReceiversAt36N2 : ∀ j : Fin 2, checkedEdges (36+j.val) ∧ receive (36+j.val) = true := by decide
end HybridFiniteLift.HC
