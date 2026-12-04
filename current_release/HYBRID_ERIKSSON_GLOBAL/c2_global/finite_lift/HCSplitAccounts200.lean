import HCPhysicalAccounts
namespace HybridFiniteLift.HC.Vertical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
theorem split200 : ∀ j : Fin 40,accountsOK (200+j.val) := by decide
end HybridFiniteLift.HC.Vertical
