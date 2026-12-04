import HCPhysicalAccounts
namespace HybridFiniteLift.HC.Vertical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
theorem split400 : ∀ j : Fin 10,accountsOK (400+j.val) := by decide
end HybridFiniteLift.HC.Vertical
