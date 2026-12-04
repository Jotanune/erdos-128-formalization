import HCPhysicalAccounts
namespace HybridFiniteLift.HC.Vertical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
theorem split240 : ∀ j : Fin 40,accountsOK (240+j.val) := by decide
end HybridFiniteLift.HC.Vertical
