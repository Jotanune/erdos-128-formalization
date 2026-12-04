import HCPlaneCheck
namespace HybridFiniteLift.HC.Vertical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem okHCInput80N20 : ∀ j : Fin 20,inputOK (80+j.val) := by decide
end HybridFiniteLift.HC.Vertical
