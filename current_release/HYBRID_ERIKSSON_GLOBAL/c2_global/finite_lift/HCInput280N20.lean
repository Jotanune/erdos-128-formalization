import HCPlaneCheck
namespace HybridFiniteLift.HC.Vertical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem okHCInput280N20 : ∀ j : Fin 20,inputOK (280+j.val) := by decide
end HybridFiniteLift.HC.Vertical
