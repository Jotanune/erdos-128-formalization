import HCPlaneCheck
namespace HybridFiniteLift.HC.Vertical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem okHCInput400N10 : ∀ j : Fin 10,inputOK (400+j.val) := by decide
end HybridFiniteLift.HC.Vertical
