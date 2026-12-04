import HCSixCore
namespace HybridFiniteLift.HC
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem okSixCore33At360N180 : ∀ t : Fin 180, imagesCorrect 30627463696 coreImages33 (360+t.val) := by decide
end HybridFiniteLift.HC
