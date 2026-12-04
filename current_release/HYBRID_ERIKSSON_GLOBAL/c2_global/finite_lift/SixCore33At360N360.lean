import HCSixCore
namespace HybridFiniteLift.HC
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem okSixCore33At360N360 : ∀ t : Fin 360, imagesCorrect 30627463696 coreImages33 (360+t.val) := by decide
end HybridFiniteLift.HC
