import HCSixCore
namespace HybridFiniteLift.HC
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem okSixCore33At0N720 : ∀ t : Fin 720, imagesCorrect 30627463696 coreImages33 (0+t.val) := by decide
end HybridFiniteLift.HC
