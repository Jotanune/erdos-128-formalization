import HCSixCore

namespace HybridFiniteLift.HC

set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem firstRanks : ∀ j : Fin 64, rankCorrect j.val := by decide
theorem firstImages : ∀ j : Fin 64, imagesCorrect 0 coreImages0 j.val := by decide

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.firstRanks
#print axioms HybridFiniteLift.HC.firstImages
