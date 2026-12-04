import HCSixCore
namespace HybridFiniteLift.HC
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem okRankBankAt360N180 : ∀ t : Fin 180, rankCorrect (360+t.val) := by decide
end HybridFiniteLift.HC
