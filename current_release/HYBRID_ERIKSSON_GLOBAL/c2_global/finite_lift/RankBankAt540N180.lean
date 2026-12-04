import HCSixCore
namespace HybridFiniteLift.HC
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem okRankBankAt540N180 : ∀ t : Fin 180, rankCorrect (540+t.val) := by decide
end HybridFiniteLift.HC
