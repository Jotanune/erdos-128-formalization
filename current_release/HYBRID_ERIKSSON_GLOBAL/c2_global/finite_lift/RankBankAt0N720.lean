import HCSixCore
namespace HybridFiniteLift.HC
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem okRankBankAt0N720 : ∀ t : Fin 720, rankCorrect (0+t.val) := by decide
end HybridFiniteLift.HC
