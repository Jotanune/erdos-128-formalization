import HCBoard240
import HCLastMile
namespace HybridFiniteLift.HC
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cost240_8 : boardSum hc8 beta240Board = (-473736 : Int) := by decide
theorem cost240_9 : boardSum hc9 beta240Board = (-5112240 : Int) := by decide
end HybridFiniteLift.HC
