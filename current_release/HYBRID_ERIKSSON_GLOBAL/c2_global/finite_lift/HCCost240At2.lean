import HCBoard240
import HCLastMile
namespace HybridFiniteLift.HC
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cost240_2 : boardSum hc2 beta240Board = (0 : Int) := by decide
theorem cost240_3 : boardSum hc3 beta240Board = (3119696 : Int) := by decide
end HybridFiniteLift.HC
