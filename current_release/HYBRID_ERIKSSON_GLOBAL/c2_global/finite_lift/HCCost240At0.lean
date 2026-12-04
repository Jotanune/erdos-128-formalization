import HCBoard240
import HCLastMile
namespace HybridFiniteLift.HC
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cost240_0 : boardSum hc0 beta240Board = (4399696 : Int) := by decide
theorem cost240_1 : boardSum hc1 beta240Board = (0 : Int) := by decide
end HybridFiniteLift.HC
