import HCBoard240
import HCLastMile
namespace HybridFiniteLift.HC
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cost240_6 : boardSum hc6 beta240Board = (4399696 : Int) := by decide
theorem cost240_7 : boardSum hc7 beta240Board = (2078504 : Int) := by decide
end HybridFiniteLift.HC
