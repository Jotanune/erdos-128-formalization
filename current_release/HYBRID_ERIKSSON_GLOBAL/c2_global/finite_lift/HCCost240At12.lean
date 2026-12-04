import HCBoard240
import HCLastMile
namespace HybridFiniteLift.HC
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cost240_12 : boardSum hc12 beta240Board = (4399696 : Int) := by decide
theorem cost240_13 : boardSum hc13 beta240Board = (-238808 : Int) := by decide
end HybridFiniteLift.HC
