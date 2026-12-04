import HCBoard240
import HCLastMile
namespace HybridFiniteLift.HC
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cost240_4 : boardSum hc4 beta240Board = (-1514928 : Int) := by decide
theorem cost240_5 : boardSum hc5 beta240Board = (2082384 : Int) := by decide
end HybridFiniteLift.HC
