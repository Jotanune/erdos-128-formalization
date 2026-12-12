import Chambers.FeesB
import Chambers.Rapid
namespace L128.Bound23.Price.Chambers
open Lanes
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 262144
theorem costB112 : Accounts Atlas.page true binB scaleB entriesB 112 120 :=
  rapid_ok (by native_decide)
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.costB112
