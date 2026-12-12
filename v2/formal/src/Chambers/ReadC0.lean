import Chambers.FeesC
import Chambers.Rapid
namespace L128.Bound23.Price.Chambers
open Lanes
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 262144
theorem costC0 : Accounts Atlas.page false binC scaleC entriesC 0 6 :=
  rapid_ok (by native_decide)
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.costC0
