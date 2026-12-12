import Even.Bench
namespace L128.Bound23.Even
open Host Host.Plain
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem range_252 : accepts 252 14 = true := by native_decide
end L128.Bound23.Even
#print axioms L128.Bound23.Even.range_252
