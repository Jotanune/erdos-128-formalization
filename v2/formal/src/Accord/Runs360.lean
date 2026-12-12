import Accord.Data
namespace L128.Bound23.Lanes.Accord
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem batch360 : archive.runs 360 24 = true := by decide +kernel
end L128.Bound23.Lanes.Accord
#print axioms L128.Bound23.Lanes.Accord.batch360
