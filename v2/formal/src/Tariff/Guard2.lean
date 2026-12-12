import Tariff.Codes

namespace L128.Tariff
open Erdos128 Finset Colours
open scoped Classical
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u

set_option maxHeartbeats 15000000 in
theorem guard2 : ((codes.drop 168).take 84).all Tag.verified = true := by decide +kernel

end
end L128.Tariff
#check L128.Tariff.guard2
#print axioms L128.Tariff.guard2
