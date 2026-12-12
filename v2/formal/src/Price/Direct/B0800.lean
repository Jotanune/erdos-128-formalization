import Price.Reader
import Price.Bank
import Bound23.Terms.B0800
import Bound23.West
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansB0800 : List Plan := plansData% "data/charge/B0800.bin"
theorem auditB0800 : pairs layout measurements .west West.slab
    (B0800.entries.filter (useRule 1672)) plansB0800 = true := by native_decide
theorem paidB0800 : PaidAt.{u} West.slab 1672 B0800.entries :=
  paidAt checked auditB0800
#print axioms paidB0800
end L128.Bound23.Price.Direct
