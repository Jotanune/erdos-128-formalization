import Price.Reader
import Price.Bank
import Bound23.Terms.B0400
import Bound23.West
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansB0400 : List Plan := plansData% "data/charge/B0400.bin"
theorem auditB0400 : pairs layout measurements .west West.slab
    (B0400.entries.filter (useRule 1672)) plansB0400 = true := by native_decide
theorem paidB0400 : PaidAt.{u} West.slab 1672 B0400.entries :=
  paidAt checked auditB0400
#print axioms paidB0400
end L128.Bound23.Price.Direct
