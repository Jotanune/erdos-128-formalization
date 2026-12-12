import Price.Reader
import Price.Bank
import Bound23.Terms.B1400
import Bound23.West
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansB1400 : List Plan := plansData% "data/charge/B1400.bin"
theorem auditB1400 : pairs layout measurements .west West.slab
    (B1400.entries.filter (useRule 1672)) plansB1400 = true := by native_decide
theorem paidB1400 : PaidAt.{u} West.slab 1672 B1400.entries :=
  paidAt checked auditB1400
#print axioms paidB1400
end L128.Bound23.Price.Direct
