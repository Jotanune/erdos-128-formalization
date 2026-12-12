import Price.Reader
import Price.Bank
import Bound23.Terms.B1000
import Bound23.West
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansB1000 : List Plan := plansData% "data/charge/B1000.bin"
theorem auditB1000 : pairs layout measurements .west West.slab
    (B1000.entries.filter (useRule 1672)) plansB1000 = true := by native_decide
theorem paidB1000 : PaidAt.{u} West.slab 1672 B1000.entries :=
  paidAt checked auditB1000
#print axioms paidB1000
end L128.Bound23.Price.Direct
