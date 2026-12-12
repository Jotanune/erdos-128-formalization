import Price.Reader
import Price.Bank
import Bound23.Terms.B1700
import Bound23.West
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansB1700 : List Plan := plansData% "data/charge/B1700.bin"
theorem auditB1700 : pairs layout measurements .west West.slab
    (B1700.entries.filter (useRule 1672)) plansB1700 = true := by native_decide
theorem paidB1700 : PaidAt.{u} West.slab 1672 B1700.entries :=
  paidAt checked auditB1700
#print axioms paidB1700
end L128.Bound23.Price.Direct
