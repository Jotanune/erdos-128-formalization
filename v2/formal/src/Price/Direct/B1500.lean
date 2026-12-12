import Price.Reader
import Price.Bank
import Bound23.Terms.B1500
import Bound23.West
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansB1500 : List Plan := plansData% "data/charge/B1500.bin"
theorem auditB1500 : pairs layout measurements .west West.slab
    (B1500.entries.filter (useRule 1672)) plansB1500 = true := by native_decide
theorem paidB1500 : PaidAt.{u} West.slab 1672 B1500.entries :=
  paidAt checked auditB1500
#print axioms paidB1500
end L128.Bound23.Price.Direct
