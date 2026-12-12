import Price.Reader
import Price.Bank
import Bound23.Terms.B1300
import Bound23.West
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansB1300 : List Plan := plansData% "data/charge/B1300.bin"
theorem auditB1300 : pairs layout measurements .west West.slab
    (B1300.entries.filter (useRule 1672)) plansB1300 = true := by native_decide
theorem paidB1300 : PaidAt.{u} West.slab 1672 B1300.entries :=
  paidAt checked auditB1300
#print axioms paidB1300
end L128.Bound23.Price.Direct
