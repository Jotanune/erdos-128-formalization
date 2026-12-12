import Price.Reader
import Price.Bank
import Bound23.Terms.B1200
import Bound23.West
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansB1200 : List Plan := plansData% "data/charge/B1200.bin"
theorem auditB1200 : pairs layout measurements .west West.slab
    (B1200.entries.filter (useRule 1672)) plansB1200 = true := by native_decide
theorem paidB1200 : PaidAt.{u} West.slab 1672 B1200.entries :=
  paidAt checked auditB1200
#print axioms paidB1200
end L128.Bound23.Price.Direct
