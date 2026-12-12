import Price.Reader
import Price.Bank
import Bound23.Terms.B1100
import Bound23.West
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansB1100 : List Plan := plansData% "data/charge/B1100.bin"
theorem auditB1100 : pairs layout measurements .west West.slab
    (B1100.entries.filter (useRule 1672)) plansB1100 = true := by native_decide
theorem paidB1100 : PaidAt.{u} West.slab 1672 B1100.entries :=
  paidAt checked auditB1100
#print axioms paidB1100
end L128.Bound23.Price.Direct
