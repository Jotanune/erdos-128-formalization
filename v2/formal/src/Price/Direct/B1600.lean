import Price.Reader
import Price.Bank
import Bound23.Terms.B1600
import Bound23.West
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansB1600 : List Plan := plansData% "data/charge/B1600.bin"
theorem auditB1600 : pairs layout measurements .west West.slab
    (B1600.entries.filter (useRule 1672)) plansB1600 = true := by native_decide
theorem paidB1600 : PaidAt.{u} West.slab 1672 B1600.entries :=
  paidAt checked auditB1600
#print axioms paidB1600
end L128.Bound23.Price.Direct
