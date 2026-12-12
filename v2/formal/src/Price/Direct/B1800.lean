import Price.Reader
import Price.Bank
import Bound23.Terms.B1800
import Bound23.West
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansB1800 : List Plan := plansData% "data/charge/B1800.bin"
theorem auditB1800 : pairs layout measurements .west West.slab
    (B1800.entries.filter (useRule 1672)) plansB1800 = true := by native_decide
theorem paidB1800 : PaidAt.{u} West.slab 1672 B1800.entries :=
  paidAt checked auditB1800
#print axioms paidB1800
end L128.Bound23.Price.Direct
