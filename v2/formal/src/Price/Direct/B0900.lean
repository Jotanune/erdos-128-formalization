import Price.Reader
import Price.Bank
import Bound23.Terms.B0900
import Bound23.West
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansB0900 : List Plan := plansData% "data/charge/B0900.bin"
theorem auditB0900 : pairs layout measurements .west West.slab
    (B0900.entries.filter (useRule 1672)) plansB0900 = true := by native_decide
theorem paidB0900 : PaidAt.{u} West.slab 1672 B0900.entries :=
  paidAt checked auditB0900
#print axioms paidB0900
end L128.Bound23.Price.Direct
