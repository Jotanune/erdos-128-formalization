import Price.Reader
import Price.Bank
import Bound23.Terms.B1900
import Bound23.West
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansB1900 : List Plan := plansData% "data/charge/B1900.bin"
theorem auditB1900 : pairs layout measurements .west West.slab
    (B1900.entries.filter (useRule 1672)) plansB1900 = true := by native_decide
theorem paidB1900 : PaidAt.{u} West.slab 1672 B1900.entries :=
  paidAt checked auditB1900
#print axioms paidB1900
end L128.Bound23.Price.Direct
