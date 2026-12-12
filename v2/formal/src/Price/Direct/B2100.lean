import Price.Reader
import Price.Bank
import Bound23.Terms.B2100
import Bound23.West
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansB2100 : List Plan := plansData% "data/charge/B2100.bin"
theorem auditB2100 : pairs layout measurements .west West.slab
    (B2100.entries.filter (useRule 1672)) plansB2100 = true := by native_decide
theorem paidB2100 : PaidAt.{u} West.slab 1672 B2100.entries :=
  paidAt checked auditB2100
#print axioms paidB2100
end L128.Bound23.Price.Direct
