import Price.Reader
import Price.Bank
import Bound23.Terms.B2000
import Bound23.West
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansB2000 : List Plan := plansData% "data/charge/B2000.bin"
theorem auditB2000 : pairs layout measurements .west West.slab
    (B2000.entries.filter (useRule 1672)) plansB2000 = true := by native_decide
theorem paidB2000 : PaidAt.{u} West.slab 1672 B2000.entries :=
  paidAt checked auditB2000
#print axioms paidB2000
end L128.Bound23.Price.Direct
