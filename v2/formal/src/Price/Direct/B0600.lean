import Price.Reader
import Price.Bank
import Bound23.Terms.B0600
import Bound23.West
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansB0600 : List Plan := plansData% "data/charge/B0600.bin"
theorem auditB0600 : pairs layout measurements .west West.slab
    (B0600.entries.filter (useRule 1672)) plansB0600 = true := by native_decide
theorem paidB0600 : PaidAt.{u} West.slab 1672 B0600.entries :=
  paidAt checked auditB0600
#print axioms paidB0600
end L128.Bound23.Price.Direct
