import Price.Reader
import Price.Bank
import Bound23.Terms.B0500
import Bound23.West
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansB0500 : List Plan := plansData% "data/charge/B0500.bin"
theorem auditB0500 : pairs layout measurements .west West.slab
    (B0500.entries.filter (useRule 1672)) plansB0500 = true := by native_decide
theorem paidB0500 : PaidAt.{u} West.slab 1672 B0500.entries :=
  paidAt checked auditB0500
#print axioms paidB0500
end L128.Bound23.Price.Direct
