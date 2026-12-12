import Price.Reader
import Price.Bank
import Bound23.Terms.B0700
import Bound23.West
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansB0700 : List Plan := plansData% "data/charge/B0700.bin"
theorem auditB0700 : pairs layout measurements .west West.slab
    (B0700.entries.filter (useRule 1672)) plansB0700 = true := by native_decide
theorem paidB0700 : PaidAt.{u} West.slab 1672 B0700.entries :=
  paidAt checked auditB0700
#print axioms paidB0700
end L128.Bound23.Price.Direct
