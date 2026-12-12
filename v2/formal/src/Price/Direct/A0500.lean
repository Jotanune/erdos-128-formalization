import Price.Reader
import Price.Bank
import Bound23.Terms.A0500
import Bound23.Lower
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansA0500 : List Plan := plansData% "data/charge/A0500.bin"
theorem auditA0500 : pairs layout measurements .quad Lower.slab
    (A0500.entries.filter (useRule 1672)) plansA0500 = true := by native_decide
theorem paidA0500 : PaidAt.{u} Lower.slab 1672 A0500.entries :=
  paidAt checked auditA0500
#print axioms paidA0500
end L128.Bound23.Price.Direct
