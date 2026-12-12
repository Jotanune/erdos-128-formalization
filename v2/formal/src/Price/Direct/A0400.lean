import Price.Reader
import Price.Bank
import Bound23.Terms.A0400
import Bound23.Lower
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansA0400 : List Plan := plansData% "data/charge/A0400.bin"
theorem auditA0400 : pairs layout measurements .quad Lower.slab
    (A0400.entries.filter (useRule 1672)) plansA0400 = true := by native_decide
theorem paidA0400 : PaidAt.{u} Lower.slab 1672 A0400.entries :=
  paidAt checked auditA0400
#print axioms paidA0400
end L128.Bound23.Price.Direct
