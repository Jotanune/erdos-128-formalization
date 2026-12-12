import Price.Reader
import Price.Bank
import Bound23.Terms.A0800
import Bound23.Lower
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansA0800 : List Plan := plansData% "data/charge/A0800.bin"
theorem auditA0800 : pairs layout measurements .quad Lower.slab
    (A0800.entries.filter (useRule 1672)) plansA0800 = true := by native_decide
theorem paidA0800 : PaidAt.{u} Lower.slab 1672 A0800.entries :=
  paidAt checked auditA0800
#print axioms paidA0800
end L128.Bound23.Price.Direct
