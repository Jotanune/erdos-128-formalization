import Price.Reader
import Price.Bank
import Bound23.Terms.A0900
import Bound23.Lower
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansA0900 : List Plan := plansData% "data/charge/A0900.bin"
theorem auditA0900 : pairs layout measurements .quad Lower.slab
    (A0900.entries.filter (useRule 1672)) plansA0900 = true := by native_decide
theorem paidA0900 : PaidAt.{u} Lower.slab 1672 A0900.entries :=
  paidAt checked auditA0900
#print axioms paidA0900
end L128.Bound23.Price.Direct
