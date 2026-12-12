import Price.Reader
import Price.Bank
import Bound23.Terms.A2100
import Bound23.Lower
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansA2100 : List Plan := plansData% "data/charge/A2100.bin"
theorem auditA2100 : pairs layout measurements .quad Lower.slab
    (A2100.entries.filter (useRule 1672)) plansA2100 = true := by native_decide
theorem paidA2100 : PaidAt.{u} Lower.slab 1672 A2100.entries :=
  paidAt checked auditA2100
#print axioms paidA2100
end L128.Bound23.Price.Direct
