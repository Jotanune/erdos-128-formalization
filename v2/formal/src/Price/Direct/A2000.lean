import Price.Reader
import Price.Bank
import Bound23.Terms.A2000
import Bound23.Lower
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansA2000 : List Plan := plansData% "data/charge/A2000.bin"
theorem auditA2000 : pairs layout measurements .quad Lower.slab
    (A2000.entries.filter (useRule 1672)) plansA2000 = true := by native_decide
theorem paidA2000 : PaidAt.{u} Lower.slab 1672 A2000.entries :=
  paidAt checked auditA2000
#print axioms paidA2000
end L128.Bound23.Price.Direct
