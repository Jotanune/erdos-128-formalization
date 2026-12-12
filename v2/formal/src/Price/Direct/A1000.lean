import Price.Reader
import Price.Bank
import Bound23.Terms.A1000
import Bound23.Lower
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansA1000 : List Plan := plansData% "data/charge/A1000.bin"
theorem auditA1000 : pairs layout measurements .quad Lower.slab
    (A1000.entries.filter (useRule 1672)) plansA1000 = true := by native_decide
theorem paidA1000 : PaidAt.{u} Lower.slab 1672 A1000.entries :=
  paidAt checked auditA1000
#print axioms paidA1000
end L128.Bound23.Price.Direct
