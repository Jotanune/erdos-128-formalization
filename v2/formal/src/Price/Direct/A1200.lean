import Price.Reader
import Price.Bank
import Bound23.Terms.A1200
import Bound23.Lower
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansA1200 : List Plan := plansData% "data/charge/A1200.bin"
theorem auditA1200 : pairs layout measurements .quad Lower.slab
    (A1200.entries.filter (useRule 1672)) plansA1200 = true := by native_decide
theorem paidA1200 : PaidAt.{u} Lower.slab 1672 A1200.entries :=
  paidAt checked auditA1200
#print axioms paidA1200
end L128.Bound23.Price.Direct
