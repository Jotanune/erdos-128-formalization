import Price.Reader
import Price.Bank
import Bound23.Terms.A1300
import Bound23.Lower
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansA1300 : List Plan := plansData% "data/charge/A1300.bin"
theorem auditA1300 : pairs layout measurements .quad Lower.slab
    (A1300.entries.filter (useRule 1672)) plansA1300 = true := by native_decide
theorem paidA1300 : PaidAt.{u} Lower.slab 1672 A1300.entries :=
  paidAt checked auditA1300
#print axioms paidA1300
end L128.Bound23.Price.Direct
