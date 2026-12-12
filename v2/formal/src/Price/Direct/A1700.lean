import Price.Reader
import Price.Bank
import Bound23.Terms.A1700
import Bound23.Lower
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansA1700 : List Plan := plansData% "data/charge/A1700.bin"
theorem auditA1700 : pairs layout measurements .quad Lower.slab
    (A1700.entries.filter (useRule 1672)) plansA1700 = true := by native_decide
theorem paidA1700 : PaidAt.{u} Lower.slab 1672 A1700.entries :=
  paidAt checked auditA1700
#print axioms paidA1700
end L128.Bound23.Price.Direct
