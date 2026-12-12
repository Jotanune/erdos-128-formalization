import Price.Reader
import Price.Bank
import Bound23.Terms.A1500
import Bound23.Lower
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansA1500 : List Plan := plansData% "data/charge/A1500.bin"
theorem auditA1500 : pairs layout measurements .quad Lower.slab
    (A1500.entries.filter (useRule 1672)) plansA1500 = true := by native_decide
theorem paidA1500 : PaidAt.{u} Lower.slab 1672 A1500.entries :=
  paidAt checked auditA1500
#print axioms paidA1500
end L128.Bound23.Price.Direct
