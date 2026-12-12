import Price.Reader
import Price.Bank
import Bound23.Terms.A1100
import Bound23.Lower
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansA1100 : List Plan := plansData% "data/charge/A1100.bin"
theorem auditA1100 : pairs layout measurements .quad Lower.slab
    (A1100.entries.filter (useRule 1672)) plansA1100 = true := by native_decide
theorem paidA1100 : PaidAt.{u} Lower.slab 1672 A1100.entries :=
  paidAt checked auditA1100
#print axioms paidA1100
end L128.Bound23.Price.Direct
