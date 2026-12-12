import Price.Reader
import Price.Bank
import Bound23.Terms.A1600
import Bound23.Lower
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansA1600 : List Plan := plansData% "data/charge/A1600.bin"
theorem auditA1600 : pairs layout measurements .quad Lower.slab
    (A1600.entries.filter (useRule 1672)) plansA1600 = true := by native_decide
theorem paidA1600 : PaidAt.{u} Lower.slab 1672 A1600.entries :=
  paidAt checked auditA1600
#print axioms paidA1600
end L128.Bound23.Price.Direct
