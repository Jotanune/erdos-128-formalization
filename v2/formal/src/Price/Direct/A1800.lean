import Price.Reader
import Price.Bank
import Bound23.Terms.A1800
import Bound23.Lower
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansA1800 : List Plan := plansData% "data/charge/A1800.bin"
theorem auditA1800 : pairs layout measurements .quad Lower.slab
    (A1800.entries.filter (useRule 1672)) plansA1800 = true := by native_decide
theorem paidA1800 : PaidAt.{u} Lower.slab 1672 A1800.entries :=
  paidAt checked auditA1800
#print axioms paidA1800
end L128.Bound23.Price.Direct
