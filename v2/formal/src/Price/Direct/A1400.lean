import Price.Reader
import Price.Bank
import Bound23.Terms.A1400
import Bound23.Lower
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansA1400 : List Plan := plansData% "data/charge/A1400.bin"
theorem auditA1400 : pairs layout measurements .quad Lower.slab
    (A1400.entries.filter (useRule 1672)) plansA1400 = true := by native_decide
theorem paidA1400 : PaidAt.{u} Lower.slab 1672 A1400.entries :=
  paidAt checked auditA1400
#print axioms paidA1400
end L128.Bound23.Price.Direct
