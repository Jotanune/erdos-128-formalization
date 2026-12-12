import Price.Reader
import Price.Bank
import Bound23.Terms.A0600
import Bound23.Lower
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansA0600 : List Plan := plansData% "data/charge/A0600.bin"
theorem auditA0600 : pairs layout measurements .quad Lower.slab
    (A0600.entries.filter (useRule 1672)) plansA0600 = true := by native_decide
theorem paidA0600 : PaidAt.{u} Lower.slab 1672 A0600.entries :=
  paidAt checked auditA0600
#print axioms paidA0600
end L128.Bound23.Price.Direct
