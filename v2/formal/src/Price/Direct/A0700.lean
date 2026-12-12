import Price.Reader
import Price.Bank
import Bound23.Terms.A0700
import Bound23.Lower
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansA0700 : List Plan := plansData% "data/charge/A0700.bin"
theorem auditA0700 : pairs layout measurements .quad Lower.slab
    (A0700.entries.filter (useRule 1672)) plansA0700 = true := by native_decide
theorem paidA0700 : PaidAt.{u} Lower.slab 1672 A0700.entries :=
  paidAt checked auditA0700
#print axioms paidA0700
end L128.Bound23.Price.Direct
