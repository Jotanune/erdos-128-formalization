import Price.Reader
import Price.Bank
import Bound23.Terms.E1200
import Bound23.UpperB
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansE1200 : List Plan := plansData% "data/charge/E1200.bin"
theorem auditE1200 : pairs layout measurements .line UpperB.slab
    (E1200.entries.filter (useRule 1002)) plansE1200 = true := by native_decide
theorem paidE1200 : PaidAt.{u} UpperB.slab 1002 E1200.entries :=
  paidAt checked auditE1200
#print axioms paidE1200
end L128.Bound23.Price.Direct
