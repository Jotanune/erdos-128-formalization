import Price.Reader
import Price.Bank
import Bound23.Terms.E1000
import Bound23.UpperB
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansE1000 : List Plan := plansData% "data/charge/E1000.bin"
theorem auditE1000 : pairs layout measurements .line UpperB.slab
    (E1000.entries.filter (useRule 1002)) plansE1000 = true := by native_decide
theorem paidE1000 : PaidAt.{u} UpperB.slab 1002 E1000.entries :=
  paidAt checked auditE1000
#print axioms paidE1000
end L128.Bound23.Price.Direct
