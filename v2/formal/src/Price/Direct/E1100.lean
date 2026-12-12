import Price.Reader
import Price.Bank
import Bound23.Terms.E1100
import Bound23.UpperB
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansE1100 : List Plan := plansData% "data/charge/E1100.bin"
theorem auditE1100 : pairs layout measurements .line UpperB.slab
    (E1100.entries.filter (useRule 1002)) plansE1100 = true := by native_decide
theorem paidE1100 : PaidAt.{u} UpperB.slab 1002 E1100.entries :=
  paidAt checked auditE1100
#print axioms paidE1100
end L128.Bound23.Price.Direct
