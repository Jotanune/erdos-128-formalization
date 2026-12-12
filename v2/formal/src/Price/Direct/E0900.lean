import Price.Reader
import Price.Bank
import Bound23.Terms.E0900
import Bound23.UpperB
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansE0900 : List Plan := plansData% "data/charge/E0900.bin"
theorem auditE0900 : pairs layout measurements .line UpperB.slab
    (E0900.entries.filter (useRule 1002)) plansE0900 = true := by native_decide
theorem paidE0900 : PaidAt.{u} UpperB.slab 1002 E0900.entries :=
  paidAt checked auditE0900
#print axioms paidE0900
end L128.Bound23.Price.Direct
