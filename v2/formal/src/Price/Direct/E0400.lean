import Price.Reader
import Price.Bank
import Bound23.Terms.E0400
import Bound23.UpperB
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansE0400 : List Plan := plansData% "data/charge/E0400.bin"
theorem auditE0400 : pairs layout measurements .line UpperB.slab
    (E0400.entries.filter (useRule 1002)) plansE0400 = true := by native_decide
theorem paidE0400 : PaidAt.{u} UpperB.slab 1002 E0400.entries :=
  paidAt checked auditE0400
#print axioms paidE0400
end L128.Bound23.Price.Direct
