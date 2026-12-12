import Price.Reader
import Price.Bank
import Bound23.Terms.E0300
import Bound23.UpperB
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansE0300 : List Plan := plansData% "data/charge/E0300.bin"
theorem auditE0300 : pairs layout measurements .line UpperB.slab
    (E0300.entries.filter (useRule 1002)) plansE0300 = true := by native_decide
theorem paidE0300 : PaidAt.{u} UpperB.slab 1002 E0300.entries :=
  paidAt checked auditE0300
#print axioms paidE0300
end L128.Bound23.Price.Direct
