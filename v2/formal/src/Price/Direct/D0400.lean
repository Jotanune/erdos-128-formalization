import Price.Reader
import Price.Bank
import Bound23.Terms.D0400
import Bound23.UpperA
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansD0400 : List Plan := plansData% "data/charge/D0400.bin"
theorem auditD0400 : pairs layout measurements .east UpperA.slab
    (D0400.entries.filter (useRule 1002)) plansD0400 = true := by native_decide
theorem paidD0400 : PaidAt.{u} UpperA.slab 1002 D0400.entries :=
  paidAt checked auditD0400
#print axioms paidD0400
end L128.Bound23.Price.Direct
