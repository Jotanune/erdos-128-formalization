import Price.Reader
import Price.Bank
import Bound23.Terms.D0900
import Bound23.UpperA
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansD0900 : List Plan := plansData% "data/charge/D0900.bin"
theorem auditD0900 : pairs layout measurements .east UpperA.slab
    (D0900.entries.filter (useRule 1002)) plansD0900 = true := by native_decide
theorem paidD0900 : PaidAt.{u} UpperA.slab 1002 D0900.entries :=
  paidAt checked auditD0900
#print axioms paidD0900
end L128.Bound23.Price.Direct
