import Price.Reader
import Price.Bank
import Bound23.Terms.D1100
import Bound23.UpperA
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansD1100 : List Plan := plansData% "data/charge/D1100.bin"
theorem auditD1100 : pairs layout measurements .east UpperA.slab
    (D1100.entries.filter (useRule 1002)) plansD1100 = true := by native_decide
theorem paidD1100 : PaidAt.{u} UpperA.slab 1002 D1100.entries :=
  paidAt checked auditD1100
#print axioms paidD1100
end L128.Bound23.Price.Direct
