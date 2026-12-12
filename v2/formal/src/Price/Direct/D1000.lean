import Price.Reader
import Price.Bank
import Bound23.Terms.D1000
import Bound23.UpperA
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansD1000 : List Plan := plansData% "data/charge/D1000.bin"
theorem auditD1000 : pairs layout measurements .east UpperA.slab
    (D1000.entries.filter (useRule 1002)) plansD1000 = true := by native_decide
theorem paidD1000 : PaidAt.{u} UpperA.slab 1002 D1000.entries :=
  paidAt checked auditD1000
#print axioms paidD1000
end L128.Bound23.Price.Direct
