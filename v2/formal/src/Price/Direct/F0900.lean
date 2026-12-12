import Price.Reader
import Price.Bank
import Bound23.Terms.F0900
import Bound23.Tail
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansF0900 : List Plan := plansData% "data/charge/F0900.bin"
theorem auditF0900 : pairs layout measurements .line Tail.slab
    (F0900.entries.filter (useRule 1056)) plansF0900 = true := by native_decide
theorem paidF0900 : PaidAt.{u} Tail.slab 1056 F0900.entries :=
  paidAt checked auditF0900
#print axioms paidF0900
end L128.Bound23.Price.Direct
