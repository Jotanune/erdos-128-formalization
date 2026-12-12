import Price.Reader
import Price.Bank
import Bound23.Terms.F1300
import Bound23.Tail
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansF1300 : List Plan := plansData% "data/charge/F1300.bin"
theorem auditF1300 : pairs layout measurements .line Tail.slab
    (F1300.entries.filter (useRule 1056)) plansF1300 = true := by native_decide
theorem paidF1300 : PaidAt.{u} Tail.slab 1056 F1300.entries :=
  paidAt checked auditF1300
#print axioms paidF1300
end L128.Bound23.Price.Direct
