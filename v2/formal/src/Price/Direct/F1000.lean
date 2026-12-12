import Price.Reader
import Price.Bank
import Bound23.Terms.F1000
import Bound23.Tail
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansF1000 : List Plan := plansData% "data/charge/F1000.bin"
theorem auditF1000 : pairs layout measurements .line Tail.slab
    (F1000.entries.filter (useRule 1056)) plansF1000 = true := by native_decide
theorem paidF1000 : PaidAt.{u} Tail.slab 1056 F1000.entries :=
  paidAt checked auditF1000
#print axioms paidF1000
end L128.Bound23.Price.Direct
