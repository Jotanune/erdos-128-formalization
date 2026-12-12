import Price.Reader
import Price.Bank
import Bound23.Terms.F1200
import Bound23.Tail
namespace L128.Bound23.Price.Direct
open Lanes BankData
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def plansF1200 : List Plan := plansData% "data/charge/F1200.bin"
theorem auditF1200 : pairs layout measurements .line Tail.slab
    (F1200.entries.filter (useRule 1056)) plansF1200 = true := by native_decide
theorem paidF1200 : PaidAt.{u} Tail.slab 1056 F1200.entries :=
  paidAt checked auditF1200
#print axioms paidF1200
end L128.Bound23.Price.Direct
