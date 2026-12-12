import Balance.Gram.Batch1
import Balance.Gram.Batch2

namespace L128.Balance.Gram
open Host Host.Plain

/-- All 107 signed totals use all 5040 orders, with both wing orders
and exactly the same matrices as in the factorization proof. -/
theorem totals : validate 0 book7.size = true := by
  exact combine (s:=0) (m:=32) (n:=75) batch1 batch2

end L128.Balance.Gram
#print axioms L128.Balance.Gram.totals
