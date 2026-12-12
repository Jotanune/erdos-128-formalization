import Balance.Gram.Fast

namespace L128.Balance.Gram

theorem batch1 : validate 0 32 = true := by
  rw [← fast_eq]
  native_decide

end L128.Balance.Gram
#print axioms L128.Balance.Gram.batch1
