import Balance.Gram.Fast

namespace L128.Balance.Gram

theorem batch2 : validate 32 75 = true := by
  rw [← fast_eq]
  native_decide

end L128.Balance.Gram
#print axioms L128.Balance.Gram.batch2
