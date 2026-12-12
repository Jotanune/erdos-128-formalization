import Density.CheckData

/-! Compiled finite check of the six-position charges and both directed density inequalities. -/
namespace L128.Density.Data
open L128.Balance.Gram (Booklet MatrixBlock catalogue_valid)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192


theorem six_full : ss6.all (validPack true)=true := by native_decide

theorem six_ok : p6.Good true := block_ok six_full

end L128.Density.Data
#print axioms L128.Density.Data.six_ok
