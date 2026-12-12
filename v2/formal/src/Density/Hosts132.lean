import Density.Data
import Density.Signs

/-! Finite signed host test, 40,320 relabellings per host. -/
namespace L128.Density.Data
open L128.Balance.Gram (Booklet MatrixBlock catalogue_valid)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem trial132 : trial witness 132 12=true := by native_decide

end L128.Density.Data
#print axioms L128.Density.Data.trial132
