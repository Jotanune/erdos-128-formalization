import R2_MartData
import R2_Greedy
namespace R2Data
open SpectralReplay R2Replay
def verifiedLower : Option Int := do
  let dirs ← bank mdata ps
  tree mdata.graph dirs bits (initial mdata.graph) 0 14
def expectationFails : Bool := match verifiedLower with
  | none => false
  | some v => 50*v>scale && v≥20172462575
theorem martingale_fails : expectationFails=true := by native_decide
#print axioms martingale_fails
end R2Data
