import HCRecordedPrices10
import HCLedger
namespace HybridFiniteLift.HC.Vertical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
theorem weighted10 (h : Fin 410) : quoted hc10 (Catalogue.representative h) = (9896526156517941788504847960000000000000:ℝ)*(frozen10.getD h.val 0 : Int)/(C243.Parts.denom:ℝ) := by
  rw [quoted,charged10]
  norm_num [weight,hc10,evalDen,C243.Parts.denom]
  <;> ring
end HybridFiniteLift.HC.Vertical
