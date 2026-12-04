import HCRecordedPrices6
import HCLedger
namespace HybridFiniteLift.HC.Vertical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
theorem weighted6 (h : Fin 410) : quoted hc6 (Catalogue.representative h) = (350731625255310575309234401200000000000000:ℝ)*(frozen6.getD h.val 0 : Int)/(C243.Parts.denom:ℝ) := by
  rw [quoted,charged6]
  norm_num [weight,hc6,evalDen,C243.Parts.denom]
  <;> ring
end HybridFiniteLift.HC.Vertical
