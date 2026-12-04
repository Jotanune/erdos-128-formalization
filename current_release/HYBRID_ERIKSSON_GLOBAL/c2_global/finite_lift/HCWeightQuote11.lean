import HCRecordedPrices11
import HCLedger
namespace HybridFiniteLift.HC.Vertical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
theorem weighted11 (h : Fin 410) : quoted hc11 (Catalogue.representative h) = (40220776586368697134894540000000000000000:ℝ)*(frozen11.getD h.val 0 : Int)/(C243.Parts.denom:ℝ) := by
  rw [quoted,charged11]
  norm_num [weight,hc11,evalDen,C243.Parts.denom]
  <;> ring
end HybridFiniteLift.HC.Vertical
