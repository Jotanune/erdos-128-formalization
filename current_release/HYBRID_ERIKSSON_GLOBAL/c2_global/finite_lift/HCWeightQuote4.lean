import HCRecordedPrices4
import HCLedger
namespace HybridFiniteLift.HC.Vertical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
theorem weighted4 (h : Fin 410) : quoted hc4 (Catalogue.representative h) = (36667854257123530076895576240000000000000:ℝ)*(frozen4.getD h.val 0 : Int)/(C243.Parts.denom:ℝ) := by
  rw [quoted,charged4]
  norm_num [weight,hc4,evalDen,C243.Parts.denom]
  <;> ring
end HybridFiniteLift.HC.Vertical
