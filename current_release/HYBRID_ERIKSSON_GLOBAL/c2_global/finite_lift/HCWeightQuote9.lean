import HCRecordedPrices9
import HCLedger
namespace HybridFiniteLift.HC.Vertical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
theorem weighted9 (h : Fin 410) : quoted hc9 (Catalogue.representative h) = (3964038376340062274769890760000000000000:ℝ)*(frozen9.getD h.val 0 : Int)/(C243.Parts.denom:ℝ) := by
  rw [quoted,charged9]
  norm_num [weight,hc9,evalDen,C243.Parts.denom]
  <;> ring
end HybridFiniteLift.HC.Vertical
