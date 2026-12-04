import HCRecordedPrices0
import HCLedger
namespace HybridFiniteLift.HC.Vertical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
theorem weighted0 (h : Fin 410) : quoted hc0 (Catalogue.representative h) = (530063220157434619259035124000000000000000:ℝ)*(frozen0.getD h.val 0 : Int)/(C243.Parts.denom:ℝ) := by
  rw [quoted,charged0]
  norm_num [weight,hc0,evalDen,C243.Parts.denom]
  <;> ring
end HybridFiniteLift.HC.Vertical
