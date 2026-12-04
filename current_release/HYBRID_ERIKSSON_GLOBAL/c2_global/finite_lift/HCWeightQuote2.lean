import HCRecordedPrices2
import HCLedger
namespace HybridFiniteLift.HC.Vertical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
theorem weighted2 (h : Fin 410) : quoted hc2 (Catalogue.representative h) = (363963756204825262112906078800000000000000:ℝ)*(frozen2.getD h.val 0 : Int)/(C243.Parts.denom:ℝ) := by
  rw [quoted,charged2]
  norm_num [weight,hc2,evalDen,C243.Parts.denom]
  <;> ring
end HybridFiniteLift.HC.Vertical
