import HCRecordedPrices7
import HCLedger
namespace HybridFiniteLift.HC.Vertical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
theorem weighted7 (h : Fin 410) : quoted hc7 (Catalogue.representative h) = (63128569640616817791755039200000000000000:ℝ)*(frozen7.getD h.val 0 : Int)/(C243.Parts.denom:ℝ) := by
  rw [quoted,charged7]
  norm_num [weight,hc7,evalDen,C243.Parts.denom]
  <;> ring
end HybridFiniteLift.HC.Vertical
