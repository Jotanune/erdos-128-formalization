import HCRecordedPrices13
import HCLedger
namespace HybridFiniteLift.HC.Vertical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
theorem weighted13 (h : Fin 410) : quoted hc13 (Catalogue.representative h) = (10881567165867603440704139440000000000000:ℝ)*(frozen13.getD h.val 0 : Int)/(C243.Parts.denom:ℝ) := by
  rw [quoted,charged13]
  norm_num [weight,hc13,evalDen,C243.Parts.denom]
  <;> ring
end HybridFiniteLift.HC.Vertical
