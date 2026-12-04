import HCRecordedPrices12
import HCLedger
namespace HybridFiniteLift.HC.Vertical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
theorem weighted12 (h : Fin 410) : quoted hc12 (Catalogue.representative h) = (13062144734122749942005966560000000000000:ℝ)*(frozen12.getD h.val 0 : Int)/(C243.Parts.denom:ℝ) := by
  rw [quoted,charged12]
  norm_num [weight,hc12,evalDen,C243.Parts.denom]
  <;> ring
end HybridFiniteLift.HC.Vertical
