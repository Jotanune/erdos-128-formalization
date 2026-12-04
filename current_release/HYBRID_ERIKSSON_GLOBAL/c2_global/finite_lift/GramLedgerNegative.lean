import GramLedgerBasic
import Coverage243
namespace HybridFiniteLift.Grams
open scoped BigOperators

/-- After discharging the 360 concrete square directions, a quoted total ledger
forces a negative expectation on the physically priced remainder. -/
theorem remainder_negative {V : Type*} [Fintype V] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (norm : ∑ v, w v = 1) (G : TFGraph V) (remaining : TFGraph Positions → ℝ)
    (quoted : ∀ h, orbit8 (fun H => gramLedger H + remaining H)
       (Catalogue.representative h) = C243.price h) :
    expectation Positions w (fun x => remaining (induced G x)) < 0 := by
  have neg := Catalogue.finite_certificate_243 w hw norm G
    (fun H => gramLedger H + remaining H) quoted
  change expectation Positions w (fun x => gramLedger (induced G x) + remaining (induced G x)) < 0 at neg
  rw [expectation_add] at neg
  exact lt_of_le_of_lt (le_add_of_nonneg_left (gram_ledger_nonnegative w hw G)) neg


end HybridFiniteLift.Grams
#print axioms HybridFiniteLift.Grams.remainder_negative
