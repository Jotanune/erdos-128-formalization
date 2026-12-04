import GramLedgerNegative
import GramLedgerSymmetry
import LedgerParts243

namespace HybridFiniteLift.Grams

open scoped BigOperators

theorem orbit_add (f g : TFGraph Positions → ℝ) (H : TFGraph Positions) :
    orbit8 (fun L => f L + g L) H = orbit8 f H + orbit8 g H := by
  simp only [orbit8, Finset.sum_add_distrib, add_div]

theorem typed_remainder {V : Type*} [Fintype V] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (norm : ∑ v, w v = 1) (G : TFGraph V) (remaining : TFGraph Positions → ℝ)
    (gram_prices : ∀ h, gramLedger (Catalogue.representative h) = C243.Parts.gram h)
    (other_prices : ∀ h, orbit8 remaining (Catalogue.representative h) = C243.Parts.remaining h) :
    expectation Positions w (fun x => remaining (induced G x)) < 0 := by
  apply remainder_negative w hw norm G remaining
  intro h
  exact (orbit_add gramLedger remaining (Catalogue.representative h)).trans
    ((congrArg₂ ((· + ·) : ℝ → ℝ → ℝ) ((gram_orbit _).trans (gram_prices h))
      (other_prices h)).trans (C243.Parts.two_ledgers h))

end HybridFiniteLift.Grams
#print axioms HybridFiniteLift.Grams.typed_remainder
