import HCInteger
import Integrated243

namespace HybridFiniteLift.HC

open scoped BigOperators
open R3Spectral SparseHalfSuite

noncomputable section

def weight (q : Recipe) : ℝ := (q.weightNum:ℝ)/(q.weightDen:ℝ)
def quoted (q : Recipe) (G : TFGraph Positions) : ℝ := weight q * orbit8 (host q threshold cap) G
def hcLedger (G : TFGraph Positions) : ℝ := (actual.map (fun q => quoted q G)).sum

theorem quote_invariant (q : Recipe) (G : TFGraph Positions) (p : Equiv.Perm Positions) :
    quoted q (induced G p) = quoted q G := congrArg (fun z : ℝ => weight q*z) (relabel_orbit _ G p)

theorem ledger_invariant (G : TFGraph Positions) (p : Equiv.Perm Positions) :
    hcLedger (induced G p) = hcLedger G :=
  congrArg (fun f : Recipe → ℝ => (actual.map f).sum) (funext fun q => quote_invariant q G p)

theorem invariant_orbit (f : TFGraph Positions → ℝ)
    (inv : ∀ G, ∀ p : Equiv.Perm Positions, f (induced G p) = f G) (G : TFGraph Positions) :
    orbit8 f G = f G := by
  have card : Fintype.card (Equiv.Perm Positions) = 40320 := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  change _ / (40320:ℝ) = _
  have total : (∑ p : Equiv.Perm Positions, f (induced G p)) =
      ∑ _p : Equiv.Perm Positions, f G := Finset.sum_congr rfl fun p _ => inv G p
  rw [total,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul]
  norm_num

theorem ledger_nonnegative {V : Type} [Fintype V] [DecidableEq V] (w : V → ℝ)
    (hw : capacities w) (G : TFGraph V) (bad : threshold ≤ beta (adj G) w)
    (density : energy (adj G) w ≤ cap/2) :
    0 ≤ expectation Positions w (fun x => hcLedger (induced G x)) := by
  have one (q : Recipe) : 0 ≤ expectation Positions w (fun x => quoted q (induced G x)) := by
    unfold quoted
    rw [expectation_const_mul]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (actual_positive w hw G bad density q)
  have every (ls : List Recipe) : 0 ≤ expectation Positions w
      (fun x => (ls.map (fun q => quoted q (induced G x))).sum) := by
    induction ls with
    | nil => simp [expectation]
    | cons h t ih =>
      simp only [List.map_cons,List.sum_cons,Grams.expectation_add]
      exact add_nonneg (one h) ih
  exact every actual

theorem surviving36 {V : Type} [Fintype V] [DecidableEq V] (w : V → ℝ)
    (hw : capacities w) (G : TFGraph V) (bad : threshold ≤ beta (adj G) w)
    (density : energy (adj G) w ≤ cap/2) (others : TFGraph Positions → ℝ)
    (gram_prices : ∀ h, Grams.gramLedger (Catalogue.representative h) = C243.Parts.gram h)
    (remainder_prices : ∀ h, hcLedger (Catalogue.representative h) +
        orbit8 others (Catalogue.representative h) = C243.Parts.remaining h) :
    expectation Positions w (fun x => others (induced G x)) < 0 := by
  have negative := Grams.typed_remainder w hw.1 hw.2 G (fun H => hcLedger H + others H) gram_prices
    (fun h => (Grams.orbit_add hcLedger others _).trans
      ((congrArg (fun z : ℝ => z + orbit8 others (Catalogue.representative h))
        (invariant_orbit hcLedger ledger_invariant _)).trans (remainder_prices h)))
  change expectation Positions w (fun x => hcLedger (induced G x) + others (induced G x)) < 0 at negative
  rw [Grams.expectation_add] at negative
  exact lt_of_le_of_lt (le_add_of_nonneg_left (ledger_nonnegative w hw G bad density)) negative

end
end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.ledger_nonnegative
#print axioms HybridFiniteLift.HC.surviving36
