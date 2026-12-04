import AllGrams243

namespace HybridFiniteLift.Grams
open scoped BigOperators

noncomputable def quoteGram (q : Recipe) (H : TFGraph Positions) : ℝ :=
  (q.weightNum:ℝ)/(q.weightDen:ℝ) * orbit8 (host q q.fits) H

noncomputable def gramLedger (H : TFGraph Positions) : ℝ :=
  (active.toList.map (fun q => quoteGram q H)).sum

theorem expectation_add {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]
    (w : V → ℝ) (f g : (I → V) → ℝ) :
    expectation I w (fun x => f x + g x) = expectation I w f + expectation I w g := by
  simp only [expectation, mul_add, Finset.sum_add_distrib]

theorem gram_ledger_nonnegative {V : Type*} [Fintype V] (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (G : TFGraph V) :
    0 ≤ expectation Positions w (fun x => gramLedger (induced G x)) := by
  have separate (q : Recipe) : 0 ≤ expectation Positions w (fun x => quoteGram q (induced G x)) := by
    unfold quoteGram
    rw [expectation_const_mul]
    exact weighted_gram w hw G q q.fits
  have combine (ls : List Recipe) : 0 ≤ expectation Positions w
      (fun x => (ls.map (fun q => quoteGram q (induced G x))).sum) := by
    induction ls with
    | nil => simp [expectation]
    | cons h t ih =>
      simp only [List.map_cons, List.sum_cons, expectation_add]
      exact add_nonneg (separate h) ih
  exact combine _


end HybridFiniteLift.Grams
#print axioms HybridFiniteLift.Grams.gram_ledger_nonnegative
