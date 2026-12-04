import GramLedgerBasic

namespace HybridFiniteLift.Grams
open scoped BigOperators

theorem quote_invariant (q : Recipe) (H : TFGraph Positions) (p : Equiv.Perm Positions) :
    quoteGram q (induced H p) = quoteGram q H :=
  congrArg (fun v : ℝ => (q.weightNum:ℝ)/(q.weightDen:ℝ)*v)
    (relabel_orbit (host q q.fits) H p)

theorem gram_invariant (H : TFGraph Positions) (p : Equiv.Perm Positions) :
    gramLedger (induced H p) = gramLedger H :=
  congrArg (fun f : Recipe → ℝ => (active.toList.map f).sum)
    (funext (fun q => quote_invariant q H p))

theorem gram_orbit (H : TFGraph Positions) : orbit8 gramLedger H = gramLedger H := by
  have card : Fintype.card (Equiv.Perm Positions) = 40320 := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  have total : (∑ p : Equiv.Perm Positions, gramLedger (induced H p)) =
      ∑ _p : Equiv.Perm Positions, gramLedger H :=
    Finset.sum_congr rfl (fun p _ => gram_invariant H p)
  have scalar (v : ℝ) : ((40320 : ℕ) • v) / 40320 = v := by
    rw [nsmul_eq_mul]
    norm_num
  change _ / (40320:ℝ) = _
  rw [total, Finset.sum_const, Finset.card_univ, card]
  exact scalar _

end HybridFiniteLift.Grams
#print axioms HybridFiniteLift.Grams.gram_orbit
