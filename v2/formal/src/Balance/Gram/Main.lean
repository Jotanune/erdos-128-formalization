import Balance.Gram.Factored
import Balance.Gram.Totals

/-! No row values, numerical identities or partition facts are hypotheses
of the Gram inequality. -/
namespace L128.Balance.Gram
open Erdos128 Host Host.Plain

theorem paid {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    (tf : TriangleFree G) (hw : Normalized w) :
    0 ≤ ∑ j ∈ Finset.range book7.size, (Balance.plain tf).P w j * (costs j : ℝ) := by
  have E := summed factored.1 factored.2.1 factored.2.2 Cuts.exhaustive (Balance.plain tf) hw
  refine le_trans E (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro i hi
  rw [validate_iff.mp totals i (Nat.zero_le i) (by simpa using Finset.mem_range.mp hi)]

end L128.Balance.Gram
#check L128.Balance.Gram.paid
#print axioms L128.Balance.Gram.paid
