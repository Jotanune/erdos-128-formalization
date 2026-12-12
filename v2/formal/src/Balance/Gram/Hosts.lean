import Balance.Gram.Blocks
import Balance.Gram.Transport
import Balance.Cuts.Codes
import Balance.Space

namespace L128.Balance.Gram
open Host Host.Plain
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def validate (s n : ℕ) : Bool :=
  each n fun i => aggregate Cuts.codes (atom one three five (book7.get (s+i))) == costs (s+i)

theorem validate_iff {s n : ℕ} : validate s n = true ↔
    ∀ j, s ≤ j → j < s+n →
      aggregate Cuts.codes (atom one three five (book7.get j)) = costs j := by
  simp only [validate,each_iff,beq_iff_eq]
  constructor
  · intro h j hj hh
    simpa only [Nat.add_sub_of_le hj] using h (j-s) (by omega)
  · intro h j hj
    exact h (s+j) (by omega) (by omega)

theorem combine {s m n : ℕ}
    (h : validate s m = true)
    (h' : validate (s+m) n = true) :
    validate s (m+n) = true := by
  rw [validate_iff] at *
  intro t hl hu
  rcases Nat.lt_or_ge t (s+m) with h₀|h₀
  · exact h t hl h₀
  · exact h' t h₀ (by omega)

end L128.Balance.Gram
#print axioms L128.Balance.Gram.validate_iff
