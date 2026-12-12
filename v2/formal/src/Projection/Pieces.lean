import Projection.Reader

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


abbrev Deck := List (ℕ×Bool)
def pieces (n x : ℕ) : Deck :=
  (List.range n).map fun i=>((x >>> (10*i))%512,x.testBit (10*i+9))
def tested (A B : ℕ→Deck) (l r : ℕ) :=
  each (r-l) fun i=>A (l+i)==B (l+i)

def CoveredDeck (A B : ℕ→Deck) (l r : ℕ) :=
  ∀ i, l ≤ i → i < r → A i=B i

variable {A B : ℕ→Deck} {l m r : ℕ}
theorem tested_sound (h : tested A B l r=true) : CoveredDeck A B l r := by
  intro i hl hu
  have he:=beq_iff_eq.mp (each_iff.mp h (i-l) (by omega))
  rw [Nat.add_sub_of_le hl] at he
  exact he

theorem CoveredDeck.join (h : CoveredDeck A B l m) (k : CoveredDeck A B m r) :
    CoveredDeck A B l r := by
  intro i hlo hhi
  by_cases hu : i < m
  · exact h _ hlo hu
  · exact k _ (le_of_not_gt hu) hhi

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.tested_sound
#print axioms L128.Bound23.Price.Projection.CoveredDeck.join
