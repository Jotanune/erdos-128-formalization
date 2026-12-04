import HCThinPrice
import HCBooks
import HCRanksDone
import Coverage243

namespace HybridFiniteLift.HC

open scoped BigOperators

def boardSum (q : Recipe) (row : Array Nat) : Int :=
  ∑ a : Positions, ∑ b : Fin 7, chargedCell q (row.getD (7*a.val+b.val) 0)

def matchesBoard (whole : Nat) (row : Array Nat) : Prop :=
  ∀ a : Positions, ∀ b : Fin 7, boardOK whole (row.getD (7*a.val+b.val) 0) a b

instance (whole : Nat) (row : Array Nat) : Decidable (matchesBoard whole row) := by
  unfold matchesBoard
  infer_instance

theorem quote_board (q : Recipe) (hq : q ∈ actual) (h : Fin 410) (row : Array Nat)
    (board : matchesBoard (Catalogue.hosts8.getD h.val 0) row)
    (laneBook : ∀ i : Fin 720, laneCorrect i.val)
    (receivers : ∀ k : Fin 38, matchBook k.val q) :
    orbit8 (host q threshold cap) (Catalogue.representative h) = (boardSum q row:ℝ)/(evalDen:ℝ) := by
  rw [exact_price q _ hq]
  apply congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ))
  rw [split_profiles]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  let v := row.getD (7*a.val+b.val) 0
  let k := coreIx v
  exact one_thin q (Catalogue.hosts8.getD h.val 0) v (Catalogue.valid8 h) (all_core_valid k)
    a b (board a b) (all_core_pairs k) allRankWords laneBook (receivers k) (book_indices k)

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.quote_board
