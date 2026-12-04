import HCInteger
import Coverage243

namespace HybridFiniteLift.HC

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped BigOperators

theorem concrete_empty : ∀ i j : Positions, (Catalogue.representative 0).edge i j = false := by decide

theorem positive_code (q : Recipe) (h : q ∈ actual) : ∃ i j : Fin 6, i<j ∧ expectedEdge q i j = true := by
  simp only [actual,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> decide

theorem zero_on_empty (q : Recipe) (h : q ∈ actual) : rawTotal q (Catalogue.representative 0) = 0 := by
  have none (r : Fin 6 → Positions) : mark q (Catalogue.representative 0) r = false := by
    obtain ⟨i,j,hij,he⟩ := positive_code q h
    apply decide_eq_false
    intro m
    have e := m i j hij
    rw [concrete_empty,he] at e
    contradiction
  simp [rawTotal,tick,none]

theorem empty_prices (q : Recipe) (h : q ∈ actual) :
    orbit8 (host q threshold cap) (Catalogue.representative 0) = 0 := by
  rw [exact_price q _ h,zero_on_empty q h]
  simp

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.empty_prices
