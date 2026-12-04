import HCQuotes9
import HCPurchaseWall0
import HCPurchaseWall1
import HCPurchaseWall2
import HCPurchaseWall3
import HCPurchaseWall4
import HCPurchaseWall5
import HCPurchaseWall6
import HCPurchaseWall7
import HCInputComplete
namespace HybridFiniteLift.HC.Vertical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2048
def fullBoard9 : (a : Positions) → (b : Fin 7) → Tile program9 a b := (Fin.cases tilesA0q9 (Fin.cases tilesA1q9 (Fin.cases tilesA2q9 (Fin.cases tilesA3q9 (Fin.cases tilesA4q9 (Fin.cases tilesA5q9 (Fin.cases tilesA6q9 (Fin.cases tilesA7q9 (fun i : Fin 0 => Fin.elim0 i)))))))))
def subBooks9 : Array Counts := #[accountA0q9,accountA1q9,accountA2q9,accountA3q9,accountA4q9,accountA5q9,accountA6q9,accountA7q9]
theorem subBooks9_exact (a : Positions) : banking (List.ofFn (fun b : Fin 7 => (fullBoard9 a b).payment.data)) = subBooks9.getD a.val emptyBook := by
  fin_cases a
  · exact auditA0q9
  · exact auditA1q9
  · exact auditA2q9
  · exact auditA3q9
  · exact auditA4q9
  · exact auditA5q9
  · exact auditA6q9
  · exact auditA7q9
theorem bookkeeping9 : boardBook program9 fullBoard9 = completeBook9 := by
  unfold boardBook
  simp only [subBooks9_exact]
  decide
theorem charged9 (h : Fin 410) : orbit8 (host hc9 threshold cap) (Catalogue.representative h) = ((frozen9.getD h.val 0 : Int):ℝ)/(evalDen:ℝ) := by
  rw [exact_price hc9 _ program9.member]
  have he := board_value program9 fullBoard9 h (physicalInput h)
  rw [bookkeeping9,numerators9] at he
  exact congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) he
end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.charged9
