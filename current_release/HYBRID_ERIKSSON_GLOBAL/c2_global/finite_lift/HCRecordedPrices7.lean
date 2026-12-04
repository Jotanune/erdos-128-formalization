import HCQuotes7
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
def fullBoard7 : (a : Positions) → (b : Fin 7) → Tile program7 a b := (Fin.cases tilesA0q7 (Fin.cases tilesA1q7 (Fin.cases tilesA2q7 (Fin.cases tilesA3q7 (Fin.cases tilesA4q7 (Fin.cases tilesA5q7 (Fin.cases tilesA6q7 (Fin.cases tilesA7q7 (fun i : Fin 0 => Fin.elim0 i)))))))))
def subBooks7 : Array Counts := #[accountA0q7,accountA1q7,accountA2q7,accountA3q7,accountA4q7,accountA5q7,accountA6q7,accountA7q7]
theorem subBooks7_exact (a : Positions) : banking (List.ofFn (fun b : Fin 7 => (fullBoard7 a b).payment.data)) = subBooks7.getD a.val emptyBook := by
  fin_cases a
  · exact auditA0q7
  · exact auditA1q7
  · exact auditA2q7
  · exact auditA3q7
  · exact auditA4q7
  · exact auditA5q7
  · exact auditA6q7
  · exact auditA7q7
theorem bookkeeping7 : boardBook program7 fullBoard7 = completeBook7 := by
  unfold boardBook
  simp only [subBooks7_exact]
  decide
theorem charged7 (h : Fin 410) : orbit8 (host hc7 threshold cap) (Catalogue.representative h) = ((frozen7.getD h.val 0 : Int):ℝ)/(evalDen:ℝ) := by
  rw [exact_price hc7 _ program7.member]
  have he := board_value program7 fullBoard7 h (physicalInput h)
  rw [bookkeeping7,numerators7] at he
  exact congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) he
end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.charged7
