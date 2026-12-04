import HCQuotes1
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
def fullBoard1 : (a : Positions) → (b : Fin 7) → Tile program1 a b := (Fin.cases tilesA0q1 (Fin.cases tilesA1q1 (Fin.cases tilesA2q1 (Fin.cases tilesA3q1 (Fin.cases tilesA4q1 (Fin.cases tilesA5q1 (Fin.cases tilesA6q1 (Fin.cases tilesA7q1 (fun i : Fin 0 => Fin.elim0 i)))))))))
def subBooks1 : Array Counts := #[accountA0q1,accountA1q1,accountA2q1,accountA3q1,accountA4q1,accountA5q1,accountA6q1,accountA7q1]
theorem subBooks1_exact (a : Positions) : banking (List.ofFn (fun b : Fin 7 => (fullBoard1 a b).payment.data)) = subBooks1.getD a.val emptyBook := by
  fin_cases a
  · exact auditA0q1
  · exact auditA1q1
  · exact auditA2q1
  · exact auditA3q1
  · exact auditA4q1
  · exact auditA5q1
  · exact auditA6q1
  · exact auditA7q1
theorem bookkeeping1 : boardBook program1 fullBoard1 = completeBook1 := by
  unfold boardBook
  simp only [subBooks1_exact]
  decide
theorem charged1 (h : Fin 410) : orbit8 (host hc1 threshold cap) (Catalogue.representative h) = ((frozen1.getD h.val 0 : Int):ℝ)/(evalDen:ℝ) := by
  rw [exact_price hc1 _ program1.member]
  have he := board_value program1 fullBoard1 h (physicalInput h)
  rw [bookkeeping1,numerators1] at he
  exact congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) he
end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.charged1
