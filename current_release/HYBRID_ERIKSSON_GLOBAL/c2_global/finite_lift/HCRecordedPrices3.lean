import HCQuotes3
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
def fullBoard3 : (a : Positions) → (b : Fin 7) → Tile program3 a b := (Fin.cases tilesA0q3 (Fin.cases tilesA1q3 (Fin.cases tilesA2q3 (Fin.cases tilesA3q3 (Fin.cases tilesA4q3 (Fin.cases tilesA5q3 (Fin.cases tilesA6q3 (Fin.cases tilesA7q3 (fun i : Fin 0 => Fin.elim0 i)))))))))
def subBooks3 : Array Counts := #[accountA0q3,accountA1q3,accountA2q3,accountA3q3,accountA4q3,accountA5q3,accountA6q3,accountA7q3]
theorem subBooks3_exact (a : Positions) : banking (List.ofFn (fun b : Fin 7 => (fullBoard3 a b).payment.data)) = subBooks3.getD a.val emptyBook := by
  fin_cases a
  · exact auditA0q3
  · exact auditA1q3
  · exact auditA2q3
  · exact auditA3q3
  · exact auditA4q3
  · exact auditA5q3
  · exact auditA6q3
  · exact auditA7q3
theorem bookkeeping3 : boardBook program3 fullBoard3 = completeBook3 := by
  unfold boardBook
  simp only [subBooks3_exact]
  decide
theorem charged3 (h : Fin 410) : orbit8 (host hc3 threshold cap) (Catalogue.representative h) = ((frozen3.getD h.val 0 : Int):ℝ)/(evalDen:ℝ) := by
  rw [exact_price hc3 _ program3.member]
  have he := board_value program3 fullBoard3 h (physicalInput h)
  rw [bookkeeping3,numerators3] at he
  exact congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) he
end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.charged3
