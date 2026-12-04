import HCQuotes12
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
def fullBoard12 : (a : Positions) → (b : Fin 7) → Tile program12 a b := (Fin.cases tilesA0q12 (Fin.cases tilesA1q12 (Fin.cases tilesA2q12 (Fin.cases tilesA3q12 (Fin.cases tilesA4q12 (Fin.cases tilesA5q12 (Fin.cases tilesA6q12 (Fin.cases tilesA7q12 (fun i : Fin 0 => Fin.elim0 i)))))))))
def subBooks12 : Array Counts := #[accountA0q12,accountA1q12,accountA2q12,accountA3q12,accountA4q12,accountA5q12,accountA6q12,accountA7q12]
theorem subBooks12_exact (a : Positions) : banking (List.ofFn (fun b : Fin 7 => (fullBoard12 a b).payment.data)) = subBooks12.getD a.val emptyBook := by
  fin_cases a
  · exact auditA0q12
  · exact auditA1q12
  · exact auditA2q12
  · exact auditA3q12
  · exact auditA4q12
  · exact auditA5q12
  · exact auditA6q12
  · exact auditA7q12
theorem bookkeeping12 : boardBook program12 fullBoard12 = completeBook12 := by
  unfold boardBook
  simp only [subBooks12_exact]
  decide
theorem charged12 (h : Fin 410) : orbit8 (host hc12 threshold cap) (Catalogue.representative h) = ((frozen12.getD h.val 0 : Int):ℝ)/(evalDen:ℝ) := by
  rw [exact_price hc12 _ program12.member]
  have he := board_value program12 fullBoard12 h (physicalInput h)
  rw [bookkeeping12,numerators12] at he
  exact congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) he
end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.charged12
