import HCQuotes13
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
def fullBoard13 : (a : Positions) → (b : Fin 7) → Tile program13 a b := (Fin.cases tilesA0q13 (Fin.cases tilesA1q13 (Fin.cases tilesA2q13 (Fin.cases tilesA3q13 (Fin.cases tilesA4q13 (Fin.cases tilesA5q13 (Fin.cases tilesA6q13 (Fin.cases tilesA7q13 (fun i : Fin 0 => Fin.elim0 i)))))))))
def subBooks13 : Array Counts := #[accountA0q13,accountA1q13,accountA2q13,accountA3q13,accountA4q13,accountA5q13,accountA6q13,accountA7q13]
theorem subBooks13_exact (a : Positions) : banking (List.ofFn (fun b : Fin 7 => (fullBoard13 a b).payment.data)) = subBooks13.getD a.val emptyBook := by
  fin_cases a
  · exact auditA0q13
  · exact auditA1q13
  · exact auditA2q13
  · exact auditA3q13
  · exact auditA4q13
  · exact auditA5q13
  · exact auditA6q13
  · exact auditA7q13
theorem bookkeeping13 : boardBook program13 fullBoard13 = completeBook13 := by
  unfold boardBook
  simp only [subBooks13_exact]
  decide
theorem charged13 (h : Fin 410) : orbit8 (host hc13 threshold cap) (Catalogue.representative h) = ((frozen13.getD h.val 0 : Int):ℝ)/(evalDen:ℝ) := by
  rw [exact_price hc13 _ program13.member]
  have he := board_value program13 fullBoard13 h (physicalInput h)
  rw [bookkeeping13,numerators13] at he
  exact congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) he
end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.charged13
