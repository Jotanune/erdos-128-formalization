import HCQuotes8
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
def fullBoard8 : (a : Positions) → (b : Fin 7) → Tile program8 a b := (Fin.cases tilesA0q8 (Fin.cases tilesA1q8 (Fin.cases tilesA2q8 (Fin.cases tilesA3q8 (Fin.cases tilesA4q8 (Fin.cases tilesA5q8 (Fin.cases tilesA6q8 (Fin.cases tilesA7q8 (fun i : Fin 0 => Fin.elim0 i)))))))))
def subBooks8 : Array Counts := #[accountA0q8,accountA1q8,accountA2q8,accountA3q8,accountA4q8,accountA5q8,accountA6q8,accountA7q8]
theorem subBooks8_exact (a : Positions) : banking (List.ofFn (fun b : Fin 7 => (fullBoard8 a b).payment.data)) = subBooks8.getD a.val emptyBook := by
  fin_cases a
  · exact auditA0q8
  · exact auditA1q8
  · exact auditA2q8
  · exact auditA3q8
  · exact auditA4q8
  · exact auditA5q8
  · exact auditA6q8
  · exact auditA7q8
theorem bookkeeping8 : boardBook program8 fullBoard8 = completeBook8 := by
  unfold boardBook
  simp only [subBooks8_exact]
  decide
theorem charged8 (h : Fin 410) : orbit8 (host hc8 threshold cap) (Catalogue.representative h) = ((frozen8.getD h.val 0 : Int):ℝ)/(evalDen:ℝ) := by
  rw [exact_price hc8 _ program8.member]
  have he := board_value program8 fullBoard8 h (physicalInput h)
  rw [bookkeeping8,numerators8] at he
  exact congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) he
end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.charged8
