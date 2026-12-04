import HCQuotes4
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
def fullBoard4 : (a : Positions) → (b : Fin 7) → Tile program4 a b := (Fin.cases tilesA0q4 (Fin.cases tilesA1q4 (Fin.cases tilesA2q4 (Fin.cases tilesA3q4 (Fin.cases tilesA4q4 (Fin.cases tilesA5q4 (Fin.cases tilesA6q4 (Fin.cases tilesA7q4 (fun i : Fin 0 => Fin.elim0 i)))))))))
def subBooks4 : Array Counts := #[accountA0q4,accountA1q4,accountA2q4,accountA3q4,accountA4q4,accountA5q4,accountA6q4,accountA7q4]
theorem subBooks4_exact (a : Positions) : banking (List.ofFn (fun b : Fin 7 => (fullBoard4 a b).payment.data)) = subBooks4.getD a.val emptyBook := by
  fin_cases a
  · exact auditA0q4
  · exact auditA1q4
  · exact auditA2q4
  · exact auditA3q4
  · exact auditA4q4
  · exact auditA5q4
  · exact auditA6q4
  · exact auditA7q4
theorem bookkeeping4 : boardBook program4 fullBoard4 = completeBook4 := by
  unfold boardBook
  simp only [subBooks4_exact]
  decide
theorem charged4 (h : Fin 410) : orbit8 (host hc4 threshold cap) (Catalogue.representative h) = ((frozen4.getD h.val 0 : Int):ℝ)/(evalDen:ℝ) := by
  rw [exact_price hc4 _ program4.member]
  have he := board_value program4 fullBoard4 h (physicalInput h)
  rw [bookkeeping4,numerators4] at he
  exact congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) he
end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.charged4
