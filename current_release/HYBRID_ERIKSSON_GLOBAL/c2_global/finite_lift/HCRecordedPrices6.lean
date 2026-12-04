import HCQuotes6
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
def fullBoard6 : (a : Positions) → (b : Fin 7) → Tile program6 a b := (Fin.cases tilesA0q6 (Fin.cases tilesA1q6 (Fin.cases tilesA2q6 (Fin.cases tilesA3q6 (Fin.cases tilesA4q6 (Fin.cases tilesA5q6 (Fin.cases tilesA6q6 (Fin.cases tilesA7q6 (fun i : Fin 0 => Fin.elim0 i)))))))))
def subBooks6 : Array Counts := #[accountA0q6,accountA1q6,accountA2q6,accountA3q6,accountA4q6,accountA5q6,accountA6q6,accountA7q6]
theorem subBooks6_exact (a : Positions) : banking (List.ofFn (fun b : Fin 7 => (fullBoard6 a b).payment.data)) = subBooks6.getD a.val emptyBook := by
  fin_cases a
  · exact auditA0q6
  · exact auditA1q6
  · exact auditA2q6
  · exact auditA3q6
  · exact auditA4q6
  · exact auditA5q6
  · exact auditA6q6
  · exact auditA7q6
theorem bookkeeping6 : boardBook program6 fullBoard6 = completeBook6 := by
  unfold boardBook
  simp only [subBooks6_exact]
  decide
theorem charged6 (h : Fin 410) : orbit8 (host hc6 threshold cap) (Catalogue.representative h) = ((frozen6.getD h.val 0 : Int):ℝ)/(evalDen:ℝ) := by
  rw [exact_price hc6 _ program6.member]
  have he := board_value program6 fullBoard6 h (physicalInput h)
  rw [bookkeeping6,numerators6] at he
  exact congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) he
end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.charged6
