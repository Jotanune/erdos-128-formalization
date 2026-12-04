import HCQuotes2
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
def fullBoard2 : (a : Positions) → (b : Fin 7) → Tile program2 a b := (Fin.cases tilesA0q2 (Fin.cases tilesA1q2 (Fin.cases tilesA2q2 (Fin.cases tilesA3q2 (Fin.cases tilesA4q2 (Fin.cases tilesA5q2 (Fin.cases tilesA6q2 (Fin.cases tilesA7q2 (fun i : Fin 0 => Fin.elim0 i)))))))))
def subBooks2 : Array Counts := #[accountA0q2,accountA1q2,accountA2q2,accountA3q2,accountA4q2,accountA5q2,accountA6q2,accountA7q2]
theorem subBooks2_exact (a : Positions) : banking (List.ofFn (fun b : Fin 7 => (fullBoard2 a b).payment.data)) = subBooks2.getD a.val emptyBook := by
  fin_cases a
  · exact auditA0q2
  · exact auditA1q2
  · exact auditA2q2
  · exact auditA3q2
  · exact auditA4q2
  · exact auditA5q2
  · exact auditA6q2
  · exact auditA7q2
theorem bookkeeping2 : boardBook program2 fullBoard2 = completeBook2 := by
  unfold boardBook
  simp only [subBooks2_exact]
  decide
theorem charged2 (h : Fin 410) : orbit8 (host hc2 threshold cap) (Catalogue.representative h) = ((frozen2.getD h.val 0 : Int):ℝ)/(evalDen:ℝ) := by
  rw [exact_price hc2 _ program2.member]
  have he := board_value program2 fullBoard2 h (physicalInput h)
  rw [bookkeeping2,numerators2] at he
  exact congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) he
end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.charged2
