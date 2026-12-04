import HCQuotes5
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
def fullBoard5 : (a : Positions) → (b : Fin 7) → Tile program5 a b := (Fin.cases tilesA0q5 (Fin.cases tilesA1q5 (Fin.cases tilesA2q5 (Fin.cases tilesA3q5 (Fin.cases tilesA4q5 (Fin.cases tilesA5q5 (Fin.cases tilesA6q5 (Fin.cases tilesA7q5 (fun i : Fin 0 => Fin.elim0 i)))))))))
def subBooks5 : Array Counts := #[accountA0q5,accountA1q5,accountA2q5,accountA3q5,accountA4q5,accountA5q5,accountA6q5,accountA7q5]
theorem subBooks5_exact (a : Positions) : banking (List.ofFn (fun b : Fin 7 => (fullBoard5 a b).payment.data)) = subBooks5.getD a.val emptyBook := by
  fin_cases a
  · exact auditA0q5
  · exact auditA1q5
  · exact auditA2q5
  · exact auditA3q5
  · exact auditA4q5
  · exact auditA5q5
  · exact auditA6q5
  · exact auditA7q5
theorem bookkeeping5 : boardBook program5 fullBoard5 = completeBook5 := by
  unfold boardBook
  simp only [subBooks5_exact]
  decide
theorem charged5 (h : Fin 410) : orbit8 (host hc5 threshold cap) (Catalogue.representative h) = ((frozen5.getD h.val 0 : Int):ℝ)/(evalDen:ℝ) := by
  rw [exact_price hc5 _ program5.member]
  have he := board_value program5 fullBoard5 h (physicalInput h)
  rw [bookkeeping5,numerators5] at he
  exact congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) he
end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.charged5
