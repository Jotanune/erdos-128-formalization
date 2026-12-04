import HCQuotes11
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
def fullBoard11 : (a : Positions) → (b : Fin 7) → Tile program11 a b := (Fin.cases tilesA0q11 (Fin.cases tilesA1q11 (Fin.cases tilesA2q11 (Fin.cases tilesA3q11 (Fin.cases tilesA4q11 (Fin.cases tilesA5q11 (Fin.cases tilesA6q11 (Fin.cases tilesA7q11 (fun i : Fin 0 => Fin.elim0 i)))))))))
def subBooks11 : Array Counts := #[accountA0q11,accountA1q11,accountA2q11,accountA3q11,accountA4q11,accountA5q11,accountA6q11,accountA7q11]
theorem subBooks11_exact (a : Positions) : banking (List.ofFn (fun b : Fin 7 => (fullBoard11 a b).payment.data)) = subBooks11.getD a.val emptyBook := by
  fin_cases a
  · exact auditA0q11
  · exact auditA1q11
  · exact auditA2q11
  · exact auditA3q11
  · exact auditA4q11
  · exact auditA5q11
  · exact auditA6q11
  · exact auditA7q11
theorem bookkeeping11 : boardBook program11 fullBoard11 = completeBook11 := by
  unfold boardBook
  simp only [subBooks11_exact]
  decide
theorem charged11 (h : Fin 410) : orbit8 (host hc11 threshold cap) (Catalogue.representative h) = ((frozen11.getD h.val 0 : Int):ℝ)/(evalDen:ℝ) := by
  rw [exact_price hc11 _ program11.member]
  have he := board_value program11 fullBoard11 h (physicalInput h)
  rw [bookkeeping11,numerators11] at he
  exact congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) he
end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.charged11
