import HCQuotes0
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
def fullBoard0 : (a : Positions) → (b : Fin 7) → Tile program0 a b := (Fin.cases tilesA0q0 (Fin.cases tilesA1q0 (Fin.cases tilesA2q0 (Fin.cases tilesA3q0 (Fin.cases tilesA4q0 (Fin.cases tilesA5q0 (Fin.cases tilesA6q0 (Fin.cases tilesA7q0 (fun i : Fin 0 => Fin.elim0 i)))))))))
def subBooks0 : Array Counts := #[accountA0q0,accountA1q0,accountA2q0,accountA3q0,accountA4q0,accountA5q0,accountA6q0,accountA7q0]
theorem subBooks0_exact (a : Positions) : banking (List.ofFn (fun b : Fin 7 => (fullBoard0 a b).payment.data)) = subBooks0.getD a.val emptyBook := by
  fin_cases a
  · exact auditA0q0
  · exact auditA1q0
  · exact auditA2q0
  · exact auditA3q0
  · exact auditA4q0
  · exact auditA5q0
  · exact auditA6q0
  · exact auditA7q0
theorem bookkeeping0 : boardBook program0 fullBoard0 = completeBook0 := by
  unfold boardBook
  simp only [subBooks0_exact]
  decide
theorem charged0 (h : Fin 410) : orbit8 (host hc0 threshold cap) (Catalogue.representative h) = ((frozen0.getD h.val 0 : Int):ℝ)/(evalDen:ℝ) := by
  rw [exact_price hc0 _ program0.member]
  have he := board_value program0 fullBoard0 h (physicalInput h)
  rw [bookkeeping0,numerators0] at he
  exact congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) he
end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.charged0
