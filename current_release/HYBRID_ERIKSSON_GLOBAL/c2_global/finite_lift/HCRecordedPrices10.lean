import HCQuotes10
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
def fullBoard10 : (a : Positions) → (b : Fin 7) → Tile program10 a b := (Fin.cases tilesA0q10 (Fin.cases tilesA1q10 (Fin.cases tilesA2q10 (Fin.cases tilesA3q10 (Fin.cases tilesA4q10 (Fin.cases tilesA5q10 (Fin.cases tilesA6q10 (Fin.cases tilesA7q10 (fun i : Fin 0 => Fin.elim0 i)))))))))
def subBooks10 : Array Counts := #[accountA0q10,accountA1q10,accountA2q10,accountA3q10,accountA4q10,accountA5q10,accountA6q10,accountA7q10]
theorem subBooks10_exact (a : Positions) : banking (List.ofFn (fun b : Fin 7 => (fullBoard10 a b).payment.data)) = subBooks10.getD a.val emptyBook := by
  fin_cases a
  · exact auditA0q10
  · exact auditA1q10
  · exact auditA2q10
  · exact auditA3q10
  · exact auditA4q10
  · exact auditA5q10
  · exact auditA6q10
  · exact auditA7q10
theorem bookkeeping10 : boardBook program10 fullBoard10 = completeBook10 := by
  unfold boardBook
  simp only [subBooks10_exact]
  decide
theorem charged10 (h : Fin 410) : orbit8 (host hc10 threshold cap) (Catalogue.representative h) = ((frozen10.getD h.val 0 : Int):ℝ)/(evalDen:ℝ) := by
  rw [exact_price hc10 _ program10.member]
  have he := board_value program10 fullBoard10 h (physicalInput h)
  rw [bookkeeping10,numerators10] at he
  exact congrArg (fun z : Int => (z:ℝ)/(evalDen:ℝ)) he
end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.charged10
