import R2_Barriers
namespace SparseHalfSuite.ReplayBounds
def billPass : Option Int → Bool
  | none => false
  | some v => 50*v>R2Replay.scale && v≥20172462575

theorem option_bill (o : Option Int) (ok : billPass o=true) :
    ∃ v : Int,o=some v ∧ 20172462575≤v := by
  cases o with
  | none=>cases ok
  | some v=>
    change (decide (50*v>R2Replay.scale) && decide (v≥20172462575))=true at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨v,rfl,ok.2⟩

/-- Replay the finite archived tree with an explicitly parametrised final test. -/
theorem tree_bill_pass : billPass R2Data.verifiedLower=true := by native_decide

theorem archived_bill : ∃ v : Int, R2Data.verifiedLower=some v ∧ 20172462575≤v :=
  option_bill R2Data.verifiedLower tree_bill_pass
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.tree_bill_pass
#print axioms SparseHalfSuite.ReplayBounds.option_bill
#print axioms SparseHalfSuite.ReplayBounds.archived_bill
