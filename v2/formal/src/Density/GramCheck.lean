import Density.CheckData

/-! Compiled finite check of 98,068 matrix entries against 9,547,462 signed integer products. -/
namespace L128.Density.Data
open L128.Balance.Gram (Booklet MatrixBlock catalogue_valid)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192


theorem fullGram :
    gs0.all MatrixBlock.valid && gs2.all MatrixBlock.valid &&
    gs4.all MatrixBlock.valid && gs6.all MatrixBlock.valid := by native_decide

theorem gram_ready : d0.Valid ∧ d2.Valid ∧ d4.Valid ∧ d6.Valid := by
  have H := fullGram
  simp only [Bool.and_eq_true] at H
  exact ⟨gram_ok H.1.1.1,gram_ok H.1.1.2,gram_ok H.1.2,gram_ok H.2⟩

end L128.Density.Data
#print axioms L128.Density.Data.gram_ready
