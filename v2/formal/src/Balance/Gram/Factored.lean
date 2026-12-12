import Balance.Gram.Blocks

namespace L128.Balance.Gram

def verifyFactors (d : Booklet) := d.matrices.toList.all MatrixBlock.valid
theorem verifyFactors_sound {d : Booklet} (h : verifyFactors d = true) : d.Valid := by
  intro a ha
  exact List.all_eq_true.mp h a (Array.mem_toList_iff.mpr ha)

-- 18 square matrices, n up to 50. The largest pure reduction alone
-- exceeds the per-file time limit. This finite check is compiled.
theorem blocks :
    (verifyFactors one && verifyFactors three && verifyFactors five) = true := by
  native_decide

theorem factored : one.Valid ∧ three.Valid ∧ five.Valid := by
  have H := blocks
  simp only [Bool.and_eq_true] at H
  exact ⟨verifyFactors_sound (d:=one) H.1.1, verifyFactors_sound (d:=three) H.1.2,
    verifyFactors_sound (d:=five) H.2⟩

end L128.Balance.Gram
#print axioms L128.Balance.Gram.factored
