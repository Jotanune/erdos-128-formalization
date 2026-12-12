import Colours.Files

namespace L128.Colours.Data
open L128.Balance.Gram (Booklet MatrixBlock)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def checked (d : Booklet) := d.matrices.toList.all MatrixBlock.valid
theorem sound {d : Booklet} (h : checked d = true) : d.Valid := by
  intro a ha
  exact List.all_eq_true.mp h a (Array.mem_toList_iff.mpr ha)

-- 66 signed matrices. One pure reduction at dimension 63
-- already exceeded the 30-second budget for this finite check.
theorem factors :
    (checked g0 &&
      checked g2 &&
      checked g4 &&
      checked s1 &&
      checked t1 &&
      checked s3 &&
      checked t3 &&
      checked n0 &&
      checked n1 &&
      checked n2 &&
      checked n3) = true := by
  native_decide

theorem admissible : witness.Valid := by
  have H := factors
  simp only [Bool.and_eq_true] at H
  exact ⟨sound (d:=g0) H.1.1.1.1.1.1.1.1.1.1,
    sound (d:=g2) H.1.1.1.1.1.1.1.1.1.2,
    sound (d:=g4) H.1.1.1.1.1.1.1.1.2,
    sound (d:=s1) H.1.1.1.1.1.1.1.2,
    sound (d:=t1) H.1.1.1.1.1.1.2,
    sound (d:=s3) H.1.1.1.1.1.2,
    sound (d:=t3) H.1.1.1.1.2,
    sound (d:=n0) H.1.1.1.2,
    sound (d:=n1) H.1.1.2,
    sound (d:=n2) H.1.2,
    sound (d:=n3) H.2⟩

end L128.Colours.Data
#print axioms L128.Colours.Data.admissible
