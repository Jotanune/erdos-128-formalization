import Main_ColoredBatch
namespace SparseHalfSuite.ColoredCuts.Group11
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def parent : WindowBox := ⟨(⟨10637,25600⟩,⟨167,400⟩),(⟨7,16⟩,⟨15,32⟩),(⟨197,4700⟩,⟨2,47⟩),(⟨61,128⟩,⟨31,64⟩)⟩

def cells00 : List WindowBox :=
  [⟨(⟨10637,25600⟩,⟨5327,12800⟩),(⟨7,16⟩,⟨15,32⟩),(⟨197,4700⟩,⟨2,47⟩),(⟨61,128⟩,⟨31,64⟩)⟩,
   ⟨(⟨5327,12800⟩,⟨167,400⟩),(⟨7,16⟩,⟨15,32⟩),(⟨197,4700⟩,⟨2,47⟩),(⟨61,128⟩,⟨31,64⟩)⟩]
theorem cells00_included : cells00.all (fun c=>boxCover c parent)=true := by decide

theorem strict_receipts : (((-4531769912773/20000000000000):ℚ)<0 ∧ 0<((250464347342814524481/100000000000000000000):ℚ)) := by norm_num
end
end SparseHalfSuite.ColoredCuts.Group11
#print axioms SparseHalfSuite.ColoredCuts.Group11.cells00_included
#print axioms SparseHalfSuite.ColoredCuts.Group11.strict_receipts
