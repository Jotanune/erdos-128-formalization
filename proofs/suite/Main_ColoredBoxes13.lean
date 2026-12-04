import Main_ColoredBatch
namespace SparseHalfSuite.ColoredCuts.Group13
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def parent : WindowBox := ⟨(⟨10603,25600⟩,⟨42429,102400⟩),(⟨31,64⟩,⟨1,2⟩),(⟨197,4700⟩,⟨1775186023,41943040000⟩),(⟨31,64⟩,⟨1210875904,2491206659⟩)⟩

def cells00 : List WindowBox :=
  [⟨(⟨10603,25600⟩,⟨42429,102400⟩),(⟨31,64⟩,⟨1,2⟩),(⟨197,4700⟩,⟨1775186023,41943040000⟩),(⟨31,64⟩,⟨1210875904,2491206659⟩)⟩]
theorem cells00_included : cells00.all (fun c=>boxCover c parent)=true := by decide

theorem strict_receipts : (((-107679062653/781250000000):ℚ)<0 ∧ 0<((49160245397410677049/25000000000000000000):ℚ)) := by norm_num
end
end SparseHalfSuite.ColoredCuts.Group13
#print axioms SparseHalfSuite.ColoredCuts.Group13.cells00_included
#print axioms SparseHalfSuite.ColoredCuts.Group13.strict_receipts
