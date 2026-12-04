import Main_ColoredBatch
namespace SparseHalfSuite.ColoredCuts.Group06
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def parent : WindowBox := ⟨(⟨137,320⟩,⟨4339,10000⟩),(⟨1,2⟩,⟨9,16⟩),(⟨775043,18800000⟩,⟨2,47⟩),(⟨15,32⟩,⟨23788128,49097375⟩)⟩

def cells00 : List WindowBox :=
  [⟨(⟨137,320⟩,⟨4339,10000⟩),(⟨1,2⟩,⟨9,16⟩),(⟨775043,18800000⟩,⟨2,47⟩),(⟨15,32⟩,⟨23788128,49097375⟩)⟩]
theorem cells00_included : cells00.all (fun c=>boxCover c parent)=true := by decide

theorem strict_receipts : (((-1315557508123/10000000000000):ℚ)<0 ∧ 0<((250178349856782547369/100000000000000000000):ℚ)) := by norm_num
end
end SparseHalfSuite.ColoredCuts.Group06
#print axioms SparseHalfSuite.ColoredCuts.Group06.cells00_included
#print axioms SparseHalfSuite.ColoredCuts.Group06.strict_receipts
