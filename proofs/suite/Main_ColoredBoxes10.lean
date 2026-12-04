import Main_ColoredBatch
namespace SparseHalfSuite.ColoredCuts.Group10
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def parent : WindowBox := ⟨(⟨2107,5120⟩,⟨1319,3200⟩),(⟨7,16⟩,⟨29,64⟩),(⟨29323048291,708444160000⟩,⟨2,47⟩),(⟨61,128⟩,⟨31,64⟩)⟩

def cells00 : List WindowBox :=
  [⟨(⟨2107,5120⟩,⟨42157,102400⟩),(⟨7,16⟩,⟨29,64⟩),(⟨30030821830219,725446819840000⟩,⟨2,47⟩),(⟨61,128⟩,⟨31,64⟩)⟩,
   ⟨(⟨42157,102400⟩,⟨21087,51200⟩),(⟨7,16⟩,⟨29,64⟩),(⟨7507369794259,181361704960000⟩,⟨2,47⟩),(⟨61,128⟩,⟨31,64⟩)⟩,
   ⟨(⟨21087,51200⟩,⟨42191,102400⟩),(⟨7,16⟩,⟨29,64⟩),(⟨30028139050291,725446819840000⟩,⟨2,47⟩),(⟨61,128⟩,⟨31,64⟩)⟩,
   ⟨(⟨42191,102400⟩,⟨1319,3200⟩),(⟨7,16⟩,⟨29,64⟩),(⟨29323048291,708444160000⟩,⟨2,47⟩),(⟨61,128⟩,⟨31,64⟩)⟩]
theorem cells00_included : cells00.all (fun c=>boxCover c parent)=true := by decide

theorem strict_receipts : (((-12461380868461/50000000000000):ℚ)<0 ∧ 0<((7672966474603976001/4000000000000000000):ℚ)) := by norm_num
end
end SparseHalfSuite.ColoredCuts.Group10
#print axioms SparseHalfSuite.ColoredCuts.Group10.cells00_included
#print axioms SparseHalfSuite.ColoredCuts.Group10.strict_receipts
