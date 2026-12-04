import Main_ForestCorrelated056030Left00
import Main_ForestCorrelated056030Left01
import Main_ForestCorrelated056030Left02
import Main_ForestCorrelated056030Left03
import Main_ForestCorrelated056030Left04
import Main_ForestCorrelated056030Left05
import Main_ForestCorrelated056030Left06
import Main_ForestCorrelated056030Left07
import Main_ForestCorrelated056030Left08
import Main_ForestCorrelated056030Left09
import Main_ForestCorrelated056030Left10
import Main_ForestCorrelated056030Right00
import Main_ForestCorrelated056030Right01
import Main_ForestCorrelated056030Right02
import Main_ForestCorrelated056030Right03
import Main_ForestCorrelated056030Right04
import Main_ForestCorrelated056030Right05
import Main_ForestCorrelated056030Right06
import Main_ForestCorrelated056030Right07
import Main_ForestCorrelated056030Right08
import Main_ForestCorrelated056030Right09
open SparseHalfSuite.Cuts SparseHalfSuite.Cuts.DirectPanels SparseHalfSuite.Cuts.DirectPanels.DegreeTape
namespace SparseHalfSuite.Correlated056030
theorem left_grid : rawGrid (.centered [0,1,2]) region left .residual bills.base.J bills.base.bias true leftSlabs=true:=by
  simp only [rawGrid,leftSlabs,walkSlabs,left00_ok,left01_ok,left02_ok,left03_ok,left04_ok,left05_ok,left06_ok,left07_ok,left08_ok,left09_ok,left10_ok,Bool.and_true]
  decide +kernel
theorem right_grid : rawGrid (.centered [0,1,2]) region right .absolute bills.base.J bills.base.bias true rightSlabs=true:=by
  simp only [rawGrid,rightSlabs,walkSlabs,right00_ok,right01_ok,right02_ok,right03_ok,right04_ok,right05_ok,right06_ok,right07_ok,right08_ok,right09_ok,Bool.and_true]
  decide +kernel
theorem verified : rawTerminal (.centered [0,1,2]) region bills left right true leftSlabs rightSlabs 12=true:=by
  simp only [rawTerminal,left_grid,right_grid,charges.1,charges.2,Bool.and_true,Bool.true_and]
  decide +kernel
theorem terminal {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop):JointBox (T:ℝ) region.box:=
  raw_terminal_sound (.centered [0,1,2]) region bills left right true leftSlabs rightSlabs 12 verified lo hi
end SparseHalfSuite.Correlated056030
#print axioms SparseHalfSuite.Correlated056030.left_grid
#print axioms SparseHalfSuite.Correlated056030.right_grid
#print axioms SparseHalfSuite.Correlated056030.verified
#print axioms SparseHalfSuite.Correlated056030.terminal
