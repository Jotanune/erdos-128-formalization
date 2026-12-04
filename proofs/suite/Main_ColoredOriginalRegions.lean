import Main_ColoredBranchLaw
import Main_ColoredFamilyData
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts
def originalRegions:Fin 17→OuterRecord:=![⟨(3/8),(317/800),(5/8),(11/16),(1/25),(2/47),0,1⟩,⟨(3/8),(317/800),(5/8),(11/16),(1/25),(2/47),0,1⟩,⟨(3/8),(317/800),(11/16),(3/4),(1/25),(2/47),0,1⟩,⟨(3/8),(317/800),(11/16),(3/4),(1/25),(2/47),0,1⟩,⟨(5157/12800),(651/1600),(15/32),(1/2),(1575043/37600000),(3175043/75200000),(17808873027/37010056000),(237377118648018279/486767655609248000)⟩,⟨(1251/3200),(317/800),(9/16),(19/32),(1575043/37600000),(3175043/75200000),(1969921403/4074501440),(15905293159/32596011520)⟩,⟨(2107/5120),(1319/3200),(7/16),(29/64),(29323048291/708444160000),(2/47),(61/128),(31/64)⟩,⟨(41851/102400),(1319/3200),(29/64),(15/32),(30028139050291/725446819840000),(2/47),(61/128),(31/64)⟩,⟨(10637/25600),(167/400),(7/16),(15/32),(197/4700),(2/47),(61/128),(31/64)⟩,⟨(10603/25600),(42429/102400),(31/64),(1/2),(197/4700),(1775186023/41943040000),(31/64),(1210875904/2491206659)⟩,⟨(1353/3200),(137/320),(15/32),(1/2),(197/4700),(2/47),(61/128),(18919936/39150859)⟩,⟨(167/400),(1353/3200),(7/16),(15/32),(197/4700),(2/47),(61/128),(31/64)⟩,⟨(1353/3200),(43823/102400),(7/16),(15/32),(197/4700),(2/47),(61/128),(18919936/39150859)⟩,⟨(10127/25600),(317/800),(69/128),(35/64),(178801926667723/4227245743600000),(2/47),(55393262573256/117253228813105),(8004825525896/16750461259015)⟩,⟨(2519/6400),(317/800),(35/64),(9/16),(307701275171/7321369775000),(2/47),(1534430922064/3249223906145),(312812450816/649844781229)⟩,⟨(317/800),(651/1600),(11/16),(23/32),(29951438011/708444160000),(2/47),(247/512),(31/64)⟩,⟨(137/320),(4339/10000),(1/2),(9/16),(775043/18800000),(2/47),(15/32),(23788128/49097375)⟩]
def assignedBranch:Fin 17→ShoreBranch:=![.large,.small,.large,.small,.either,.either,.either,.either,.either,.either,.either,.either,.either,.either,.either,.either,.either]
def assignedMarks:Fin 17→List Formula:=![formulas00_1,formulas01_1,formulas02_1,formulas03_1,formulas04_1,formulas05_1,formulas06_1,formulas07_1,formulas08_1,formulas09_1,formulas10_1,formulas11_1,formulas12_1,formulas13_1,formulas14_1,formulas15_1,formulas16_1]
theorem original_domains : ∀ i:Fin 17,clippedRegion (originalRegions i)=(archiveCutPrice i).region ∧ (assignedMarks i).all ((assignedBranch i).supports)=true:=by decide +kernel
theorem original_mark_allowed (i:Fin 17) (a t:ℝ) (fit:(assignedBranch i).holds a t) (k:MarkPrice) (used:Formula.marked k∈assignedMarks i):k.allowed a t:=
  branch_allowed _ _ _ fit k (List.all_eq_true.mp (original_domains i).2 _ used)
theorem original_box_contains (i:Fin 17) {x z b L:ℝ} (fit:Forest.InBox (coord4 x z b L) (originalRegions i).box) (xh:x≤4339/10000) (lo:411/10000≤b):Forest.InBox (coord4 x z b L) (archiveCutPrice i).region.box:=by
  rw [←(original_domains i).1];exact clipped_membership _ fit xh lo
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.original_domains
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.original_mark_allowed
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.original_box_contains
