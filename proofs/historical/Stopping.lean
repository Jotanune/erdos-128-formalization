import Bridge
import Std.Internal.Rat
open Std.Internal
namespace SparseHalf
/-- Total mass s=1/5 remains active while the outstanding quota is only 1/50.
Both states freeze three sites on C5, with one or two internal edges. -/
theorem exterior_counter :
    (1/2:Rat)-3*(4/25)=1/50 ∧ (1/50:Rat) ≠ (1/5)/2 ∧
    (4/25:Rat)*(4/25)>3/125 ∧ 2*(4/25:Rat)*(4/25)>3/125 := by decide

/-- On K2 with weights 5/6 and 1/6, (1,-5) spans the weighted mean-zero line.
The unrestricted Q has zero on (1,-1). -/
theorem centering_cost :
    (5/6:Rat)*1+(1/6)*(-5)=0 ∧
    ((5/6:Rat)*(1/6)*(1-5)*(1-5))/((5/6)*1+(1/6)*25)=4/9 ∧
    (4/9:Rat)>15/94 ∧ (4/9:Rat)>7/50 := by decide

/-- A nonhomothetic, small-defect mode on the uniform Clebsch graph.
Half of |z|² equals 225/257, the other half exceeds one. -/
theorem clebsch_regime :
    (225/257:Rat)<1 ∧ (289/257:Rat)>1 ∧ ((225/257:Rat)+289/257)/2=1 ∧
    (5/16:Rat)*(1-225/257)/2=5/257 ∧ (5/257:Rat)≤1/50 ∧
    (2486/10000:Rat)≤5/16 ∧ (5/16:Rat)≤3197/10000 := by decide

/-- Both terminal choices on K2 have a zero-energy complementary orientation. -/
theorem corrected_k2 :
    (0:Rat)*(1/2)=0 ∧ ((1/6:Rat)-1/6)*((5/6)-(1/2-1/6))=0 ∧
    (1/2:Rat)*(1/6)*(1-2*(1/6))=1/18 := by decide
end SparseHalf
