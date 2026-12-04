import Main_ControlIntervalsCase00
import Main_ControlIntervalsCase01
import Main_ControlIntervalsCase02
import Main_ControlIntervalsCase03
import Main_ControlIntervalsCase04
import Main_ControlIntervalsCase05
import Main_ControlIntervalsCase06
import Main_ControlIntervalsCase07
namespace SparseHalfSuite.ControlIntervals
noncomputable section
def PhysicalInterval {n} (d : Book n) (low high : ℚ) : Prop :=
  let w:=amounts d.u d.N
  let f:=amounts d.f d.D
  f∈halves w ∧ energy (matrix d) f=(high:ℝ) ∧ (low:ℝ)≤beta (matrix d) w ∧ beta (matrix d) w≤(high:ℝ)
theorem eight_physical_intervals :
    PhysicalInterval Case00.book (344172424777261201100983/34235767402680000000000000) (384656937884/23109142996809) ∧
    PhysicalInterval Case01.book (19034223459457601561803/1847080440200000000000000) (1287667201/73883217608) ∧
    PhysicalInterval Case02.book (136986479654471231/14288400000000000000) (44945/3684366) ∧
    PhysicalInterval Case03.book (529874388069/80000000000000) (975813/100000000) ∧
    PhysicalInterval Case04.book (3999776720949/400000000000000) (27/2500) ∧
    PhysicalInterval Case05.book (1924869000965851/118580000000000000) (15/847) ∧
    PhysicalInterval Case06.book (3609856048969/400000000000000) (8/625) ∧
    PhysicalInterval Case07.book (3579432981549/400000000000000) (79/6250) :=
  ⟨Case00.physical_interval,Case01.physical_interval,Case02.physical_interval,Case03.physical_interval,Case04.physical_interval,Case05.physical_interval,Case06.physical_interval,Case07.physical_interval⟩
end
#print axioms SparseHalfSuite.ControlIntervals.eight_physical_intervals
end SparseHalfSuite.ControlIntervals
