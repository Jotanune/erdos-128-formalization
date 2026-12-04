import Main_ControlIntervalsPhysical
import Main_ControlIntervalsRows04x000
namespace SparseHalfSuite.ControlIntervals.Case04
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem header : totalTest book=true := by decide +kernel
theorem rows : Rows book := by
  intro i
  have cap := i.isLt
  exact in_span rows000 i (by omega) (by omega)
theorem physical_interval : let w:=amounts book.u book.N; let f:=amounts book.f book.D
    f∈halves w ∧ energy (matrix book) f=(book.high:ℝ) ∧ (book.low:ℝ)≤beta (matrix book) w ∧ beta (matrix book) w≤(book.high:ℝ) := interval rows header
#print axioms SparseHalfSuite.ControlIntervals.Case04.header
#print axioms SparseHalfSuite.ControlIntervals.Case04.rows
#print axioms SparseHalfSuite.ControlIntervals.Case04.physical_interval
end SparseHalfSuite.ControlIntervals.Case04
