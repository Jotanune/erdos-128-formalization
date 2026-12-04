import Main_ControlIntervalsPhysical
import Main_ControlIntervalsRows06x000
import Main_ControlIntervalsRows06x001
import Main_ControlIntervalsRows06x129
import Main_ControlIntervalsRows06x257
namespace SparseHalfSuite.ControlIntervals.Case06
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem header : totalTest book=true := by native_decide
theorem rows : Rows book := by
  intro i
  have cap := i.isLt
  by_cases h0 : i.val < 1
  · exact in_span rows000 i (by omega) (by omega)
  by_cases h1 : i.val < 129
  · exact in_span rows001 i (by omega) (by omega)
  by_cases h2 : i.val < 257
  · exact in_span rows129 i (by omega) (by omega)
  exact in_span rows257 i (by omega) (by omega)
theorem physical_interval : let w:=amounts book.u book.N; let f:=amounts book.f book.D
    f∈halves w ∧ energy (matrix book) f=(book.high:ℝ) ∧ (book.low:ℝ)≤beta (matrix book) w ∧ beta (matrix book) w≤(book.high:ℝ) := interval rows header
#print axioms SparseHalfSuite.ControlIntervals.Case06.header
#print axioms SparseHalfSuite.ControlIntervals.Case06.rows
#print axioms SparseHalfSuite.ControlIntervals.Case06.physical_interval
end SparseHalfSuite.ControlIntervals.Case06
