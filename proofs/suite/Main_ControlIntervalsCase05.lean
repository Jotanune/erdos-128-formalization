import Main_ControlIntervalsPhysical
import Main_ControlIntervalsRows05x000
import Main_ControlIntervalsRows05x026
import Main_ControlIntervalsRows05x052
namespace SparseHalfSuite.ControlIntervals.Case05
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem header : totalTest book=true := by decide +kernel
theorem rows : Rows book := by
  intro i
  have cap := i.isLt
  by_cases h0 : i.val < 26
  · exact in_span rows000 i (by omega) (by omega)
  by_cases h1 : i.val < 52
  · exact in_span rows026 i (by omega) (by omega)
  exact in_span rows052 i (by omega) (by omega)
theorem physical_interval : let w:=amounts book.u book.N; let f:=amounts book.f book.D
    f∈halves w ∧ energy (matrix book) f=(book.high:ℝ) ∧ (book.low:ℝ)≤beta (matrix book) w ∧ beta (matrix book) w≤(book.high:ℝ) := interval rows header
#print axioms SparseHalfSuite.ControlIntervals.Case05.header
#print axioms SparseHalfSuite.ControlIntervals.Case05.rows
#print axioms SparseHalfSuite.ControlIntervals.Case05.physical_interval
end SparseHalfSuite.ControlIntervals.Case05
