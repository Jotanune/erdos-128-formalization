import Main_ForestArithmeticIntervals
namespace SparseHalfSuite.ForestArithmetic.NativeIntervals
/-- Minimum of rational endpoints, using their decidable total order. -/
def lesser (a b : ℚ) : ℚ := if a ≤ b then a else b
def greater (a b : ℚ) : ℚ := if a ≤ b then b else a

def mul (a b : QInterval) : QInterval :=
  let p:=a.lo*b.lo
  let q:=a.lo*b.hi
  let r:=a.hi*b.lo
  let s:=a.hi*b.hi
  ⟨lesser (lesser p q) (lesser r s), greater (greater p q) (greater r s)⟩

@[csimp] theorem mul_eq : QInterval.mul = mul := by
  funext a b
  simp only [QInterval.mul, mul, lesser, greater, min_def, max_def]

end SparseHalfSuite.ForestArithmetic.NativeIntervals
#print axioms SparseHalfSuite.ForestArithmetic.NativeIntervals.mul_eq
