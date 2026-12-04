import R2_OddHalf
namespace R2Odd
/-- Quarter circle through rational points with common parameter denominator k.
Reflect the horizontal coordinate in reverse order for the second arc. -/
def xx (k j : Int) := k*k-j*j
def yy (k j : Int) := 2*k*j
def den (k j : Int) := k*k+j*j

theorem unit (k j : Int) : xx k j*xx k j + yy k j*yy k j=den k j*den k j := by
  unfold xx yy den; grind
theorem nextGap (k j : Int) :
    den k j*den k (j+1) - (xx k j*xx k (j+1)+yy k j*yy k (j+1))=2*k*k := by
  unfold xx yy den; grind
theorem lowerDen (k j : Int) : k*k*(k*k) ≤ den k j*den k (j+1) := by
  have sq (x : Int) : 0≤x*x := by
    rcases Int.le_total 0 x with h|h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have a := sq k
  have b := sq j
  have c := sq (j+1)
  unfold den
  exact Int.le_trans
    (Int.mul_le_mul_of_nonneg_right (show k*k≤k*k+j*j from by omega) a)
    (Int.mul_le_mul_of_nonneg_left (show k*k≤k*k+(j+1)*(j+1) from by omega) (by omega))

theorem endpoints (k : Int) : xx k 0=den k 0 ∧ yy k 0=0 ∧ xx k k=0 ∧ yy k k=den k k := by
  unfold xx yy den; grind
#print axioms nextGap
#print axioms lowerDen
end R2Odd
