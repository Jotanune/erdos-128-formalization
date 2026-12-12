import SweepChoice
open Finset
namespace SparseHalfSuite.Graphon.Third.Sweep
noncomputable section
set_option maxHeartbeats 1500000
variable {R : Type} [LinearOrder R] [Fintype R]

def circuit (A B C : R→ℝ):=tri A B+tri B C+tri C A
def charge (P : Chart R) (r : R) : ℝ:=
  (P 0 r*P 1 r+P 1 r*P 2 r+P 2 r*P 0 r)/4
def sumFee (P : Chart R):=∑ r,charge P r

omit [LinearOrder R] in
theorem toll (P : Chart R) : sumFee P=fee (P 0) (P 1) 1+fee (P 1) (P 2) 1+fee (P 2) (P 0) 1:=by
  simp only [sumFee,charge,fee_total,sum_div,sum_add_distrib,add_div]

theorem enough (P : Chart R)
    (full : amount (P 0)+amount (P 1)+amount (P 2)=1)
    (cost : circuit (P 0) (P 1) (P 2)+sumFee P≤1/5) :
    0≤expenses P 0+expenses P 1+expenses P 2:=by
  change 0≤score (P 0) (P 1) 1 + score (P 1) (P 2) 1 + score (P 2) (P 0) 1
  simp only [score,front,head_full]
  rw [toll,circuit] at cost
  have sq:=congrArg (fun z:ℝ=>z^2) full
  dsimp only at sq
  nlinarith only [full,cost,sq,tri_skew (P 0) (P 1),tri_skew (P 1) (P 2),
    tri_skew (P 2) (P 0)]

theorem charge_bound {a b c:ℝ} (small : a+b+c≤2/5) (nonneg : 0≤a+b+c) :
    (a*b+b*c+c*a)/4≤(a+b+c)/30:=by
  nlinarith only [mul_le_mul_of_nonneg_right small nonneg,sq_nonneg (a-b),sq_nonneg (b-c),
    sq_nonneg (c-a)]

end
end SparseHalfSuite.Graphon.Third.Sweep
#print axioms SparseHalfSuite.Graphon.Third.Sweep.toll
#print axioms SparseHalfSuite.Graphon.Third.Sweep.enough
#print axioms SparseHalfSuite.Graphon.Third.Sweep.charge_bound
