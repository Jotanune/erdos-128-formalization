import SweepChoose
import SweepBills
open Finset
namespace SparseHalfSuite.Graphon.Third.Sweep
noncomputable section
set_option maxHeartbeats 1500000
variable {R : Type} [LinearOrder R] [Fintype R]

variable {A B C u v:R→ℝ}

theorem before (a : ∀ i,0≤A i) (p : Prefix u) {i : R} (h : 0<u i) :
    initial A i ≤ amount (head A u):=by
  rw [initial,sum_filter]
  apply sum_le_sum
  intro j _
  by_cases lt : j< i
  · rw [if_pos lt,head,(p.order _ _ lt).resolve_right (ne_of_gt h),mul_one]
  rw [if_neg lt]
  exact head_pos p a _

theorem after (a : ∀ i,0≤A i) (p : Prefix u) {i : R} (h : u i≠1) :
    amount (head A u)≤ inclusive A i:=by
  rw [inclusive,sum_filter]
  apply sum_le_sum
  intro j _
  by_cases le : j≤ i
  · rw [if_pos le]
    exact mul_le_of_le_one_right (a j) (p.bound j).2
  rw [if_neg le,head,(p.order _ _ (lt_of_not_ge le)).resolve_left h,mul_zero]

def Narrow (A B:R→ℝ):=∀ i,0<A i→0<B i→amount A-initial A i+inclusive B i<1/2

theorem do_not_meet (a : ∀ i,0≤A i) (b : ∀ i,0≤B i) (p : Prefix u) (q : Prefix v)
    (thin : Narrow A B) (half : amount (tail A u)+amount (head B v)=1/2) :
    2*loss A B v ≤ fee A B v - fee A B u:=by
  apply fee_cross a b q
  intro i ai bi h
  by_contra miss
  rw [mass_tail] at half
  linarith only [half,before a p h,after b q miss,thin i ai bi]

theorem score_lower (a : ∀ i,0≤A i) (b : ∀ i,0≤B i) (p : Prefix u) :
    -3/10*amount A - fee A B 1 ≤ score A B u + loss A B u:=by
  have ha:=head_pos p a
  have t:=tri_nonneg (head_pos p b) ha
  have l:=tri_nonneg (tail_pos p b) ha
  unfold score front loss
  have nonneg:=amount_pos ha
  have lower:=amount_le p a
  nlinarith only [t,l,lower,mul_le_mul_of_nonneg_right lower nonneg,
    sq_nonneg (amount (head A u)),fee_le a b u]

end
end SparseHalfSuite.Graphon.Third.Sweep
#print axioms SparseHalfSuite.Graphon.Third.Sweep.before
#print axioms SparseHalfSuite.Graphon.Third.Sweep.after
#print axioms SparseHalfSuite.Graphon.Third.Sweep.do_not_meet
#print axioms SparseHalfSuite.Graphon.Third.Sweep.score_lower
