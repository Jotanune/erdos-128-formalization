import PetersenStability.Hinge

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


namespace Plan

variable (p : Plan G w)


def vote (a : Name) : ℝ := if p.delta a < 0 then -1 else 1
def center := (∑a,p.vote a)/10
def skew (a : Name) := p.vote a-p.center

theorem vote_abs (a : Name) : |p.vote a|=1 := by unfold vote;split <;> norm_num

theorem center_box : |p.center|≤1 := by
  have E := abs_sum_le_sum_abs p.vote univ
  simp only [p.vote_abs,ten_total] at E
  rw [center,abs_div,abs_of_pos (show (0:ℝ)<10 by norm_num)]
  linarith only [E]

theorem skew_box (a : Name) : |p.skew a|≤2 := by
  unfold skew
  exact (abs_sub _ _).trans (by linarith only [p.center_box,p.vote_abs a])

theorem skew_zero : ∑a,p.skew a=0 := by
  unfold skew center
  rw [sum_sub_distrib,ten_total]
  ring

theorem skew_abs (a : Name) : |p.skew a|=1-p.vote a*p.center := by
  have h:=abs_le.mp p.center_box
  unfold skew vote
  split
  · rw [abs_of_nonpos (by linarith only [h.1])]
    ring
  rw [abs_of_nonneg (by linarith only [h.2])]
  ring

theorem skew_sum : ∑a,|p.skew a|≤10 := by
  simp only [p.skew_abs,sum_sub_distrib,ten_total,←sum_mul]
  unfold center
  nlinarith only [sq_nonneg (∑a,p.vote a)]

theorem vote_gain (a : Name) : p.delta a*p.vote a=|p.delta a| := by
  unfold vote
  split_ifs with h
  · rw [abs_of_neg h];ring
  rw [abs_of_nonneg (le_of_not_gt h)];ring

theorem skew_gain : p.totalDiff-p.leftOut≤av p.delta p.skew := by
  unfold av skew
  simp only [mul_sub,p.vote_gain,sum_sub_distrib,←sum_mul,p.deviations]
  unfold totalDiff
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp p.center_box).1 p.left_nn]

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Plan.skew_box
#print axioms L128.PetersenStability.Plan.skew_zero
#print axioms L128.PetersenStability.Plan.skew_sum
#print axioms L128.PetersenStability.Plan.skew_gain

