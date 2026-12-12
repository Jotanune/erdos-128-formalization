import PetersenStability.Motion

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

namespace Near

variable (p : Near G w X Y ε x y)
include p

theorem drift_error (i u : V) :
    |∑ v,(turn G X i u v+PetersenCurve.column G Y i v)| ≤ |drift G X u|+|drift G Y i| := by
  rw [sum_add_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  unfold turn
  rw [←mul_sum]
  change |-bit G i u*drift G X u| ≤ _
  rw [abs_mul,abs_neg]
  rcases sign G i u with h|h <;> rw [h] <;> simp

theorem cross_price (i u : V) :
    4*lowerT ε ≤ 2*energy G X+interaction G X Y+2*loss G Y i+
      interaction G (turn G X i u) (PetersenCurve.column G Y i)+
      (|drift G X u|+|drift G Y i|)/2 := by
  let F v:=turn G X i u v+PetersenCurve.column G Y i v
  have H : ∀ v,-w v≤F v ∧ F v≤w v := by
    intro v
    unfold F PetersenCurve.column
    rcases sign G v i with a|a <;> rw [a] <;>
      constructor <;> linarith only [p.d.right v,p.d.join v,(p.turn_cap i u v).1,(p.turn_cap i u v).2]
  have h := signed_restore p.hw p.H H
  have wE := energy_affine G X Y 1
  simp only [one_mul,one_pow,p.d.join] at wE
  have FE := energy_affine G (turn G X i u) (PetersenCurve.column G Y i) 1
  simp only [one_mul,one_pow] at FE
  unfold F at h
  linarith only [h,FE,wE,p.balance_y i,signed_cap G (p.turn_cap i u),p.drift_error i u]

theorem prod_bound (i u : V) : prodRow G X Y i u ≤
    (4*energy G X+2*interaction G X Y-8*lowerT ε+|drift G X u|)+
      4*loss G Y i+4*|weightedDegree G Y i-y/2| := by
  have E : |bit G i u*drift G X u*drift G Y i| ≤ |drift G Y i| := by
    rw [abs_mul,abs_mul]
    have w : |bit G i u|=1 := by rcases sign G i u with a|a <;> simp [a]
    rw [w,one_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (p.drift_cap u)
  have he := (abs_le.mp E).1
  linarith only [he,rotated_price G X Y i u,p.cross_price i u,p.drift_y i]

theorem prod_avg (u : V) :
    av Y (fun z=>dot G X u z^2) ≤ x*(2*interaction G X Y-8*lowerT ε+5000*ε)+x*|drift G X u| := by
  have W := av_mono p.d.left (fun i=>p.prod_bound i u)
  rw [av_add,av_add,av_const p.d.first,av_mul,av_mul] at W
  have eq : av Y (fun z=>dot G X u z^2)=av X (fun i=>prodRow G X Y i u) := sum_dot G X Y u
  linarith only [eq,W,p.loss_avg,p.trace_error,mul_le_mul_of_nonneg_left p.bounds.small_cost p.xp.le,
    mul_nonneg p.xp.le p.ep]

end Near

end
end L128.PetersenStability
#print axioms L128.PetersenStability.Near.cross_price
#print axioms L128.PetersenStability.Near.prod_bound
#print axioms L128.PetersenStability.Near.prod_avg

