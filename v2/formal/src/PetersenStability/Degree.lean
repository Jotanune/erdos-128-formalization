import PetersenStability.Withdrawal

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

theorem ex_cap (v : V) : 0≤excessD G Y x v ∧ excessD G Y x v≤weightedDegree G Y v :=
  ⟨le_max_right _ _,max_le (sub_le_self _ p.hp.le) (p.l_nonneg v)⟩

theorem excess_local (i : V) :
    av (side G Y i) (excessD G Y x) ≤ 117*ε+101/100*loss G Y i+301/10000*tiny G Y i := by
  have H := neigh_split p.tf p.d.right p.d.second i
  unfold tiny
  split_ifs with ha
  · have K := av_mono H.left (fun v=>(p.ex_cap v).2)
    rw [p.trace_vol i] at K
    have hc := p.cap
    unfold upperI at hc
    linarith only [K,hc,p.bounds.qn,p.et,p.ep,p.loss_nn i]
  · have D := quantile (fun u=>withdrawal x (lowerT ε) (energy G Y)-weightedDegree G Y u)
      (not_lt.mp ha) H.massA H.left p.hp p.bounds.narrow.2.2.2.2.2 (p.remove i)
    have h (u : V) :
        excessD G Y x u ≤ max (-(withdrawal x (lowerT ε) (energy G Y)-
          weightedDegree G Y u)) 0+171*ε := by
      unfold excessD
      refine max_le ?_ ?_
      · linarith only [p.bounds.wd_cap,
          le_max_left (-(withdrawal x (lowerT ε) (energy G Y)-weightedDegree G Y u)) (0:ℝ)]
      linarith only [p.ep,
        le_max_right (-(withdrawal x (lowerT ε) (energy G Y)-weightedDegree G Y u)) (0:ℝ)]
    have K := av_mono H.left h
    rw [av_add,av_const H.massA] at K
    linarith only [D,p.withdrawal_fee i (not_lt.mp ha),K,p.ep,
      mul_le_mul_of_nonneg_left (p.bound_a i) p.ep]

theorem excess_rows :
    av X (fun i=>av (side G Y i) (excessD G Y x))≤x*(360*ε) := by
  have Q := av_mono p.d.left p.excess_local
  rw [av_add,av_add,av_const p.d.first,av_mul,av_mul] at Q
  linarith only [Q,p.loss_avg,p.tiny_mass,mul_nonneg p.xp.le p.ep]

theorem excess_bound : av Y (excessD G Y x)≤4300*ε := by
  have h := p.excess_rows
  rw [fubini G X Y _ p.xp] at h
  have hh (i : V) : excessD G Y x i ≤ 4*(column G X x i*excessD G Y x i)+
      8*(column G X x i-1/2)^2 := by
    rcases le_total (column G X x i) (1/4) with hi|hi
    · have hq : 1/4≤1/2-column G X x i := by linarith only [hi]
      linarith only [pow_le_pow_left₀ (by norm_num) hq 2,p.bound_a i,(p.ex_cap i).2,
        mul_nonneg (p.col_cap i).1 (p.ex_cap i).1]
    linarith only [mul_le_mul_of_nonneg_right hi (p.ex_cap i).1,sq_nonneg (column G X x i-1/2)]
  have Q := av_mono p.d.right hh
  rw [av_add,av_mul,av_mul] at Q
  linarith only [(mul_le_mul_left p.xp).mp h,Q,p.variance,p.ep]

theorem degree_bound : av Y (fun i=>|weightedDegree G Y i-1/10|) ≤ 10000*ε := by
  have h (i : V) : |weightedDegree G Y i-1/10|≤
      2*excessD G Y x i-weightedDegree G Y i+(1/10+300*ε) := by
    rw [abs_le]
    constructor
    · linarith only [(p.ex_cap i).1,p.ep]
    linarith only [p.bounds.left,p.ep,show weightedDegree G Y i-(1/2-x) ≤excessD G Y x i from
      le_max_left _ _]
  have H := av_mono p.d.right h
  rw [av_add,av_sub,av_const p.d.second,av_mul] at H
  have E : av Y (weightedDegree G Y)=2*energy G Y := weighted_degree_average G Y
  linarith only [H,E,p.excess_bound,(abs_le.mp p.bounds.large_cost).1,
    p.bounds.left,p.xy,mul_le_mul_of_nonneg_right p.bounds.narrow.2.2.2.1 p.ep,p.ep]

end Near

end
end L128.PetersenStability
#print axioms L128.PetersenStability.Near.excess_local
#print axioms L128.PetersenStability.Near.excess_rows
#print axioms L128.PetersenStability.Near.degree_bound

