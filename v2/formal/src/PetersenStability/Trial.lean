import PetersenStability.StarBound

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem part_half (g : Colour) (u : Name → ℝ) :
    |2*part g u - ∑a,u a| ≤ ∑a,|u a| := by
  have E (a : Name) : |2*(unit (g a)*u a)-u a|=|u a| := by
    cases t:g a
    · simp [unit]
    rw [show unit true=1 by rfl,show 2*((1:ℝ)*u a)-u a=u a by ring]
  unfold part
  rw [mul_sum,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun a _=>E a)

theorem linear_toll (q : Hand) (u : Name → ℝ) :
    linear (inside q) u/10-asking q * part (inside q) u =
      -av u (fun a=>(toll q a:ℝ))/10 := by
  have E (a : Name) : u a*(unit (inside q a)*(inc (inside q) a:ℝ))-
      (level q:ℝ)*(unit (inside q a)*u a) = -(u a*(toll q a:ℝ)) := by
    unfold toll
    cases h:inside q a
    · rw [Nat.sub_eq_zero_of_le (menu.2.2.2.2.1 q a h)]
      simp [unit]
    rw [Nat.cast_sub (menu.2.2.2.1 q a h),show unit true=1 from rfl]
    ring
  have H:=sum_congr (show univ=(univ:Finset Name) from rfl) (fun a _=>E a)
  rw [sum_sub_distrib,←mul_sum,sum_neg_distrib] at H
  unfold linear av asking part
  linarith only [H]

namespace Plan

variable (p : Plan G w)


def bargain (q : Hand) := {v | part (inside q) (p.contact v)<asking q}
def picked (q : Hand) := restricted p.residual (p.bargain q)
def trial (q : Hand) := fun v=>p.picked q v+p.stripe (inside q) v
def excess (q : Hand) := load (p.trial q)-1/2

theorem picked_nn (q : Hand) : ∀v,0≤p.picked q v := set_nn p.bad_nn _
theorem picked_le (q : Hand) : ∀v,p.picked q v≤p.residual v := set_le p.bad_nn _
theorem picked_cap (q : Hand) : load (p.picked q)≤p.leftOut := load_le (p.picked_le q)

theorem trial_nn (q : Hand) (v : V) : 0≤p.trial q v :=
  add_nonneg (p.picked_nn q v) (p.stripe_nn _ v)

theorem trial_le (q : Hand) (v : V) : p.trial q v≤w v := by
  unfold trial
  linarith only [p.picked_le q v,p.stripe_sub (inside q) v,p.partition v]

theorem over (q : Hand) : p.excess q=load (p.picked q)+part (inside q) p.delta := by
  unfold excess trial
  rw [load_add,p.stripe_weight,(menu.2.2.1 q).1]
  push_cast
  ring

theorem overbox (q : Hand) : |p.excess q|≤p.totalErr/2 := by
  have E:=part_half (inside q) p.delta
  rw [p.deviations] at E
  rw [p.over,abs_le]
  unfold totalErr totalDiff
  constructor <;> linarith only [(abs_le.mp E).1,(abs_le.mp E).2,p.picked_cap q,load_nn (p.picked_nn q)]

theorem error_nn : 0≤p.totalErr := add_nonneg p.err_nn p.left_nn

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.part_half
#print axioms L128.PetersenStability.linear_toll
#print axioms L128.PetersenStability.Plan.overbox

