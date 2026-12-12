import PetersenStability.Trial

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem blanket (G : SimpleGraph V) (hf : ∀u,0≤X u) :
    energy G X≤ (load X)^2 / 2 := by
  have E:=interaction_cap G hf hf (show ∑u,X u=load X from rfl) (show ∑u,X u=load X from rfl)
  rw [interaction_self] at E
  linarith only [E]

namespace Plan

variable (p : Plan G w)


theorem picked_cross (q : Hand) :
    interaction G (p.picked q) (p.stripe (inside q)) =
      asking q*load (p.picked q)-p.badPrice q := by
  rw [p.stripe_contact, mul_comm,←av_const (show (∑v,p.picked q v)=load (p.picked q) from rfl) (asking q)]
  unfold badPrice picked
  rw [av_ind,av_ind,←av_sub]
  congr 1
  funext v
  by_cases h : v∈p.bargain q
  · have E : part (inside q) (p.contact v)<asking q:=h
    rw [ind_in h,pointPrice,max_eq_left (sub_nonneg.mpr E.le)]
    ring
  have E : asking q≤part (inside q) (p.contact v):=not_lt.mp h
  rw [ind_out h,pointPrice,max_eq_right (sub_nonpos.mpr E)]
  ring

theorem picked_cost (q : Hand) : energy G (p.picked q)≤p.leftOut^2/2 := by
  exact (blanket G (p.picked_nn q)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (load_nn (p.picked_nn q)) (p.picked_cap q) 2) (by norm_num))

def tollSum (q : Hand) := av p.delta (fun a=>(toll q a:ℝ))

theorem trial_cost (q : Hand) :
    energy G (p.trial q)-asking q*p.excess q≤1/50-p.tollSum q/10-p.badPrice q-
      p.missing (inside q)+(p.totalDiff^2+p.leftOut^2)/2 := by
  have E:=p.stripe_above (inside q)
  rw [(menu.2.2.1 q).2] at E
  push_cast at E
  unfold trial
  rw [energy_sum,p.picked_cross,p.over,tollSum]
  linarith only [p.picked_cost q,E,linear_toll q p.delta]

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Plan.picked_cross
#print axioms L128.PetersenStability.Plan.trial_cost

