import PetersenStability.Repair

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


theorem stripe_contains (g : Colour) (a : Name) (h : g a=true) (v : V) :
    p.team a v≤p.stripe g v := by
  have E := single_le_sum (s:=univ) (f:=fun a=>unit (g a)*p.team a v)
    (fun a _=>mul_nonneg (unit_box _).1 (p.team_nn a v)) (mem_univ a)
  dsimp only at E
  rwa [h,show unit true=1 from rfl,one_mul] at E

theorem stripe_complement (g : Colour) (v : V) :
    p.stripe g v+p.stripe (fun a=> !g a) v=cover p.team v := by
  unfold stripe cover
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  cases h:g a <;> simp [h,unit]

theorem trial_contains (q : Hand) (a : Name) (h : inside q a=true) (v : V) :
    p.team a v≤p.trial q v := by
  unfold trial
  linarith only [p.picked_nn q v,p.stripe_contains (inside q) a h v]

theorem trial_absent (q : Hand) (a : Name) (h : inside q a=false) (v : V) :
    p.trial q v+p.team a v≤w v := by
  have E:=p.stripe_contains (fun b=> !inside q b) a (by simp [h]) v
  unfold trial
  linarith only [E,p.picked_le q v,p.partition v,p.stripe_complement (inside q) v]

theorem repaired_half (q : Hand) (a : Name) (h : inside q a=decide (0≤p.excess q)) :
    PhysicalHalf w (p.repaired q a) := by
  refine ⟨?_,p.repaired_total q a⟩
  intro v
  unfold repaired
  have H := p.team_nn a v
  have D:=abs_le.mp (p.topup_size q a)
  by_cases hh : 0 ≤ p.excess q
  · rw [decide_eq_true hh] at h
    have L : p.topup q a≤0:=div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) (p.mass_ok a).le
    constructor
    · linarith only [mul_le_mul_of_nonneg_right D.1 H,p.trial_contains q a h v]
    linarith only [mul_nonpos_of_nonpos_of_nonneg L H,p.trial_le q v]
  rw [decide_eq_false hh] at h
  have L : 0≤p.topup q a:=div_nonneg (neg_nonneg.mpr (not_le.mp hh).le) (p.mass_ok a).le
  constructor
  · exact add_nonneg (p.trial_nn q v) (mul_nonneg L H)
  linarith only [mul_le_mul_of_nonneg_right D.2 H,p.trial_absent q a h v]

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Plan.trial_absent
#print axioms L128.PetersenStability.Plan.repaired_half

