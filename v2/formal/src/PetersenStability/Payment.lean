import PetersenStability.Physical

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


def tab := p.totalErr/2*(p.totalErr+22*p.holes)
def errors := (p.totalDiff^2+p.leftOut^2)/2+p.tab

theorem topup_abs (a : Name) (q : Hand) :
    |p.topup q a| * load (p.team a)= |p.excess q| := by
  have E:=congrArg (fun t:ℝ=>|t|) (p.topup_weight q a)
  simpa only [abs_mul,abs_neg,abs_of_pos (p.mass_ok a)] using E

theorem overcharge (a : Name) (q : Hand) (hit : inc (inside q) a=level q) :
    energy G (p.repaired q a) ≤ energy G (p.trial q)-asking q*p.excess q+p.tab := by
  let c:=p.topup q a
  let I:=interaction G (p.trial q) (p.team a)
  let L:=load (p.team a)
  have E : c*(I-asking q*L)≤p.tab := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (p.true_price a q hit) (abs_nonneg c)).trans ?_
    have e : |c| * ((p.totalErr+22*p.holes)*load (p.team a)) =
        |p.excess q| * (p.totalErr+22*p.holes) := by
      rw [←p.topup_abs a q]
      unfold c
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (p.overbox q)
      (add_nonneg p.error_nn (mul_nonneg (by norm_num) p.hole_nn))
  have C : c*L = -p.excess q := p.topup_weight q a
  have F := congrArg (fun x:ℝ=>asking q*x) C
  dsimp only [c,I,L] at E F
  unfold repaired
  rw [energy_affine,p.team_independent,mul_zero,add_zero]
  linarith only [F,E]

theorem paid_trial (q : Hand) :
    beta G w ≤ 1/50-p.tollSum q/10-p.badPrice q-p.missing (inside q)+p.errors := by
  obtain ⟨a,h,hit⟩:=menu.2.2.2.2.2 q (decide (0≤p.excess q))
  have E:=cap G p.hw (p.repaired_half q a h)
  unfold errors
  linarith only [E,p.overcharge a q hit,p.trial_cost q]

theorem average_trial (s : Fin 5) (l : Bool) :
    beta G w ≤ 1/50-av (p.fees s l) p.tollSum/10-av (p.fees s l) p.badPrice-
      av (p.fees s l) (fun q=>p.missing (inside q))+p.errors := by
  have E:=av_mono (p.fees_nn s l) p.paid_trial
  rw [av_const (p.fees_total s l),av_add,av_sub,av_sub,av_sub,av_const (p.fees_total s l),
    av_div,av_const (p.fees_total s l)] at E
  simpa only [one_mul] using E

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Plan.overcharge
#print axioms L128.PetersenStability.Plan.paid_trial
#print axioms L128.PetersenStability.Plan.average_trial

