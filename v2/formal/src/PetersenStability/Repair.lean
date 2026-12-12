import PetersenStability.UnitPrice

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


theorem picked_unit (a : Name) (q : Hand) :
    |interaction G (p.picked q) (p.team a)| ≤ p.leftOut*load (p.team a) := by
  rw [abs_of_nonneg (interaction_nn G (p.picked_nn q) (p.team_nn a))]
  have E : 0≤vacancy G (p.picked q) (p.team a):=
    vacancy_nn _ (p.picked_nn q) (p.team_nn a)
  exact (sub_nonneg.mp E).trans (mul_le_mul_of_nonneg_right (p.picked_cap q) (p.mass_ok a).le)

theorem true_price (a : Name) (q : Hand) (hit : inc (inside q) a=level q) :
    |interaction G (p.trial q) (p.team a)-asking q*load (p.team a)|≤
      (p.totalErr+22*p.holes)*load (p.team a) := by
  have K : |∑b∈N a,unit (inside q b)*p.delta b| ≤p.totalDiff :=
    row_upper _ _ _
  have P := abs_le.mp (p.hole_payment a (inside q))
  have C := abs_le.mp (p.picked_unit a q)
  have L := mul_le_mul_of_nonneg_right (abs_le.mp K).1 (p.mass_ok a).le
  have U := mul_le_mul_of_nonneg_right (abs_le.mp K).2 (p.mass_ok a).le
  unfold trial
  rw [added,p.stripe_unit,hit,asking,abs_le]
  unfold totalErr
  constructor <;> linarith only [P.1,P.2,C.1,C.2,L,U]

def topup (q : Hand) (a : Name) := -p.excess q/load (p.team a)

def repaired (q : Hand) (a : Name) := fun v=>p.trial q v+p.topup q a*p.team a v

theorem topup_weight (q : Hand) (a : Name) :
    p.topup q a*load (p.team a)= -p.excess q :=
  div_mul_cancel₀ _ (p.mass_ok a).ne'

theorem topup_size (q : Hand) (a : Name) : |p.topup q a| ≤1 := by
  rw [topup,abs_div,abs_neg,abs_of_pos (p.mass_ok a),div_le_iff₀ (p.mass_ok a)]
  linarith only [p.mass_min a,p.overbox q,p.err_bound]

theorem repaired_total (q : Hand) (a : Name) : load (p.repaired q a)=1/2 := by
  unfold repaired
  rw [load_add]
  have E : load (fun v=>p.topup q a*p.team a v)=p.topup q a*load (p.team a) := by
    unfold load;rw [mul_sum]
  rw [E,p.topup_weight,excess]
  ring

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Plan.true_price
#print axioms L128.PetersenStability.Plan.topup_size
#print axioms L128.PetersenStability.Plan.repaired_total

