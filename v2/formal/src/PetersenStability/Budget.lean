import PetersenStability.Move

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


theorem deviations : ∑a,p.delta a = -p.leftOut := by
  unfold delta
  rw [sum_sub_distrib,ten_total,←cover_load]
  linarith only [p.teams]

theorem mass_ok (a : Name) : 0<load (p.team a) := lt_of_lt_of_le (by norm_num) (p.mass_min a)

theorem err_nn : 0≤p.totalDiff := sum_nonneg fun _ _=>abs_nonneg _

theorem err_bound : p.totalErr≤203/2000000 := by
  have E (a : Name) : |p.delta a|≤
      1/100000 + (load (p.team a)-load (p.keep a))+(load (p.U a)-load (p.keep a)) := by
    unfold delta
    apply abs_le.mpr
    constructor <;> linarith only [p.old_min a,p.old_max a,
      load_le (p.keep_old a),load_le (p.keep_new a)]
  have H := sum_le_sum (s:=univ) (fun a _=>E a)
  simp only [sum_add_distrib,sum_sub_distrib,ten_total,←cover_load] at H
  unfold totalErr totalDiff
  linarith only [H,p.changed_new,p.changed_old,p.left_le]

theorem hole_nn : 0≤p.holes := div_nonneg (debt_nn G p.team_nn) (by norm_num)

theorem hole_bound : p.holes≤51/100000000 := by
  have K:=debt_extra G p.keep_nn p.keep_new
  have A: load (cover p.keep) ≤ load (cover p.team) :=
    load_le fun v=>sum_le_sum fun a _=>p.keep_new a v
  have B:load (cover p.team)≤1:= (load_le p.against).trans_eq p.hw.2
  have J := mul_le_mul p.changed_new (show load (cover p.team)+load (cover p.keep)≤2 by
    linarith only [A,B]) (add_nonneg (load_nn (cover_nn p.team_nn))
    (load_nn (cover_nn p.keep_nn))) (by norm_num)
  unfold holes
  linarith only [K,J,debt_incr G p.keep_nn p.keep_old,p.miss]

theorem no_adjacency {a b : Name} (ne : ¬P.Adj a b) :
    interaction G (p.team a) (p.team b)=0 := by
  rw [interaction_box]
  apply sum_eq_zero
  intro v _
  by_cases hv : v∈p.field b
  · have E : av (p.team a) (fun u=>hit G u v)=0 := by
      apply sum_eq_zero
      intro u _
      by_cases hu : u∈p.field a
      · have no : ¬G.Adj u v:=fun h=>ne (p.only_edges hu hv h)
        simp [hit,no]
      simp [team,restricted,hu]
    exact mul_eq_zero_of_right _ E
  simp [team,restricted,hv]

theorem team_independent (a : Name) : energy G (p.team a)=0 := by
  have H:=p.no_adjacency (a:=a) (b:=a) (P.loopless a)
  rw [←Near.mean,ordered_self] at H
  linarith only [H]

theorem family_cost : edit G p.team=2*p.holes := by
  rw [holes,mul_div_cancel₀ _ (show (2:ℝ)≠0 by norm_num)]
  refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>?_
  unfold damage debit
  split_ifs with h
  · rfl
  exact p.no_adjacency h

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Plan.err_bound
#print axioms L128.PetersenStability.Plan.hole_bound
#print axioms L128.PetersenStability.Plan.team_independent
#print axioms L128.PetersenStability.Plan.family_cost

