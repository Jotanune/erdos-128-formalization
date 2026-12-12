import PetersenStability.TrialCost

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem row_upper (g : Colour) (u : Name → ℝ) (N₀ : Finset Name) :
    |∑a∈N₀,unit (g a)*u a| ≤ ∑a,|u a| := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  have E (a : Name) : |unit (g a)*u a|≤|u a| := by
    cases t:g a <;> simp [unit]
  exact (sum_le_sum (fun a _=>E a)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _=>abs_nonneg _))

namespace Plan

variable (p : Plan G w)


theorem hole_row (a : Name) :
    ∑b∈N a,vacancy G (p.team a) (p.team b)≤2*p.holes := by
  rw [←p.debts,edgeSum]
  exact single_le_sum (s:=univ) (f:=fun a=>∑b∈N a,vacancy G (p.team a) (p.team b))
    (fun a _=>sum_nonneg (fun b _=>vacancy_nn G (p.team_nn a) (p.team_nn b))) (mem_univ a)

theorem hole_payment (a : Name) (g : Colour) :
    |∑b∈N a,unit (g b)*vacancy G (p.team a) (p.team b)|≤
      22*p.holes*load (p.team a) := by
  have E (b : Name) : |unit (g b)*vacancy G (p.team a) (p.team b)|≤
      vacancy G (p.team a) (p.team b) := by
    rw [abs_of_nonneg (mul_nonneg (unit_box _).1 (vacancy_nn _ (p.team_nn _) (p.team_nn _)))]
    exact mul_le_of_le_one_left (vacancy_nn _ (p.team_nn _) (p.team_nn _)) (unit_box _).2
  have K : 2*p.holes≤22*p.holes*load (p.team a) := by
    linarith only [mul_le_mul_of_nonneg_left (p.mass_min a) p.hole_nn,p.hole_nn]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun b _=>E b)).trans ((p.hole_row a).trans K))

theorem stripe_unit (a : Name) (g : Colour) :
    interaction G (p.stripe g) (p.team a)=
      (inc g a:ℝ)/10*load (p.team a) +
      (∑b∈N a,unit (g b)*p.delta b)*load (p.team a) -
      ∑b∈N a,unit (g b)*vacancy G (p.team a) (p.team b) := by
  unfold stripe
  rw [←sum_interact G (fun b v=>unit (g b)*p.team b v) (p.team a),
    ←inc_real, sum_div, sum_mul, sum_mul,←sum_add_distrib,←sum_sub_distrib,
    N,sum_filter]
  apply sum_congr rfl
  intro b _
  dsimp only
  rw [left_scale,interaction_symm]
  split_ifs with h
  · unfold delta vacancy
    ring
  rw [p.no_adjacency h,mul_zero]

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Plan.hole_payment
#print axioms L128.PetersenStability.Plan.stripe_unit

