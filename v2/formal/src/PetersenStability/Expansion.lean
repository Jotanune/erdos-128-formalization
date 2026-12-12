import PetersenStability.Stripe

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


def linear (g : Colour) (u : Name → ℝ) :=
  av u (fun a=>unit (g a)*(inc g a:ℝ))
def bilinear (g : Colour) (u : Name → ℝ) :=
  edgeSum (fun a b=>bothIn g a b*(u a*u b))/2

theorem edge_linear (g : Colour) (u : Name → ℝ) :
    edgeSum (fun a b=>bothIn g a b*u a)=linear g u := by
  unfold edgeSum linear bothIn av
  apply sum_congr rfl
  intro a _
  rw [←sum_mul,←mul_sum,inc_real]
  ring

theorem edge_linear' (g : Colour) (u : Name → ℝ) :
    edgeSum (fun a b=>bothIn g a b*u b)=linear g u := by
  rw [edge_flip,←edge_linear]
  apply edge_eq
  intro a b _
  unfold bothIn;ring

theorem edge_quad (g : Colour) (u : Name → ℝ) :
    |bilinear g u|≤ (∑a,|u a|)^2/2 := by
  let f (a b : Name) := bothIn g a b*(u a*u b)
  have L (a : Name) : |∑b∈N a,f a b| ≤ ∑b,|u a| * |u b| := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    have E (b : Name) : |f a b| ≤ |u a| * |u b| := by
      unfold f
      simp only [abs_mul,abs_of_nonneg (both_box g a b).1]
      exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (both_box _ _ _).2
    exact (sum_le_sum (fun b _=>E b)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _=>mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  have F := (abs_sum_le_sum_abs (fun a=>∑b∈N a,f a b) univ).trans (sum_le_sum (fun a _=>L a))
  simp only [←mul_sum,←sum_mul] at F
  unfold bilinear edgeSum
  rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num),sq]
  exact div_le_div_of_nonneg_right F (by norm_num)

namespace Plan

variable (p : Plan G w)


def missing (g : Colour) :=
  edgeSum (fun a b=>bothIn g a b*vacancy G (p.team a) (p.team b))/2

theorem stripe_energy (g : Colour) :
    energy G (p.stripe g)=(countE g:ℝ)/200+linear g p.delta/10+
      bilinear g p.delta - p.missing g := by
  have E : edgeSum (fun a b=>bothIn g a b*interaction G (p.team a) (p.team b)) =
      edgeSum (fun a b=>
        1/100*bothIn g a b+1/10*(bothIn g a b*p.delta a)+1/10*(bothIn g a b*p.delta b)+
        bothIn g a b*(p.delta a*p.delta b)-bothIn g a b*vacancy G (p.team a) (p.team b)) := by
    apply edge_eq
    intro a b _
    unfold delta vacancy
    ring
  rw [p.stripe_count,edge_sub,edge_add,edge_add,edge_add,edge_scale,edge_scale,edge_scale,
      edge_linear,edge_linear',count_real] at E
  unfold missing bilinear
  linarith only [E]

theorem stripe_above (g : Colour) :
    energy G (p.stripe g)≤(countE g:ℝ)/200+linear g p.delta/10+
      p.totalDiff^2/2 - p.missing g := by
  rw [p.stripe_energy]
  unfold totalDiff
  linarith only [(abs_le.mp (edge_quad g p.delta)).2]

theorem stripe_below (g : Colour) :
    (countE g:ℝ)/200+linear g p.delta/10-p.totalDiff^2/2-p.missing g≤
      energy G (p.stripe g) := by
  rw [p.stripe_energy]
  unfold totalDiff
  linarith only [(abs_le.mp (edge_quad g p.delta)).1]

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.edge_quad
#print axioms L128.PetersenStability.Plan.stripe_energy
#print axioms L128.PetersenStability.Plan.stripe_above
#print axioms L128.PetersenStability.Plan.stripe_below

