import PetersenStability.Quota

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem picked_le (s : Pattern) {f : Angle → ℝ} (h : ∀a,0≤f a) :
    ∑i,f (avoid s i) ≤ ∑a,f a := by
  rw [both,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  cases q : s i
  · rw [show avoid s i=flip (plus i) by simp [avoid,flip,plus,q]]
    exact le_add_of_nonneg_left (h _)
  rw [show avoid s i=plus i by simp [avoid,plus,q]]
  exact le_add_of_nonneg_right (h _)

theorem avoids (s : Pattern) (i j : Fin 3) : avoid s i≠flip (avoid s j) := by
  intro h
  have E : i=j := congrArg Prod.fst h
  subst j
  exact opp_neq _ h.symm

theorem average_cap {f : V → ℝ} (h : ∀u,X u≤Y u) (hf : ∀u,0≤f u) :
    av X f ≤ av Y f := sum_le_sum fun u _=>mul_le_mul_of_nonneg_right (h u) (hf u)

namespace Centers

variable (c : Centers G X Y x) (p : Near G w X Y ε x y)


def pickWeight (s : Pattern) (u : V) := ∑i,c.weight (avoid s i) u

theorem pick_some {s : Pattern} {u : V} (hu : 0<c.pickWeight s u) :
    ∃i,u∈c.zone (avoid s i) := by
  by_contra! h
  have hz : c.pickWeight s u=0 := sum_eq_zero fun i _=>if_neg (h i)
  exact hu.ne' hz

include p

theorem pick_range (s : Pattern) (u : V) :
    0≤c.pickWeight s u ∧ c.pickWeight s u≤Y u := by
  refine ⟨sum_nonneg fun i _=>c.weight_nn p (avoid s i) u,?_⟩
  have e:=picked_le s (f:=fun a=>c.weight a u) (fun a=>c.weight_nn p a u)
  exact e.trans ((le_add_of_nonneg_right (set_nn p.d.right c.rest u)).trans_eq (c.partition p u))

theorem pick_size (s : Pattern) : 3/10-350000*ε≤∑u,c.pickWeight s u := by
  have e:=picked_le s (f:=fun a=>|c.mass a-1/10|) (fun _=>abs_nonneg _)
  have H := sum_le_sum (s:=univ) (fun i _=>neg_le_abs (c.mass (avoid s i)-1/10))
  rw [sum_neg_distrib,sum_sub_distrib,three_sum] at H
  unfold pickWeight
  rw [sum_comm]
  simp only [c.weight_mass]
  linarith only [H,e,c.mass_error p]

theorem pick_edge (s : Pattern) {u : V} (hu : 0<c.pickWeight s u) :
    weightedDegree G (c.pickWeight s) u≤25*lost G X Y x u := by
  obtain ⟨i,hi⟩:=c.pick_some hu
  unfold weightedDegree lost av
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  by_cases a : G.Adj u v
  · simp only [if_pos a,side,restricted,neighborSites,Set.mem_setOf,a,if_true]
    rcases (c.pick_range p s v).1.eq_or_lt with h|h
    · rw [←h]
      exact mul_nonneg (by norm_num) (mul_nonneg (p.d.right v) (p.d0 _ _))
    obtain ⟨j,hj⟩:=c.pick_some h
    linarith only [(c.pick_range p s v).2,mul_le_mul_of_nonneg_left
      (c.far p hi hj (avoids s j i)) (p.d.right v)]
  simp [a,side,restricted,neighborSites]

theorem pick_cost (s : Pattern) : energy G (c.pickWeight s)≤1750*ε := by
  have E : av (c.pickWeight s) (weightedDegree G (c.pickWeight s))≤25*av Y (lost G X Y x) := by
    unfold av
    rw [mul_sum]
    apply sum_le_sum
    intro u _
    have H := mul_nonneg (p.d.right u) (p.lost_nn u)
    rcases (c.pick_range p s u).1.eq_or_lt with h|h
    · rw [←h,zero_mul]
      exact mul_nonneg (by norm_num) H
    linarith only [mul_le_mul_of_nonneg_left (c.pick_edge p s h) h.le,
      mul_le_mul_of_nonneg_right (c.pick_range p s u).2 (p.lost_nn u)]
  rw [ordered_self] at E
  linarith only [E,p.lost_avg,p.ep]

end Centers


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Centers.pick_range
#print axioms L128.PetersenStability.Centers.pick_size
#print axioms L128.PetersenStability.Centers.pick_cost

