import PetersenStability.Outsider

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


def asking (q : Hand) := (level q:ℝ)/10

namespace Plan

variable (p : Plan G w)


def pointPrice (v : V) (q : Hand) :=
  max (asking q-part (inside q) (p.contact v)) 0

def pay (s : Fin 5) (b : Bool) (v : V) := part (colour s b) (p.contact v)

theorem part_limit (v : V) (g : Colour) :
    part g (p.shortened v)/10 ≤ part g (p.contact v) ∧
    part g (p.contact v) ≤ part g (p.shortened v)/10 + 201/200000 := by
  have E (a : Name) : unit (g a)*p.shortened v a/10≤unit (g a)*p.contact v a∧
      unit (g a)*p.contact v a≤unit (g a)*p.shortened v a/10 + 201/2000000 := by
    cases t:g a
    · norm_num [unit]
    simpa [unit] using p.shortened_diff v a
  unfold part
  rw [sum_div]
  refine ⟨sum_le_sum fun a _=>(E a).1,?_⟩
  have F:=sum_le_sum (s:=univ) (fun a _=>(E a).2)
  rw [sum_add_distrib,ten_total] at F
  linarith only [F]

theorem point_lower (v : V) (q : Hand) :
    gap (p.shortened v) q*(1/10) ≤ p.pointPrice v q+201/200000 := by
  have E : (level q:ℝ)/10-part (inside q) (p.contact v) ≤ p.pointPrice v q :=
    le_max_left _ _
  have H : 0 ≤ p.pointPrice v q := le_max_right _ _
  unfold gap
  rw [max_def]
  split <;> linarith only [E,H,(p.part_limit v (inside q)).2]

theorem point_fees (v : V) (hv : v∈p.bad) (s : Fin 5) (l b : Bool) :
    profit l/10+3/5000≤av (p.fees s l) (p.pointPrice v)+lambda l*p.pay s b v := by
  obtain ⟨J,hJ⟩ := p.shortened_support v
  have K:=p.minimum_reward v hv s l b J hJ
  have L:=p.paid_outside s l b J (p.shortened v) (p.shortened_box v) hJ
  have P:=av_mono (p.fees_nn s l) (p.point_lower v)
  rw [av_scale,av_add,av_const (p.fees_total s l)] at P
  have C:=mul_le_mul_of_nonneg_left (p.part_limit v (colour s b)).1 (lambda_bounds l).1
  unfold pay
  linarith only [K,L,P,C]

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Plan.part_limit
#print axioms L128.PetersenStability.Plan.point_fees

