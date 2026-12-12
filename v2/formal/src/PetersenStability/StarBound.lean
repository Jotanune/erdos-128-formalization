import PetersenStability.Missing

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem colour_on (s : Fin 5) : colour s true=spoke s := by
  funext a
  unfold colour
  cases spoke s a <;> rfl

theorem colour_off (s : Fin 5) : colour s false=away s := by
  funext a
  unfold colour away
  cases spoke s a <;> rfl

theorem linear_away (s : Fin 5) (u : Name → ℝ) : linear (away s) u=part (away s) u := by
  unfold linear av part
  apply sum_congr rfl
  intro a _
  dsimp only
  cases h:away s a
  · simp [h,unit]
  rw [field_shape.2.2 s a h]
  simp [h,unit,mul_comm]

namespace Plan

variable (p : Plan G w)


def colourPrice (s : Fin 5) (S : Set V) := av p.residual (fun v=>p.pay s (sided S v) v)

theorem split_restricted (g : Colour) (S : Set V)
    (h : ∀a v,v∈p.field a → 0<w v → sided S v=g a) :
    restricted w S=(fun v=>restricted p.residual S v+p.stripe g v) := by
  funext v
  have E : p.stripe g v=unit (sided S v)*cover p.team v := by
    unfold stripe cover
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    by_cases hv : v∈p.field a
    · rcases (p.hw.1 v).eq_or_lt with h0|hp
      · simp [team,restricted,←h0]
      rw [h a v hv hp]
    simp [team,restricted,hv]
  rw [E]
  by_cases hv : v∈S
  · simp only [restricted,sided,hv,if_true,decide_true,unit,one_mul]
    linarith only [p.partition v]
  simp [restricted,sided,hv,unit]

theorem price_cross (s : Fin 5) (S : Set V) :
    interaction G (restricted p.residual S) (p.stripe (spoke s))+
      interaction G (restricted p.residual Sᶜ) (p.stripe (away s))=p.colourPrice s S := by
  rw [p.stripe_contact,p.stripe_contact,av_ind,av_ind,←av_add]
  unfold colourPrice pay
  congr 1
  funext v
  by_cases hv : v∈S <;> simp [ind,sided,hv,colour_on,colour_off]

theorem cut_below (s : Fin 5) (S : Set V) (hs : p.Follows S s)
    (hc : cutInternalEnergy G w S=cut G w) :
    3/100+part (away s) p.delta/10-p.totalDiff^2/2-p.missing (away s)+p.colourPrice s S≤cut G w := by
  have ht : ∀a v,v∈p.field a→0<w v→sided Sᶜ v=away s a := by
    intro a v hv hw
    rw [side_comp,hs a v hv hw,away]
  have E:=p.stripe_below (away s)
  rw [(field_shape.1 s).2,linear_away] at E
  push_cast at E
  rw [←hc,cutInternalEnergy,p.split_restricted _ S hs,p.split_restricted _ Sᶜ ht,energy_sum,energy_sum,
    ←p.price_cross s S]
  linarith only [E,energy_nonneg G (p.stripe_nn (spoke s)),
    energy_nonneg G (set_nn p.bad_nn S),energy_nonneg G (set_nn p.bad_nn Sᶜ)]


def badPrice (q : Hand) := av p.residual (fun v=>p.pointPrice v q)

theorem outsider_price (s : Fin 5) (S : Set V) (l : Bool) :
    p.leftOut*(profit l/10+3/5000)≤av (p.fees s l) p.badPrice+lambda l*p.colourPrice s S := by
  have E := on_le (s:=p.bad) p.hw.1
    (fun v hv=>p.point_fees v hv s l (sided S v))
  change av p.residual (fun _=>profit l/10+3/5000)≤
    av p.residual (fun v=>av (p.fees s l) (p.pointPrice v)+lambda l*p.pay s (sided S v) v) at E
  rw [av_const (show (∑v,p.residual v)=p.leftOut from rfl),av_add,av_mul,
    av_comm p.residual (p.fees s l) p.pointPrice] at E
  exact E

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Plan.cut_below
#print axioms L128.PetersenStability.Plan.outsider_price

