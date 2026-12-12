import Curve.Mark

/- Both estimates use the same sublaw: add it to the light side, or
subtract it from the heavy side. The two sides can meet at a vertex. -/
namespace L128.Curve.Reserve
open Erdos128 Universal Universal.Price Universal.Fill
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w I D Z U : V → ℝ}
variable {u m B C d : ℝ}

theorem Mark.spend (h : Mark G w I D Z U u m B) (ce : NoCheapHalf G w (23/1000))
    (law : Model G U (u/2) d (C/2)) :
    2*(23/1000) ≤ density G D-d*(density G D+density G U)+C ∧
    2*(23/1000) ≤ density G I+2*d*interaction G I U+C := by
  obtain ⟨J,fj,π,F,hπ,hF,hm,hc⟩ := law
  have hd (j) : PhysicalHalf w (fun v => D v-F j v) := by
    refine ⟨fun v => ⟨sub_nonneg.mpr (((hF j).1 v).2.trans (h.below v)),
      (sub_le_self _ ((hF j).1 v).1).trans (h.split.rest v).2⟩,?_⟩
    rw [Finset.sum_sub_distrib,(hF j).2,h.split.other];ring
  have hi (j) : PhysicalHalf w (fun v => I v+1*F j v) := by
    simp only [one_mul]
    refine ⟨fun v => ⟨add_nonneg (h.split.bought v).1 ((hF j).1 v).1,
      (add_le_add_left (((hF j).1 v).2.trans (h.below v)) _).trans_eq (h.split.part v)⟩,?_⟩
    rw [Finset.sum_add_distrib,(hF j).2,h.split.mass];ring
  have hl := mean_mono hπ.1 (fun j => ce _ (hd j))
  have hr := mean_mono hπ.1 (fun j => ce _ (hi j))
  have he (A : V → ℝ) : lawMean π (fun j => interaction G A (F j)) = d*interaction G A U := by
    rw [mean_interaction]
    simp only [hm,interaction_scale]
  simp only [energy_sub,energy_affine] at hl hr
  simp only [one_pow,one_mul,lawMean_add,lawMean_sub,lawMean_const hπ,he]
    at hl hr
  constructor
  · have hD := congrArg (fun z => d*z) h.cost
    unfold density at hD ⊢
    linarith only [hD,hl,hc]
  · unfold density
    linarith only [hr,hc]

def delta (u m B v : ℝ) := u*m*v/(B^2*(u*m+v))

theorem delta_nonneg {v : ℝ} (hu : 0 ≤ u) (hm : 0 ≤ m) (hv : 0 ≤ v) :
    0 ≤ delta u m B v := by
  unfold delta
  positivity

theorem delta_eq {v : ℝ} (hu : 0 ≤ u) (hm : 0 ≤ m) (hp : 0 < B) (hv : 0 ≤ v) :
    (B^2*(u*m+v))*delta u m B v = u*m*v := by
  rcases (add_nonneg (mul_nonneg hu hm) hv).eq_or_lt with h|h
  · have hz : v=0 := by linarith only [h,hv,mul_nonneg hu hm]
    rw [← h,hz];ring
  · exact mul_div_cancel₀ _ (show 0 < B^2*(u*m+v) by positivity).ne'

theorem absolute_gain {v : ℝ} (hu : 0 ≤ u) (hm : 0 < m) (he : m+u=B) (hv : 0 ≤ v) :
    (B/2)^2*discount (u/B) (v/(B/2)^2) = u*m*v*delta u m B v/B^2 := by
  have hp : 0 < B := by linarith only [he,hm,hu]
  by_cases hz : u*m+v=0
  · have h : v=0 := by linarith only [hz,mul_nonneg hu hm.le,hv]
    simp [h,discount]
  have e : variance (u/B)=u*m/B^2 := by
    rw [variance,show m=B-u by linarith only [he]]
    field_simp <;> ring_nf <;> simp
  unfold discount delta
  rw [e,show 4*(u*m/B^2)+v/(B/2)^2=4*(u*m+v)/B^2 by field_simp;ring]
  field_simp
  <;> ring

theorem Scope.purchase (s : Scope G w) (h : Mark G w I D Z U u m B) (hu : 0 ≤ u) :
    let v := density G U
    let C := (u/B)^2*v - u*m*v*delta u m B v/B^2
    2*(23/1000) ≤ density G D-u/B*(density G D+v)+C ∧
    2*(23/1000) ≤ density G I+2*(u/B)*interaction G I U+C := by
  have hm : 0 < m := by linarith only [s.m_bound h]
  have hp := s.B_bound h hu
  have hv : 0 ≤ density G U := mul_nonneg (by norm_num) (energy_nonneg _ h.pos)
  have hc := gain s.tf h.pos h.mass (by positivity) (div_nonneg hu hp.le)
    ((div_le_one hp).mpr (by linarith only [h.Bdef,hm]))
  dsimp only at hc ⊢
  apply h.spend s.ce
  rw [show (u/B)*(B/2)=u/2 by field_simp] at hc
  apply hc.weaken
  have hx := absolute_gain hu hm h.Bdef hv
  have he : (B/2)^2*((u/B)^2*(density G U/(B/2)^2))=(u/B)^2*density G U := by field_simp;ring
  linarith only [hx,he]

theorem Scope.savings (s : Scope G w) (h : Mark G w I D Z U u m B) (hu : 0 ≤ u) :
    let v := density G U
    let y := u*m*v*delta u m B v
    y ≤ m*B*(density G D-2*(23/1000))-2*(23/1000)*u*B-m*u*v ∧
    y ≤ B^2*(density G I-2*(23/1000))+2*u*B*interaction G I U+u^2*v := by
  obtain ⟨hd,hi⟩ := s.purchase h hu
  have hp := s.B_bound h hu
  have hl := mul_le_mul_of_nonneg_left hd (sq_nonneg B)
  have hr := mul_le_mul_of_nonneg_left hi (sq_nonneg B)
  dsimp only at hl hr ⊢
  have p := mul_div_cancel₀ (u*m*density G U*delta u m B (density G U))
    (sq_pos_of_pos hp).ne'
  have e := mul_div_cancel₀ u hp.ne'
  have z := congrArg (fun t => t^2*density G U) e
  have v := congrArg (fun t => t*B*(density G D+density G U)) e
  have w' := congrArg (fun t => t*B*interaction G I U) e
  have d := congrArg (fun t => t*(B*density G D-u*density G U-2*(23/1000)*B)) h.Bdef
  constructor
  · linarith only [hl,p,z,v,d]
  · linarith only [hr,p,z,w']

theorem Scope.lower (s : Scope G w) (h : Mark G w I D Z U u m B) (hu : 0 ≤ u) :
    2*(23/1000)*u/m+(u*density G U/B)*(1+delta u m B (density G U)) ≤
      density G D-2*(23/1000) := by
  have hm : 0 < m := by linarith only [s.m_bound h]
  have hp := s.B_bound h hu
  apply le_of_mul_le_mul_left _ (mul_pos hm hp)
  have e : m*B*(2*(23/1000)*u/m+(u*density G U/B)*(1+delta u m B (density G U)))=
      B*2*(23/1000)*u + m*(u*density G U)*(1+delta u m B (density G U)) := by
    field_simp;ring
  rw [e]
  linarith only [(s.savings h hu).1]

end
end L128.Curve.Reserve
#print axioms L128.Curve.Reserve.Scope.savings
#print axioms L128.Curve.Reserve.Scope.lower
