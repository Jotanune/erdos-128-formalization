import PetersenStability.Quantile

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

def withdrawal (x T j : ℝ) := (j-T)/(1/2-x)

namespace Near

variable (p : Near G w X Y ε x y)
include p

theorem subset (i : V) {f : V → ℝ} (hf : ∀ v,0≤f v ∧ f v≤ side G Y i v) :
    (∀ v,f v≤Y v) ∧ energy G f=0 := by
  have H := neigh_split p.tf p.d.right p.d.second i
  have hn := fun v=>(hf v).1
  refine ⟨fun v=>(hf v).2.trans ((le_add_of_nonneg_right (H.right v)).trans (H.join v).le),?_⟩
  exact le_antisymm ((energy_mono G hn (fun v=>(hf v).2)).trans_eq H.indep) (energy_nonneg _ hn)

theorem buy (i : V) (f : V → ℝ) (hf : ∀ v,0≤f v ∧ f v≤ side G Y i v)
    (hm : ∑ v,f v=1/2-x) : 0≤av f (fun j=>column G X x j-base ε) := by
  obtain ⟨h,e⟩ := p.subset i hf
  have ph : PhysicalHalf w (fun v=>X v+1*f v) := by
    simp only [one_mul]
    refine ⟨fun v=>⟨add_nonneg (p.d.left v) (hf v).1,
      (add_le_add le_rfl (h v)).trans (p.d.join v).le⟩,?_⟩
    rw [sum_add_distrib,p.d.first,hm]
    ring
  have C := p.H _ ph
  rw [energy_affine,e] at C
  have low : x*(1/2-x)*base ε≤lowerT ε-energy G X := p.bounds.residual
  rw [av_sub,av_const hm]
  apply (mul_le_mul_left p.xp).mp
  rw [mul_zero,mul_sub,col_interaction _ _ _ p.xp]
  linarith only [low,C]

theorem remove (i : V) (f : V → ℝ) (hf : ∀ v,0≤f v ∧ f v≤ side G Y i v)
    (hm : ∑ v,f v=1/2-x) :
    0≤av f (fun j=>withdrawal x (lowerT ε) (energy G Y)-weightedDegree G Y j) := by
  obtain ⟨h,e⟩ := p.subset i hf
  have ph : PhysicalHalf w (fun v=>Y v+(-1)*f v) := by
    refine ⟨fun v=>⟨by linarith only [h v],by linarith only [(hf v).1,p.d.upper v]⟩,?_⟩
    rw [sum_add_distrib,←mul_sum,p.d.second,hm,p.xy]
    ring
  have C := p.H _ ph
  rw [energy_affine,e,interaction_eq_degree_sum] at C
  rw [av_sub,av_const hm,withdrawal,mul_div_cancel₀ _ p.hp.ne']
  unfold av
  linarith only [C]

theorem trace_vol (i : V) :
    av (side G Y i) (weightedDegree G Y)=energy G Y-loss G Y i := by
  have H := neigh_split p.tf p.d.right p.d.second i
  have h := interaction_shift G (side G Y i) (side G Y i) (outside G Y i) 1
  simp only [one_mul,H.join] at h
  have e : interaction G (side G Y i) (side G Y i)=0 := by
    rw [interaction_eq_degree_sum,weighted_degree_average,H.indep,mul_zero]
  have z := H.total
  unfold loss av
  rw [←interaction_eq_degree_sum,interaction_symm]
  linarith only [h,e,z]

end Near

end
end L128.PetersenStability
#print axioms L128.PetersenStability.Near.buy
#print axioms L128.PetersenStability.Near.remove
#print axioms L128.PetersenStability.Near.trace_vol

