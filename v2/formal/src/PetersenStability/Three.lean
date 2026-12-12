import PetersenStability.Clusters

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


structure Centers (G : SimpleGraph V) (X Y : V → ℝ) (x : ℝ) where
  point : Fin 3 → V
  valid : ∀ i,point i∈good G X Y x
  apart : ∀ i j,i≠j → 3/25<pd G X x (point i) (point j)
  cover : ∀v∈good G X Y x,∃ i,pd G X x (point i) v≤1/50

namespace Packing

variable (b : Packing G X Y x) (p : Near G w X Y ε x y)
include p

theorem upper : av Y (fun u=>av Y (b.remainder u))≤121/1000-(92/100)^2*b.squares := by
  rw [b.rem_avg]
  have h := p.bounds.narrow.2.2.2.1
  linarith only [p.gamma_bound,pow_le_pow_left₀ p.yp.le h 2]

theorem three : b.centers.card=3 := by
  have E := sum_le_sum (s:=b.centers) (fun c h=>b.keeps p h)
  rw [sum_const,nsmul_eq_mul,b.volumes] at E
  have upper : (b.centers.card:ℝ)<4 := by
    have H := vol_nn p.d.right (good G X Y x)ᶜ
    rw [vol_neg p.d.second] at H
    linarith only [p.bounds.narrow.2.2.2.1,H,E]
  have lower : (2:ℝ)<b.centers.card := by
    have nn := av_nn p.d.right (fun u=>av_nn p.d.right (b.surplus p u))
    linarith only [nn,b.upper p,b.tangent (3/10),p.many]
  have k : b.centers.card<4 := by exact_mod_cast upper
  have l : 2<b.centers.card := by exact_mod_cast lower
  omega

theorem cross {c d : V} (ne : c≠d) (ht : pd G X x c d≤3/25) (u v : V) :
    (68/100)^2*(ind (b.part c) u*ind (b.part d) v+
      ind (b.part d) u*ind (b.part c) v)≤ b.remainder u v := by
  by_cases hu : u∈b.part c
  · have no : u∉b.part d := fun hv=>ne (hu.2.symm.trans hv.2)
    rw [ind_in hu,ind_out no,one_mul,zero_mul,add_zero]
    by_cases hv : v∈b.part d
    · rw [ind_in hv,mul_one]
      exact b.extra p hu hv ne ht
    rw [ind_out hv,mul_zero]
    exact b.surplus p u v
  rw [ind_out hu,zero_mul,zero_add]
  by_cases ku : u∈b.part d
  · rw [ind_in ku,one_mul]
    by_cases hv : v∈b.part c
    · rw [ind_in hv,mul_one]
      exact b.extra p ku hv ne.symm (by rw [pd_symm];exact ht)
    rw [ind_out hv,mul_zero]
    exact b.surplus p u v
  rw [ind_out ku,zero_mul,mul_zero]
  exact b.surplus p u v

theorem separated {c d : V} (hc : c∈b.centers) (hd : d∈b.centers) (ne : c≠d) :
    3/25<pd G X x c d := by
  by_contra! h
  have H := av_mono p.d.right (fun u=>av_mono p.d.right (b.cross p ne h u))
  have J := H.trans (b.upper p)
  simp only [av_mul,av_add,av_scale] at J
  have kk := b.tangent (1/5)
  rw [b.three p] at kk
  have A := mul_le_mul (b.keeps p hc) (b.keeps p hd) (by norm_num) (vol_nn p.d.right _)
  unfold vol at A
  linarith only [A,J,kk,p.many]

end Packing

namespace Near

variable (p : Near G w X Y ε x y)
include p


theorem centers : Nonempty (Centers G X Y x) := by
  obtain ⟨b⟩:=p.packing
  let e : Fin 3 ≃ b.centers := (Fintype.equivFinOfCardEq
    (by rw [Fintype.card_coe,b.three p])).symm
  refine ⟨fun i=>(e i).val,fun i=>b.valid _ (e i).property,?_,?_⟩
  · intro i j h
    exact b.separated p (e i).property (e j).property
      (fun he=>h (e.injective (Subtype.ext he)))
  intro v hv
  obtain ⟨i,hi⟩:=e.surjective ⟨b.near v,b.stays v⟩
  refine ⟨i,?_⟩
  change pd G X x (e i).val v ≤ 1/50
  rw [hi]
  exact b.close v hv

end Near


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Packing.three
#print axioms L128.PetersenStability.Packing.separated
#print axioms L128.PetersenStability.Near.centers

