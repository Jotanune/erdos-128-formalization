import PetersenStability.Packing

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem av_sum₂ {ι : Type*} (X Y : V → ℝ) (U : Finset ι) (f : ι → V → V → ℝ) :
    av X (fun u=>av Y (fun v=>∑ i ∈ U,f i u v))=
      ∑ i ∈ U,av X (fun u=>av Y (f i u)) := by
  have E (u : V) := av_sum Y U (fun i=>f i u)
  rw [funext E]
  exact av_sum X U (fun i u=>av Y (f i u))

namespace Packing

variable (b : Packing G X Y x)

def inside (u v : V) := ∑ c ∈ b.centers,ind (b.part c) u*ind (b.part c) v

def squares := ∑ c ∈ b.centers, vol Y (b.part c)^2

theorem single (u v : V) : b.inside u v=ind (b.part (b.near u)) u*ind (b.part (b.near u)) v := by
  unfold inside
  rw [sum_eq_single_of_mem (b.near u) (b.stays u)]
  intro c _ h
  rw [ind_out (show u∉b.part c from fun g=>h g.2.symm),zero_mul]

theorem intra : av Y (fun u=>av Y (b.inside u))=b.squares := by
  exact (av_sum₂ Y Y b.centers (fun c u v=>ind (b.part c) u*ind (b.part c) v)).trans
    (sum_congr rfl fun c _=>by rw [av_pair,sq])

theorem tangent (t : ℝ) :
    2*t*vol Y (good G X Y x)-b.centers.card*t^2≤ b.squares := by
  have h (c : V) (_ : c∈b.centers) :
      2*t*vol Y (b.part c)-t^2≤vol Y (b.part c)^2 := by
    linarith only [sq_nonneg (vol Y (b.part c)-t)]
  have H := sum_le_sum h
  rw [sum_sub_distrib,←mul_sum,b.volumes,sum_const,nsmul_eq_mul] at H
  exact H

theorem diameter (p : Near G w X Y ε x y) {c d u v : V}
    (hu : u∈b.part c) (hv : v∈b.part d) :
    pd G X x u v≤pd G X x c d+1/25 := by
  have A:=b.close u hu.1
  have B:=b.close v hv.1
  rw [hu.2,pd_symm] at A
  rw [hv.2] at B
  linarith only [A,B,p.pd_tri u c v,p.pd_tri c d v]

def remainder (u v : V) := corr G X x u v^2-(92/100)^2*b.inside u v

theorem surplus (p : Near G w X Y ε x y) (u v : V) : 0≤ b.remainder u v := by
  unfold remainder
  rw [b.single]
  by_cases hu : u∈b.part (b.near u)
  · rw [ind_in hu,one_mul]
    by_cases hv : v∈b.part (b.near u)
    · rw [ind_in hv,mul_one]
      have h := b.diameter p hu hv
      rw [pd_diag,zero_add] at h
      linarith only [p.corr_cap h (by norm_num)]
    rw [ind_out hv,mul_zero,sub_zero]
    exact sq_nonneg _
  rw [ind_out hu,zero_mul,mul_zero,sub_zero]
  exact sq_nonneg _

theorem rem_avg : av Y (fun u=>av Y (b.remainder u))=
    gamma G X Y x-(92/100)^2*b.squares := by
  change av Y (fun u=>av Y (fun z=>corr G X x u z^2-(92/100)^2*b.inside u z))=_
  simp only [gamma,av_sub,av_mul,b.intra]

theorem extra (p : Near G w X Y ε x y) {c d u v : V}
    (hu : u∈b.part c) (hv : v∈b.part d) (ne : c≠d) (ht : pd G X x c d≤3/25) :
    (68/100)^2≤ b.remainder u v := by
  have h : pd G X x u v≤4/25 := by linarith only [ht,b.diameter p hu hv]
  have no : v∉b.part c := fun hc=>ne (hc.2.symm.trans hv.2)
  unfold remainder
  rw [b.single,hu.2,ind_out no,mul_zero,mul_zero,sub_zero]
  linarith only [p.corr_cap h (by norm_num)]

end Packing


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Packing.intra
#print axioms L128.PetersenStability.Packing.surplus
#print axioms L128.PetersenStability.Packing.extra

