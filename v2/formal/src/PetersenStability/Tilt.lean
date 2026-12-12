import PetersenStability.Votes

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


attribute [local instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

theorem small_exact : ∀q,level q=1 → ∃a,smallCode q a=1 := by decide +kernel

theorem small_hit {q : Hand} {a : Name} (h : smallCode q a=1) (b : Name) :
    smallCode q b=if b=a then 1 else 0 := by
  have t : level q=1 := by by_contra ht;simp [smallCode,ht] at h
  rw [smallCode,if_pos t,small_shape.2.2 q a b h]

theorem sparse_count (a : Name) : (∑q,(smallCode q a:ℝ))=3 := by
  exact_mod_cast small_shape.2.1 a

theorem sparse_sum (f : Name → ℝ) :
    (∑q:Hand,∑a,(smallCode q a:ℝ)*f a)=3*∑a,f a := by
  rw [sum_comm]
  simp only [←sum_mul,sparse_count,mul_sum]

namespace Plan

variable (p : Plan G w)


def tilt (q : Hand) := (∑a,(smallCode q a:ℝ)*p.skew a)/1000

def fees (s : Fin 5) (l : Bool) (q : Hand) := basePrice s l q+p.tilt q

theorem tilt_zero : ∑q,p.tilt q=0 := by
  unfold tilt
  rw [←sum_div,sparse_sum,p.skew_zero]
  ring

theorem tilt_large {q : Hand} (h : level q≠1) : p.tilt q=0 := by
  simp [tilt,smallCode,h]

theorem tilt_small {q : Hand} {a : Name} (h : smallCode q a=1) : p.tilt q=p.skew a/1000 := by
  simp [tilt,small_hit h]

theorem tilt_abs : ∑q,|p.tilt q|≤3/100 := by
  have E (q : Hand) : |p.tilt q|≤(∑a,(smallCode q a:ℝ)*|p.skew a|)/1000 := by
    unfold tilt
    rw [abs_div,abs_of_pos (show (0:ℝ)<1000 by norm_num)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)] using
      abs_sum_le_sum_abs (fun a=>(smallCode q a:ℝ)*p.skew a) univ
  have T:=sum_le_sum (s:=univ) (fun q _=>E q)
  rw [←sum_div,sparse_sum (fun a=>|p.skew a|)] at T
  linarith only [T,p.skew_sum]

theorem fees_nn (s : Fin 5) (l : Bool) (q : Hand) : 0≤p.fees s l q := by
  unfold fees
  by_cases h : level q=1
  · obtain ⟨a,ha⟩:=small_exact q h
    rw [p.tilt_small ha]
    linarith only [fee_floor s l q h,(abs_le.mp (p.skew_box a)).1]
  rw [p.tilt_large h,add_zero,basePrice]
  positivity

theorem fees_total (s : Fin 5) (l : Bool) : ∑q,p.fees s l q=1 := by
  unfold fees
  rw [sum_add_distrib,base_total,p.tilt_zero,add_zero]

theorem tilt_gain (b : Name) : av p.tilt (fun q=>(toll q b:ℝ))=3/1000*p.skew b := by
  have E (q : Hand) : p.tilt q*(toll q b:ℝ)=(smallCode q b:ℝ)*p.skew b/1000 := by
    by_cases h : level q=1
    · obtain ⟨a,ha⟩:=small_exact q h
      rw [p.tilt_small ha,small_hit ha,small_shape.2.2 q a b ha]
      split_ifs with h
      · subst b;norm_num
      norm_num
    simp [p.tilt_large h,smallCode,h]
  unfold av
  simp only [E,←sum_div,←sum_mul,sparse_count]
  ring

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Plan.tilt_abs
#print axioms L128.PetersenStability.Plan.fees_total
#print axioms L128.PetersenStability.Plan.fees_nn
#print axioms L128.PetersenStability.Plan.tilt_gain

