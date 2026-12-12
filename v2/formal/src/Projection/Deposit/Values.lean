import Projection.Deposit.Coordinates

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

namespace Deposit

open Universal Universal.Price Universal.Fill Curve.Reserve
namespace Rooted
variable {s : Chart} [Fintype V] {r : ℕ→V} (h : Rooted s G w r)
include h

theorem price : value (field s G w r) s.density=density G w := by
  have ht:(s.Δ:ℝ)≠0:=by exact_mod_cast s.delta.1.ne'
  have he : (s.lo:ℝ)+s.Δ=s.hi := by exact_mod_cast s.delta.2
  have hy : field s G w r 20 = (if s.sc then clock s (density G w) else 2*clock s (density G w)-1) :=
    rfl
  cases hs:s.sc <;> simp only [Chart.density,hs,Bool.false_eq_true,↓reduceIte,value_add,
    value_scale,value_C,value_X,h.balanced,hy,clock] <;> push_cast <;> (try rw [←he]) <;>
      field_simp <;> ring

theorem size (b : Bool) : value (field s G w r) (s.mass b)=tot s G w r (side b) := by
  rw [Chart.mass]
  cases hs:s.sc
  · rw [if_neg (by decide),h.average hs]
    exact Finset.sum_congr rfl fun v _=>(side_load (s:=s) (G:=G) (r:=r) (w:=w) b v).symm
  · have h1 : value (field s G w r) (X 1)=tot s G w r (side true) := by
      rw [value_X]
      change tot s G w r 1=_
      apply Finset.sum_congr rfl
      intro i _
      unfold Fork.load
      rw [s.entry _ _ (Fork.mask_lt G r i),s.entry _ _ (Fork.mask_lt G r i)]
      simp [Chart.column,hs,side]
    rw [if_pos rfl]
    cases b
    · rw [if_neg (by decide),value_sub,value_one,h1]
      have ht:tot s G w r (side false)=(1-u0 s G w r true)/2:=(h.split true).mass
      rw [ht,u0]
      ring
    · exact h1

theorem bias (b : Bool) : value (field s G w r) (s.imbalance b)=u0 s G w r b := by
  rw [Chart.imbalance]
  cases hs:s.sc
  · rw [if_neg (by decide),h.average hs,u0]
    change _ = 2*(∑ v, load s G w r (side b) v)-1
    rw [←h.live.sc.hw.2,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [side_load]
    push_cast;ring
  · rw [if_pos rfl,value_sub,value_scale,value_one,h.size]
    unfold u0;push_cast;rfl

omit h [Fintype V] in
theorem star_load (s : Chart) (G : SimpleGraph V) (w : V→ℝ) (r : ℕ→V)
    (b : Bool) :
    load s G w r (star b) =
      fun i=>if (Fork.mask G r i).testBit (s.mark b) then load s G w r (side b) i else 0 := by
  funext i
  simp only [load,Fork.load,s.entry _ _ (Fork.mask_lt G r i)]
  cases b <;> norm_num [Chart.mark,Chart.column,star,side] <;> split <;> simp_all
omit h in
theorem costed (b : Bool) :
    value (field s G w r) (X (cost b))=density G (load s G w r (side b)) := by
  rw [value_X]
  cases b <;> norm_num [cost,side,field,slotPair,interaction_self,density]
theorem attached (b : Bool) (hu : 0≤u0 s G w r b) :
    Attached (field s G w r) (s.axis b) G w (load s G w r (side (!b)))
      (load s G w r (side b)) (u0 s G w r b) :=
  ⟨h.live.sc.toScope,h.sel,h.split b,hu,h.balanced,h.price,h.bias b,costed b,costed (!b)⟩
end Rooted

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.price
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.size
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.bias
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.star_load
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.costed
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.attached
