import Projection.Deposit.Values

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

theorem marked (b : Bool) : s.mark b<4 := by
  cases b
  · exact h.limits.2.2
  · exact h.limits.2.1
theorem star_side (b : Bool) :
    load s G w r (star b)=restricted (load s G w r (side b)) (neighborSites G (r (s.mark b))) := by
  rw [star_load]
  funext v
  simp [Fork.mask_bit G r v (h.marked b),restricted,neighborSites]
theorem free_mass (hs : s.sc=false) (b : Bool) (j : ℕ) (hj : j<4) :
    value (field s G w r) (s.corner b j)=weightedDegree G (load s G w r (side b)) (r j) := by
  rw [Chart.corner,h.average hs]
  apply Finset.sum_congr rfl
  intro i _
  rw [(h.code i).2.1,side_load]
  by_cases hi:G.Adj (r j) i
  · simp [Fork.mask_bit G r i hj,hi]
  · simp [Fork.mask_bit G r i hj,hi]
omit h in
theorem arm (hs : s.sc=true) (b : Bool) :
    value (field s G w r) (s.z b)=tot s G w r (star b) := by
  cases b <;> simp only [Chart.z,Bool.false_eq_true,↓reduceIte,value_X]
  · change tot s G w r 4=_
    apply Finset.sum_congr rfl
    intro i _
    unfold Fork.load
    rw [s.entry _ _ (Fork.mask_lt G r i),s.entry _ _ (Fork.mask_lt G r i)]
    simp [Chart.column,hs,star]
  · change tot s G w r 3=_
    apply Finset.sum_congr rfl
    intro i _
    unfold Fork.load
    rw [s.entry _ _ (Fork.mask_lt G r i),s.entry _ _ (Fork.mask_lt G r i)]
    simp [Chart.column,hs,star]
omit h [Fintype V] in
theorem subtract (b : Bool) :
    load s G w r (spare b)=fun i=>load s G w r (side b) i-load s G w r (star b) i := by
  funext i
  unfold load Fork.load
  simp only [s.entry _ _ (Fork.mask_lt G r i)]
  cases b <;> norm_num [Chart.column,spare,star,side] <;> split <;> simp

theorem recognize (hs : s.sc=true) (b : Bool) :
    Realized (field s G w r) (s.face b) G w
      (load s G w r (side (!b))) (load s G w r (side b))
      (load s G w r (star b)) (load s G w r (spare b)) (u0 s G w r b) := by
  refine ⟨h.live.sc.toScope,h.size b,arm (G:=G) (w:=w) (r:=r) hs b,costed b,?_,?_,?_,?_⟩
  · cases b <;> norm_num [Chart.face,charge,value_X,field,slotPair,interaction_self,density,spare]
  · cases b <;> norm_num [Chart.face,cross,value_X,field,slotPair,spare,side]
  · have h0 := costed (s:=s) (G:=G) (r:=r) (w:=w) true
    have h1 := costed (s:=s) (G:=G) (r:=r) (w:=w) false
    simp only [cost,Bool.false_eq_true,↓reduceIte] at h0 h1
    simp only [Chart.face,value_sub,h.price,h0,h1]
    cases b <;> simp
    ring
  · have hp:=root_mark h.live.sc.tf (h.split b) (r (s.mark b))
    have he:tot s G w r (star b) = weightedDegree G (load s G w r (side b)) (r (s.mark b)) := by
      change (∑ i,load s G w r (star b) i)=_
      rw [h.star_side]
      rfl
    simp only [Chart.face,value_sub,value_scale,value_one,arm (G:=G) (w:=w) (r:=r) hs b,he]
    rw [subtract,h.star_side]
    push_cast
    exact hp
end Rooted

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.marked
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.star_side
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.free_mass
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.arm
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.subtract
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.recognize
