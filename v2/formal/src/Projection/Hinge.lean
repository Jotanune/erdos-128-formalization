import Curve.Main

namespace L128.Bound23.Price.Projection
open Erdos128
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Universal Universal.Price Curve Curve.Reserve
namespace Hinge

def tangent (η r U a : ℝ) :=
  4*(23/1000)*(1-η)*U + 2*(23/1000)*η*(2*r*U-r^2*(U-2*a))
def slope (η : ℝ) := (21/250)*(1-η)
def link (k L W X : ℝ) := L-W+(k-59/1000)*X
def potential (z k Y L W X : ℝ) :=
  4*z*(Y-L*X-k*X^2)+(z*X+link k L W X)^2

theorem as_light (z k Y L W X : ℝ) :
    potential z k Y L W X =
    4*z*(Y-W*X-(59/1000)*X^2)+(z*X-link k L W X)^2 := by
  unfold potential link
  ring

variable [Fintype V] {P : V→ℝ} {d η r U a L W X z : ℝ}

theorem left (s : Scope G w) (h : Subweight w P) (hd : ∑ i,P i=(1+d)/2)
    (hn : 0≤d) (v : V) (he : 0≤η) (he' : η≤1) (r : ℝ) :
    0 ≤ density G P-2*(23/1000)-tangent η r 1 (weightedDegree G P v)*d-slope η*d^2 := by
  have hc:=complement s.hw h (y:=-d) (by linarith only [hd])
  have k : Split w (fun i=>w i-P i) P d := by
    refine ⟨hc.rest,h,fun i=>by ring,?_,hd⟩
    linarith only [hc.other]
  have hm:=root_mark s.tf k v
  have ht:=s.retained hm hn (Or.inl rfl) 1 r 0 0
  have hu:=heavy_bound s.tf s.ce h hd hn hm.ule
  have hs : (21/250)≤heavyFee d := le_max_left _ _
  have hx:= (mul_le_mul_of_nonneg_left hs (sq_nonneg d)).trans hu
  unfold heavyGap at hx
  unfold tangent slope
  linarith only [mul_nonneg he ht,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr he')]

theorem right (bcl : Selection.Partitions.{u}) (s : Scope G w) (h : Subweight w P)
    (hd : ∑ i,P i=(1+d)/2) (hn : d≤0) :
    0 ≤ density G P-2*(23/1000)-(density G w-4*(23/1000))*d-(59/1000)*d^2 := by
  have hc:=complement s.hw h (y:=-d) (by linarith only [hd])
  have hu : -d≤1 := by linarith only [hd,Finset.sum_nonneg (s:=Finset.univ) fun i _=>(h i).1]
  have hl:=light_bound (selected bcl s.tf) s.tf s.ce hc (by linarith only [hn]) hu
  have hs : (59/1000)≤lightFee (-d) := le_max_left _ _
  unfold lightGap at hl
  linarith only [hl,mul_le_mul_of_nonneg_left hs (sq_nonneg (-d))]

theorem physical (bcl : Selection.Partitions.{u}) (s : Scope G w) (h : Subweight w P)
    (hd : ∑ i,P i=(1+d)/2) (v : V) (he : 0≤η) (he' : η≤1) (hz : 0<z) (hu : 0<U)
    (hX : X=U*d) (hW : U*(density G w-4*(23/1000))≤W)
    (hL : L=tangent η r U (U*weightedDegree G P v)) :
    0 ≤ potential z (slope η) (U^2*(density G P-2*(23/1000))) L W X := by
  rcases le_total 0 d with hn|hn
  · have hb:=mul_nonneg (sq_nonneg U) (left s h hd hn v he he' r)
    rw [potential]
    apply add_nonneg _ (sq_nonneg _)
    apply mul_nonneg (by positivity)
    rw [hX,hL]
    unfold tangent at *
    linarith only [hb]
  · have hb:=mul_nonneg (sq_nonneg U) (right bcl s h hd hn)
    rw [as_light]
    apply add_nonneg _ (sq_nonneg _)
    apply mul_nonneg (by positivity)
    rw [hX]
    linarith only [hb,mul_le_mul_of_nonpos_right hW (mul_nonpos_of_nonneg_of_nonpos hu.le hn)]
end Hinge

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Hinge.as_light
#print axioms L128.Bound23.Price.Projection.Hinge.left
#print axioms L128.Bound23.Price.Projection.Hinge.right
#print axioms L128.Bound23.Price.Projection.Hinge.physical
