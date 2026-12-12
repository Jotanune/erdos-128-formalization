import Curve.Main
import Operator.Base

/- The same subweight enters the two branches. The marked heavy estimate
   is homogeneous in two independent linear forms and permits Q = 0. -/
namespace L128.Bound23.Ramp
open Erdos128 Universal Universal.Price Curve Operator
noncomputable section
set_option maxHeartbeats 1500000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w P : V → ℝ}
    {d c a : ℝ}

theorem broad (tf : TriangleFree G) (hw : Normalized w)
    (ce : NoCheapHalf G w (23/1000))
    (hp : Subweight w P) (hm : ∑ v,P v=(1+d)/2)
    (hc : c ≤ 21/250) (hd : 0 ≤ d) :
    2*(23/1000)+(4*(23/1000)+c*d)*d ≤ 2*energy G P := by
  have hu : d ≤ 1 := by
    linarith only [hm,hw.2,Finset.sum_le_sum (s:=Finset.univ) fun v _ => (hp v).2]
  have h := heavy_bound tf ce hp hm hd hu
  have h₁ : c ≤ heavyFee d := hc.trans (le_max_left _ _)
  unfold heavyGap density at h
  linarith only [h,mul_le_mul_of_nonneg_right h₁ (sq_nonneg d)]

theorem narrow (bcl : Selection.Partitions.{u}) (tf : TriangleFree G) (hw : Normalized w)
    (ce : NoCheapHalf G w (23/1000)) (hr : 59/200 ≤ density G w)
    (hp : Subweight w P) (hm : ∑ v,P v=(1+d)/2)
    (hc : c ≤ 37/500) (hd : d ≤ 0) :
    2*(23/1000)+(density G w-4*(23/1000))*d+c*d^2 ≤ 2*energy G P := by
  have hh := complement hw hp (y:=-d) (by linarith only [hm])
  have hu : -d ≤ 1 := by
    linarith only [hm,Finset.sum_nonneg (s:=Finset.univ) fun v _ => (hp v).1]
  have hx := dense_bound (Curve.selected bcl tf) tf ce hh (neg_nonneg.mpr hd) hu hr
  unfold lightGap at hx
  change _ ≤ 2*energy G P - _ + _ at hx
  linarith only [hx,mul_le_mul_of_nonneg_right hc (sq_nonneg d)]

theorem marked_square (tf : TriangleFree G)
    (ce : NoCheapHalf G w (23/1000))
    (hp : Subweight w P) (hm : ∑ v,P v=(1+d)/2)
    (v : V) (Q W : ℝ) (hd : 0 ≤ d) :
    d*(2*(23/1000)*(2*Q*W-(1-2*weightedDegree G P v)*W^2)) ≤
       Q^2*(2*energy G P-2*(23/1000)) := by
  have ha : Subweight P (restricted P (neighborSites G v)) := by
    intro u
    by_cases h : G.Adj v u <;> simp [restricted,neighborSites,h,(hp u).1]
  have hz := energy_restricted_independent G P _ (neighborhood_independent G tf v)
  have he : ∑ u, restricted P (neighborSites G v) u = weightedDegree G P v := rfl
  have hb : (0:ℝ) < 23/1000 := by norm_num
  have hh := independent_mass ce hb hp ha hz he
  have hf := retain ce hb hp ha hz he hm hd
  let m := 1-2*weightedDegree G P v
  have hm' : 0 < m := by unfold m;linarith
  have h₁ : 2*(23/1000)/m*d ≤ 2*energy G P-2*(23/1000) := by
    unfold m;linarith only [hf]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (sq_nonneg Q))
  apply le_of_mul_le_mul_left _ hm'
  change m * (d * (2*(23/1000)*(2*Q*W-m*W^2))) ≤ _
  rw [mul_left_comm m (Q^2),← mul_assoc m (2*(23/1000)/m),mul_div_cancel₀ _ hm'.ne']
  linarith only [mul_nonneg hd (sq_nonneg (Q-m*W))]

end
end L128.Bound23.Ramp
#print axioms L128.Bound23.Ramp.broad
#print axioms L128.Bound23.Ramp.narrow
#print axioms L128.Bound23.Ramp.marked_square
