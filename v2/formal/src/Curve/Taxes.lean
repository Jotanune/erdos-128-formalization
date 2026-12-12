import Curve.UseReserve

/- Remaining linked and rational-profile square factors. -/
namespace L128.Curve.Reserve
open Erdos128 Universal Universal.Price
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w I D : V → ℝ}
variable {u k k' g s : ℝ}

theorem rational_square (hu : 0 ≤ u) (hu' : u ≤ 1) (hk : 0 ≤ k) (hle : k ≤ k')
    (hg : u^2*(4*(23/1000)/(1+k*u)) ≤ g) (f h : ℝ) :
    let a := 4*(23/1000)/(1+k')
    let b := 4*(23/1000)-a
    0 ≤ (g-a*u^2)*f^2+b*(1-u)*h*((1+k'*u)*h-2*u*f) := by
  let a := 4*(23/1000)/(1+k')
  let b := 4*(23/1000)-a
  have hp := hk.trans hle
  have hd : 0 < 1+k'*u := by positivity
  have ha : (1+k')*a=4*(23/1000) := mul_div_cancel₀ _ (show 0 < 1+k' by positivity).ne'
  have hb : 0 ≤ b := by
    have hc : 0 ≤ a := by unfold a;positivity
    unfold b
    linarith only [ha,mul_nonneg hp hc]
  have hg' : u^2*(4*(23/1000)/(1+k'*u)) ≤ g := by
    exact le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (add_le_add_left (mul_le_mul_of_nonneg_right hle hu) _)) (sq_nonneg u)) hg
  rw [← mul_div_assoc,div_le_iff₀ hd] at hg'
  have he : 4*(23/1000)-a*(1+k'*u)=b*(1-u) := by
    unfold b
    linarith only [congrArg (fun z => z*u) ha]
  have hs := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hu')) (sq_nonneg (u*f-(1+k'*u)*h))
  apply le_of_mul_le_mul_left _ hd
  change _ ≤ (1+k'*u)*((g-a*u^2)*f^2+b*(1-u)*h*((1+k'*u)*h-2*u*f))
  linarith only [hs,mul_le_mul_of_nonneg_right hg' (sq_nonneg f),congrArg (fun z => z*(u*f)^2) he]

theorem heavy_square (tf : TriangleFree G) (ce : NoCheapHalf G w (23/1000))
    (h : Split w I D u) (hu : 0 ≤ u) (hu' : u ≤ 1) (hk : 1/7 ≤ k) (f t : ℝ) :
    let a := 4*(23/1000)/(1+k)
    let b := 4*(23/1000)-a
    0 ≤ (heavyGap G D u-a*u^2)*f^2+b*(1-u)*t*((1+k*u)*t-2*u*f) := by
  have he := heavy_bound tf ce h.rest h.other hu hu'
  apply rational_square hu hu' (by norm_num) hk _ f t
  rw [show 1/7*u = u/7 by ring]
  exact le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)) he

theorem light_square (sel : SelectionLaw G) (tf : TriangleFree G) (ce : NoCheapHalf G w (23/1000))
    (h : Split w I D u) (hu : 0 ≤ u) (hu' : u ≤ 1) (hk : 11/10 ≤ k) (f t : ℝ) :
    let a := 4*(23/1000)/(1+k)
    let b := 4*(23/1000)-a
    0 ≤ (lightGap G w I u-a*u^2)*f^2+b*(1-u)*t*((1+k*u)*t-2*u*f) := by
  have he := light_bound sel tf ce h hu hu'
  apply rational_square hu hu' (by norm_num) hk _ f t
  rw [show 11/10*u = 11*u/10 by ring]
  exact le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)) he

theorem left_square (sel : SelectionLaw G) (tf : TriangleFree G) (ce : NoCheapHalf G w (23/1000))
    (h : Split w I D u) (hu : 0 ≤ u) (hu' : u ≤ 1) (hs : s ≤ 117/2000) (f c : ℝ) :
    0 ≤ (lightGap G w I u-s*u^2)*f^2+u*(heavyGap G D u-(21/250)*u^2)*c*((1+u)*c-2*f) := by
  have he := heavy_bound tf ce h.rest h.other hu hu'
  have hi := linked_bound sel tf ce h hu hu'
  have hp : 0 < 1+u := by positivity
  rw [div_le_iff₀ hp] at hi
  apply tilted_square hu hp _ _ f c
  · have hh : 21/250 ≤ heavyFee u := le_max_left _ _
    linarith only [he,mul_le_mul_of_nonneg_left hh (sq_nonneg u)]
  · linarith only [hi,mul_le_mul_of_nonneg_right hs (mul_nonneg (sq_nonneg u) hp.le)]

end
end L128.Curve.Reserve
#print axioms L128.Curve.Reserve.heavy_square
#print axioms L128.Curve.Reserve.light_square
#print axioms L128.Curve.Reserve.left_square
