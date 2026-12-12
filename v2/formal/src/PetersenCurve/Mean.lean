import PetersenCurve.Tangent

namespace L128.PetersenCurve
open Erdos128 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y : V → ℝ} {x y T r : ℝ}

theorem mass_pos {U : V → ℝ} (p : 0 < ∑ i,U i) : ∃ v,0<U v := by
  by_contra! n
  exact not_lt.mpr (sum_nonpos fun v _=>n v) p

theorem at_mean (G : SimpleGraph V) (d : Sides w X Y x y) (hx : 0<x) :
    ∃ v, interaction G X Y/x ≤ weightedDegree G Y v := by
  obtain ⟨i,-⟩ := mass_pos (U:=X) (by rw [d.first]; exact hx)
  obtain ⟨v,-,hv⟩ := exists_max_image (univ : Finset V) (weightedDegree G Y)
    ⟨i,mem_univ i⟩
  refine ⟨v,(div_le_iff₀ hx).mpr ?_⟩
  rw [interaction_symm,interaction_eq_degree_sum,←d.first,mul_comm (weightedDegree G Y v),sum_mul]
  exact sum_le_sum fun u _=>mul_le_mul_of_nonneg_left (hv u (mem_univ _)) (d.left u)

theorem mean_tangent (tf : TriangleFree G) (hw : Normalized w)
    (hNo : NoCheapHalf G w T) (hT : 0<T)
    (d : Sides w X Y x y) (hx : 0<x) (hu : x<1/2) :
    line x y (1/2-x) (interaction G X Y/x) T ≤ x^2*energy G Y ∧
    line x y (1/2-x) (interaction G X Y/x) T ≤
      x^2*(y*(energy G X + energy G Y)+(1/2-x)*interaction G X Y) := by
  obtain ⟨v,hv⟩ := at_mean G d hx
  have P := tangent hw hNo hT d hx hu (neigh_split tf d.right d.second v)
  have L : line x y (1/2-x) (interaction G X Y/x) T ≤
      line x y (1/2-x) (weightedDegree G Y v) T :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub hv le_rfl) (by positivity))
  exact ⟨L.trans P.1,L.trans P.2⟩

theorem start_data :
    16/41 < start ∧ start < 2/5 ∧ 4*start^2+start=1 := by
  have hn := Real.sqrt_nonneg 17
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  unfold start
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    nlinarith only [h,hn,hs]
  · by_contra! h
    nlinarith only [h,hs]
  · linarith only [hs]

theorem height_pos (hr : start ≤ r) (hu : r<1/2) : 0 < height r := by
  have h := start_data.1.trans_le hr
  exact half_pos (mul_pos (by linarith) (sub_pos.mpr hu))

theorem domain (hw : Normalized w) (hr : start ≤ r) (hu : r<1/2)
    (hNo : NoCheapHalf G w (height r)) (d : Sides w X Y x y)
    (hxy : x≤y) (hc : energy G X+energy G Y ≤ budget r) :
    3/8 < x ∧ x < 1/2 := by
  have hy := d.xy hw
  have hj := d.scaled hNo (by linarith)
  have hq := energy_nonneg G d.left
  have hh := height_pos hr hu
  have h := start_data.1.trans_le hr
  constructor
  · by_contra! h₁
    have hs : 25/16 ≤ 4*y^2 := by nlinarith [show 5/8≤y by linarith]
    have he := (mul_le_mul_of_nonneg_right hs hh.le).trans hj
    have hp := mul_pos (show 0<41*r-16 by linarith) (sub_pos.mpr hu)
    unfold height at he
    unfold budget at hc
    linarith only [hp,he,hq,hc]
  · by_contra! h₂
    have hy' : y=1/2 := by linarith
    have hx' : x=1/2 := by linarith
    have hX := scale hNo d.left (fun v =>
      (le_add_of_nonneg_right (d.right v)).trans (d.join v).le) d.first h₂
    rw [hx'] at hX
    rw [hy'] at hj
    have hp := mul_pos (show 0<3*r-1 by linarith) (sub_pos.mpr hu)
    unfold height at hj hX
    unfold budget at hc
    linarith only [hp,hc,hj,hX]

end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.mean_tangent
#print axioms L128.PetersenCurve.domain

