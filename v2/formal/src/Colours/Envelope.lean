import Colours.Class

namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}

/-- Division-free lower bounds for the largest and smallest classes. -/
theorem envelope {r a b c : ℝ} (h : a+b+c=1)
    (hab : b ≤ a) (hbc : c ≤ b) (ha : a ≤ 2/5) (hc : 1/5 ≤ c)
    (hs : 25*r*((1/2-a)*(1/2-b)) ≥ (1-a)*(1/2-b)+c*(1/2-a)) :
    1-a ≤ 50*r*a*(1/2-a) ∧ 1+3*c ≤ 25*r*c := by
  have H : c = 1-a-b := by linarith
  subst c
  have p : 0<1/2-a := by linarith
  have q : 0<1/2-b := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ q
    linarith only [mul_le_mul_of_nonneg_left hs (by linarith : 0≤a),
      mul_nonneg (sub_nonneg.mpr hbc) (sq_nonneg (1/2-a))]
  · apply le_of_mul_le_mul_left _ (mul_pos p q)
    have hgap : 0≤ (1/2-b)-2*(1/2-a)*(1-a-b) := by
      linarith only [hab,mul_nonneg p.le (by linarith : 0 ≤ 1-2*(1-a-b))]
    linarith only [mul_nonneg (sub_nonneg.mpr hab) hgap,
      mul_le_mul_of_nonneg_left hs (by linarith : 0≤1-a-b)]

theorem class_interval {r a c : ℝ} (hr : r ≤ ceiling)
    (ha : 1/3≤a) (ht : a ≤ 2/5) (hc : 1/5≤c)
    (hp : 1-a ≤ 50*r*a*(1/2-a)) (hq : 1+3*c ≤ 25*r*c) :
    lower ≤ c ∧ a ≤ upper ∧ 9*a-3 ≤ 25*r-6 ∧ 3-9*c ≤ 25*r-6 := by
  have hap : 0 < a*(1/2-a) := mul_pos (by linarith) (by linarith)
  have hcp : 0 < c := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · have H := mul_le_mul_of_nonneg_right hr hcp.le
    unfold ceiling at H
    unfold lower
    linarith only [H,hq]
  · have H := mul_le_mul_of_nonneg_right hr hap.le
    unfold ceiling at H
    unfold upper
    by_contra! h
    linarith only [h,hp,H,sq_nonneg (a-8537/25000)]
  · apply le_of_mul_le_mul_left _ hap
    have H : 0 ≤ 6*(a-1/4)-9*a*(1/2-a) := by
      linarith only [ha,mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0≤a-1/6)]
    linarith only [hp,mul_nonneg (sub_nonneg.mpr ha) H]
  · apply le_of_mul_le_mul_left _ hcp
    linarith only [hq,sq_nonneg (3*c-1)]

theorem sort_colours (x : Fin 3 → ℝ) :
    ∃ i j k, Suite i j k ∧ x j ≤ x i ∧ x k ≤ x j := by
  rcases le_total (x 1) (x 0) with h|h
  · rcases le_total (x 2) (x 1) with g|g
    · exact ⟨0,1,2,by unfold Suite;decide,h,g⟩
    rcases le_total (x 2) (x 0) with a|a
    · exact ⟨0,2,1,by unfold Suite;decide,a,g⟩
    · exact ⟨2,0,1,by unfold Suite;decide,a,h⟩
  · rcases le_total (x 2) (x 0) with g|g
    · exact ⟨1,0,2,by unfold Suite;decide,h,g⟩
    rcases le_total (x 2) (x 1) with a|a
    · exact ⟨1,2,0,by unfold Suite;decide,a,g⟩
    · exact ⟨2,1,0,by unfold Suite;decide,a,h⟩

end
end L128.Colours
#print axioms L128.Colours.envelope
#print axioms L128.Colours.class_interval
