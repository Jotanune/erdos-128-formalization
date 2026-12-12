import PetersenCurve.Mean

namespace L128.PetersenCurve
open Erdos128 L128.Bound23
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {r x y h T I A B F e d t : ℝ}

theorem forcing_coefficients (hr : start≤r) (hu : r<1/2) (hx : 3/8<x) (hv : x<1/2)
    (hh : h=1/2-x) (hy : y=1-x) (ht : t=1/2-r) :
    0 < 8*height r*h^2 ∧ 0 < h*x^3 - 8*height r*h^2 ∧
    0 < x - 4*r*h*(y+t) ∧ t*(1+r)-r^2 ≤ 0 := by
  have hn := start_data.1.trans_le hr
  have hp := height_pos hr hu
  have hh₀ : 0 < h := by linarith
  have hb : height r < 3/128 := by
    unfold height
    nlinarith only [mul_pos (show 0<r-3/8 by linarith)
      (show 0<r-1/8 by linarith)]
  refine ⟨by positivity,?_,?_,?_⟩
  · have hhh : 8*height r*h < 3/128 := by
      nlinarith only [mul_lt_mul_of_pos_left (show h<1/8 by linarith) hp,hb]
    have hxx : 27/512<x^3 := by
      have ha := pow_lt_pow_left₀ hx (by norm_num) (by decide : (3:ℕ)≠0)
      norm_num at ha
      exact ha
    have hq := mul_pos hh₀ (show 0<x^3-8*height r*h by linarith only [hhh,hxx])
    linarith only [hq]
  · have a : 4*r*h < 1/4 := by
      nlinarith only [mul_lt_mul_of_pos_right hu hh₀,show h < 1/8 by linarith]
    have b : y+t < 3/4 := by linarith
    have c := mul_lt_mul_of_pos_right a (show 0<y+t by linarith)
    linarith only [c,b,hx]
  · rw [ht]
    have hΔ := mul_nonneg (sub_nonneg.mpr hr) (show 0≤4*(r+start)+1 by
      linarith [start_data.1])
    linarith only [hΔ,start_data.2.2]

/-- Divide neither by the slope discrepancy d nor by the budget I.
    This keeps the equality case at the stationary parameter. -/
theorem squeeze (hr : start≤r) (hu : r<1/2) (hx : 3/8<x) (hv : x<1/2)
    (hh : h=1/2-x) (hy : y=1-x)
    (hA : A=x^2*budget r-height r*x*y) (hB : B=8*height r*h^2)
    (hF : F=h*x^3-B) (he : e=x*budget r+x^2*h/2-height r)
    (high : B*d≤A) (low : B*d≤x*e) (link : 0≤x*y*e+F*d) :
    x=r ∧ d=0 := by
  have h₀ : 0<x := by linarith
  have h₁ : 0<h := by linarith
  have h₂ : 0<y := by linarith
  have h₃ : 0<1/2-r := sub_pos.mpr hu
  obtain ⟨hb,hf,hp,ht⟩ := forcing_coefficients hr hu hx hv hh hy rfl
  rw [←hB] at hb hf
  rw [←hF] at hf
  rcases lt_trichotomy x r with hl|heq|hg
  · have comb : 0≤F*A+B*x*y*e := by
      linarith only [mul_nonneg hb.le link,mul_le_mul_of_nonneg_left high hf.le]
    have id : F*A+B*x*y*e=(x-r)*x^3*h*(1/2-r)/2*(x-4*r*h*(y+(1/2-r))) := by
      rw [hF,hB,hA,he,hh,hy]
      unfold height budget
      ring
    rw [id] at comb
    have ht' : 0<x^3*h*(1/2-r)/2*(x-4*r*h*(y+(1/2-r))) := by positivity
    exfalso
    linarith only [comb,mul_neg_of_neg_of_pos (sub_neg.mpr hl) ht']
  · have hz : e=0 := by
      rw [he,hh,heq];unfold height budget;ring
    have hz' : A=0 := by
      rw [hA,hy,heq];unfold height budget;ring
    rw [hz] at link
    rw [hz'] at high
    refine ⟨heq,le_antisymm ?_ ?_⟩
    · exact (mul_le_mul_left hb).mp (by simpa using high)
    · apply (mul_le_mul_left hf).mp
      simpa using link
  · have outer : (1/2-r)*(1+x)-x^2<0 := by
      have hn := start_data.1.trans_le hr
      have point := mul_neg_of_pos_of_neg (sub_pos.mpr hg)
        (show (1/2-r)-x-r<0 by linarith)
      linarith only [point,ht]
    have j : e < 0 := by
      have E : e=(x-r)*((1/2-r)*(1+x)-x^2)/2 := by
        rw [he,hh];unfold height budget;ring
      rw [E]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hg) outer) (by norm_num)
    have hd : d < 0 := by
      apply (mul_lt_mul_left hb).mp
      rw [mul_zero]
      exact lt_of_le_of_lt low (mul_neg_of_pos_of_neg h₀ j)
    exact False.elim (not_lt.mpr link (add_neg (mul_neg_of_pos_of_neg (mul_pos h₀ h₂) j)
        (mul_neg_of_pos_of_neg hf hd)))

end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.squeeze

