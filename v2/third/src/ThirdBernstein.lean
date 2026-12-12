import ThirdVega
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Rim
noncomputable section

def bern (a b c d e x y : ℝ) :=
  a*y^4+4*b*x*y^3+6*c*x^2*y^2+4*d*x^3*y+e*x^4
theorem positive {a b c d e x y : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hd : 0<d) (he : 0<e) (hx : 0≤x) (hy : 0≤y) (both : x+y=1) :
    0<bern a b c d e x y := by
  unfold bern
  rcases hx.eq_or_lt with z|p
  · have one : y=1:=by linarith
    simp [←z,one,ha]
  positivity

def polynomial (t : ℝ) :=
  144-1000*t+1400*t^2+12500*t^3/9-5000*t^4/9

theorem signs {t : ℝ} (a : 1/5≤t) (b : t≤7/25) : 0<polynomial t := by
  rcases le_total t (6/25) with early|late
  · have eq : polynomial t=bern (92/9) (329/45) (124/25) (398/125) (1248/625)
        (25*t-5) (6-25*t):=by
      unfold polynomial bern
      ring
    rw [eq]
    exact positive (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) (by linarith) (by ring)
  · have eq : polynomial t=bern (1248/625) (506/625) (132/625) (1211/5625) (1564/1875)
        (25*t-6) (7-25*t):=by
      unfold polynomial bern
      ring
    rw [eq]
    exact positive (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) (by linarith) (by ring)

def threshold (t : ℝ):=2/(25*t)-t/9
def upper (t c : ℝ):=c*(1+3*(1-t)/2-9*c/2)

theorem polynomial_margin {t : ℝ} (pos : 0<t) :
    polynomial t=5000*t^2*(6/25-upper t (threshold t)) := by
  unfold polynomial upper threshold
  field_simp
  ring

theorem threshold_high {t : ℝ} (a : 1/5≤t) (b : t≤7/25) : 1/4<threshold t := by
  have large : 2/7≤2/(25*t):=by
    rw [le_div_iff₀ (by linarith only [a] : 0<25*t)]
    linarith only [b]
  unfold threshold
  linarith only [large,b]

theorem strict {t c : ℝ} (a : 1/5≤t) (b : t≤7/25) :
    t^2/36+c*t/4<1/50 ∨ upper t c<6/25 := by
  have tp : 0<t:=by linarith only [a]
  rcases lt_or_ge c (threshold t) with small|large
  · left
    have pay : (threshold t+t/9)*(25*t)=2:=by
      unfold threshold
      rw [sub_add_cancel,div_mul_cancel₀ _ (by positivity)]
    nlinarith only [pay,mul_lt_mul_of_pos_right small tp]
  right
  have threshold_ok : upper t (threshold t)<6/25 := by
    have gap:=signs a b
    rw [polynomial_margin tp] at gap
    exact sub_pos.mp (pos_of_mul_pos_right gap (by positivity))
  apply lt_of_le_of_lt _ threshold_ok
  have drop : 0≤9*(c+threshold t)/2-1-3*(1-t)/2:=by
    linarith only [threshold_high a b,a,large]
  unfold upper
  nlinarith only [mul_nonneg drop (sub_nonneg.mpr large)]

end
end SparseHalfSuite.Graphon.Third.Rim
#print axioms SparseHalfSuite.Graphon.Third.Rim.positive
#print axioms SparseHalfSuite.Graphon.Third.Rim.signs
#print axioms SparseHalfSuite.Graphon.Third.Rim.polynomial_margin
#print axioms SparseHalfSuite.Graphon.Third.Rim.threshold_high
#print axioms SparseHalfSuite.Graphon.Third.Rim.strict
