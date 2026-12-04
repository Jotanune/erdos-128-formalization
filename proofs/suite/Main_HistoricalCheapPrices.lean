import Main_DensityBernstein
namespace SparseHalfSuite.CheapHistorical
noncomputable section

/-- All costs count an edge once. The neighbourhood mass m is unnormalised. -/
theorem residual_price {x y h m j : ℝ} (xl : 49/125≤x) (xh : x≤2/5) (ym : x+y=1) (hm : x+h=1/2)
    (ml : y/2-1/2500≤m) (mh : m≤y/2+7/25000)
    (paid : j-(23/1000)*y/x≤1/64000) :
    let q:=h/y
    let B:=(23/1000)/y^2
    let z:=(y-m)/y
    let s:=(j/y^2-B)/q
    s-B/(z-q)≤1/1400 := by
  intro q B z s
  have xp : 0<x:=by linarith
  have yp : 3/5≤y:=by linarith
  have hp : 1/10≤h:=by linarith
  have h1 : h≤27/250:=by linarith
  have spare : 49/250-7/25000≤1/2-m:=by linarith
  have sigma : 0<1/2-m:=by linarith
  have xe : 0<x*(1/2-m):=mul_pos xp sigma
  have floor := mul_le_mul xl spare (by norm_num : (0:ℝ)≤49/250-7/25000) xp.le
  have dn : z-q=(1/2-m)/y:=by dsimp only [z,q];rw [show y=1/2+h by linarith];ring
  have y0 : 0<y:=by linarith
  have h0 : 0<h:=by linarith
  have eq : (s-B/(z-q))*(h*y)=j-(23/1000)*y/x+(2*(23/1000)*h)*(y/2-m)/(x*(1/2-m)) := by
    have one : s*(h*y)=j-23/1000 := by
      dsimp only [s,B,q];field_simp;ring
    have two : (B/(z-q))*(h*y)=(23/1000)*h/(1/2-m) := by
      rw [dn];generalize hk : 1/2-m=k at sigma ⊢;dsimp only [B];field_simp;ring
    rw [sub_mul,one,two]
    generalize hk : 1/2-m=k at sigma ⊢
    field_simp;rw [←hk,show h=1/2-x by linarith,show y=1-x by linarith];ring
  have b1:=mul_le_mul_of_nonneg_left (show y/2-m≤1/2500 by linarith) (show 0≤2*(23/1000)*h by positivity)
  have frac : (2*(23/1000)*h)*(y/2-m)/(x*(1/2-m))≤
      (2*(23/1000)*(27/250))*(1/2500)/((49/125)*(49/250-7/25000)) := by
    apply (div_le_iff₀ xe).mpr
    nlinarith only [b1,h1,floor]
  apply le_of_mul_le_mul_right (a:=h*y) _ (mul_pos h0 y0)
  rw [eq];nlinarith only [paid,frac,mul_le_mul hp yp (by norm_num : (0:ℝ)≤3/5) h0.le]

theorem price_variance {x y h m u S : ℝ} (xl : 49/125≤x) (xh : x≤2/5) (ym : x+y=1) (hm : x+h=1/2)
    (ml : y/2-1/2500≤m) (mh : m≤y/2+7/25000)
    (u1 : u≤23/1000-x*h/2+11/500000)
    (second : ((23/1000)-u)*(y-m)≤h^2*y/1400+h*x*(m-y*S)) :
    S-(m/y)^2≤1/1250 := by
  have hp : 1/10≤h:=by linarith
  have yp : 3/5≤y:=by linarith
  have xp : 0<x:=by linarith
  have h0 : 0<h:=by linarith
  have y0 : 0<y:=by linarith
  have yu : y≤76/125:=by linarith
  have hu : h≤27/250:=by linarith
  have rem : 0≤y-m:=by linarith
  have ncap : y-m≤76/250+1/2500:=by linarith
  have dev := mul_le_mul_of_nonneg_right u1 rem
  have sq := mul_le_mul (pow_le_pow_left₀ h0.le hu 2) yu y0.le (by norm_num : (0:ℝ)≤(27/250)^2)
  have dh := mul_le_mul_of_nonneg_left (show m-y/2≤7/25000 by linarith) (mul_nonneg xp.le h0.le)
  have product := mul_le_mul xh hu h0.le (by norm_num : (0:ℝ)≤2/5)
  have cover:=mul_le_mul (mul_le_mul xl hp (by norm_num : (0:ℝ)≤1/10) xp.le) yp (by norm_num : (0:ℝ)≤3/5) (mul_nonneg xp.le h0.le)
  have id : (S-(m/y)^2)*(x*h*y)=x*h*y*S-x*h*(m-y/4)-x*h*(m-y/2)^2/y := by field_simp;ring
  have pos : 0≤x*h*(m-y/2)^2/y:=by positivity
  apply le_of_mul_le_mul_right (a:=x*h*y) _ (by positivity)
  rw [id];nlinarith only [dev,second,sq,dh,product,ncap,cover,pos]

end
end SparseHalfSuite.CheapHistorical
#print axioms SparseHalfSuite.CheapHistorical.residual_price
#print axioms SparseHalfSuite.CheapHistorical.price_variance
