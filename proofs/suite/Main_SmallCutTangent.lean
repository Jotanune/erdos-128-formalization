import Main_TraceConversion
namespace SparseHalfSuite.Cuts
noncomputable section

theorem trace_tangent {x a : ℝ} (xp : 0<x) (short : a<1/2) :
    let y := 1-x
    let h := 1/2-x
    let T : ℝ := 1/50
    T*y/x+(8*T*h^2/x^2)*(a-y/2)≤2*T*(y+h+h^2/(1/2-a)) := by
  dsimp only
  have sp : 0<1/2-a := by linarith
  have id : 2*(1/50:ℝ)*((1-x)+(1/2-x)+(1/2-x)^2/(1/2-a))-
      ((1/50)*(1-x)/x+8*(1/50)*(1/2-x)^2/x^2*(a-(1-x)/2))=
      8*(1/50)*(1/2-x)^2*(a-(1-x)/2)^2/(x^2*(1/2-a)) := by
    generalize eq : (1/2:ℝ)-a=s at sp ⊢
    field_simp [xp.ne',sp.ne'];rw [←eq];ring
  have pos : 0≤8*(1/50:ℝ)*(1/2-x)^2*(a-(1-x)/2)^2/(x^2*(1/2-a)) := by positivity
  linarith only [id,pos]

theorem small_cut_obstruction {x a m j u : ℝ} (lo : 3/8<x) (hi : x<1/2)
    (short : a<1/2) (mean : m≤a) (budget : u+j≤3/100) (u0 : 0≤u)
    (complete : 1/50≤u+x*(1/2-x)/2)
    (pure : 2*(1/50)*((1-x)+(1/2-x)+(1/2-x)^2/(1/2-a))<j)
    (mixed : 2*(1/50)*((1-x)+(1/2-x)+(1/2-x)^2/(1/2-a))<(1-x)*(3/100)+(1/2-x)*x*m) :
    False := by
  let y := 1-x
  let h := 1/2-x
  let b := 8*(1/50)*h^2/x^2
  let S := (1/50)*y/x
  let e := 3/100+x*h/2-(1/50)/x
  let D := a-y/2
  let d := m-y/2
  have xp : 0<x := by linarith
  have yp : 0<y := by dsimp [y];linarith
  have hp : 0<h := by dsimp [h];linarith
  have bpos : 0<b := by dsimp [b];positivity
  have dD : d≤D := by dsimp [d,D];linarith
  have grow : 0<h*x-b := by
    have low3 : (3/8:ℝ)^3≤x^3 := pow_le_pow_left₀ (by norm_num) lo.le 3
    have hsmall : h<1/8 := by dsimp [h];linarith
    have poly : 8*(1/50)*h<x^3 := by linarith
    have z := mul_lt_mul_of_pos_left poly hp
    dsimp [b];apply sub_pos.mpr;apply (div_lt_iff₀ (sq_pos_of_pos xp)).mpr;nlinarith only [z]
  have line := trace_tangent xp short
  change S+b*D≤_ at line
  have A : b*D<3/100-S := by linarith only [line,pure,u0,budget]
  have C : b*D<e := by
    change 1/50≤u+x*h/2 at complete
    have id : 3/100-(1/50-x*h/2)-S=e := by dsimp [h,S,y,e];field_simp;ring
    linarith only [line,pure,budget,complete,id]
  have B : -y*e<(h*x-b)*d := by
    have id : y*(3/100)+h*x*m-S=y*e+h*x*d := by dsimp [y,h,S,e,d];field_simp;ring
    have ord := mul_le_mul_of_nonneg_left dD bpos.le
    change _<y*(3/100)+h*x*m at mixed
    nlinarith only [mixed,line,id,ord]
  have fact : e= -(x-2/5)*(x^2-x/10-1/10)/(2*x) := by dsimp [e,h];field_simp;ring
  by_cases left : x≤2/5
  · have hs : (h*x-b)/20-b*y/2*(x^2-x/10-1/10)>0 := by
      have hx : 1/25≤h*x := by dsimp [h];nlinarith only [mul_nonneg (sub_nonneg.mpr left) (show 0≤x-1/10 by linarith)]
      have bSmall : b≤4/225 := by
        dsimp [b];apply (div_le_iff₀ (sq_pos_of_pos xp)).mpr
        have hcap : h≤1/8 := by dsimp [h];linarith
        nlinarith only [pow_le_pow_left₀ hp.le hcap 2,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/8) lo.le 2]
      have ys : y≤5/8 := by dsimp [y];linarith
      have poly : x^2-x/10-1/10≤1/50 := by nlinarith only [mul_nonneg (sub_nonneg.mpr left) (show 0≤x+3/10 by linarith)]
      have up := mul_le_mul_of_nonneg_left poly (show 0≤b*y/2 by positivity)
      have bys := mul_le_mul bSmall ys yp.le (by norm_num)
      nlinarith only [up,bys,hx,bSmall]
    have id : (h*x-b)*(3/100-S)+b*y*e=(x-2/5)/x*((h*x-b)/20-b*y/2*(x^2-x/10-1/10)) := by
      dsimp [y,h,S,e];field_simp;ring
    have neg := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr left) xp.le) hs.le
    have a1 := mul_lt_mul_of_pos_left A grow
    have a2 := mul_lt_mul_of_pos_left B bpos
    have o := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left dD bpos.le) grow.le
    linarith only [id,neg,a1,a2,o,show b*((h*x-b)*d)=(h*x-b)*(b*d) by ring,show b*(-y*e)= -(b*y*e) by ring]
  · have right : 2/5<x := lt_of_not_ge left
    have pos : 0<x^2-x/10-1/10 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr right.le) (show 0≤x+3/10 by linarith)]
    have en : e<0 := by rw [fact];exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr right)) pos) (by positivity)
    have Dneg : D<0 := neg_of_mul_neg_right (C.trans en) bpos.le
    have dneg := dD.trans Dneg.le
    have no := mul_nonpos_of_nonneg_of_nonpos grow.le dneg
    have low := mul_pos_of_neg_of_neg (neg_neg_of_pos yp) en
    linarith only [no,B,low]

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.trace_tangent
#print axioms SparseHalfSuite.Cuts.small_cut_obstruction
