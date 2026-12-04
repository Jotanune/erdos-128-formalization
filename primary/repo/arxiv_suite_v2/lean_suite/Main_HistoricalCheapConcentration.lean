import Main_HistoricalCheapRange
namespace SparseHalfSuite.CheapHistorical
noncomputable section
set_option maxHeartbeats 1500000

/-- Two tangent inequalities on the very same largest neighbourhood. -/
theorem concentration {x a m j u : ℝ} (low : 3/8≤x) (high : x<1/2) (short : a<1/2)
    (mm : m≤a) (paid : u+j≤cap) (restore : tau≤u+x*(1/2-x)/2)
    (pure : 2*tau*(1-x+(1/2-x)+(1/2-x)^2/(1/2-a))≤j)
    (mixed : 2*tau*(1-x+(1/2-x)+(1/2-x)^2/(1/2-a))≤(1-x)*cap+(1/2-x)*x*m)
    (second : tau*(1+(1/2-x)/(1/2-a))≤j) :
    49/125≤x ∧ x≤2/5 ∧ (1-x)/2-1/2500≤m ∧ a≤(1-x)/2+7/25000 ∧
    u≤tau-x*(1/2-x)/2+11/500000 ∧ cap+x*(1/2-x)/2-tau/x≤1/64000 ∧ 3449/100000≤j := by
  let h:=1/2-x
  let y:=1-x
  let e:=cap+x*h/2-tau/x
  let s:=tau*y/x
  let b:=8*tau*h^2/x^2
  let c:=4*tau*h/x^2
  let D:=a-y/2
  let d:=m-y/2
  let u0:=tau-x*h/2
  have xp : 0<x := by linarith
  have yp : 0<y := by dsimp [y];linarith
  have hp : 0<h := by dsimp [h];linarith
  have bp : 0<b := by dsimp [b,tau];positivity
  have cp : 0<c := by dsimp [c,tau];positivity
  have dD : d≤D := by dsimp [d,D];linarith only [mm]
  have sp : 0<1/2-a := by linarith
  have tangent : s+b*D≤2*tau*(y+h+h^2/(1/2-a)) := by
    have old:=Cuts.trace_tangent xp short
    dsimp only at old
    dsimp only [s,b,D,y,h,tau]
    convert mul_le_mul_of_nonneg_left old (by norm_num : (0:ℝ)≤23/20) using 1 <;> ring
  have square : tau*(1+h/(1/2-a))-(s+c*D)=4*tau*h*D^2/(x^2*(1/2-a)) := by
    dsimp only [h,s,c,D,y]
    generalize eq : (1/2:ℝ)-a=t at sp ⊢
    field_simp [xp.ne',sp.ne'];rw [←eq];ring
  have tg2 : s+c*D≤tau*(1+h/(1/2-a)) := by
    linarith only [square,show 0≤4*tau*h*D^2/(x^2*(1/2-a)) by positivity]
  change 2*tau*(y+h+h^2/(1/2-a))≤j at pure
  change 2*tau*(y+h+h^2/(1/2-a))≤y*cap+h*x*m at mixed
  change tau*(1+h/(1/2-a))≤j at second
  have umin : u0≤u := by change tau≤u+x*h/2 at restore;dsimp only [u0];linarith only [restore]
  have id1 : cap-u0=s+e := by dsimp [u0,s,e,h,y];field_simp;ring
  have id2 : y*cap+h*x*m-s=y*e+h*x*d := by dsimp [s,e,h,y,d];field_simp;ring
  have bD : b*D≤e := by linarith only [tangent,pure,paid,umin,id1]
  have cD : c*D≤e := by linarith only [tg2,second,paid,umin,id1]
  have bd : -y*e≤(h*x-b)*d := by
    have le := (add_le_add_left (mul_le_mul_of_nonneg_left dD bp.le) s).trans (tangent.trans mixed)
    calc
      -y*e ≤ h*x*d-b*d := by linarith only [id2,le]
      _ = _ := by ring
  have grow : 0<h*x-b := by
    have cub:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/8) low 3
    have p : 8*tau*h<x^3 := by dsimp [tau,h];linarith only [cub,low]
    have q:=mul_lt_mul_of_pos_left p hp
    dsimp [b];apply sub_pos.mpr;apply (div_lt_iff₀ (sq_pos_of_pos xp)).mpr;nlinarith only [q]
  have e0 : 0≤e := by
    by_contra! no
    have Dneg:=neg_of_mul_neg_right (bD.trans_lt no) bp.le
    have want:=mul_nonpos_of_nonneg_of_nonpos grow.le (dD.trans Dneg.le)
    have opp:=mul_pos_of_neg_of_neg (neg_neg_of_pos yp) no
    linarith only [bd,want,opp]
  have factor : 2*x*e=(2/5-x)*(x^2-x/10-23/200) := by dsimp [e,h,tau,cap];field_simp;ring
  have eq0:=mul_nonneg (show 0≤2*x by positivity) e0
  have qdiff (t : ℝ) : x^2-x/10-23/200=(x-t)*(x+t-1/10)+(t^2-t/10-23/200) := by ring
  have xmax : x≤2/5 := by
    by_contra! far
    have poly : 0<x^2-x/10-23/200 := by
      nlinarith only [qdiff (2/5),mul_nonneg (sub_nonneg.mpr far.le) (show 0≤x+2/5-1/10 by linarith)]
    have neg:=mul_neg_of_neg_of_pos (sub_neg.mpr far) poly
    linarith only [eq0,factor,neg]
  have xmin : 3921/10000≤x := by
    by_contra! far
    have poly : x^2-x/10-23/200<0 := by
      nlinarith only [qdiff (3921/10000),mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr far.le) (show 0≤x+3921/10000-1/10 by linarith)]
    have neg:=mul_neg_of_pos_of_neg (show 0<2/5-x by linarith) poly
    linarith only [eq0,factor,neg]
  have etop : e≤1/64000 := by
    have lhs:=mul_nonneg (sub_nonneg.mpr xmin) (show 0≤2*x-(x+3921/10000-1/10) by linarith)
    have pol : x^2-x/10-23/200≤(x-3921/10000)*(2*x) := by nlinarith only [qdiff (3921/10000),lhs]
    have top:=mul_le_mul_of_nonneg_left pol (sub_nonneg.mpr xmax)
    have small : (2/5-x)*(x-3921/10000)≤1/64000 := by nlinarith only [sq_nonneg (x-(2/5+3921/10000)/2)]
    have bound:=mul_le_mul_of_nonneg_right small (show 0≤2*x by positivity)
    apply le_of_mul_le_mul_left (a:=2*x) _ (by positivity)
    nlinarith only [bound,top,factor]
  have xlo : 49/125≤x := by linarith
  have hlo : 1/10≤h := by dsimp [h];linarith
  have hup : h≤27/250 := by dsimp [h];linarith
  have yup : y≤76/125 := by dsimp [y];linarith
  have bcap : b≤7/500 := by
    apply (div_le_iff₀ (sq_pos_of_pos xp)).mpr
    have p:=pow_le_pow_left₀ hp.le hup 2
    have q:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤49/125) xlo 2
    dsimp [tau];linarith only [p,q]
  have cmin : 23/400≤c := by
    apply (le_div_iff₀ (sq_pos_of_pos xp)).mpr
    have q:=pow_le_pow_left₀ xp.le xmax 2
    dsimp [tau];linarith only [q,hlo]
  have du : D≤7/25000 := by
    by_contra! no
    have t:=mul_le_mul_of_nonneg_right cmin (show 0≤D by linarith)
    linarith only [no,t,cD,etop]
  have gap : 49/1250-7/500≤h*x-b := by
    have prod:=mul_le_mul hlo xlo (by norm_num : (0:ℝ)≤49/125) hp.le
    linarith only [prod,bcap]
  have dl : -(1/2500)≤d := by
    by_contra! no
    have vv:=mul_le_mul (show y≤76/125 from yup) etop e0 (by norm_num)
    have qq:=mul_le_mul_of_nonpos_right gap (show d≤0 by linarith)
    linarith only [vv,qq,bd,no]
  have negprod : -(7/500)/2500≤b*D := by
    have k:=mul_le_mul_of_nonneg_left (dl.trans dD) bp.le
    linarith only [k,bcap]
  have floor : (3/2)*tau≤s := by
    apply (le_div_iff₀ xp).mpr
    dsimp [y,tau];linarith only [xmax]
  refine ⟨xlo,xmax,?_,?_,?_,etop,?_⟩
  · change y/2-1/2500≤m;dsimp [d] at dl;linarith
  · change a≤y/2+7/25000;dsimp [D] at du;linarith
  · change u≤u0+11/500000;linarith only [tangent,pure,paid,id1,etop,negprod]
  · dsimp [tau] at floor;linarith only [floor,tangent,pure,negprod]

end
end SparseHalfSuite.CheapHistorical
#print axioms SparseHalfSuite.CheapHistorical.concentration
