import Main_HistoricalCheapJensen
import Main_HistoricalCheapPrices
open Finset R3Spectral
namespace SparseHalfSuite.CheapHistorical
open Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem physical_means (K : M I) (tf : R4Sphere.TF K) (X ν : V I) (x0 : ∀ i,0≤X i) (law : capacities ν)
    {x y h m j : ℝ} (xl : 49/125≤x) (xh : x≤2/5) (ym : x+y=1) (hm : x+h=1/2)
    (mx : (∑ i,X i)=x) (density : j=y^2*energy K ν)
    (cross : form K ν X=x*m/y) (ml : y/2-1/2500≤m) (mh : m≤y/2+7/25000)
    (paid : j-(23/1000)*y/x≤1/64000) (u1 : energy K X≤23/1000-x*h/2+11/500000)
    (bad : 23/1000≤beta K (fun i=>X i+y*ν i)) :
    let π (i : I):=X i/x
    let W (i : I):=row K X i/x
    let J (i : I):=energy K (fun k=>ν k-neighborMass K ν i k)
    average π J≤37/100000 ∧ average ν (fun i=>(W i)^2)-(m/y)^2≤1/1250 ∧ average ν W=m/y := by
  intro π W J
  have xp : 0<x:=by linarith
  have yp : 1/2<y:=by linarith
  have y0 : 0<y:=by linarith
  have h0 : 0<h:=by linarith
  have prob : capacities π := ⟨fun i=>div_nonneg (x0 i) xp.le,by simp only [π,div_eq_mul_inv,←sum_mul,mx,mul_inv_cancel₀ xp.ne']⟩
  let T : ℝ:=23/1000
  let u:=energy K X
  let a i:=1-row K ν i
  let F i:=J i/a i
  let z i:=form K (neighborMass K ν i) X/y
  let q:=h/y
  let B:=T/y^2
  let s:=(energy K ν-B)/q
  let V:=average ν (fun i=>(W i)^2)
  have quota : 1-1/(2*y)=q:=by dsimp only [q];field_simp;rw [show h=y-1/2 by linarith];ring
  have e i := convex_purchase_pair K tf X ν x0 law yp (by linarith only [mx,ym]) (by norm_num : (0:ℝ)<23/1000) bad i
  simp only [quota] at e
  have room i : q<a i:=(e i).1
  have each i : B≤(a i-q)*(s-F i):=(e i).2.2.2.1
  have two i : (T-u)/y^2*a i≤q^2*F i+q*(form K ν X/y-z i):=(e i).2.2.2.2
  obtain ⟨first,lin,quad⟩:=convex_purchase_averages K tf.symmetry X ν (y:=y) xp mx
  have L : average ν W=m/y := by
    change form K ν X/y=(x/y)*average ν W at lin
    rw [cross] at lin
    apply (eq_div_iff y0.ne').mpr
    apply mul_left_cancel₀ xp.ne'
    calc x*(average ν W*y)=((x/y)*average ν W)*y^2:=by field_simp;ring
         _ = x*m:=by rw [←lin];field_simp;left;ring
  have am : average π a=(y-m)/y := by
    change average π a=1-average ν W at first;rw [first,L];field_simp
  have zq : q<(y-m)/y:=(div_lt_div_iff_of_pos_right y0).mpr (by linarith)
  have pairs := mean_residuals π prob a F room am zq (by positivity : 0≤B) (by positivity : 0≤q) each
  have ecap : s-B/((y-m)/y-q)≤1/1400 := by
    have cap:=residual_price xl xh ym hm ml mh paid
    dsimp only at cap;change (energy K ν-T/y^2)/(h/y)-(T/y^2)/((y-m)/y-h/y)≤_
    rwa [show energy K ν=j/y^2 by rw [density];field_simp]
  have non : 0≤(y-m)/y:=by apply div_nonneg _ y0.le;linarith only [ym,xh,mh]
  have rem : (y-m)/y≤51/100:=(div_le_iff₀ y0).mpr (by linarith only [ml,ym,xh])
  have Jid : (fun i=>a i*F i)=J:=by
    funext i;dsimp only [F];field_simp [(lt_trans (by positivity : 0<q) (room i)).ne']
  have Jc := pairs.2.trans (mul_le_mul_of_nonneg_left ecap non)
  rw [Jid] at Jc
  refine ⟨by linarith only [Jc,rem],?_,L⟩
  have bound:=av_mono π prob (fun i _=>two i)
  have right : (fun i=>q^2*F i+q*(form K ν X/y-z i))=(fun i=>q^2*F i)+
      ((fun _=>q*(form K ν X/y))-(fun i=>q*z i)):=by funext i;simp only [Pi.add_apply,Pi.sub_apply];ring
  rw [right,map_add,map_sub,avg_constant π prob,avg_scale,avg_scale,avg_scale,am] at bound
  change average π z=(x/y)*V at quad
  rw [quad,cross] at bound
  have Fmax:=pairs.1.trans ecap
  have pay : (T-u)/y^2*((y-m)/y)≤q^2*(1/1400)+(q*(x*m/y/y)-q*(x/y*V)):=by
    linarith only [bound,mul_le_mul_of_nonneg_left Fmax (sq_nonneg q)]
  have scale:=mul_le_mul_of_nonneg_right pay (show 0≤y^3 by positivity)
  have unpack : ((T-u)/y^2*((y-m)/y))*y^3=(T-u)*(y-m):=by field_simp;left;ring
  have unpack' : (q^2*(1/1400)+(q*(x*m/y/y)-q*(x/y*V)))*y^3=h^2*y/1400+h*x*(m-y*V) := by
    dsimp only [q];field_simp;ring
  rw [unpack,unpack'] at scale
  exact price_variance xl xh ym hm ml mh u1 scale

end
end SparseHalfSuite.CheapHistorical
#print axioms SparseHalfSuite.CheapHistorical.physical_means
