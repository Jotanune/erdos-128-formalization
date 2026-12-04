import CheapMeshInversion
namespace CheapDiscount.Mesh
open Iv

def Box.price (b:Box) (m:ℚ):Iv :=
  ((point ((1+m)/2)).sub b.c).plus ((b.y.divide b.x).times (b.mu.sub ((b.p.times (point KQ)).times b.p)))
def Box.defBudget (b:Box) (m η:ℚ):Iv :=
  (b.r.times ((point 1).sub ((point 2).times b.c))).plus
    ((point (2*η*max 0 (b.price m).h)).divide b.p)
def Box.cutBudget (b:Box) (D B S:ℚ):Iv:=
  (((b.x.sq.times ((point D).divide b.r)).times (point (1/2))).plus ((b.y.sq.times (point D)).times (point (1/2)))).plus
  (((b.x.times b.y).times (point (1+B-S))).times (point (1/4)))

theorem local_deficit (m:Model) (b:Box) (loc:Located m b) {a η:ℚ}
    (l:m.L≤(1+(a:ℝ))/2) (e:m.η≤(η:ℝ)) (px:0<b.x.l) (pz:0<b.p.l) :
    m.D≤((b.defBudget a η).h:ℝ) := by
  let c:=anchor m
  let p:=1-quota m
  have pp:0<p:=lt_of_lt_of_le (by exact_mod_cast pz) loc.p.1
  have nn:0≤(η:ℝ):=m.η0.trans e
  have top:(point ((1+a)/2)).has ((1+(a:ℝ))/2):=by simpa only [Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat] using hp ((1+a)/2)
  have ko:(point KQ).has (4*tPrice):=by simpa only [cast_KQ] using hp KQ
  have upper:=hp_add _ _ (hp_sub _ _ top loc.c) (hp_mul _ _ (hp_div _ _ loc.y loc.x px)
      (hp_sub _ _ loc.mu (hp_mul _ _ (hp_mul _ _ loc.p ko) loc.p)))
  let z:=m.L-c+(1-m.x)/m.x*(m.μ-p*(4*tPrice)*p)
  have ub:z≤((b.price a).h:ℝ):=
    (add_le_add_right (sub_le_sub_right l c) _).trans upper.2
  have pen:max 0 z≤((max 0 (b.price a).h:ℚ):ℝ):=by
    simp only [Rat.cast_max,Rat.cast_zero];exact max_le_max_left 0 ub
  have charge:=mul_le_mul e pen (le_max_left 0 z) nn
  let cost:=2*(η:ℝ)*((max 0 (b.price a).h:ℚ):ℝ)
  have num:2*m.η*max 0 z≤cost:=by dsimp only [cost];nlinarith only [charge]
  have cmp:=div_le_div_of_nonneg_right num pp.le
  have paid:=m.ceiling
  change m.D≤2*m.μ*(1-2*c)+2*m.η*max 0 z/p at paid
  have stage:=paid.trans (add_le_add_left cmp _)
  have ib:(point (2*η*max 0 (b.price a).h)).has cost:=
    by simpa only [cost,Rat.cast_mul,Rat.cast_ofNat] using hp (2*η*max 0 (b.price a).h)
  have one: (point 1).has (1:ℝ):=by norm_num [point,has]
  have two: (point 2).has (2:ℝ):=by norm_num [point,has]
  exact stage.trans (hp_add _ _ (hp_mul _ _ loc.r (hp_sub _ _ one (hp_mul _ _ two loc.c))) (hp_div _ _ ib loc.p pz)).2

theorem local_trace (m:Model) (b:Box) (loc:Located m b) {E S:ℚ}
    (cap:m.E≤(E:ℝ)) (rp:0<b.r.l) (ck:S≤0 ∨ S≤2*b.r.l-12*E/b.r.l) : (S:ℝ)≤m.S := by
  rcases ck with zero|im
  · exact (show (S:ℝ)≤0 by exact_mod_cast zero).trans m.S0
  · have u:0<(b.r.l:ℝ):=by exact_mod_cast rp
    have r0:=u.trans_le loc.r.1
    have e0:=m.E0.trans cap
    have bnd:12*m.E/(2*m.μ)≤12*(E:ℝ)/(b.r.l:ℝ):=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cap (by norm_num)) r0.le).trans (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) e0) u loc.r.1)
    have h:2*(2*m.μ)-12*m.E/(2*m.μ)≤m.S:=by
      apply le_of_mul_le_mul_left (a:=2*m.μ) _ r0
      have exactCost:(2*m.μ)*(2*(2*m.μ)-12*m.E/(2*m.μ))=2*(2*m.μ)^2-12*m.E:=by field_simp;ring
      rw [exactCost];exact m.traceFloor
    have t:(S:ℝ)≤2*(b.r.l:ℝ)-12*(E:ℝ)/(b.r.l:ℝ):=by exact_mod_cast im
    exact t.trans ((sub_le_sub (mul_le_mul_of_nonneg_left loc.r.1 (by norm_num : (0:ℝ)≤2)) bnd).trans h)

theorem final_price (m:Model) (b:Box) (loc:Located m b) {D B S:ℚ}
    (dc:m.D≤(D:ℝ)) (bc:m.B≤(B:ℝ)) (sc:(S:ℝ)≤m.S) (rp:0<b.r.l)
    (ck:(b.cutBudget D B S).h<IQ-b.loss.h) : False := by
  have positive:0<2*m.μ:=lt_of_lt_of_le (by exact_mod_cast rp) loc.r.1
  have xy:0≤m.x*(1-m.x):=mul_nonneg (by linarith only [m.xl]) (by linarith only [m.xh])
  have xpay:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right dc positive.le) (sq_nonneg m.x)
  have ypay:=mul_le_mul_of_nonneg_left dc (sq_nonneg (1-m.x))
  have cross:=mul_le_mul_of_nonneg_left (show 1+m.B-m.S≤1+(B:ℝ)-(S:ℝ) by linarith only [bc,sc]) xy
  have c:=m.minCut
  have u:m.i≤m.x^2*((D:ℝ)/(2*m.μ))/2+(1-m.x)^2*(D:ℝ)/2+m.x*(1-m.x)*(1+(B:ℝ)-(S:ℝ))/4:=by linarith only [xpay,ypay,cross,c]
  have half: (point (1/2)).has (1/2:ℝ):=by norm_num [point,has]
  have quart: (point (1/4)).has (1/4:ℝ):=by norm_num [point,has]
  have cst:(point (1+B-S)).has (1+(B:ℝ)-(S:ℝ)):=by simpa only [Rat.cast_sub,Rat.cast_add,Rat.cast_one] using hp (1+B-S)
  have o:=hp_add _ _ (hp_add _ _ (hp_mul _ _ (hp_mul _ _ (hp_sq _ loc.x) (hp_div _ _ (hp D) loc.r rp)) half)
    (hp_mul _ _ (hp_mul _ _ (hp_sq _ loc.y) (hp D)) half)) (hp_mul _ _ (hp_mul _ _ (hp_mul _ _ loc.x loc.y) cst) quart)
  have h:m.i≤((b.cutBudget D B S).h:ℝ):=u.trans (by simpa only [Box.cutBudget,div_eq_mul_inv,one_mul] using o.2)
  have low:1/25-loss m≤m.i:=m.shore.2
  have price:((b.cutBudget D B S).h:ℝ)<1/25-(b.loss.h:ℝ):=by
    have rat:(1:ℝ)/25=(IQ:ℝ):=by norm_num [IQ]
    rw [rat];exact_mod_cast ck
  linarith only [h,loc.l.2,price,low]
end CheapDiscount.Mesh
#print axioms CheapDiscount.Mesh.final_price


