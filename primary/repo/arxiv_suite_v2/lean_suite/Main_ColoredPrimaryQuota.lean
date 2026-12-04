import Main_ColoredGeoProducts
import Main_ColoredPairPrices
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem primary_quota (A : M I) (sy : symm A) (w : V I) (hw : capacities w) (S : Finset I)
    (small : value w S≤1/2) {T : ℝ} (bad : T≤beta A w) :
    let x:=value w S
    let y:=value w Sᶜ
    let t:=1/2-x
    T*y^2≤energy A (shore w S)*y^2+energy A (shore w Sᶜ)*t^2+form A (shore w S) (shore w Sᶜ)*y*t := by
  intro x y t
  let X:=shore w S
  let Y:=shore w Sᶜ
  have mx : (∑ i,X i)=x:=by simp [X,x,shore,value]
  have size (B : Finset I) : (∑ i,shore w B i)=value w B:=by simp [shore,value]
  have my : (∑ i,Y i)=y:=size Sᶜ
  have total:=congrArg (fun f : V I=>∑ i,f i) (shore_decomposition w S)
  change (∑ i,(X i+Y i))=∑ i,w i at total
  rw [sum_add_distrib,mx,my,hw.2] at total
  have y0 : 0<y:=by linarith only [small,total,show value w S=x from rfl]
  let k:=t/y
  have kn : 0≤k:=div_nonneg (sub_nonneg.mpr small) y0.le
  have ku : k≤1:=(div_le_one y0).mpr (by dsimp only [t];linarith only [total])
  have half : (fun i=>1*X i+k*Y i)∈halves w:=by
    constructor
    · intro i
      have ex:=congrFun (shore_decomposition w S) i
      change X i+Y i=w i at ex
      change 0≤1*X i+k*Y i ∧ 1*X i+k*Y i≤w i
      rw [one_mul]
      exact ⟨add_nonneg (shore_nonneg hw S i) (mul_nonneg kn (shore_nonneg hw Sᶜ i)),
        (add_le_add_left (mul_le_of_le_one_left (shore_nonneg hw Sᶜ i) ku) _).trans_eq ex⟩
    · rw [sum_add_distrib,←mul_sum,←mul_sum,mx,my,one_mul,show k*y=t from div_mul_cancel₀ _ y0.ne']
      dsimp only [t];ring
  have fee:=bad.trans (beta_le hw half)
  change T≤R4Rounding.cost A (fun i=>1*X i+k*Y i) at fee
  rw [R4Rounding.splitCost A sy X Y 1 k] at fee
  simp only [one_pow,one_mul] at fee
  change T≤energy A X+k^2*energy A Y+k*form A X Y at fee
  have bill:=mul_le_mul_of_nonneg_right fee (sq_nonneg y)
  have pay : (energy A X+k^2*energy A Y+k*form A X Y)*y^2=energy A X*y^2+energy A Y*t^2+form A X Y*y*t:=by
    dsimp only [k];field_simp;ring
  exact bill.trans_eq pay

theorem flagged_primary_quota (A : M I) (sy : symm A) (w : V I) (hw : capacities w) (S : Finset I)
    (small : value w S≤1/2) {T : ℝ} (bad : T≤beta A w) (mark : V (I×I)) (non : ∀ p,0≤mark p) :
    let y:=memberPay Sᶜ
    let t i:=1/2-memberPay S i
    let xx:=diagPrice A S
    let yy:=diagPrice A Sᶜ
    let xy:=geoSample A S .crossing
    let term (u : Fin 6→I):=((xx (u 0,u 1)-T)*y (u 2)*y (u 3)+
      yy (u 0,u 1)*t (u 2)*t (u 3)+xy (u 0,u 1)*y (u 2)*t (u 3))*mark (u 4,u 5)
    0≤average (sample w 6) term := by
  intro y t xx yy xy term
  let π:=productLaw w w
  let term₁:=fun (f g : V (I×I)) (u : Fin 6→I)=>f (u 0,u 1)*g (u 2,u 3)*mark (u 4,u 5)
  let a:=fun p=>xx p-T
  have idn : term=(term₁ a (independentProduct y y)+term₁ yy (independentProduct t t))+term₁ xy (independentProduct y t):=by
    funext u;dsimp only [term,term₁,a,independentProduct,Pi.add_apply];ring
  have size (B : Finset I) : average w (memberPay B)=value w B:=by simp [average,memberPay,value,mul_ite]
  have Y : average w y=value w Sᶜ:=size Sᶜ
  have X : average w (memberPay S)=value w S:=by simp [average,memberPay,value,mul_ite]
  have Tm : average w t=1/2-value w S:=by
    change average w ((fun _=>1/2)-memberPay S)=_
    rw [map_sub,avg_constant w hw,X]
  have ex : average π a=energy A (shore w S)-T:=by
    change average π (diagPrice A S-(fun _=>T))=_
    rw [map_sub,diag_price_mean,avg_constant π (product_probability hw hw)]
  have ey : average π yy=energy A (shore w Sᶜ):=diag_price_mean A w Sᶜ
  have ec : average π xy=form A (shore w S) (shore w Sᶜ):=geo_mean A sy w hw S .crossing
  have mark0 : 0≤average π mark:=sum_nonneg (fun p _=>mul_nonneg ((product_probability hw hw).1 p) (non p))
  rw [idn,map_add,map_add]
  simp only [term₁,triple_factor,independent_mean,Y,Tm,ex,ey,ec]
  change (average π a)*_*(average π mark)+(average π yy)*_*(average π mark)+(average π xy)*_*(average π mark)≥0
  rw [ex,ey,ec]
  have bound:=primary_quota A sy w hw S small bad
  dsimp only at bound
  nlinarith only [mul_nonneg (sub_nonneg.mpr bound) mark0]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.primary_quota
#print axioms SparseHalfSuite.ColoredCuts.flagged_primary_quota
