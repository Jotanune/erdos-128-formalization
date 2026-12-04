import Main_ColoredMarkedBill
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts PentagonGluing
noncomputable section
variable {I : Type} [Fintype I]

def buyRatio (X Y B : V I) (y m k θ : ℝ) (i : I):=X i+θ*(k/y)*Y i+(1-θ)*(k/m)*B i

theorem purchase_plan (w X Y B : V I) (hw : capacities w)
    (xn : ∀ i,0≤X i) (yn : ∀ i,0≤Y i) (bn : ∀ i,0≤B i) (bySide : ∀ i,B i≤Y i)
    (unit : ∀ i,X i+Y i=1) {y m k θ : ℝ} (yval : average w Y=y) (mval : average w B=m)
    (quota : average w X+k=1/2) (yp : 0<y) (mp : 0<m) (kn : 0≤k) (ky : k≤y) (km : k≤m)
    (θ0 : 0≤θ) (θ1 : θ≤1) :
    let f i:=w i*buyRatio X Y B y m k θ i
    f∈halves w ∧ (fun i=>w i-f i)∈halves w := by
  intro f
  have t0 := sub_nonneg.mpr θ1
  have ay := div_nonneg kn yp.le
  have am := div_nonneg kn mp.le
  have bounds i : 0≤buyRatio X Y B y m k θ i ∧ buyRatio X Y B y m k θ i≤1:=by
    obtain ⟨yi,bi⟩:=And.intro (yn i) (bn i)
    have yh:=(div_le_one yp).mpr ky
    have mh:=(div_le_one mp).mpr km
    have lower:=add_nonneg (add_nonneg (xn i) (mul_nonneg (mul_nonneg θ0 ay) yi)) (mul_nonneg (mul_nonneg t0 am) bi)
    refine ⟨lower,?_⟩
    have ycap:=mul_le_mul_of_nonneg_left (mul_le_of_le_one_left yi yh) θ0
    have bcap:=mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left bi mh).trans (bySide i)) t0
    unfold buyRatio;nlinarith only [ycap,bcap,unit i]
  have fit i : 0≤f i ∧ f i≤w i:=⟨mul_nonneg (hw.1 i) (bounds i).1,mul_le_of_le_one_right (hw.1 i) (bounds i).2⟩
  have xy : (k/y)*y=k:=div_mul_cancel₀ _ yp.ne'
  have xm : (k/m)*m=k:=div_mul_cancel₀ _ mp.ne'
  have total : (∑ i,f i)=1/2:=by
    change average w (buyRatio X Y B y m k θ)=_
    have eq : buyRatio X Y B y m k θ=(X+(fun i=>θ*(k/y)*Y i))+(fun i=>(1-θ)*(k/m)*B i):=rfl
    rw [eq,map_add,map_add,avg_scale,avg_scale,yval,mval];nlinarith only [quota,congrArg (fun u : ℝ=>θ*u) xy,congrArg (fun u : ℝ=>(1-θ)*u) xm]
  refine ⟨⟨fit,total⟩,fun i=>⟨sub_nonneg.mpr (fit i).2,sub_le_self _ (fit i).1⟩,?_⟩
  rw [sum_sub_distrib,hw.2,total];norm_num
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.purchase_plan
