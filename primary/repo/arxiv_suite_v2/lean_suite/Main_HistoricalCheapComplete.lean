import Main_HistoricalCheapDouble
import Main_DensityPurchasesPhysical
import Main_HistoricalCheapMeans
import Main_HistoricalCheapLottery
import Main_HistoricalCheapReduction
open Finset R3Spectral
namespace SparseHalfSuite.CheapHistorical
open Cuts Minimum PathStructure DegreeReduction FiniteRows TraceCut
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem concentrated_exclusion (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) {w : V I} (hw : capacities w) (S : Finset I)
    (budget : insideCost (matrixOf E) w S≤3/80) (bad : 23/1000≤beta (matrixOf E) w) :
    let K:=matrixOf E
    let x:=value w S
    let y:=1-x
    let h:=1/2-x
    let X:=shore w S
    let Y:=shore w Sᶜ
    let m:=form K X Y/x
    49/125≤x → x≤2/5 → y/2-1/2500≤m → (∀ b,row K Y b≤y/2+7/25000) →
    tau-x*h/2≤energy K X → energy K X≤tau-x*h/2+11/500000 →
    cap+x*h/2-tau/x≤1/64000 → 3449/100000≤energy K Y → False := by
  intro K x y h X Y m xl xh mlow degree ul uh eps jl
  let R:=edge E
  let π i:=X i/x
  let ν i:=Y i/y
  have xp : 0<x:=by linarith
  have total : x+y=1:=by dsimp only [y];ring
  have hm : x+h=1/2:=by dsimp only [h];ring
  have yl : 3/5≤y:=by linarith
  have yp : 0<y:=by linarith
  have join:=shore_decomposition w S
  have split i : w i=X i+Y i:=(congrFun join i).symm
  have xm : (∑ i,X i)=x:=by simp [X,x,value,shore]
  have ym : (∑ i,Y i)=y:=by
    have e:=congrArg (fun f : V I=>∑ i,f i) join
    change (∑ i,(X i+Y i))=∑ i,w i at e
    rw [sum_add_distrib,hw.2,xm] at e;linarith
  have x0:=shore_nonneg hw S
  have y0:=shore_nonneg hw Sᶜ
  have p : capacities π:=⟨fun i=>div_nonneg (x0 i) xp.le,by simp only [π,div_eq_mul_inv,←sum_mul,xm,mul_inv_cancel₀ xp.ne']⟩
  have v : capacities ν:=⟨fun i=>div_nonneg (y0 i) yp.le,by simp only [ν,div_eq_mul_inv,←sum_mul,ym,mul_inv_cancel₀ yp.ne']⟩
  have Xw i : x*π i=X i:=by dsimp only [π];field_simp
  have Yw i : y*ν i=Y i:=by dsimp only [ν];field_simp
  have red i j : bit (R i j)=K i j:=edge_bit _ _
  have tr:=Deletion.matrix_triangle E sy ir tf
  have ex : form K ν X=x*m/y:=by
    have q:=DensityWindow.scale_form_right K X ν y
    rw [funext Yw,form_symm tr.symmetry X ν] at q
    change form K X Y=y*form K ν X at q
    apply (eq_div_iff yp.ne').mpr
    dsimp only [m];rw [show x*(form K X Y/x)=form K X Y by field_simp,q,mul_comm]
  have ec : energy K Y=y^2*energy K ν:=by
    have e:=R4Rounding.costScale K ν y;change energy K (fun i=>y*ν i)=_ at e;rwa [funext Yw] at e
  have xu : energy K X=x^2*energy K π:=by
    have e:=R4Rounding.costScale K π x;change energy K (fun i=>x*π i)=_ at e;rwa [funext Xw] at e
  have weighted i : y*average ν (fun j=>bit (R i j))=row K Y i := by
    rw [row_mean]
    unfold row;rw [mul_sum];apply sum_congr rfl;intro j _;rw [←Yw j,mul_left_comm]
  let L:=average π (fun a=>average ν (fun i=>bit (R a i)))
  have wl i : average π (fun a=>bit (R a i))=row K X i/x:=by
    change (∑ j,π j*bit (R j i))=row K X i/x
    apply (eq_div_iff xp.ne').mpr
    rw [sum_mul];apply sum_congr rfl;intro j _;rw [red,show K j i=K i j from tr.symmetry j i,←Xw j];ring
  have mean : y*L=m:=by
    apply (eq_div_iff xp.ne').mpr
    dsimp only [L];change (y*∑ i,π i*average ν (fun j=>bit (R i j)))*x=form K X Y
    rw [mul_sum,sum_mul];apply sum_congr rfl;intro i _
    rw [←weighted i,←Xw i];ring
  have mhigh : m≤y/2+7/25000 := by
    have f:=average_cap π p (fun i=>y*average ν (fun j=>bit (R i j))) (y/2+7/25000) (fun i _=>(weighted i).le.trans (degree i))
    rw [avg_scale] at f;exact mean ▸ f
  have adj : (fun i=>X i+y*ν i)=w := by funext i;rw [Yw,split]
  have pay : energy K Y-tau*y/x≤1/64000 := by
    have id : tau+tau*y/x=tau/x:=by dsimp only [y];field_simp;ring
    change energy K X+energy K Y≤cap at budget
    have ub : energy K Y≤cap+x*h/2-tau := calc
      energy K Y = (energy K X+energy K Y)-energy K X:=by ring
      _ ≤ cap-(tau-x*h/2):=sub_le_sub budget ul
      _ = _:=by ring
    calc
      _ ≤ (cap+x*h/2-tau)-tau*y/x:=sub_le_sub_right ub _
      _ = cap+x*h/2-tau/x:=by rw [←id];ring
      _ ≤ _:=eps
  obtain ⟨Javg,var,avW⟩:=physical_means K tr X ν x0 v xl xh total hm xm ec ex mlow mhigh pay uh (by rwa [adj])
  have lW : average ν (fun i=>average π (fun a=>bit (R a i)))=m/y:=by rwa [funext wl]
  obtain ⟨lowSign,highSign⟩:=biases π p ν v R yl mlow mhigh (fun a _=>by rw [weighted];exact degree a)
    lW (by simpa only [wl] using var)
  have miss i j (e : R i j=true) a : ¬(R a i=true ∧ R a j=true):=by
    rintro ⟨b,c⟩;exact tf a i j (of_decide_eq_true b) (of_decide_eq_true e) (sy (of_decide_eq_true c))
  have miss' i j (e : R i j=true) a : ¬(R i a=true ∧ R j a=true):=by
    rintro ⟨b,c⟩;exact tf i j a (of_decide_eq_true e) (of_decide_eq_true c) (sy (of_decide_eq_true b))
  have symmetric i j : R i j=R j i:=by
    by_cases b : E i j
    · simp [R,edge,b,sy b]
    · simp [R,edge,b,show ¬E j i from fun h=>b (sy h)]
  obtain ⟨betaw,enw⟩:=duplicated (E:=E) sy w X Y π ν p v xp.le yp.le total split Xw Yw
  have capU : x^2/2*pairSum π (fun i j=>bit (R i j))≤1511/500000:=by
    simp_rw [red,pair_energy]
    have low : 1/25≤x*h:=by rw [show h=1/2-x by linarith];nlinarith only [mul_nonneg (sub_nonneg.mpr xh) (show 0≤x-1/10 by linarith)]
    nlinarith only [xu,uh,low]
  have upper : energy K w≤3/80+x*m:=by
    have e:=R4Rounding.splitCost K tr.symmetry X Y 1 1
    change energy K (fun i=>1*X i+1*Y i)=_ at e
    simp only [one_mul,one_pow,mul_one,show (fun i=>X i+Y i)=w from join] at e
    change energy K X+energy K Y≤3/80 at budget
    have same : x*m=form K X Y:=by dsimp only [m];field_simp
    rw [same];linarith only [e,budget]
  have rh : 93/500≤pairSum ν (fun i j=>bit (R i j)):=by
    simp_rw [red,pair_energy];change 93/500≤2*energy K ν
    by_contra! no
    have cmp:=mul_lt_mul_of_pos_left no (sq_pos_of_pos yp)
    nlinarith only [cmp,jl,ec,pow_le_pow_left₀ yp.le (show y≤76/125 by linarith) 2]
  have jnorm : average π (localResidual ν R R)≤37/100000:=by
    have eq : localResidual ν R R=(fun i=>energy K (fun k=>ν k-neighborMass K ν i k)):=funext (mark_energy ν)
    rw [eq];exact Javg
  exact lottery_exclusion R R R symmetric symmetric π ν p v miss' miss xl xh total mhigh capU
    (enw.le.trans upper) mean lowSign highSign rh jnorm (betaw.ge.trans' bad)

theorem cut_three_eightieths (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) {w : V I} (hw : capacities w) (S : Finset I)
    (budget : insideCost (matrixOf E) w S≤3/80) : beta (matrixOf E) w<23/1000 := by
  by_contra! bad
  have orient (U : Finset I) (short : value w U≤1/2) (paid : insideCost (matrixOf E) w U≤cap) : False:=by
    obtain ⟨lo,hi,ml,deg,ul,uh,eps,j⟩:=reduced E sy ir tf hw U short paid bad
    exact concentrated_exclusion E sy ir tf hw U paid bad lo hi ml deg ul uh eps j
  by_cases small : value w S≤1/2
  · exact orient S small budget
  have sum:=sum_compl_add_sum S w
  rw [hw.2] at sum
  exact orient Sᶜ (by unfold value at *;linarith only [sum,lt_of_not_ge small])
    (by simpa [insideCost,add_comm] using budget)

end
end SparseHalfSuite.CheapHistorical
#print axioms SparseHalfSuite.CheapHistorical.concentrated_exclusion
#print axioms SparseHalfSuite.CheapHistorical.cut_three_eightieths
