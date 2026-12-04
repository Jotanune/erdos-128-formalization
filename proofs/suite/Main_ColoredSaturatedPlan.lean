import Main_ColoredMarkedBill
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts PentagonGluing
noncomputable section
variable {I : Type} [Fintype I]

def exhausted (X U R : V I) (k u r : ℝ) (i : I):=X i+U i+((k-u)/r)*R i
def exhaustedPay (X U R K : V I) (i j : I):=2*(X i+U i)*R j+R i*(K j-2*U j)

theorem exhausted_halves (w X U R : V I) (hw : capacities w) (xn : ∀ i,0≤X i) (un : ∀ i,0≤U i)
    (rn : ∀ i,0≤R i) (unit : ∀ i,X i+U i+R i=1) {u r k : ℝ} (hu : average w U=u)
    (hr : average w R=r) (quota : average w X+k=1/2) (enough : u≤k) (rp : 0<r) (rest : k-u≤r) :
    let f i:=w i*exhausted X U R k u r i
    f∈halves w ∧ (fun i=>w i-f i)∈halves w := by
  intro f
  let c:=(k-u)/r
  have c0 : 0≤c:=div_nonneg (sub_nonneg.mpr enough) rp.le
  have c1 : c≤1:=(div_le_one rp).mpr rest
  have cr : c*r=k-u:=div_mul_cancel₀ _ rp.ne'
  have fit i : 0≤f i ∧ f i≤w i:=by
    have low:=add_nonneg (add_nonneg (xn i) (un i)) (mul_nonneg c0 (rn i))
    have top:=mul_le_of_le_one_left (rn i) c1
    change 0≤w i*(X i+U i+c*R i) ∧ w i*(X i+U i+c*R i)≤w i
    exact ⟨mul_nonneg (hw.1 i) low,mul_le_of_le_one_right (hw.1 i) (by linarith only [unit i,top])⟩
  have paid : (∑ i,f i)=1/2:=by
    change average w ((X+U)+(fun i=>c*R i))=_
    rw [map_add,map_add,avg_scale,hu,hr,cr];linarith only [quota]
  refine ⟨⟨fit,paid⟩,fun i=>⟨sub_nonneg.mpr (fit i).2,sub_le_self _ (fit i).1⟩,?_⟩
  rw [sum_sub_distrib,hw.2,paid];norm_num

theorem exhausted_mean (w X U R K : V I) {u r k : ℝ} (hu : average w U=u)
    (hr : average w R=r) (hk : average w K=2*k) (rp : 0<r) (i : I) :
    average w (exhaustedPay X U R K i)=2*r*exhausted X U R k u r i ∧
    average w (fun j=>2*R j-exhaustedPay X U R K i j)=2*r*(1-exhausted X U R k u r i) := by
  have paid : average w (exhaustedPay X U R K i)=2*r*exhausted X U R k u r i:=by
    have expr : exhaustedPay X U R K i =
        (fun j=>2*(X i+U i)*R j)+(fun j=>R i*((K-(fun t=>2*U t)) j)):=rfl
    rw [expr,map_add,avg_scale,avg_scale,map_sub,avg_scale,hu,hr,hk];unfold exhausted;field_simp;ring
  refine ⟨paid,?_⟩
  change average w ((fun j=>2*R j)-exhaustedPay X U R K i)=_
  rw [map_sub,avg_scale,hr,paid];ring

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.exhausted_halves
#print axioms SparseHalfSuite.ColoredCuts.exhausted_mean
