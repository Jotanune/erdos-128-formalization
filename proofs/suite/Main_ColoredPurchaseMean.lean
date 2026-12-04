import Main_ColoredPurchasePlan
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts PentagonGluing
noncomputable section
variable {I : Type} [Fintype I]

def markedDen (Y B : V I) (e : I×I):=Y e.1*B e.2
def markedPay (X Y B : V I) (h : ℝ) (i : I) (e : I×I):=
  4*X i*markedDen Y B e+h*Y i*((Y e.1-X e.1)*B e.2)+(2-h)*B i*((Y e.1-X e.1)*Y e.2)
def opposingPay (Y B : V I) (F : I→I×I→ℝ) (i : I) (e : I×I):=4*markedDen Y B e-F i e

theorem marked_payment_mean (w X Y B : V I) {y m k : ℝ} (yval : average w Y=y) (mval : average w B=m)
    (diff : y-average w X=2*k) (yp : 0<y) (mp : 0<m) (h : ℝ) (i : I) :
    let π:=productLaw w w
    let d:=average π (markedDen Y B)
    let f:=buyRatio X Y B y m k (h/2) i
    average π (markedPay X Y B h i)=4*d*f ∧ average π (opposingPay Y B (markedPay X Y B h) i)=4*d*(1-f) := by
  intro π d f
  let K:=Y-X
  have kd : average w K=2*k:=by change average w (Y-X)=_;rw [map_sub,yval,diff]
  have den : d=y*m:=by change average (productLaw w w) (fun e=>Y e.1*B e.2)=_;rw [product_separable,yval,mval]
  have pay : average π (markedPay X Y B h i)=4*d*f:=by
    let p:=fun e : I×I=>K e.1*B e.2
    let q:=fun e : I×I=>K e.1*Y e.2
    have factors : average π p=(2*k)*m ∧ average π q=(2*k)*y:=by
      constructor
      · change average (productLaw w w) (fun e=>K e.1*B e.2)=_;rw [product_separable,kd,mval]
      · change average (productLaw w w) (fun e=>K e.1*Y e.2)=_;rw [product_separable,kd,yval]
    have eq : markedPay X Y B h i=((fun e=>4*X i*markedDen Y B e)+(fun e=>h*Y i*p e))+(fun e=>(2-h)*B i*q e):=rfl
    rw [eq,map_add,map_add,avg_scale,avg_scale,avg_scale,factors.1,factors.2]
    change 4*X i*d+_+_=4*d*f
    rw [den];dsimp only [f,buyRatio];field_simp;ring
  refine ⟨pay,?_⟩
  have ex : opposingPay Y B (markedPay X Y B h) i=(fun e=>4*markedDen Y B e)-markedPay X Y B h i:=rfl
  rw [ex,map_sub,avg_scale,pay];change 4*d-4*d*f=4*d*(1-f);ring

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.marked_payment_mean
