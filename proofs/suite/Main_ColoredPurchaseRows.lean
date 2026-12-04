import Main_ColoredPurchaseMean
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts PentagonGluing
noncomputable section
variable {I : Type} [Fintype I]

def markedPurchaseRow (A : M I) (den : V (I×I)) (F : I→I×I→ℝ) (T : ℝ) (u : Fin 6→I):=
  A (u 0) (u 1)*F (u 0) (u 2,u 3)*F (u 1) (u 4,u 5)/32-T*(den (u 2,u 3)*den (u 4,u 5))

theorem purchase_row_nonneg (A : M I) (w : V I) (hw : capacities w) (F : I→I×I→ℝ) (den : V (I×I))
    (f : V I) (hf : f∈halves w) {T : ℝ} (bad : T≤beta A w)
    (scaled : ∀ i,w i*average (productLaw w w) (F i)=4*average (productLaw w w) den*f i) :
    0≤average (sample w 6) (markedPurchaseRow A den F T) := by
  have full:=six_physical_bill A w hw F den f hf bad scaled
  have eq (u : Fin 6→I) : A (u 0) (u 1)*F (u 0) (u 2,u 3)*F (u 1) (u 4,u 5)/2-
        (4:ℝ)^2*T*(den (u 2,u 3)*den (u 4,u 5))=16*markedPurchaseRow A den F T u:=by unfold markedPurchaseRow;ring
  simp_rw [eq,avg_scale] at full;linarith only [full]

theorem paired_purchase_rows (A : M I) (w X Y B : V I) (hw : capacities w)
    (xn : ∀ i,0≤X i) (yn : ∀ i,0≤Y i) (bn : ∀ i,0≤B i) (bySide : ∀ i,B i≤Y i)
    (unit : ∀ i,X i+Y i=1) {y m k h T : ℝ} (yval : average w Y=y) (mval : average w B=m)
    (quota : average w X+k=1/2) (yp : 0<y) (mp : 0<m) (kn : 0≤k) (ky : k≤y) (km : k≤m)
    (h0 : 0≤h) (h2 : h≤2) (bad : T≤beta A w) :
    let F:=markedPay X Y B h
    let d:=markedDen Y B
    0≤average (sample w 6) (markedPurchaseRow A d F T) ∧
    0≤average (sample w 6) (markedPurchaseRow A d (opposingPay Y B F) T) := by
  intro F d
  let f (i : I):=w i*buyRatio X Y B y m k (h/2) i
  have halves:=purchase_plan w X Y B hw xn yn bn bySide unit yval mval quota yp mp kn ky km
    (by linarith : 0≤h/2) (by linarith : h/2≤1)
  have both : average w X+average w Y=1 := by
    rw [←map_add,show X+Y=(fun _=>1) from funext unit,avg_constant w hw]
  have diff : y-average w X=2*k:=by linarith only [yval,both,quota]
  let π :=productLaw w w
  have means :=marked_payment_mean w X Y B yval mval diff yp mp h
  constructor
  · apply purchase_row_nonneg A w hw F d f halves.1 bad
    intro i;rw [(means i).1];dsimp only [f,d];ring
  · apply purchase_row_nonneg A w hw _ d (fun i=>w i-f i) halves.2 bad
    intro i;rw [(means i).2];dsimp only [f,d];ring

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.purchase_row_nonneg
#print axioms SparseHalfSuite.ColoredCuts.paired_purchase_rows
