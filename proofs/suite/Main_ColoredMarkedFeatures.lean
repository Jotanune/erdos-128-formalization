import Main_ColoredMarkedGeometry
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section

def markedX (a : MarkedSix) (i : Fin 6):=bit (a.1.1 i)
def markedY (a : MarkedSix) (i : Fin 6):=1-markedX a i
def markedU (a : MarkedSix) (i : Fin 6):=bit (a.2 i)
def cohort (a : MarkedSix) (chosen : Bool) (i : Fin 6):=if chosen then markedU a i else markedY a i-markedU a i
def markMatrix (a : MarkedSix) (i j : Fin 6):=bit (a.1.2 i j)
def buyFeature (chosen complement : Bool) (h T : ℝ) (a : MarkedSix):=
  let F:=markedPay (markedX a) (markedY a) (cohort a chosen) h
  let d:=markedDen (markedY a) (cohort a chosen)
  markedPurchaseRow (markMatrix a) d (if complement then opposingPay (markedY a) (cohort a chosen) F else F) T id
def saturationFeature (complement : Bool) (T : ℝ) (a : MarkedSix):=
  let R:=cohort a false
  let F:=exhaustedPay (markedX a) (markedU a) R (markedY a-markedX a)
  exhaustedRow (markMatrix a) R (if complement then fun i j=>2*R j-F i j else F) T id

variable {I : Type} [Fintype I] [DecidableEq I]
theorem observed_marks (E : I→I→Prop) [DecidableRel E] (S U : Finset I) (inside : U⊆Sᶜ) (v : Fin 6→I) :
    let a:=markObservation E S U v
    (∀ i,markedX a i=memberPay S (v i)) ∧ (∀ i,markedY a i=memberPay Sᶜ (v i)) ∧
    (∀ i,markedU a i=memberPay U (v i)) ∧ (∀ i,cohort a false i=memberPay (Sᶜ\U) (v i)) ∧
    ∀ i j,markMatrix a i j=matrixOf E (v i) (v j) := by
  intro a
  have x (i : Fin 6) : markedX a i=memberPay S (v i):=by by_cases hi : v i∈S <;> simp [markedX,a,markObservation,observation,bit,memberPay,hi]
  have u (i : Fin 6) : markedU a i=memberPay U (v i):=by by_cases hi : v i∈U <;> simp [markedU,a,markObservation,bit,memberPay,hi]
  have y (i : Fin 6) : markedY a i=memberPay Sᶜ (v i):=by unfold markedY;rw [x];linarith only [member_unit S (v i)]
  refine ⟨x,y,u,?_,?_⟩
  · intro i;change markedY a i-markedU a i=_;rw [y,u];linarith only [member_unit S (v i),marked_partition inside (v i)]
  · intro i j;by_cases edge : E (v i) (v j) <;> simp [markMatrix,a,markObservation,observation,bit,matrixOf,edge]

def cohortSites {I : Type} [Fintype I] [DecidableEq I] (S U : Finset I) (b : Bool):=if b then U else Sᶜ\U

theorem observed_purchase (E : I→I→Prop) [DecidableRel E] (S U : Finset I) (inside : U⊆Sᶜ) (chosen complement : Bool)
    (h T : ℝ) (v : Fin 6→I) :
    let X:=memberPay S
    let Y:=memberPay Sᶜ
    let B:=memberPay (cohortSites S U chosen)
    let F:=markedPay X Y B h
    buyFeature chosen complement h T (markObservation E S U v)=
    markedPurchaseRow (matrixOf E) (markedDen Y B) (if complement then opposingPay Y B F else F) T v := by
  intro X Y B F
  obtain ⟨xx,yy,uu,rr,adj⟩:=observed_marks E S U inside v
  have bs (i : Fin 6) : cohort (markObservation E S U v) chosen i=B (v i):=by
    cases chosen with
    | false => exact rr i
    | true => exact uu i
  cases complement <;> simp only [buyFeature,markedPurchaseRow,opposingPay,markedDen,markedPay,id_eq,if_true,if_false,Bool.false_eq_true,ite_false,ite_true,F,xx,yy,bs,adj];all_goals rfl

theorem observed_saturation (E : I→I→Prop) [DecidableRel E] (S U : Finset I) (inside : U⊆Sᶜ)
    (complement : Bool) (T : ℝ) (v : Fin 6→I) :
    let X:=memberPay S
    let Y:=memberPay Sᶜ
    let B:=memberPay U
    let R:=memberPay (Sᶜ\U)
    let F:=exhaustedPay X B R (Y-X)
    saturationFeature complement T (markObservation E S U v)=
      exhaustedRow (matrixOf E) R (if complement then fun i j=>2*R j-F i j else F) T v := by
  intro X Y B R F
  obtain ⟨xx,yy,uu,rr,adj⟩:=observed_marks E S U inside v
  cases complement <;> simp only [saturationFeature,exhaustedRow,exhaustedPay,id_eq,if_true,if_false,Bool.false_eq_true,ite_false,ite_true,F,Pi.sub_apply,xx,yy,uu,rr,adj];all_goals rfl
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.observed_marks
#print axioms SparseHalfSuite.ColoredCuts.observed_purchase
#print axioms SparseHalfSuite.ColoredCuts.observed_saturation
