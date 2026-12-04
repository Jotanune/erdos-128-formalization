import Main_ColoredCubicSampling
import Main_ColoredFeatureOrbit
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing
noncomputable section

def cubicMask (a : ColourSix) (first second : Bool) (p : Fin 6×Fin 6) : ℝ :=
  if a.1 p.1=first ∧ a.1 p.2=second then bit (a.2 p.1 p.2) else 0
def cubicFeature (other : Bool) (T : ℝ) (a : ColourSix) :=
  let X i:=bit (a.1 i)
  let Y i:=bit (!a.1 i)
  cubicTest other (cubicMask a (!other) (!other)) (cubicMask a true false) Y (Y-X) T id

variable {I : Type} [Fintype I] [DecidableEq I]
theorem observed_cubic (E : I→I→Prop) [DecidableRel E] (S : Finset I) (z : Fin 6→I) (other : Bool) (T : ℝ) :
    let A:=matrixOf E
    let B:=if other then Sᶜ else S
    cubicFeature other T (observation E S z)=cubicTest other (pairSame A B B) (pairSame A S Sᶜ)
      (memberPay Sᶜ) (memberPay Sᶜ-memberPay S) T z := by
  intro A B
  let a:=observation E S z
  have mask (c d : Bool) (p : Fin 6×Fin 6) : cubicMask a c d p=
      pairSame A (if c then S else Sᶜ) (if d then S else Sᶜ) (z p.1,z p.2) := by
    cases c <;> cases d <;> by_cases i : z p.1∈S <;> by_cases j : z p.2∈S <;> by_cases e : E (z p.1) (z p.2) <;>
      simp [cubicMask,a,observation,pairSame,A,matrixOf,bit,i,j,e]
  have x (i : Fin 6):bit (a.1 i)=memberPay S (z i):=by by_cases h : z i∈S <;> simp [a,observation,bit,memberPay,h]
  have y (i : Fin 6):bit (!a.1 i)=memberPay Sᶜ (z i):=by by_cases h : z i∈S <;> simp [a,observation,bit,memberPay,h]
  change cubicFeature other T a=_
  cases other <;> simp only [cubicFeature,cubicTest,pairSite,Pi.add_apply,Pi.sub_apply,id_eq,Bool.not_false,Bool.not_true,
    ite_true,ite_false,Bool.false_eq_true,mask,x,y,B,Prod.fst,Prod.snd]

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.observed_cubic
