import Main_ColoredReferenceOrbit
import Main_ColoredRootDraw
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

def wedgeFeature (inside : Bool) (a : ColourSix) : ℝ :=
  if a.1 0=false ∧ a.1 1=(!inside) ∧ a.1 2=true ∧ a.2 0 1=true ∧ a.2 0 2=true then 1 else 0

theorem wedge_row_mean (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w) (inside : Bool)
    (key : (Fin 6→I)→K) (rep : K→ColourSix)
    (model : ∀ z,∃ s,observation E S z=renameSix (rep (key z)) s) :
    let A:=matrixOf E
    let B:=if inside then Sᶜ else S
    average (typeMass (sample w 6) key) (fun d=>featureMean (wedgeFeature inside) (rep d))=
    ∑ i,shore w Sᶜ i*row A (shore w B) i*row A (shore w S) i := by
  intro A B
  let f (H : Finset I) i j : ℝ:=if j∈H ∧ E i j then 1 else 0
  have mean (H : Finset I) (i : I) : average w (f H i)=row A (shore w H) i:=by
    apply sum_congr rfl;intro j _
    by_cases h : j∈H <;> by_cases e : E i j <;> simp [f,A,shore,matrixOf,h,e]
  let a i (_ : I):=memberPay Sᶜ i
  have point (u : Fin 6→I) : wedgeFeature inside (observation E S u)=a (u 0) (u 3)*f B (u 0) (u 1)*f S (u 0) (u 2):=by
    cases inside <;> by_cases i:u 0∈S <;> by_cases j:u 1∈S <;> by_cases k:u 2∈S <;>
      by_cases e:E (u 0) (u 1) <;> by_cases g:E (u 0) (u 2) <;> simp [wedgeFeature,observation,a,memberPay,f,B,i,j,k,e,g]
  rw [feature_transfer E S w key rep model]
  simp_rw [point]
  rw [root_pair_integration w hw a (f B) (f S)]
  have first (i : I) : average w (a i)=memberPay Sᶜ i:=avg_constant w hw _
  simp_rw [first,mean]
  apply sum_congr rfl;intro i _
  by_cases h : i∈S <;> simp [memberPay,shore,h,mul_assoc]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.wedge_row_mean
