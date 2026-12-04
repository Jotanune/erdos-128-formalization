import Main_ColoredMarkedFeatures
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I : Type} [Fintype I]

theorem six_first_pair (w : V I) (hw : capacities w) (g : V (I×I)) :
    average (sample w 6) (fun u=>g (u 0,u 1))=average (productLaw w w) g := by
  have eq:=triple_factor w g (fun _=>1) (fun _=>1)
  simpa only [avg_constant _ (product_probability hw hw),mul_one] using eq

def markRegime (a : MarkedSix):=markedU a 0-(markedY a 1-markedX a 1)/2
theorem physical_mark_mass [DecidableEq I] (E : I→I→Prop) [DecidableRel E] (S U : Finset I) (inside : U⊆Sᶜ)
    (w : V I) (hw : capacities w) :
    average (sample w 6) (fun z=>markedU (markObservation E S U z) 0)=value w U ∧
    average (sample w 6) (fun z=>markRegime (markObservation E S U z))=value w U-(1/2-value w S) := by
  let X:=memberPay S
  let Y:=memberPay Sᶜ
  let B:=memberPay U
  have mass : average w X+average w Y=1:=by rw [←map_add,show X+Y=(fun _=>1) from funext (member_unit S),avg_constant w hw]
  have first : average (sample w 6) (fun z=>B (z 0))=average w B:=by
    rw [six_first_pair w hw (fun p=>B p.1),product_average];simp_rw [avg_constant w hw]
  have second (g : V I) : average (sample w 6) (fun z=>g (z 1))=average w g:=by
    rw [six_first_pair w hw (fun p=>g p.2),product_average];exact avg_constant w hw (average w g)
  have point (z : Fin 6→I): markRegime (markObservation E S U z)=B (z 0)-(1/2:ℝ)*(Y (z 1)-X (z 1)):=by
    obtain ⟨xx,yy,uu,_,_⟩:=observed_marks E S U inside z
    unfold markRegime;rw [xx,yy,uu];dsimp only [B,Y,X];ring
  have pt (z : Fin 6→I):markedU (markObservation E S U z) 0=B (z 0):=(observed_marks E S U inside z).2.2.1 _
  constructor
  · simp_rw [pt,first];exact member_mass w U
  · simp_rw [point]
    change average (sample w 6) ((fun z=>B (z 0))-(fun z=>(1/2:ℝ)*((Y-X) (z 1))))=_
    rw [map_sub,first,avg_scale,second,map_sub]
    change average w B-1/2*(average w Y-average w X)=_
    have bMass : average w B=value w U:=member_mass _ _
    have xMass : average w X=value w S:=member_mass _ _
    linarith only [mass,bMass,xMass]

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.six_first_pair
#print axioms SparseHalfSuite.ColoredCuts.physical_mark_mass
