import Main_ColoredBooleanDegrees
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
def flagBit (p : Bool):ℤ:=if p then 1 else 0
def quotaNumerator (e c₀ c₁ c₂ c₃ : Bool):ℤ:=
  let y (c : Bool):=flagBit (!c)
  let t (c : Bool):=1-2*flagBit c
  4*flagBit (e && c₀ && c₁)*y c₂*y c₃+
    flagBit (e && !c₀ && !c₁)*t c₂*t c₃+
    2*flagBit (e && (c₀ != c₁))*y c₂*t c₃

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
theorem integer_primary_quota (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I)
    (hw : capacities w) (sy : symm (matrixOf E)) (small : value w S≤1/2) {T : ℝ}
    (bad : T≤beta (matrixOf E) w) (mark : V (I×I)) (non : ∀ p,0≤mark p):
    let c (i : I):=decide (i∈S)
    0≤average (sample w 6) (fun u=>
      (((quotaNumerator (decide (E (u 0) (u 1))) (c (u 0)) (c (u 1)) (c (u 2)) (c (u 3)):ℤ):ℝ)/8-
      T*((flagBit (!c (u 2))*flagBit (!c (u 3)):ℤ):ℝ))*mark (u 4,u 5)):=by
  intro c
  have pay:=flagged_primary_quota (matrixOf E) sy w hw S small bad mark non
  convert pay using 2
  funext u
  by_cases e:E (u 0) (u 1) <;> by_cases b₀:u 0∈S <;> by_cases b₁:u 1∈S <;>
    by_cases b₂:u 2∈S <;> by_cases b₃:u 3∈S <;>
    norm_num [c,e,b₀,b₁,b₂,b₃,quotaNumerator,flagBit,geoSample,diagPrice,pairSame,memberPay,matrixOf] <;> ring_nf <;> simp
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.integer_primary_quota
