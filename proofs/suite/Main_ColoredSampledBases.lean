import Main_ColoredPhysicalGates
import Main_ColoredFrozenContext
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger Minimum PentagonGluing

noncomputable def basePhysical (r:Fin 28) (j:Nat) (a:ColourSix):ℝ:=
  flagGate baseAtlas r j a*(baseValue r a:ℝ)/80000

noncomputable def markSmall {I:Type} [Fintype I] [DecidableEq I] (E:I→I→Prop) [DecidableRel E]
    (S:Finset I) (s:Fin 9) (j:Nat) {n:Nat} (u:Fin n→I):ℝ:=
  smallGate baseAtlas s j (observation E S u)

theorem mark_positive {I:Type} [Fintype I] [DecidableEq I] (E:I→I→Prop) [DecidableRel E]
    (S:Finset I) (s:Fin 9) (j:Nat) {n:Nat} (u:Fin n→I):0≤markSmall E S s j u:=
  gate_nonnegative baseAtlas s j _

theorem bool_iff (p q:Prop) [Decidable p] [Decidable q]:
    (decide p==decide q)=decide (p↔q):=by by_cases hp:p <;> by_cases hq:q <;> simp [hp,hq]

theorem gate_four {I:Type} [Fintype I] [DecidableEq I] (E:I→I→Prop) [DecidableRel E]
    (S:Finset I) (r:Fin 28) (f:firstFour r) (j:Nat) (u:Fin 6→I):
    flagGate baseAtlas r j (observation E S u)=markSmall E S (baseFlags r) j (dropSite (dropSite u)):=by
  rw [digits4 _ _ f];rfl

theorem gate_five {I:Type} [Fintype I] [DecidableEq I] (E:I→I→Prop) [DecidableRel E]
    (S:Finset I) (r:Fin 28) (f:firstFive r) (j:Nat) (u:Fin 6→I):
    flagGate baseAtlas r j (observation E S u)=markSmall E S (baseFlags r) j (dropSite u):=by
  rw [digits5 _ _ f];rfl

theorem flag_move_degrees {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
    {S:Finset I} {w:V I} {x z L:ℝ} {i:Fin 17} (h:CutInstance i E S w x z L) (j:Nat):
    0≤average (sample w 6) (fun u=>basePhysical 11 j (observation E S u)) ∧
    0≤average (sample w 6) (fun u=>basePhysical 12 j (observation E S u)):=by
  let m:=markSmall E S (baseFlags 11) j (n:=5)
  have pay:=integer_degree_prices E S w h.probability h.positive
    (Deletion.matrix_triangle E h.symmetry h.loopless h.triangleFree).symmetry h.loopless h.minimum h.degreeCap m
    (mark_positive E S (baseFlags 11) j)
  have norm1 (u:Fin 6→I):basePhysical 11 j (observation E S u)=m (dropSite u)*
      (moveNumerator (decide (E (u 0) (u 5))) (decide (u 0∈S ↔ u 5∈S)):ℝ):=by
    simp only [basePhysical,gate_five E S (11:Fin 28) (by unfold firstFive;decide +kernel:firstFive 11)]
    change m (dropSite u)*((80000*moveNumerator (decide (E (u 0) (u 5))) (decide (u 0∈S)==decide (u 5∈S)):Int):ℝ)/80000=_
    rw [bool_iff];push_cast;ring
  have norm2 (u:Fin 6→I):basePhysical 12 j (observation E S u)=m (dropSite u)*
      ((degreeNumerator (decide (E (u 0) (u 5))):ℝ)/2500):=by
    simp only [basePhysical,gate_five E S (12:Fin 28) (by unfold firstFive;decide +kernel:firstFive 12)]
    change m (dropSite u)*((32*degreeNumerator (decide (E (u 0) (u 5))):Int):ℝ)/80000=_
    push_cast;ring
  simpa only [norm1,norm2] using pay
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.mark_positive
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.bool_iff
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.gate_four
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.gate_five
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.flag_move_degrees
