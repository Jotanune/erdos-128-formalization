import Main_ColoredSampledMoves
import Main_ColoredDualLinearAlgebra
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger Minimum PentagonGluing DegreeReduction

variable {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
variable {S:Finset I} {w:V I} {x z L:ℝ} {i:Fin 17}

omit [Fintype I] in
theorem bit_mass (S:Finset I) (a:I):(flagBit (decide (a∈S)):ℝ)=markShore S a:=by
  by_cases yes:a∈S <;> simp [flagBit,markShore,yes]

theorem mass_pair (E:I→I→Prop) [DecidableRel E] (S:Finset I) (j:Nat) (u:Fin 6→I):
    let m:=markSmall E S (baseFlags 9) j (dropSite u)
    basePhysical 9 j (observation E S u)=m ∧
    basePhysical 10 j (observation E S u)=m*markShore S (u 5):=by
  intro m
  have q9:=gate_five E S (9:Fin 28) (by unfold firstFive;decide +kernel) j u
  have q10:=gate_five E S (10:Fin 28) (by unfold firstFive;decide +kernel) j u
  constructor
  · rw [basePhysical,q9];change m*(80000:ℝ)/80000=m;ring
  · rw [basePhysical,q10]
    change m*((80000*flagBit (decide (u 5∈S)):Int):ℝ)/80000=m*markShore S (u 5)
    push_cast;rw [bit_mass];ring

theorem CutInstance.sample_mass (h:CutInstance i E S w x z L) (j:Nat) (side:Bool):
    0≤priceOn allOperands ((Formula.mass side).coeff i) (sampled E S w j):=by
  rw [mass_bill]
  let b:=archiveCutPrice i
  let m:=markSmall E S (baseFlags 9) j (n:=5)
  let μ:=sample w 6
  have stored:b∈archiveScalarPrices:=List.getElem_mem _
  have both:=(archived_flag_prices (matrixOf E) (Deletion.matrix_triangle E h.symmetry h.loopless h.triangleFree).symmetry
    w h.probability S b stored h.mass h.right h.cross h.clipped).2 m (mark_positive E S (baseFlags 9) j)
  have pay9:sampled E S w j (.base 9)=average μ (fun u=>m (dropSite u)):=by
    apply congrArg (average μ);funext u;exact (mass_pair E S j u).1
  have pay10:sampled E S w j (.base 10)=average μ (fun u=>m (dropSite u)*markShore S (u 5)):=by
    apply congrArg (average μ);funext u;exact (mass_pair E S j u).2
  rw [pay9,pay10]
  cases side with
  | false=>
    simp only [Bool.false_eq_true,if_false,one_mul]
    rw [←avg_scale,←map_sub]
    convert both.1 using 2;funext u;dsimp [Pi.sub_apply];ring
  | true=>
    simp only [if_true,neg_one_mul,neg_sub]
    rw [←avg_scale,←map_sub]
    convert both.2 using 2;funext u;dsimp [Pi.sub_apply];ring

theorem big_pair (E:I→I→Prop) [DecidableRel E] (S:Finset I) (j:Nat) (u:Fin 6→I):
    let m:=markSmall E S (baseFlags 7) j (dropSite (dropSite u))
    basePhysical 7 j (observation E S u)=m*geoSample (matrixOf E) S .large (u 4,u 5) ∧
    basePhysical 2 j (observation E S u)=m*geoSample (matrixOf E) S .yy (u 4,u 5):=by
  intro m
  have price (k:PairKind):((40000*(pairNumerator k (decide (u 4∈S)) (decide (u 5∈S)) (decide (E (u 4) (u 5))):Int):Int):ℝ)/80000=
      geoSample (matrixOf E) S k (u 4,u 5):=by
    push_cast;rw [pair_numerator_exact E S k (u 4,u 5)];ring
  constructor
  · rw [basePhysical,gate_four E S (7:Fin 28) (by unfold firstFour;decide +kernel),mul_div_assoc];exact congrArg (m*·) (price .large)
  · rw [basePhysical,gate_four E S (2:Fin 28) (by unfold firstFour;decide +kernel),mul_div_assoc];exact congrArg (m*·) (price .yy)

theorem CutInstance.sample_large (h:CutInstance i E S w x z L) (j:Nat):
    0≤priceOn allOperands (Formula.largeHalf.coeff i) (sampled E S w j):=by
  rw [(basic_bills _ _).1]
  let m:=markSmall E S (baseFlags 7) j (n:=4)
  have big:1/2≤value w Sᶜ:=by rw [h.mass_bounds.2.2];linarith only [h.mass_bounds.2.1]
  have pay:=flagged_large_shore (matrixOf E) (Deletion.matrix_triangle E h.symmetry h.loopless h.triangleFree).symmetry
    w h.probability S big h.bad m (mark_positive E S (baseFlags 7) j)
  unfold sampled
  rw [←avg_scale,←map_sub]
  convert pay using 2
  funext u
  change basePhysical 7 j (observation E S u)-(489/5000)*basePhysical 2 j (observation E S u)=_
  rw [(big_pair E S j u).1,(big_pair E S j u).2];ring

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.bit_mass
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.mass_pair
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.sample_mass
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.big_pair
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.sample_large
