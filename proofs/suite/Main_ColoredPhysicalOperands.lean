import Main_ColoredPrimaryMoments
import Main_ColoredSampledBases
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger Minimum PentagonGluing

def allOperands:List Primitive:=
  [.one]++(List.finRange 28).map Primitive.base ++coordinates.map (fun p=>.geo p.1 p.2)++
    ordinaryAtlas.rows.map (fun p=>.simple p.2)

theorem operands_match : (axes0.map Axis.primitive).Perm allOperands := by native_decide

noncomputable def Primitive.payoff (p:Primitive) (j:Nat) (v:ColourSix):ℝ:=match p with
  | .one=>1
  | .base r=>basePhysical r j v
  | .geo r s=>(if pairTag (v.1 4) (v.1 5) (v.2 4 5)=j then (geoInteger v (r,s):ℝ)/4 else 0)
  | .simple f=>f.field v
  | _=>0

theorem geo_in_bank (a:Axis) (ha:a∈axes0) (r s:Fin 9) (kind:a.primitive=.geo r s):(r,s)∈coordinates:=by
  have item:a.primitive∈axes0.map Axis.primitive:=List.mem_map.mpr ⟨a,ha,rfl⟩
  have row:=operands_match.mem_iff.mp item
  simpa [allOperands,kind] using row

theorem CutInstance.operand_price {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
    {S:Finset I} {w:V I} {x z L:ℝ} {i:Fin 17} (h:CutInstance i E S w x z L) (col:Fin 1031→Column)
    (check:∀ k,primaryCheck (col k) (archive.plain k)=true) (a:Axis) (ha:a∈axes0) (j:Nat) (fit:j<a.width):
    extendedField (surveyed (typeMass (sample w 6) (archive.owner ∘ drawType E S w)) col (n:=23715)) (a.offset+j)/(a.divisor:ℝ)=
    average (sample w 6) (fun u=>a.primitive.payoff j (observation E S u)):=by
  have shape:=plain_axis a ha
  cases k:a.primitive with
  | base r=>exact h.base_port_price col check a ha j fit r k
  | one=>
    simp only [plainAxisFits,k,Bool.and_eq_true,beq_iff_eq] at shape
    have port:a.offset+j=0:=by omega
    apply h.plain_port col check a ha j fit _ (by simp [k,Primitive.scale])
    intro v;simp [port,k,constant_port,Primitive.scale,Primitive.payoff]
  | simple f=>
    simp only [plainAxisFits,k,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at shape
    have tag:j=0:=by omega
    subst j
    apply h.plain_port col check a ha 0 fit _ (by simp [k,Primitive.scale])
    intro v;simp only [Nat.add_zero,k,simple_port v _ f shape.1.2,Primitive.scale,Primitive.payoff]
    linear_combination (norm := ring_nf) 50000000*(f.cast_num v)
  | geo r s=>
    apply h.plain_port col check a ha j fit _ (by simp [k,Primitive.scale])
    intro v
    rw [geo_port v a ha (r,s) (geo_in_bank a ha r s k) k j fit]
    by_cases ok:pairTag (v.1 4) (v.1 5) (v.2 4 5)=j <;> simp [Primitive.scale,k,Primitive.payoff,ok]
    ring
  | mark f=>simp [plainAxisFits,k] at shape
  | markMass=>simp [plainAxisFits,k] at shape

theorem omit_zero {α:Type} (xs:List α) (weight:α→ℚ) (cost:α→ℝ):
    ((xs.filter (fun x=>weight x≠0)).map (fun x=>(weight x:ℝ)*cost x)).sum=
      (xs.map (fun x=>(weight x:ℝ)*cost x)).sum:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>by_cases z:weight a=0 <;> simp [z] at ih ⊢ <;> exact ih

theorem CutInstance.operand_sum {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
    {S:Finset I} {w:V I} {x z L:ℝ} {i:Fin 17} (h:CutInstance i E S w x z L) (col:Fin 1031→Column)
    (check:∀ k,primaryCheck (col k) (archive.plain k)=true) (f:Formula) (j:Nat)
    (scope:∀ a∈nonzeroAxes axes0 i f,j<a.width):
    formulaBill (surveyed (typeMass (sample w 6) (archive.owner ∘ drawType E S w)) col (n:=23715)) axes0 i f j=
      (allOperands.map (fun p=>(f.coeff i p:ℝ)*average (sample w 6) (fun u=>p.payoff j (observation E S u)))).sum:=by
  let value (p:Primitive):ℝ:=average (sample w 6) (fun u=>p.payoff j (observation E S u))
  have priced (a:Axis) (used:a∈nonzeroAxes axes0 i f):extendedField (surveyed (typeMass (sample w 6) (archive.owner ∘ drawType E S w)) col (n:=23715))
      (a.offset+j)/(a.divisor:ℝ)=value a.primitive:=h.operand_price col check a (List.mem_filter.mp used).1 j (scope a used)
  unfold formulaBill
  calc
    _ = ((nonzeroAxes axes0 i f).map (fun a=>(f.coeff i a.primitive:ℝ)*value a.primitive)).sum:=by
      apply congrArg List.sum;apply List.map_congr_left;intro a used;rw [priced a used]
    _ = (axes0.map (fun a=>(f.coeff i a.primitive:ℝ)*value a.primitive)).sum:=
      omit_zero axes0 (fun a=>f.coeff i a.primitive) (fun a=>value a.primitive)
    _ = _:=by simpa only [List.map_map,Function.comp_def,value] using
        (operands_match.map (fun p=>(f.coeff i p:ℝ)*value p)).sum_eq
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.operands_match
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.geo_in_bank
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.operand_price
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.omit_zero
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.operand_sum
