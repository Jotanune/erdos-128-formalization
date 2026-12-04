import Main_ColoredSampledQuotas
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger Minimum PentagonGluing

variable {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
variable {S:Finset I} {w:V I} {x z L:ℝ} {i:Fin 17}

noncomputable def pairMark (E:I→I→Prop) [DecidableRel E] (S:Finset I) (j:Nat) (p:I×I):ℝ:=
  smallGate baseAtlas 8 j (observation E S (![p.1,p.2]:Fin 2→I))

omit [Fintype I] in
theorem pair_gate (E:I→I→Prop) [DecidableRel E] (S:Finset I) (r:Fin 28) (eight:(baseFlags r).val=8)
    (j:Nat) (u:Fin 6→I):flagGate baseAtlas r j (observation E S u)=pairMark E S j (u 4,u 5):=by
  rw [digits2 baseAtlas r eight]
  unfold pairMark
  rw [show baseFlags r=8 from Fin.ext eight]
  apply congrArg (smallGate baseAtlas 8 j)
  have f:(fun k:Fin 2=>u (shift2 k))=(![u 4,u 5]:Fin 2→I):=by funext k;fin_cases k <;> rfl
  change observation E S (fun k:Fin 2=>u (shift2 k))=observation E S (![u 4,u 5]:Fin 2→I)
  rw [f]

omit [Fintype I] in
theorem primary_pair (E:I→I→Prop) [DecidableRel E] (S:Finset I) (j:Nat) (u:Fin 6→I):
    let c (k:Fin 6):=decide (u k∈S)
    let e:=decide (E (u 0) (u 1))
    let m:=pairMark E S j (u 4,u 5)
    basePhysical 26 j (observation E S u)=((quotaNumerator e (c 0) (c 1) (c 2) (c 3):ℝ)/8)*m ∧
    basePhysical 27 j (observation E S u)=((flagBit (!c 2)*flagBit (!c 3):Int):ℝ)*m:=by
  intro c e m
  constructor
  · rw [basePhysical,pair_gate E S (26:Fin 28) rfl]
    change m*((10000*quotaNumerator e (c 0) (c 1) (c 2) (c 3):Int):ℝ)/80000=_
    push_cast;ring
  · rw [basePhysical,pair_gate E S (27:Fin 28) rfl]
    change m*((80000*flagBit (!c 2 && !c 3):Int):ℝ)/80000=_
    cases h2:c 2 <;> cases h3:c 3 <;> norm_num [flagBit]

theorem CutInstance.sample_primary (h:CutInstance i E S w x z L) (j:Nat):
    0≤priceOn allOperands (Formula.primaryHalf.coeff i) (sampled E S w j):=by
  rw [(basic_bills _ _).2]
  have pay:=integer_primary_quota E S w h.probability (Deletion.matrix_triangle E h.symmetry h.loopless h.triangleFree).symmetry
    (h.mass.symm▸h.mass_bounds.2.1.le) h.bad (pairMark E S j) (fun _=>gate_nonnegative _ _ _ _)
  unfold sampled
  rw [←avg_scale,←map_sub]
  dsimp only at pay
  convert pay using 2;funext u
  change basePhysical 26 j (observation E S u)-(489/20000)*basePhysical 27 j (observation E S u)=_
  rw [(primary_pair E S j u).1,(primary_pair E S j u).2];ring
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.pair_gate
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.primary_pair
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.sample_primary
