import Main_ColoredSampledMoves
import Main_ColoredDualLinearAlgebra
import Main_ColoredJointTapes
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger Minimum PentagonGluing

def OrdinaryPrimitive.validPrice:OrdinaryPrimitive→Bool
  | .wedge _|.auxiliary _=>false | _=>true

def plainFormula:Formula→Bool
  | .marked _=>false
  | .ordinary k=>k.validPrice
  | _=>true

theorem plain_formulas:∀ i:Fin 17,(assignedPlain i).all plainFormula=true:=by decide +kernel

variable {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
variable {S:Finset I} {w:V I} {x z L:ℝ} {i:Fin 17}

theorem CutInstance.sample_extras (h:CutInstance i E S w x z L) (tag:Nat) (k:OrdinaryPrimitive)
    (allowed:k.validPrice=true):0≤priceOn allOperands ((Formula.ordinary k).coeff i) (sampled E S w tag):=by
  change 0≤priceOn allOperands (fun p=>unit p (.simple k)) _
  rw [price_unit allOperands library_nodup]
  split
  next _=>
    change 0≤average (sample w 6) (fun u=>k.field (observation E S u))
    rw [←(chosen_prices E h.symmetry h.loopless h.triangleFree S w h.probability).2.2.2.1]
    cases k with
    | root r a b e=>exact h.ordinary (rootKind r) a b e
    | parity=>exact h.ordinary .parity false false false
    | cubic o=>exact h.ordinary (.cubic o) false false false
    | reference t e c o=>exact h.ordinary (.reference t e c o) false false false
    | wedge _=>contradiction
    | auxiliary _=>contradiction
  next _=>exact le_rfl

set_option maxRecDepth 8192 in
theorem CutInstance.sample_wedge (h:CutInstance i E S w x z L) (tag:Nat) (rule:Wedge.WedgeRow):
    0≤priceOn allOperands ((Formula.wedge rule).coeff i) (sampled E S w tag):=by
  let key:=archive.owner ∘ drawType E S w
  let π:=typeMass (sample w 6) key
  let a:=(archiveWedgeBudget i).coefficients rule
  let F (b:Bool) (k:Fin 1031):ℝ:=featureMean (wedgeFeature b) (archive.plain k)
  have pay:=(archiveWedgeBudget i).on_law (archiveCutPrice i) (low_shore_certificates i).1
    (low_shore_certificates i).2.1 E S w h.probability (Deletion.matrix_triangle E h.symmetry h.loopless h.triangleFree)
    h.minimum h.degreeCap h.mass_bounds.1 h.mass_bounds.2.1 h.mass h.right h.cross h.clipped h.bad h.bisection h.trisection
    key archive.plain (fun u=>by obtain ⟨perm,_,eq⟩:=chosen_models E h.symmetry h.loopless h.triangleFree S w h.probability u;exact ⟨perm,eq⟩) rule
  have one:sampled E S w tag .one=1:=avg_constant _ (sample_law w h.probability 6) _
  have field (b:Bool):sampled E S w tag (.simple (.wedge b))=average π (F b):=
    ((chosen_prices E h.symmetry h.loopless h.triangleFree S w h.probability).2.2.2.1 (wedgeFeature b)).symm
  rw [wedge_bill,one,mul_one,field,field]
  change 0≤(a.1:ℝ)+(a.2.1:ℝ)*average π (F false)+(a.2.2:ℝ)*average π (F true)
  dsimp only at pay
  change 0≤average π (((fun _=>(a.1:ℝ))+(fun k=>(a.2.1:ℝ)*F false k))+(fun k=>(a.2.2:ℝ)*F true k)) at pay
  simpa only [map_add,avg_constant π (type_law _ (sample_law w h.probability 6) key),avg_scale] using pay
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.plain_formulas
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.sample_extras
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.sample_wedge
