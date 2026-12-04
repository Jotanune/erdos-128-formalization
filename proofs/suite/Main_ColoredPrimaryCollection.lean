import Main_ColoredSampledScalars
import Main_ColoredSampledPrimary
import Main_ColoredSampledExtras
import Main_ColoredSampledAnchors
import Main_ColoredExtensionsOnPacket
import Main_ColoredLinearAssembly
import Main_ColoredMeanLedger
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger Minimum PentagonGluing

variable {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
variable {S:Finset I} {w:V I} {x z L:ℝ} {i:Fin 17}

theorem CutInstance.plain_ledger (h:CutInstance i E S w x z L) (col:Fin 1031→Column)
    (check:∀ k,primaryCheck (col k) (archive.plain k)=true) (f:Formula) (present:f∈assignedPlain i)
    (j:Nat) (scope:∀ a∈nonzeroAxes axes0 i f,j<a.width):
    0≤formulaBill (surveyed (typeMass (sample w 6) (archive.owner ∘ drawType E S w)) col (n:=23715)) axes0 i f j:=by
  rw [h.operand_sum col check f j scope]
  change 0≤priceOn allOperands (f.coeff i) (sampled E S w j)
  have legal:=List.all_eq_true.mp (plain_formulas i) f present
  cases f with
  | mass side=>exact h.sample_mass j side
  | scalar f=>exact h.sample_scalar j f
  | fixed q=>rw [fixed_bill];exact h.sample_fixed q j
  | largeHalf=>exact h.sample_large j
  | primaryHalf=>exact h.sample_primary j
  | anchor choice=>exact h.sample_anchor j choice
  | product f=>exact h.sample_product j f
  | wedge f=>exact h.sample_wedge j f
  | ordinary f=>exact h.sample_extras j f legal
  | marked _=>contradiction

theorem CutInstance.base_payment (h:CutInstance i E S w x z L) (orig:Array Column)
    (read:plainColumns=some orig) (check:∀ k:Fin 1031,primaryCheck (orig[k.val]?.getD []) (archive.plain k)=true) (v:Weights)
    (ok:rawCollection (archivedPacket i).tables (archivedPacket i).linearBase (archivedPacket i).grams
      (archivedPacket i).lower (archivedPacket i).uBase (archivedPacket i).nBase=some v):
    0≤average (typeMass (sample w 6) (archive.owner ∘ drawType E S w)) (fun k:Fin 1031=>
      (dot v (orig[k.val]?.getD []):ℝ)/(archivedPacket i).uBase):=by
  obtain ⟨_,_,_,width,_,positive,_⟩:=packet_geometry i
  let p:=archivedPacket i
  let cols (k:Fin 1031):=orig[k.val]?.getD []
  let π:=typeMass (sample w 6) (archive.owner ∘ drawType E S w)
  let H:Fin 23715→ℝ:=surveyed π cols
  rw [rawCollection,width] at ok
  cases lin:collectLinear p.linearBase p.uBase (Array.replicate 23715 0) with
  | none=>change ((collectLinear p.linearBase p.uBase _).bind _)=some v at ok;simp [lin] at ok
  | some a=>
    have co:((collectGrams p.grams p.uBase a).bind (collectLower p.tables p.lower p.uBase))=some v:=by simpa only [p,lin,Option.bind_some] using ok
    cases mul:collectGrams p.grams p.uBase a with
    | none=>simp only [mul,Option.bind_none] at co;contradiction
    | some b=>
      have low:collectLower p.tables p.lower p.uBase b=some v:=by simpa only [mul,Option.bind_some] using co
      obtain ⟨sa,na⟩:=linear_tape_price H axes0 i (assignedPlain i) _ (signed_0 i) positive _ a (by simp) lin (h.plain_ledger cols check)
      obtain ⟨sb,nb⟩:=h.gram_payment orig read p.uBase positive a b sa mul
      obtain ⟨sv,nv⟩:=h.lower_payment cols check p.uBase positive b v sb low
      change 0≤average π (fun k=>(dot v (cols k):ℝ)/p.uBase)
      rw [expected_dot π cols v sv]
      have zero:ledgerValue H p.uBase (Array.replicate 23715 0)=0:=by simp [ledgerValue,atW]
      change 0≤ledgerValue H p.uBase v
      rw [←zero]
      exact na.trans (nb.trans nv)
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.plain_ledger
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.base_payment
