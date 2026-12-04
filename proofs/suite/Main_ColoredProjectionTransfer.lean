import Main_ColoredProjectionPorts
import Main_ColoredProjectionPayment
import Main_ColoredProjectionShape
import Main_ColoredGramsOnPacket
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger Minimum PentagonGluing

theorem projection_list {off:Nat} {raw common:Int} {caps prices:Weights} {owners:Array Nat}
    {cols:Array Column} {entries:List Entry} (yes:projectionEntries off raw common caps owners cols prices=some entries):
    entries=(List.range caps.size).map (fun j=>Entry.mk (off+j) (atW caps j) (raw*common)):=by
  unfold projectionEntries at yes
  split at yes
  · exact (Option.some.inj yes).symm
  · contradiction

theorem projection_transfer {K:Type} [Fintype K] (π:V K) (codeAt:K→Option Nat) {m n:Nat} (off:Nat)
    (raw common:Int) (caps:Weights) (shape:caps.size=m) (H:Fin n→ℝ) (es:List Entry)
    (entries:es=(List.range caps.size).map (fun j=>Entry.mk (off+j) (atW caps j) (raw*common)))
    (legal:∀ k,∃ t:Fin m,codeAt k=some t.val)
    (price:∀ j:Fin m,extendedField H (off+j.val)/(raw:ℝ)=average π (fun k=>if codeAt k=some j.val then (1:ℝ) else 0))
    (non:0≤average π (fun k=>(atW caps ((codeAt k).getD 0):ℝ)/common)):
    0≤(es.map (entryValue H)).sum:=by
  subst m
  choose owner own using legal
  have real (j:Fin caps.size):extendedField H (off+j.val)/(raw:ℝ)=average π (fun k=>if owner k=j then (1:ℝ) else 0):=by
    rw [price]
    apply congrArg (average π);funext k
    simp only [own,Option.some.injEq,Fin.val_inj]
  rw [entries,projection_payment π caps owner H off raw common real]
  simpa only [own,Option.getD_some] using non

theorem parsed_extension (tables:Array (Option LowerTable)) (v:ExtensionLine) (es:List Entry)
    (run:v.priced tables=some es):∃ t,tables[v.table]?.join=some t ∧
    projectionWeights v.weights t.rowDiv v.prices v.multiplier v.common=true ∧
    projectionEntries v.offset v.raw v.common v.caps t.owners t.cols v.prices=some es:=by
  cases h:tables[v.table]?.join with
  | none=>simp [ExtensionLine.priced,h] at run
  | some t=>
    by_cases valid:projectionWeights v.weights t.rowDiv v.prices v.multiplier v.common=true
    · exact ⟨t,rfl,valid,by simpa [ExtensionLine.priced,h,valid,guard] using run⟩
    · simp [ExtensionLine.priced,h,valid,guard,Alternative.failure] at run
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.projection_list
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.projection_transfer
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.parsed_extension
