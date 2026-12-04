import Main_ColoredMarkedAssembly
import Main_ColoredJointTapes
import Main_ColoredMeanLedger
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger

theorem marked_collection (t:Array (Option LowerTable)) (l:String) (u:Int) (n:Nat):
    rawCollection t l "" "" u n=collectLinear l u (Array.replicate n 0):=by
  simp only [rawCollection,collectGrams,collectLower,show items "" "|"=[] by rfl,List.foldlM_nil]
  cases h:collectLinear l u (Array.replicate n 0) <;> rfl

theorem CutInstance.marked_payment {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
    {S:Finset I} {w:V I} {x z L:ℝ} {i:Fin 17} (h:CutInstance i E S w x z L) (orig:Array Column)
    (check:∀ k:Fin 5927,markedAtlas.matches (orig[k.val]?.getD []) (archive.marked k)=true)
    (v:Weights) (ok:rawCollection (archivedPacket i).tables (archivedPacket i).linearMarked "" ""
      (archivedPacket i).uMark (archivedPacket i).nMark=some v):
    0≤average (typeMass (sample w 6) (drawType E S w))
      (fun k:Fin 5927=>(dot v (orig[k.val]?.getD []):ℝ)/(archivedPacket i).uMark):=by
  obtain ⟨_,_,_,_,size,_,pos⟩:=packet_geometry i
  rw [marked_collection,size] at ok
  let c (j:Fin 5927):=orig[j.val]?.getD []
  let π:=typeMass (sample w 6) (drawType E S w)
  let H:Fin 25→ℝ:=rawField π c
  obtain ⟨len,non⟩:=linear_tape_price H axes1 i (assignedMarks i) _ (signed_1 i) pos
    (Array.replicate 25 0) v (by simp) ok (h.marked_ledger c check)
  change 0≤average π (fun k=>(dot v (c k):ℝ)/(archivedPacket i).uMark)
  rw [expected_dot π c v len]
  have zero:ledgerValue H (archivedPacket i).uMark (Array.replicate 25 0)=0:=by
    simp [ledgerValue,atW]
  rw [zero] at non
  exact non
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.marked_collection
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.marked_payment
