import Main_ColoredProjectionTransfer
import Main_ColoredJointTapes
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger Minimum PentagonGluing

variable {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
variable {S:Finset I} {w:V I} {x z L:ℝ} {i:Fin 17}

theorem CutInstance.pay_core (h:CutInstance i E S w x z L) (col:Fin 1031→Column)
    (check:∀ k,primaryCheck (col k) (archive.plain k)=true) (v:ExtensionLine)
    (which:v.table=0 ∨ v.table=2) (offset:v.offset=2680) (raw:v.raw=6) (width:v.caps.size=212)
    (es:List Entry) (run:v.priced lowerTables=some es):
    let H:Fin 23715→ℝ:=surveyed (typeMass (sample w 6) (archive.owner ∘ drawType E S w)) col
    0≤(es.map (entryValue H)).sum:=by
  intro H
  obtain ⟨tab,table,weights,proj⟩:=parsed_extension lowerTables v es run
  have pos:0≤average (sample w 5) (fun u=>(atW v.caps ((prefixOwner 1 (observation E S u)).getD 0):ℝ)/v.common):=by
    rcases which with zero|two
    · rw [zero] at table
      exact h.core_projection projectionKinds0 tab (by simpa only [table] using fields0) _ _ _ _ _ _ _ _ weights proj
    · rw [two] at table
      exact h.core_projection projectionKinds2 tab (by simpa only [table] using fields2) _ _ _ _ _ _ _ _ weights proj
  apply projection_transfer (sample w 5) (fun u=>prefixOwner 1 (observation E S u)) 2680 (6:Int) v.common
    v.caps width H es _ h.prefix_five _ pos
  · simpa only [offset,raw] using projection_list proj
  · simpa only [Int.cast_ofNat] using (h.projection_frequencies col check).1

theorem CutInstance.pay_subcut (h:CutInstance i E S w x z L) (col:Fin 1031→Column)
    (check:∀ k,primaryCheck (col k) (archive.plain k)=true) (v:ExtensionLine)
    (which:v.table=1 ∨ v.table=3) (offset:v.offset=2624) (raw:v.raw=30) (width:v.caps.size=56)
    (es:List Entry) (run:v.priced lowerTables=some es):
    let H:Fin 23715→ℝ:=surveyed (typeMass (sample w 6) (archive.owner ∘ drawType E S w)) col
    0≤(es.map (entryValue H)).sum:=by
  intro H
  obtain ⟨tab,table,weights,proj⟩:=parsed_extension lowerTables v es run
  have pos:0≤average (sample w 4) (fun u=>(atW v.caps ((prefixOwner 0 (observation E S u)).getD 0):ℝ)/v.common):=by
    rcases which with one|three
    · rw [one] at table
      exact h.cut_projection projectionKinds1 tab (by simpa only [table] using fields1) _ _ _ _ _ _ _ _ weights proj
    · rw [three] at table
      exact h.cut_projection projectionKinds3 tab (by simpa only [table] using fields3) _ _ _ _ _ _ _ _ weights proj
  apply projection_transfer (sample w 4) (fun u=>prefixOwner 0 (observation E S u)) 2624 (30:Int) v.common
    v.caps width H es _ h.prefix_four _ pos
  · simpa only [offset,raw] using projection_list proj
  · simpa only [Int.cast_ofNat] using (h.projection_frequencies col check).2

theorem parsed_geometry {k:Nat} {s:String} (ok:extensionFits k s=true):
    ∃ v,readExtension s=some v ∧ v.table=k ∧
      v.offset=(if k%2=0 then 2680 else 2624) ∧ v.raw=(if k%2=0 then 6 else 30) ∧
      v.caps.size=(if k%2=0 then 212 else 56):=by
  cases h:readExtension s with
  | none=>simp [extensionFits,h] at ok
  | some v=>
    simp only [extensionFits,h,Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨v,rfl,ok.1.1.1,by simpa using ok.1.1.2,by simpa using ok.1.2,by simpa using ok.2⟩

theorem original_extensions (i:Fin 17):∃ (a b:String) (t:Nat),items (archivedPacket i).lower "|"=[a,b] ∧
    (t=0 ∨ t=2) ∧ extensionFits t a=true ∧ extensionFits (t+1) b=true:=by
  have proof:=projection_programs i
  let t:=if i=2 || i=3 then 0 else 2
  change (match items (archivedPacket i).lower "|" with | [a,b]=>extensionFits t a && extensionFits (t+1) b | _=>false)=true at proof
  rcases parts:items (archivedPacket i).lower "|" with _|⟨a,_|⟨b,_|rest⟩⟩ <;> simp only [parts,Bool.and_eq_true] at proof <;> try contradiction
  exact ⟨a,b,t,rfl,by dsimp only [t];split <;> simp,proof.1,proof.2⟩

theorem CutInstance.extension_line (h:CutInstance i E S w x z L) (col:Fin 1031→Column)
    (check:∀ k,primaryCheck (col k) (archive.plain k)=true) (k:Nat) (legal:k=0 ∨ k=1 ∨ k=2 ∨ k=3)
    (s:String) (match_:extensionFits k s=true):
    let H:Fin 23715→ℝ:=surveyed (typeMass (sample w 6) (archive.owner ∘ drawType E S w)) col
    0≤(((lowerLine lowerTables s).getD []).map (entryValue H)).sum:=by
  intro H
  obtain ⟨v,read,which,off,raw,size⟩:=parsed_geometry match_
  rw [priced_extension,read,Option.bind_some]
  cases hp:v.priced lowerTables with
  | none=>simp
  | some entries=>
    rcases legal with rfl|rfl|rfl|rfl
    · exact h.pay_core col check v (Or.inl which) off raw size entries hp
    · exact h.pay_subcut col check v (Or.inl which) off raw size entries hp
    · exact h.pay_core col check v (Or.inr which) off raw size entries hp
    · exact h.pay_subcut col check v (Or.inr which) off raw size entries hp

theorem CutInstance.lower_payment (h:CutInstance i E S w x z L) (col:Fin 1031→Column)
    (check:∀ k,primaryCheck (col k) (archive.plain k)=true) (u:Int) (uPos:0<u)
    (a b:Weights) (shape:a.size=23715) (ok:collectLower (archivedPacket i).tables (archivedPacket i).lower u a=some b):
    let H:Fin 23715→ℝ:=surveyed (typeMass (sample w 6) (archive.owner ∘ drawType E S w)) col
    b.size=23715 ∧ ledgerValue H u a≤ledgerValue H u b:=by
  intro H
  rw [(packet_geometry i).2.2.1] at ok
  obtain ⟨size,pay⟩:=lower_account H uPos lowerTables _ a b shape ok
  obtain ⟨s,t,k,eq,kinds,left,right⟩:=original_extensions i
  rw [eq] at pay
  have p:=h.extension_line col check k (by omega) s left
  have q:=h.extension_line col check (k+1) (by omega) t right
  exact ⟨size,by simpa only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero] using
    (show ledgerValue H u a≤ledgerValue H u b by rw [pay];apply le_add_of_nonneg_right;simpa using add_nonneg p q)⟩
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.pay_core
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.pay_subcut
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.parsed_geometry
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.original_extensions
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.extension_line
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.lower_payment
