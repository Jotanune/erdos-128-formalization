import Main_ColoredJointRegister
import Main_ColoredCanonicalAssignment
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.IntegerLedger
open MaskCode Cuts Minimum

def ownerCompat:Prop:=parseOwner ownerSource=some archive.owners ∧ archive.owners.size=5927 ∧
  ∀ k:Fin 5927,atN archive.owners k<1031
instance : Decidable ownerCompat:=by unfold ownerCompat;infer_instance
theorem physical_owner_check : ownerCompat := by native_decide

theorem packet_owner (i:Fin 17):(archivedPacket i).owner=ownerSource:=by fin_cases i <;> rfl

/-- This is the numerical upper estimate on the genuine distribution of
observed, compatibly marked samples. The sign of the physical row identity
is a separate issue. The two sides use the same sample and the same cut. -/
theorem observed_negative (idx:Fin 17) {I:Type} [Fintype I] [DecidableEq I]
    (E:I→I→Prop) [DecidableRel E] (sy:Symmetric E) (ir:Irreflexive E) (tf:PathStructure.TriangleFree E)
    (w:V I) (hw:capacities w) (S:Finset I):
    let p:=archivedPacket idx
    let key:=drawType E S w
    ∃ (plain marked:Array Column) (base mark:Weights),
    p.plain=some plain ∧ p.marked=some marked ∧
    rawCollection p.tables p.linearBase p.grams p.lower p.uBase p.nBase=some base ∧
    rawCollection p.tables p.linearMarked "" "" p.uMark p.nMark=some mark ∧
    average (typeMass (sample w 6) (archive.owner ∘ key)) (fun k=>((dot base (plain[k.val]?.getD []):Int):ℝ)/p.uBase)+
      average (typeMass (sample w 6) key) (fun k=>((dot mark (marked[k.val]?.getD []):Int):ℝ)/p.uMark)<0:=by
  intro p key
  obtain ⟨plain,marked,owners,base,mark,hp,hm,ho,hb,hr,neg⟩:=all_negative idx
  rw [packet_owner,physical_owner_check.1] at ho
  have own:=Option.some.inj ho
  subst owners
  let f (k:Fin 1031):ℝ:=(dot base (plain[k.val]?.getD []):ℝ)/p.uBase
  let g (k:Fin 5927):ℝ:=(dot mark (marked[k.val]?.getD []):ℝ)/p.uMark
  let ν:=typeMass (sample w 6) key
  let π:=typeMass (sample w 6) (archive.owner ∘ key)
  obtain ⟨_,law,compatible,_,_⟩:=chosen_prices E sy ir tf S w hw
  have on (k:Fin 5927):f (archive.owner k)+g k≤(p.ceiling:ℝ)/p.scale ∧ (p.ceiling:ℝ)/p.scale<0:=by
    have hk:k.val<archive.owners.size:=by rw [physical_owner_check.2.1];exact k.isLt
    have h:=neg k.val hk
    have small:=physical_owner_check.2.2 k
    have ownerAt:(archive.owner k).val=archive.owners[k.val]:=by
      change atN archive.owners k.val%1031=archive.owners[k.val]
      rw [Nat.mod_eq_of_lt small]
      simp only [atN,getElem?_pos archive.owners k.val hk,Option.getD_some]
    exact ⟨by simpa only [f,g,ownerAt] using h.2.2.1,h.2.2.2⟩
  refine ⟨plain,marked,base,mark,hp,hm,hb,hr,?_⟩
  change average π f+average ν g<0
  rw [compatible f,←map_add]
  exact (average_cap ν law _ _ (fun k _=>(on k).1)).trans_lt (on 0).2
end SparseHalfSuite.ColoredCuts.IntegerLedger
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.physical_owner_check
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.packet_owner
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.observed_negative
